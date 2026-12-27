import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s31713 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 747675606019473422) (lf 57349)) (node (lf 53328528793625) (lf 1135023667417153620) (lf 53328528793625) (lf 53328528793625)) (node (lf 869299194305118384) (lf 7527055302971760164908) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925351) (lf 1071947981182058534) (lf 1925351) (lf 1925351))) (node (node (lf 7305658333200028598407) (lf 3187075) (lf 1107976777864888342) (lf 7305658333200028598407)) (node (lf 90673421238059478307651596) (lf 589864) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827885064449117683724) (lf 1135019264605519944) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091565) (lf 1130533262801600592) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5570207763) (lf 83565568352280) (lf 118759605174308) (lf 5570207763)) (node (lf 1080969475564880044) (lf 13690830920) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1531274456545771588) (lf 698139315498287116) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 139104664576181) (lf 747672307484590088) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7896026202252887867526) (lf 918841537910636588) (lf 1108015264664748112) (lf 7896026202252887867526)) (node (lf 864792845495992472) (lf 1080947480969461784) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810643) (lf 118757658886164) (lf 1810643) (lf 1810643)) (node (lf 3195149) (lf 666609712812425228) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3440973) (lf 972874286065123342) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 98966247473176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412128261) (lf 8855355984270085161004) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778560549) (lf 1071953478740197424) (lf 6778560549) (lf 6778560549))) (node (node (lf 10201669764) (lf 13087473688) (lf 101166210138144) (lf 10201669764)) (node (lf 8707709976289488486540) (lf 116559775957036) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132676) (lf 1080976069211586636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438291535) (lf 134156257550444) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 99516339626131) (lf 774704902311346204) (lf 1062968270456193062) (lf 99516339626131)) (node (lf 1387141674136125476) (lf 16107044942) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 121510330671253) (lf 1130517865075179532) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007731) (lf 6494001586253917896712) (lf 1007731) (lf 1007731))) (node (node (lf 119307280507017) (lf 100066497462326) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564843) (lf 810733699665920028) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 135250333319190) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 1071933684510359564) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3408215) (lf 8707538824106122330132) (lf 9463472261)) (node (lf 127005875364007) (lf 98966515908636) (lf 127005875364007) (lf 127005875364007)) (node (lf 117661100425350) (lf 954858786970566702) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040911015) (lf 138004682702958) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049483) (lf 12215148598) (lf 1071964470836232224) (lf 95118293049483)) (node (lf 105015240155303) (lf 138550143057966) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929465414) (lf 698136016694919176) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856946225) (lf 6051162634893771505672) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 17044108140563) (lf 774708756708950046) (lf 118760410644548) (lf 17044108140563)) (node (lf 30239992635415) (lf 702645107438092312) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881943) (lf 698139315632504846) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523849825) (lf 135252279361544) (lf 8523849825) (lf 8523849825))) (node (node (lf 1269907) (lf 1080971125838446656) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 819742002056183838) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 16846323744) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 8707610877302113878028) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543626759) (lf 3195235) (lf 8707754996888236507156) (lf 1543626759)) (node (lf 3154485291) (lf 100066161770526) (lf 3154485291) (lf 3154485291)) (node (lf 5302214667) (lf 100064014434358) (lf 5302214667) (lf 5302214667)) (node (lf 15772246187) (lf 135253084823620) (lf 15772246187) (lf 15772246187))) (node (node (lf 25840603750407) (lf 15033172003) (lf 6494001601647080685604) (lf 25840603750407)) (node (lf 62125695688749) (lf 12214452278) (lf 62125695688749) (lf 62125695688749)) (node (lf 16107839692) (lf 891797947497889800) (lf 16107839692) (lf 16107839692)) (node (lf 132507191877809) (lf 6493920521460625080328) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 87421443301511) (lf 100059182333987) (lf 1062968272469459012) (lf 87421443301511)) (node (lf 135801968418967) (lf 7527046284777389129752) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441764505) (lf 1062934733740933134) (lf 119311441764505) (lf 119311441764505)) (node (lf 3195139) (lf 1071975467697684488) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 1080976068271767619) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 954862082686615592) (lf 4228309039) (lf 4228309039)) (node (lf 123710025179345) (lf 1071946881670430756) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424565) (lf 1098986070613721100) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 891790796242812942) (lf 155659)) (node (lf 53330676293661) (lf 1135024766928781398) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115490054320) (lf 864785691287486508) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990891) (lf 135251071557670) (lf 1990891) (lf 1990891))) (node (node (lf 40134926082057) (lf 3473789) (lf 8707800033984021921814) (lf 40134926082057)) (node (lf 130304007577771) (lf 14362001448) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082885) (lf 1080980466318344264) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007368016167116) (lf 138005085552720) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12013723795) (lf 783715955561054232) (lf 972891879727824932) (lf 12013723795)) (node (lf 131954281685164) (lf 16107044936) (lf 131954281685164) (lf 131954281685164)) (node (lf 1531274456545656852) (lf 738675560435449868) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 1135041812513849524) (lf 891787497707929608) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 18143619768341) (lf 107213927465004) (lf 135255769677932) (lf 18143619768341)) (node (lf 516157) (lf 1134990677437808664) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 738675561106538518) (lf 1827027) (lf 1827027)) (node (lf 3244303) (lf 972858892767887372) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 972885281181564942) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 112160387203096) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115943859833552900) (lf 7527082325669036064814) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 135251742646320) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 10940039198) (lf 936845484885409824) (lf 11476770955)) (node (lf 26941189316623) (lf 138550008840236) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 9298240000213807661152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110620845065368920025317422) (lf 135255768916076) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108525703317) (lf 107212853280796) (lf 135256306139174) (lf 117108525703317)) (node (lf 134702322573461) (lf 131955623329876) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406036) (lf 138003205947404) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056427) (lf 1098969577670623240) (lf 2056427) (lf 2056427))) (node (node (lf 119309428007061) (lf 1008906383028650038) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466523) (lf 8855392004271011168284) (lf 1466523) (lf 1466523)) (node (lf 8389369933) (lf 96767425511456) (lf 8389369933) (lf 8389369933)) (node (lf 3473695) (lf 828752500785184780) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000375941) (lf 3539287) (lf 1062930883167911956) (lf 10000375941)) (node (lf 1035927981061849222) (lf 112160655638556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 918833285130944564) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720617126) (lf 891820488761327684) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112711552835717) (lf 13087801408) (lf 1062958370958917664) (lf 112711552835717)) (node (lf 131404458746023) (lf 12080185396) (lf 131404458746023) (lf 131404458746023)) (node (lf 1712209) (lf 698140414741495816) (lf 1712209) (lf 1712209)) (node (lf 7584211025) (lf 7305541231908302716936) (lf 7584211025) (lf 7584211025))) (node (node (lf 30238247673863) (lf 819744752982736926) (lf 118761215950928) (lf 30238247673863)) (node (lf 1396149973036711958) (lf 711652306692849688) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 135804116164807) (lf 738675560569667598) (lf 135804116164807) (lf 135804116164807)) (node (lf 1040449) (lf 8707745983091911983112) (lf 1040449) (lf 1040449))) (node (node (lf 51129505521685) (lf 10939383880) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953559213) (lf 86869874901022) (lf 12953559213) (lf 12953559213)) (node (lf 6376054863) (lf 16846340128) (lf 6376054863) (lf 6376054863)) (node (lf 3440941) (lf 972874285930905612) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4764917767) (lf 3228009) (lf 134154915315732) (lf 4764917767)) (node (lf 11745452171) (lf 10603839518) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 105561572573248) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 118760544624710) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961593105864873598982) (lf 16107044899) (lf 1098969579549671460) (lf 9961593105864873598982)) (node (lf 35737416605737) (lf 131953610063926) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 118757658787848) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919390896) (lf 972858892499451912) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 118207768879239) (lf 112163272884264) (lf 8707800060372300988486) (lf 118207768879239)) (node (lf 7010591510958326464662) (lf 810731501045317656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008925627905638552) (lf 134150821625870) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3350935) (lf 1108015259832909832) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614550798350) (lf 112163273293900) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341871) (lf 5235081256) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095064) (lf 1130500274633703462) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408183) (lf 1062968268711362572) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 135249459937294) (lf 1204357)) (node (lf 303139) (lf 131954482593904) (lf 303139) (lf 303139)) (node (lf 680003) (lf 918828887084433452) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 1130511270421233712) (lf 1990819) (lf 1990819))) (node (node (lf 79791760605869319544422404) (lf 3383707) (lf 1108015260772433942) (lf 79791760605869319544422404)) (node (lf 130304007577765) (lf 1032232) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 1080987063388209224) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 138004548747372) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 29139004465171) (lf 918841536568459288) (lf 1062968270321975332) (lf 29139004465171)) (node (lf 12282405043) (lf 116561923440716) (lf 12282405043) (lf 12282405043)) (node (lf 134704470319301) (lf 1130500272888872972) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805928259798) (lf 135249057284104) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10330320810210796666888) (lf 918841538044854318) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 417835) (lf 810733698323644444) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 138001058545686) (lf 2056403) (lf 2056403)) (node (lf 3375385) (lf 738667307118886924) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 1062968268845580302) (lf 2483101701)) (node (lf 1026919682161262724) (lf 123155503644696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026932878448541828) (lf 864786794422992942) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909415) (lf 138001998348358) (lf 909415) (lf 909415))) (node (node (lf 13624500363) (lf 1597480) (lf 108863999754272) (lf 13624500363)) (node (lf 61026049810447) (lf 105564793733166) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523106831) (lf 85221547401228) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080995317913796782) (lf 135255903395950) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136348821) (lf 954848888547205148) (lf 972885283463266352) (lf 117110136348821)) (node (lf 134702591025301) (lf 138552827412566) (lf 134702591025301) (lf 134702591025301)) (node (lf 1540282755446358086) (lf 1071941932861472780) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 1139548161054703836) (lf 7305703361494888349704) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 972878684850667656) (lf 100066497904694) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056347) (lf 918821190502776862) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 138001863180320) (lf 15101305037) (lf 15101305037)) (node (lf 3326241) (lf 972867688861040652) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 1098968478964285460) (lf 13221666949)) (node (lf 2751782949) (lf 123155772080156) (lf 2751782949) (lf 2751782949)) (node (lf 44535120453641) (lf 1135006070465953844) (lf 44535120453641) (lf 44535120453641)) (node (lf 598057) (lf 118760410406980) (lf 598057) (lf 598057))) (node (node (lf 918828891447050372) (lf 13691543628) (lf 1071971067906097184) (lf 918828891447050372)) (node (lf 8781505959783715651750) (lf 117659824472116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434569) (lf 747682759421771784) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194641) (lf 1107962483273990152) (lf 7584194641) (lf 7584194641))) (node (node (lf 30238650327047) (lf 918841536971112478) (lf 16510779576) (lf 30238650327047)) (node (lf 101717107957927) (lf 711652312464211992) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 101165472792590) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024065) (lf 972886380290555912) (lf 1024065) (lf 1024065))) (node (node (lf 85837127663781805736280076) (lf 131954482479176) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058205) (lf 783720896249823272) (lf 12685058205) (lf 12685058205)) (node (lf 6375989279) (lf 101166076878884) (lf 6375989279) (lf 6375989279)) (node (lf 3457327) (lf 882806691430170636) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208302727) (lf 3309933) (lf 891795194289324054) (lf 11208302727)) (node (lf 26941055131685) (lf 131951999451166) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551710733) (lf 9298167925027583557696) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873101) (lf 1071965573368102982) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 86871016292486) (lf 16912769148) (lf 7305703376888051138596) (lf 86871016292486)) (node (lf 11216124826914795126824) (lf 112163071557696) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14295916691) (lf 1071941932593037320) (lf 14295916691) (lf 14295916691)) (node (lf 1666398940054569010) (lf 6051207670890045292552) (lf 1666398940054569010) (lf 1666398940054569010))) (node (node (lf 118209782145171) (lf 10939777064) (lf 8781713137456840015942) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 954846689523990552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 85222083526676) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 7231763265011608305676) (lf 3547567) (lf 3547567))) (node (node (lf 999886538786652302) (lf 131954482479182) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 131948912115752) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 1130511269750145062) (lf 843877) (lf 843877)) (node (lf 3522871) (lf 1099008060846604300) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 7674584203072756809742) (lf 1204359)) (node (lf 1400995) (lf 86871619387416) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 1080958476085690412) (lf 1728707) (lf 1728707)) (node (lf 827461) (lf 1130517867491098672) (lf 827461) (lf 827461))) (node (node (lf 83572078723204) (lf 3506559) (lf 101166075904032) (lf 83572078723204)) (node (lf 130303739076749) (lf 105564659515436) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 131949851967560) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574767) (lf 16510550171) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801155093) (lf 711654507528044572) (lf 972874287675736102) (lf 46732801155093)) (node (lf 16308953267) (lf 138552156323916) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771141) (lf 1130511268005314572) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805122822326) (lf 7674584199774221926408) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 84122774184073) (lf 1135002771931029550) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548459) (lf 1080949679992406044) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 936833944711200790) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391773) (lf 882782497342226444) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 135256305942542) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 86871887822876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 95665967923246) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 16846094520) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217805837) (lf 11678277678) (lf 16510287904) (lf 42334217805837)) (node (lf 91277957943850287122169894) (lf 116559910174766) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028197556239) (lf 130852286586990) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974385) (lf 5239505895649074839560) (lf 1974385) (lf 1974385))) (node (node (lf 7822230218758660702340) (lf 1134992876326379548) (lf 1108016362028908592) (lf 7822230218758660702340)) (node (lf 9002839869819446395028) (lf 15033417824) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 138005084995596) (lf 119311441748167) (lf 119311441748167)) (node (lf 9335178535360133824700) (lf 891813890416492552) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 253979) (lf 107215269249088) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 7527046288075924013086) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 129752774836256) (lf 14832803997) (lf 14832803997)) (node (lf 3309861) (lf 828753600296828940) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 972885281584218132) (lf 1006706695)) (node (lf 26940786647049) (lf 10603528222) (lf 26940786647049) (lf 26940786647049)) (node (lf 4899512329) (lf 1135006070600597556) (lf 4899512329) (lf 4899512329)) (node (lf 15906726091) (lf 1071964473856475204) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 1597518) (lf 16510550048) (lf 1171471)) (node (lf 8781505959233624260750) (lf 12080627764) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716473473078771784) (lf 101165472743432) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 925745) (lf 6493893499862860808200) (lf 925745) (lf 925745))) (node (node (lf 84023517546404981246148614) (lf 86869874860062) (lf 1098987173883461700) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 83567715876888) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 891797947900542990) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 794689) (lf 8707800026287440527368) (lf 794689) (lf 794689))) (node (node (lf 990878240020267148) (lf 13087260744) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091037) (lf 94563234840616) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 936838892849070116) (lf 14967038111) (lf 14967038111)) (node (lf 3211569) (lf 7305793435686459179020) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 135249996808214) (lf 13355835527)) (node (lf 59926672416781) (lf 11677319208) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132458639373) (lf 1135012667670364224) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091621) (lf 135253219041350) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 783713206178758790) (lf 1032259) (lf 1098975077107892260) (lf 783713206178758790)) (node (lf 132503030849709) (lf 123158187999296) (lf 132503030849709) (lf 132503030849709)) (node (lf 8929188018558074372242) (lf 135250333204488) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 972859992011096072) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145159) (lf 878297596391964716) (lf 1062968273274765392) (lf 118209782145159)) (node (lf 106115288719513) (lf 918817892102406168) (lf 106115288719513) (lf 106115288719513)) (node (lf 778315) (lf 882790749048438804) (lf 778315) (lf 778315)) (node (lf 3227913) (lf 8781289767206029213708) (lf 3227913) (lf 3227913))) (node (node (lf 18144022470681) (lf 13087260750) (lf 18144022470681) (lf 18144022470681)) (node (lf 1581121) (lf 1080987063388209192) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1130517866820010022) (lf 1925349) (lf 1925349)) (node (lf 3473723) (lf 972859992413749262) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 792711602964267022) (lf 90117)) (node (lf 53330676293663) (lf 116561319805012) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115624304824) (lf 783720898397323308) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 1130534359494672422) (lf 1990887) (lf 1990887))) (node (node (lf 1122313) (lf 3219847) (lf 1107982275423109142) (lf 1122313)) (node (lf 90673421238059478307602444) (lf 13690830888) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 112158642372680) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057627309) (lf 1071971070926241872) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10134659219) (lf 89620398538776) (lf 7674728330355460833316) (lf 10134659219)) (node (lf 131953275027628) (lf 639048) (lf 131953275027628) (lf 131953275027628)) (node (lf 12544200348022960848916) (lf 698140415009931276) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664330421) (lf 792708304429383688) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7896026205551489900678) (lf 94568939372588) (lf 135256306483280) (lf 7896026205551489900678)) (node (lf 101717040857240) (lf 1134990677303214104) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810635) (lf 1062934734143586324) (lf 1810635) (lf 1810635)) (node (lf 3244301) (lf 6124985642184786214924) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3457357) (lf 8781442890692871716878) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 100065759117336) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943860034904130) (lf 918828890439909420) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443613413) (lf 1130534360165761072) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739467) (lf 10940022812) (lf 1071947978161569824) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 117659287601196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 1080987063388209230) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438291503) (lf 138005085782124) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108525670547) (lf 819744752848519196) (lf 1071975469710950438) (lf 117108525670547)) (node (lf 1387141674136125460) (lf 16912449614) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 134704470204565) (lf 118756651261964) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007723) (lf 828753600028393480) (lf 1007723) (lf 1007723))) (node (node (lf 119309428007063) (lf 918834390481076278) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564827) (lf 819740898920677404) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 135249997553686) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 135249325719564) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 101165002129428) (lf 10000343173)) (node (lf 819750800901554310) (lf 100066027552796) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 126457193447558) (lf 8855446057362144362542) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577781959) (lf 16846323896) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093899) (lf 13087719478) (lf 135253084110880) (lf 112710479093899)) (node (lf 97318524477583) (lf 11677974574) (lf 97318524477583) (lf 97318524477583)) (node (lf 100948774286038799349235726) (lf 1130481580922486792) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 925807) (lf 6124949611188743929864) (lf 925807) (lf 925807))) (node (node (lf 30238247673875) (lf 878296495940796446) (lf 135253085061188) (lf 30238247673875)) (node (lf 34638307581975) (lf 702645109585575960) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 698140415144149006) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523849793) (lf 7305793433487435923464) (lf 8523849793) (lf 8523849793))) (node (node (lf 1269899) (lf 1135012667535679552) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 864777995108745246) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 16509042715) (lf 6510338135) (lf 6510338135)) (node (lf 3309863) (lf 828759097855049740) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 1107994369916977172) (lf 2617368583)) (node (lf 3020251147) (lf 105563719991326) (lf 3020251147) (lf 3020251147)) (node (lf 99740291179273090748661770) (lf 1008906380545622070) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 138005219672132) (lf 1941613) (lf 1941613))) (node (node (lf 43433863667727) (lf 15033720928) (lf 828753601907441700) (lf 43433863667727)) (node (lf 35737416622121) (lf 116560447045686) (lf 35737416622121) (lf 35737416622121)) (node (lf 131956429430988) (lf 1130512367248523272) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057660081) (lf 828743704423596040) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 100615985504407) (lf 100066497314856) (lf 134154915708996) (lf 100615985504407)) (node (lf 105015642742935) (lf 7527055291976643887128) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509721) (lf 1130533258372415502) (lf 123709622509721) (lf 123709622509721)) (node (lf 3219847) (lf 134154915217416) (lf 3219847) (lf 3219847))) (node (node (lf 18144022421519) (lf 1135019264605519939) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228309023) (lf 1080963973643681832) (lf 4228309023) (lf 4228309023)) (node (lf 123709890961617) (lf 134151425712164) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473717) (lf 972886380558991372) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 936826793187606542) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 117660831432790) (lf 53330676293657) (lf 53330676293657)) (node (lf 565315) (lf 7527136367765052981292) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 101166882185264) (lf 1925315) (lf 1925315))) (node (node (lf 9740061028098481635332) (lf 3506557) (lf 8781587010278994346006) (lf 9740061028098481635332)) (node (lf 130303739125901) (lf 15033172008) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323595) (lf 1135023662652096584) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007368016167084) (lf 135253890130000) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161207443) (lf 819744752580083736) (lf 8781587017975575740452) (lf 14161207443)) (node (lf 1466419) (lf 16912449608) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 747682759690207244) (lf 119311307530437) (lf 119311307530437)) (node (lf 1103514964915290292) (lf 936823494652723208) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 13745439023113) (lf 819750800632234030) (lf 16510779608) (lf 13745439023113)) (node (lf 499755) (lf 711654505716105244) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 747682760361295894) (lf 1827019) (lf 1827019)) (node (lf 3162391) (lf 1098959682334261260) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3457359) (lf 8781532962685419290638) (lf 1089541)) (node (lf 810742502000967812) (lf 10201186328) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377247941) (lf 819750794927980590) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 107764488822852) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 10603749406) (lf 1071953475719790624) (lf 13624254603)) (node (lf 61026184060967) (lf 11543756844) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898083468) (lf 1080987064327864416) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192090799) (lf 138005219999852) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136316053) (lf 918820090991370268) (lf 891813893100847152) (lf 117110136316053)) (node (lf 103916265447589) (lf 14228111444) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002017000365523092) (lf 1062926485121359884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072701) (lf 1107976776925364232) (lf 2072701) (lf 2072701))) (node (node (lf 119309428007049) (lf 1080963977066709046) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056371) (lf 774706000279437342) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 12349300768) (lf 6241755165) (lf 6241755165)) (node (lf 3490079) (lf 7231862344203410636812) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 134150350962708) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 10469621788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899528773) (lf 954862082686779444) (lf 4899528773) (lf 4899528773)) (node (lf 925769) (lf 1130512371275055172) (lf 925769) (lf 925769))) (node (node (lf 112711552966797) (lf 1335368) (lf 1071965570347876384) (lf 112711552966797)) (node (lf 131403384938639) (lf 112162266251316) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523156041) (lf 85221278220296) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584210993) (lf 972854494452875272) (lf 7584210993) (lf 7584210993))) (node (node (lf 47832447000599) (lf 878307491057238046) (lf 16376332472) (lf 47832447000599)) (node (lf 1396146124410372118) (lf 711652308840333336) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 118211661586583) (lf 747682759824424974) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523751521) (lf 1098986070345285640) (lf 8523751521) (lf 8523751521))) (node (node (lf 51129505521677) (lf 13086867528) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953559197) (lf 1134993975838097438) (lf 12953559197) (lf 12953559197)) (node (lf 8523604055) (lf 747687708499165220) (lf 8523604055) (lf 8523604055)) (node (lf 3457325) (lf 8707655913298387664908) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 1108015260638216212) (lf 4765048839)) (node (lf 15772016811) (lf 116558836432926) (lf 15772016811) (lf 15772016811)) (node (lf 44535388921925) (lf 954868679756595264) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792233005) (lf 138003206422598) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96217938911371) (lf 16107462768) (lf 1107976778804412452) (lf 96217938911371)) (node (lf 62125695672361) (lf 138550679928886) (lf 62125695672361) (lf 62125695672361)) (node (lf 7718215763) (lf 138003205914632) (lf 7718215763) (lf 7718215763)) (node (lf 132507124760752) (lf 8707529810309797806088) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 118209782161559) (lf 131952334995496) (lf 1107999870830641222) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 864774696573861912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311374647448) (lf 138005085011982) (lf 119311374647448) (lf 119311374647448)) (node (lf 3449251) (lf 135256305893384) (lf 3449251) (lf 3449251))) (node (node (lf 86441664369572064459407374) (lf 116553870327875) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341855) (lf 116553870278696) (lf 8523341855) (lf 8523341855)) (node (lf 123709958095056) (lf 101166211096614) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424567) (lf 1071975467966119948) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 6125057700878335901710) (lf 1335429)) (node (lf 319523) (lf 138546921832515) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 94563235069996) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 891809493645049904) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205152083657170950) (lf 3408255) (lf 135256306008086) (lf 9740205152083657170950)) (node (lf 103915728511117) (lf 95669054717996) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886871693) (lf 1135030259721961544) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007367613317292) (lf 130856380489838) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46731190509587) (lf 963853888912908312) (lf 134154915446820) (lf 46731190509587)) (node (lf 12148170899) (lf 117661435084876) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 101165472776204) (lf 117112149942421) (lf 117112149942421)) (node (lf 135805928259766) (lf 6493992579054663139336) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1261025489527685140) (lf 107214061289518) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 94905178124558540946620442) (lf 85766739132444) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 882790749182656534) (lf 1728667) (lf 1728667)) (node (lf 3408153) (lf 747674506507845644) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 1071975468100337678) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 131951596797976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276495052932) (lf 954858784151896110) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 843847) (lf 114361558589520) (lf 843847) (lf 843847))) (node (node (lf 7453250302387237781643) (lf 11544059948) (lf 14497021984) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 11677532206) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028331806735) (lf 90170356359204) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957436268718) (lf 16510779419) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 6641530511650192507012) (lf 963856087936163868) (lf 1062968271127281712) (lf 6641530511650192507012)) (node (lf 134702322458773) (lf 14362329174) (lf 134702322458773) (lf 134702322458773)) (node (lf 12617996332616565440534) (lf 1130534357749841932) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1139548161054703804) (lf 972874285662470152) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 972878684850651272) (lf 107214598553654) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9224227824150015983770) (lf 1080950779504033822) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 108862053597216) (lf 16980386013) (lf 16980386013)) (node (lf 3178789) (lf 8707601870102859120652) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 882806691967041556) (lf 13221798021)) (node (lf 26940786663433) (lf 131951865233436) (lf 26940786663433) (lf 26940786663433)) (node (lf 4899528713) (lf 98964502806580) (lf 4899528713) (lf 4899528713)) (node (lf 13282160192310947151912) (lf 138003206406212) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 918828892453707914) (lf 13690830915) (lf 135253889515552) (lf 918828892453707914)) (node (lf 8781442908838841073806) (lf 123157382692916) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843418185) (lf 1130494775062216712) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194609) (lf 639585916024897544) (lf 7584194609) (lf 7584194609))) (node (node (lf 47832447049751) (lf 963857187447791646) (lf 7674737355146901635140) (lf 47832447049751)) (node (lf 101717107957911) (lf 783709901133512728) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 138001058480142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389533793) (lf 8707754990291166740488) (lf 8389533793) (lf 8389533793))) (node (node (lf 85837127663780156267462668) (lf 138546787188803) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091061) (lf 864785690750451752) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 882795697320525860) (lf 8523603999) (lf 8523603999)) (node (lf 3506479) (lf 891813890684928012) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355786375) (lf 3162479) (lf 936831191234117654) (lf 13355786375)) (node (lf 33538393350181) (lf 138549069316126) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928820162629) (lf 1008911878103760960) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873069) (lf 1130534361642156102) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95667109314694) (lf 16912449603) (lf 7674638258362913259556) (lf 95667109314694)) (node (lf 11216124835161333678120) (lf 12885540928) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16309215443) (lf 1130534357481406472) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 6493929528659879837704) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488007) (lf 783720896249823267) (lf 1108015263993659462) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 1080947480969412632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 738675560972320788) (lf 761939) (lf 761939)) (node (lf 3383707) (lf 7305550241306580729868) (lf 3383707) (lf 3383707))) (node (node (lf 999903581552459926) (lf 138546787237955) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 138546787188776) (lf 12819292335) (lf 12819292335)) (node (lf 876645) (lf 891803996086911014) (lf 876645) (lf 876645)) (node (lf 3359035) (lf 1108015260101345292) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3244363) (lf 972867688995258382) (lf 1335431)) (node (lf 1466531) (lf 10200875032) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 1135001672419442732) (lf 1613893) (lf 1613893)) (node (lf 827429) (lf 118759068229680) (lf 827429) (lf 827429))) (node (node (lf 9195012228) (lf 3539327) (lf 936838887815544864) (lf 9195012228)) (node (lf 6936768500368374268044) (lf 11543314476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 138546921832520) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856700463) (lf 16846340312) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 46731190509573) (lf 878288799225069596) (lf 1098975077242109990) (lf 46731190509573)) (node (lf 8929043885775664726162) (lf 13691240524) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307415701) (lf 891797947766325260) (lf 119311307415701) (lf 119311307415701)) (node (lf 1112522164304265398) (lf 972867688592605192) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101715094462613) (lf 1135014320159031342) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548443) (lf 774704902646890524) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 118757658902550) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 891789696731185164) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3473749) (lf 828744804740546580) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 10469310492) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 8855355985369596788782) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 129754721378412) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887652997285959254020) (lf 11677491246) (lf 891820483057057824) (lf 9887652997285959254020)) (node (lf 91277957943850287122169870) (lf 117659421818926) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61029271330887) (lf 16510050427) (lf 61029271330887) (lf 61029271330887)) (node (lf 7584211053) (lf 5460866824533992112136) (lf 7584211053) (lf 7584211053))) (node (node (lf 7822230220957683957892) (lf 1135014318951071772) (lf 135256306221104) (lf 7822230220957683957892)) (node (lf 9002857884217955877012) (lf 138554572243056) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415315) (lf 135250333237260) (lf 135804250415315) (lf 135804250415315)) (node (lf 14093884496544365527102) (lf 936849886690279432) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 221195) (lf 954870336271843392) (lf 221195) (lf 221195)) (node (lf 4094074925) (lf 783713201815928862) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 130852286480416) (lf 16980353229) (lf 16980353229)) (node (lf 3326245) (lf 7231871351402665394188) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 1107993270405333012) (lf 1543577607)) (node (lf 3288670245) (lf 94568603549726) (lf 3288670245) (lf 3288670245)) (node (lf 5436416009) (lf 7822284278442500816950) (lf 5436416009) (lf 5436416009)) (node (lf 15906726059) (lf 1130534361507938372) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603750411) (lf 14227767363) (lf 135255768793120) (lf 25840603750411)) (node (lf 1450033) (lf 105565330604086) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078755400) (lf 138001058430984) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7583965233) (lf 972855593964519432) (lf 7583965233) (lf 7583965233))) (node (node (lf 84023517546408279781031942) (lf 107212987940894) (lf 1107994373138202692) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 83568118530072) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061472918) (lf 1130512367651176462) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14167666970339222224960) (lf 8781587002582412951560) (lf 14167666970339222224960) (lf 14167666970339222224960))) (node (node (lf 990895282651873428) (lf 112155421147203) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564735) (lf 1008900880973791272) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1130517866685792292) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 972885281047347212) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208417415) (lf 3506547) (lf 6493992586751244533782) (lf 11208417415)) (node (lf 59926403915789) (lf 12080021544) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 112155421147208) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 138005219688518) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1204243) (lf 1597566) (lf 1107982276362633252) (lf 1204243)) (node (lf 132504104607919) (lf 131954281152576) (lf 132504104607919) (lf 132504104607919)) (node (lf 1744981) (lf 138005219180552) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 8707538817509052563464) (lf 16577880243) (lf 16577880243))) (node (node (lf 6715326495144419672198) (lf 819749701120606252) (lf 134154915807312) (lf 6715326495144419672198)) (node (lf 106115288703129) (lf 918817895323631640) (lf 106115288703129) (lf 106115288703129)) (node (lf 680011) (lf 891797948303196180) (lf 680011) (lf 680011)) (node (lf 3293449) (lf 1098956383799328780) (lf 3293449) (lf 3293449))) (node (node (lf 35736342749213) (lf 963886874261880899) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362477601) (lf 123153758814248) (lf 4362477601) (lf 4362477601)) (node (lf 1990885) (lf 118758397141030) (lf 1990885) (lf 1990885)) (node (lf 3522875) (lf 8781325797102559870990) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 101164599476238) (lf 155653)) (node (lf 35736342732825) (lf 1080981565829988419) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115624304816) (lf 810742495758942252) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892547) (lf 134151559929894) (lf 1892547) (lf 1892547))) (node (node (lf 40133852209159) (lf 3416479) (lf 118759605059606) (lf 40133852209159)) (node (lf 97318390292645) (lf 639016) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939107644646129676) (lf 138546787237960) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590605) (lf 1130534362313244752) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013707411) (lf 83567380332568) (lf 7674737337554715590692) (lf 12013707411)) (node (lf 1080969475564880044) (lf 14227767368) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1531274456545771540) (lf 85221546655756) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 1135041812513980628) (lf 101164196823048) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7896026205551422750854) (lf 107213927071788) (lf 1071986468182671468) (lf 7896026205551422750854)) (node (lf 105565532897432) (lf 83571340066840) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056413) (lf 1071941933398343700) (lf 2056413) (lf 2056413)) (node (lf 3162383) (lf 6493920523659648335884) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3539277) (lf 1107982274886238222) (lf 1335443)) (node (lf 99517413499013) (lf 105563317338136) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 954857687458938924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 134152231018544) (lf 15906676933) (lf 15906676933))) (node (node (lf 80396297311661228071944203) (lf 10469531676) (lf 135251070599200) (lf 80396297311661228071944203)) (node (lf 8707709976289488437388) (lf 123156845821996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707800064226900869260) (lf 123153758814286) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438094895) (lf 135255768793115) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 86321931657349) (lf 878307490923020316) (lf 134154915463206) (lf 86321931657349)) (node (lf 1387141674136010772) (lf 1032270) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 9003002018649834406084) (lf 118757658820620) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2072827) (lf 7305658325498614562824) (lf 2072827) (lf 2072827))) (node (node (lf 101715094446217) (lf 954863187500105782) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056383) (lf 954848888547246108) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 90170355646496) (lf 8389369941) (lf 8389369941)) (node (lf 3408159) (lf 6125057699778824273932) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074084997) (lf 3473751) (lf 891794094777696276) (lf 11074084997)) (node (lf 1035927981531652258) (lf 105563585773596) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1035945575395639430) (lf 1008901982499110958) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 16510288027) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049477) (lf 12886237248) (lf 936857579513495584) (lf 95118293049477)) (node (lf 131403519221927) (lf 100067638165556) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644900102929465358) (lf 698139315229851656) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211025) (lf 6493884492663606050824) (lf 7584211025) (lf 7584211025))) (node (node (lf 30238650343447) (lf 783715955963707422) (lf 936857586492899398) (lf 30238650343447)) (node (lf 11437260579116744491030) (lf 702645109988229144) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441649815) (lf 85221680873486) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040497) (lf 7674728314962298044424) (lf 1040497) (lf 1040497))) (node (node (lf 1286173) (lf 107215269642304) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 864777998329970718) (lf 8389107741) (lf 8389107741)) (node (lf 8523620447) (lf 16510050336) (lf 8523620447) (lf 8523620447)) (node (lf 3326247) (lf 7231916387398939181068) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764852231) (lf 3178857) (lf 8707800032884510294036) (lf 4764852231)) (node (lf 11745468587) (lf 10603790366) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 1080969471201968192) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 936857584546742342) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9961448981879698046982) (lf 15033172035) (lf 7674593222366639472676) (lf 9961448981879698046982)) (node (lf 62125695688745) (lf 117659958689846) (lf 62125695688745) (lf 62125695688745)) (node (lf 16107962577) (lf 936833943771676680) (lf 16107962577) (lf 16107962577)) (node (lf 132507124990160) (lf 7305577260705321746440) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 118208171548823) (lf 4832387112) (lf 135254427336772) (lf 118208171548823)) (node (lf 135802505322663) (lf 783709906502271000) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622493337) (lf 1071941932995690510) (lf 123709622493337) (lf 123709622493337)) (node (lf 3227907) (lf 135254426845192) (lf 3227907) (lf 3227907))) (node (node (lf 34636831121423) (lf 1135019269370642508) (lf 34636831121423) (lf 34636831121423)) (node (lf 8523341879) (lf 105561572507688) (lf 8523341879) (lf 8523341879)) (node (lf 1013431976714764496) (lf 135250937339940) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522869) (lf 8707754992490189996044) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1062927584633028622) (lf 1106053)) (node (lf 10625756967207516225560) (lf 1135039055815114819) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 581699) (lf 7822284272944942678060) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 138001058758704) (lf 1925283) (lf 1925283))) (node (node (lf 9740205143286557491204) (lf 3539325) (lf 1062968269382451222) (lf 9740205143286557491204)) (node (lf 103915728511141) (lf 16107044904) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 116556688949320) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855504637150434525356) (lf 138005219770448) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7748434236364146507923) (lf 878307490654584856) (lf 1098992669294198820) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 1032264) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771155) (lf 1130494775330652172) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135041811574325428) (lf 118756382867464) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 18143619768329) (lf 918829986595848227) (lf 1108016366055440492) (lf 18143619768329)) (node (lf 1007677) (lf 774704900767809564) (lf 1007677) (lf 1007677)) (node (lf 2056415) (lf 792718756635082774) (lf 2056415) (lf 2056415)) (node (lf 3211543) (lf 1107966881589002252) (lf 3211543) (lf 3211543)))) (node (node (node (lf 872488965) (lf 3539279) (lf 972886380693209102) (lf 872488965)) (node (lf 1026919682631049378) (lf 116558433779736) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026937276964839618) (lf 7527136368864564609070) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369543845) (lf 138001864130628) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 13087522846) (lf 135251741769760) (lf 11476787339)) (node (lf 61026184060943) (lf 98967723868206) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806795) (lf 1135030259856408672) (lf 61028331806795) (lf 61028331806795)) (node (lf 132507192058031) (lf 134156391768174) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339626117) (lf 918841536836894748) (lf 118759605272624) (lf 99516339626117)) (node (lf 101716973625493) (lf 123159664394326) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1062934733606715404) (lf 1761367) (lf 1761367)) (node (lf 14020088513050138345532) (lf 828759097586614280) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 972861642219094152) (lf 1080963973643788342) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1400987) (lf 864777994169024542) (lf 1400987) (lf 1400987)) (node (lf 8389369885) (lf 16845832224) (lf 8389369885) (lf 8389369885)) (node (lf 3522847) (lf 7305649320498383061004) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 135249862590484) (lf 13221601413)) (node (lf 26940786663461) (lf 116558702215196) (lf 26940786663461) (lf 26940786663461)) (node (lf 40136939708425) (lf 1008905279020531764) (lf 40136939708425) (lf 40136939708425)) (node (lf 925737) (lf 936856485035114564) (lf 925737) (lf 925737))) (node (node (lf 774704907278172292) (lf 589891) (lf 135253218344992) (lf 774704907278172292)) (node (lf 131404458745999) (lf 12080234548) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412365) (lf 137997836353544) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856716849) (lf 8707493781512778776584) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47830836371475) (lf 86866250981406) (lf 16510550200) (lf 47830836371475)) (node (lf 1396149973036613654) (lf 7526983234382605828120) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 135804116164759) (lf 1130494775464869902) (lf 135804116164759) (lf 135804116164759)) (node (lf 1024113) (lf 1107993269600026632) (lf 1024113) (lf 1024113))) (node (node (lf 85837127537679366701088780) (lf 116553870278723) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980123837) (lf 963857190132301854) (lf 16980123837) (lf 16980123837)) (node (lf 6376054815) (lf 747687706351681572) (lf 6376054815) (lf 6376054815)) (node (lf 3506477) (lf 1098975075497279500) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9597689991) (lf 3342697) (lf 135256305991700) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 117658348077086) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551710789) (lf 954868682575216704) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016382146554406048989228) (lf 1062958374113345606) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 96217938911367) (lf 16107044931) (lf 828759099465662500) (lf 96217938911367)) (node (lf 62126769446957) (lf 12214845494) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430150867) (lf 1062934733338279944) (lf 14430150867) (lf 14430150867)) (node (lf 132506990543024) (lf 1107966881320566792) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 100615985488019) (lf 131954482479144) (lf 1062968272603676742) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 9298023787849274884120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159866687640) (lf 135250333253646) (lf 123159866687640) (lf 123159866687640)) (node (lf 3482023) (lf 639588115048153100) (lf 3482023) (lf 3482023))) (node (node (lf 105014031999119) (lf 117653516173379) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575607) (lf 117653516124200) (lf 12953575607) (lf 12953575607)) (node (lf 123709958062288) (lf 138001058676774) (lf 123709958062288) (lf 123709958062288)) (node (lf 3473719) (lf 134154915250188) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 6493992582353198022670) (lf 1597573)) (node (lf 1351843) (lf 138551552360572) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 954857684640268332) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1130512369932877872) (lf 1876069) (lf 1876069))) (node (node (lf 9740205152083657170948) (lf 3441023) (lf 747687700647411744) (lf 9740205152083657170948)) (node (lf 130304007577741) (lf 98967589650476) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301381) (lf 123153758814280) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 138004682965102) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 1080947480969371672) (lf 1108015261711958052) (lf 29139004497941)) (node (lf 16308936883) (lf 123158993305676) (lf 16308936883) (lf 16308936883)) (node (lf 121510599237829) (lf 138001058463756) (lf 121510599237829) (lf 121510599237829)) (node (lf 135805928128694) (lf 828752500516749320) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1261025489527685128) (lf 963865983540813870) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1564861) (lf 918820090991149084) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 891797948437413910) (lf 2056395) (lf 2056395)) (node (lf 3424537) (lf 792710503452639244) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 8781713106670514438158) (lf 1409392645)) (node (lf 1368103) (lf 138548666662936) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 1008901980485648430) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843815) (lf 138002669437008) (lf 843815) (lf 843815))) (node (node (lf 1155085) (lf 11543273516) (lf 130854232637472) (lf 1155085)) (node (lf 61026049777679) (lf 112161863598126) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556295) (lf 96767426125872) (lf 61028197556295) (lf 61028197556295)) (node (lf 131957436235950) (lf 16510779547) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7822122132367603810436) (lf 963877533110681628) (lf 1071975470382039088) (lf 7822122132367603810436)) (node (lf 6936804533563976614036) (lf 131956428636256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1540282755446358038) (lf 134150821609484) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 1139548161054572732) (lf 1098975075228844040) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1269787) (lf 107215269199936) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 1134993975837786142) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 138001997414432) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 1098968478427414540) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7231862348606289805445) (lf 3539291) (lf 891813891221798932) (lf 7231862348606289805445)) (node (lf 3288670247) (lf 138548935098396) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 9298239976024551850036) (lf 5436416069) (lf 5436416069)) (node (lf 7449976939) (lf 1062957274601717828) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046286980775231620) (lf 13691805772) (lf 129756868476960) (lf 7527046286980775231620)) (node (lf 8781505959783715651726) (lf 131953475846196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553901350691461298487368) (lf 792718755695558664) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584194641) (lf 6051171642093026263048) (lf 7584194641) (lf 7584194641))) (node (node (lf 84022336846697872777953286) (lf 1080950779504255006) (lf 972886384317087812) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 810731499300388888) (lf 105015777091751) (lf 105015777091751)) (node (lf 8191327264458147414166) (lf 882790748645785614) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 925793) (lf 1107994369111670792) (lf 925793) (lf 925793))) (node (node (lf 103914386137229) (lf 138551552344136) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 94562832187432) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 891802896575283236) (lf 15101321431) (lf 15101321431)) (node (lf 3522863) (lf 118759604977676) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10134610055) (lf 3244399) (lf 118757322391574) (lf 10134610055)) (node (lf 26941055082509) (lf 10604232734) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 9298239982621621616704) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 134153707413574) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95668115988618) (lf 16913031292) (lf 972874287541518372) (lf 95668115988618)) (node (lf 11216124835161333661736) (lf 116561118134336) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14430134419) (lf 134150821576712) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 828744803935240200) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532423) (lf 783720904101576748) (lf 1108016363505303622) (lf 118208171532423)) (node (lf 106115288719541) (lf 1134990677303164952) (lf 106115288719541) (lf 106115288719541)) (node (lf 761931) (lf 792718756500865044) (lf 761931) (lf 761931)) (node (lf 3178761) (lf 972855594232954892) (lf 3178761) (lf 3178761))) (node (node (lf 999903581552459918) (lf 138551552344142) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 8456306728) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 1130512369261789222) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391803) (lf 675618011578810382) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 6494001589552452780046) (lf 1597575)) (node (lf 29140078370853) (lf 94568200896536) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412161093) (lf 94566456295468) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 1062946279485440048) (lf 7315693637) (lf 7315693637))) (node (node (lf 83572078723204) (lf 3342721) (lf 135250936365088) (lf 83572078723204)) (node (lf 8707709976289488486564) (lf 112161729380396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 1080976068271784012) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324303) (lf 1071986464089030764) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46732801187861) (lf 89620666974236) (lf 1107982276496850982) (lf 46732801187861)) (node (lf 1482805) (lf 14362001486) (lf 1482805) (lf 1482805)) (node (lf 134704738771093) (lf 1130512367516958732) (lf 134704738771093) (lf 134704738771093)) (node (lf 1024123) (lf 1098968478158979080) (lf 1024123) (lf 1024123))) (node (node (lf 119307280507029) (lf 963869282075697204) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056381) (lf 7527046286976412385308) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 1062934734277804054) (lf 6510321749) (lf 6510321749)) (node (lf 3473693) (lf 936825693675978764) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3539285) (lf 7305586274501646270484) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 94568469331996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 963865983540903982) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 138004548485228) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797112474035109892) (lf 13087653934) (lf 936856480001851424) (lf 9887797112474035109892)) (node (lf 97318524510375) (lf 123156980039726) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232104501263) (lf 698134917183275016) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211053) (lf 5534653800828964536328) (lf 7584211053) (lf 7584211053))) (node (node (lf 7822230220957885309060) (lf 107212853723164) (lf 891820490707484740) (lf 7822230220957885309060)) (node (lf 9002857885867424645268) (lf 16107159664) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 135249326465036) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040509) (lf 118759604944904) (lf 1040509) (lf 1040509))) (node (node (lf 1286299) (lf 963875879145463872) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 8855256897381701435422) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 138004682096672) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 7305658327697637818380) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 7674737328758622568468) (lf 2617319431)) (node (lf 2751766537) (lf 95668115193886) (lf 2751766537) (lf 2751766537)) (node (lf 1663051) (lf 1008906378532159542) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 134153573195844) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789794827) (lf 14362001475) (lf 135255903027232) (lf 43432789794827)) (node (lf 26941189365801) (lf 12214403126) (lf 26941189365801) (lf 26941189365801)) (node (lf 132506252353741) (lf 882790748243132424) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107217) (lf 8781289765007005958152) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 87421443301523) (lf 94568939094056) (lf 972891881875308612) (lf 87421443301523)) (node (lf 135802102669463) (lf 954846689523728408) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 936833944174329870) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 1107999866669891592) (lf 3162371) (lf 3162371))) (node (node (lf 990895282651873420) (lf 954875276826345539) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592303) (lf 95662343831592) (lf 4362592303) (lf 4362592303)) (node (lf 6510223393) (lf 118758262923300) (lf 6510223393) (lf 6510223393)) (node (lf 3375413) (lf 8707745985290935238668) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 7674584207470803320854) (lf 13355901063)) (node (lf 90671650296583557193433100) (lf 12214255656) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114947140) (lf 954875276826345544) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 118761215713360) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1543675923) (lf 878287699444989976) (lf 891813892295540772) (lf 1543675923)) (node (lf 132504104607917) (lf 138551351017536) (lf 132504104607917) (lf 132504104607917)) (node (lf 46734814781461) (lf 698136016963354636) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 1107967980832210952) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7895918115861830975622) (lf 107213927022636) (lf 8781713142954398154832) (lf 7895918115861830975622)) (node (lf 864792845495992472) (lf 954846689524039704) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 104576584825608356753915930) (lf 1130512368053829652) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326217) (lf 1107963583054069772) (lf 3326217) (lf 3326217))) (node (node (lf 53328528793629) (lf 1080980466318344259) (lf 53328528793629) (lf 53328528793629)) (node (lf 11806208975238779502624) (lf 138546921832488) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1876163) (lf 1062940781927301158) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 1098960781980123150) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 882783596853854222) (lf 90119)) (node (lf 53328528777241) (lf 1135024762163740739) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115624272048) (lf 810742499382820908) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892515) (lf 138005085208614) (lf 1892515) (lf 1892515))) (node (node (lf 40133852209157) (lf 3441021) (lf 135252279476246) (lf 40133852209157)) (node (lf 97318390292621) (lf 14227767336) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114897932) (lf 8456355912) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127393965) (lf 134154378502224) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161191059) (lf 774708756306296856) (lf 972886382169604132) (lf 14161191059)) (node (lf 131954281685166) (lf 15033172040) (lf 131954281685166) (lf 131954281685166)) (node (lf 1531270608053633044) (lf 137998104789004) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1135041812513980596) (lf 882780298318970888) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1253401) (lf 963864884029186092) (lf 134156258050156) (lf 1253401)) (node (lf 105565532881048) (lf 954846692342661144) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810587) (lf 85222217744406) (lf 1810587) (lf 1810587)) (node (lf 3211535) (lf 828743704692031500) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3359055) (lf 134152767782926) (lf 1597587)) (node (lf 125906229502117) (lf 10201137176) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 1135001672554086444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 138005085290544) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 13087506460) (lf 101166881308704) (lf 9597722763)) (node (lf 1433647) (lf 131952938975276) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 1135039055815114830) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110621361578709332567834670) (lf 135255769178220) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 99516339658901) (lf 85766739353628) (lf 1108015261846175782) (lf 99516339658901)) (node (lf 101716973740197) (lf 123159530176596) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 118756652048396) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056435) (lf 972868788104249352) (lf 2056435) (lf 2056435))) (node (node (lf 119307280490633) (lf 963870381587324982) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466539) (lf 85770363273244) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 91269867290656) (lf 6241820701) (lf 6241820701)) (node (lf 3440927) (lf 6493992581253686394892) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 118757188173844) (lf 13221568645)) (node (lf 1035923583015338118) (lf 10469572636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575395639430) (lf 864790092957876276) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 16846340280) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093893) (lf 12885450816) (lf 118760543928352) (lf 112710479093893)) (node (lf 131403519221903) (lf 105565196386356) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644899552838074382) (lf 1130484879457419272) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584210993) (lf 7231754255613330292744) (lf 7584210993) (lf 7584210993))) (node (node (lf 47830836387863) (lf 810737553727979550) (lf 118760544862278) (lf 47830836387863)) (node (lf 1396149973036711974) (lf 702645113209454616) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 135804250415255) (lf 137998239006734) (lf 135804250415255) (lf 135804250415255)) (node (lf 1040481) (lf 972885280778911752) (lf 1040481) (lf 1040481))) (node (node (lf 18143888187405) (lf 112163272884296) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559221) (lf 1134993975838048286) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 16509788192) (lf 6510338079) (lf 6510338079)) (node (lf 3375405) (lf 7305703363693911605260) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617434119) (lf 3211625) (lf 1062968269248233492) (lf 2617434119)) (node (lf 11611234443) (lf 112160789856286) (lf 11611234443) (lf 11611234443)) (node (lf 1053954476615417994) (lf 1135012667535720512) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930605) (lf 1130517868967493702) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961593105863866925062) (lf 15033983072) (lf 972868789983297572) (lf 9961593105863866925062)) (node (lf 62126769446959) (lf 123157516910646) (lf 62126769446959) (lf 62126769446959)) (node (lf 131956429430988) (lf 1130517864806744072) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507124990128) (lf 7674512142180183867400) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 100615582834823) (lf 13086818344) (lf 1108015263859441732) (lf 100615582834823)) (node (lf 135801968320663) (lf 810731500642664472) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687700) (lf 1130534357884059662) (lf 123159866687700) (lf 123159866687700)) (node (lf 3293443) (lf 1099008060578168840) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614550798358) (lf 112158642372675) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 112155286896680) (lf 4228243487) (lf 4228243487)) (node (lf 1013431976714764496) (lf 792724804284579878) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359031) (lf 1098987170125365260) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1071934784021987342) (lf 1138821)) (node (lf 10625756967207516209176) (lf 131949851967555) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 614467) (lf 864785694911365164) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 882802294390292528) (lf 1990851) (lf 1990851))) (node (node (lf 9740205152082650513412) (lf 3359103) (lf 135254426959894) (lf 9740205152082650513412)) (node (lf 97318390243469) (lf 16912449576) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 1135024762163740744) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368015970476) (lf 129756868862060) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1220629) (lf 107212584845336) (lf 1107999868548939812) (lf 1220629)) (node (lf 7717969971) (lf 13690847308) (lf 7717969971) (lf 7717969971)) (node (lf 119311307530389) (lf 792718755963994124) (lf 119311307530389) (lf 119311307530389)) (node (lf 135805189939383) (lf 1062924286098145288) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 18143619751945) (lf 918829986596020270) (lf 135256306712684) (lf 18143619751945)) (node (lf 516147) (lf 783712100156768284) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 101165472858134) (lf 1826971) (lf 1826971)) (node (lf 3277079) (lf 6493929530858903093260) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 8781587005880947834894) (lf 1409359877)) (node (lf 1026915284114751620) (lf 117657945423896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 954875284410613892) (lf 7822284274044454305838) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892455) (lf 108864000450630) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 1335336) (lf 107764488110112) (lf 13624270987)) (node (lf 25841409253391) (lf 100067235512366) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028331806791) (lf 1135039055949430896) (lf 61028331806791) (lf 61028331806791)) (node (lf 131957436268774) (lf 138005085798510) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 117108525670533) (lf 85767142006812) (lf 7305793455477668479024) (lf 117108525670533)) (node (lf 134702591025317) (lf 131955757547606) (lf 134702591025317) (lf 134702591025317)) (node (lf 47834326425623) (lf 1130533258238197772) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664527037) (lf 7231916385199915925512) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 972878684850667668) (lf 1135007172595253302) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056363) (lf 86866250760222) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 107762541953056) (lf 15101305045) (lf 15101305045)) (node (lf 3244321) (lf 7674584201973245181964) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 7674584206371291693076) (lf 11074183301)) (node (lf 22542605918217) (lf 117658213859356) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436416071) (lf 1080962874132201524) (lf 5436416071) (lf 5436416071)) (node (lf 7583899689) (lf 1130517868833275972) (lf 7583899689) (lf 7583899689))) (node (node (lf 918820095354028164) (lf 1597512) (lf 1062963868517138464) (lf 918820095354028164)) (node (lf 7010555477762724118670) (lf 116560312827956) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434573) (lf 738675560167014408) (lf 62127843434573) (lf 62127843434573)) (node (lf 925805) (lf 1098955284019249160) (lf 925805) (lf 925805))) (node (node (lf 47832446984211) (lf 918821190502998046) (lf 135255769415788) (lf 47832446984211)) (node (lf 11437260579116744491030) (lf 711652309242986520) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804653068487) (lf 792718756098211854) (lf 135804653068487) (lf 135804653068487)) (node (lf 1024097) (lf 7674737322161552801800) (lf 1024097) (lf 1024097))) (node (node (lf 85837127663781805736280084) (lf 117653516124227) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685058221) (lf 1134993975972691998) (lf 12685058221) (lf 12685058221)) (node (lf 8523604047) (lf 792723704772952100) (lf 8523604047) (lf 8523604047)) (node (lf 3359023) (lf 1107982274752020492) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3244397) (lf 101165136347158) (lf 10134560903)) (node (lf 1417261) (lf 123155906297886) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 963875881829974080) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091627) (lf 1130533262130511942) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 783713206178758790) (lf 16107724912) (lf 7231916400593078714404) (lf 783713206178758790)) (node (lf 11215908654132681343016) (lf 12885491776) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16309199059) (lf 1130533257969762312) (lf 16309199059) (lf 16309199059)) (node (lf 1990771) (lf 675614713043927048) (lf 1990771) (lf 1990771))) (node (node (lf 118208171532435) (lf 138549404860456) (lf 135254427353158) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 864774699795087384) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866671256) (lf 698140415546802196) (lf 123159866671256) (lf 123159866671256)) (node (lf 3514795) (lf 6493893502061884063756) (lf 3514795) (lf 3514795))) (node (node (lf 855771350710796430) (lf 131948912164931) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 123151745351720) (lf 12953575599) (lf 12953575599)) (node (lf 123709823844560) (lf 882796796832153638) (lf 123709823844560) (lf 123709823844560)) (node (lf 3506487) (lf 135254426877964) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 828752500919402510) (lf 1138823)) (node (lf 1368227) (lf 85772107743256) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 963864884029227052) (lf 1663171) (lf 1663171)) (node (lf 893029) (lf 936845489918836784) (lf 893029) (lf 893029))) (node (node (lf 83572078723204) (lf 3473791) (lf 792723697592205344) (lf 83572078723204)) (node (lf 103915460010125) (lf 100067101294636) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 1135039055815114824) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574799) (lf 16846323928) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46731190542357) (lf 1134990677303123992) (lf 7231916401692590342182) (lf 46731190542357)) (node (lf 12282388627) (lf 131955086458956) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 882790748511567884) (lf 121510599237781) (lf 121510599237781)) (node (lf 1112522164304265398) (lf 7305649318299359805448) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1261025489527668744) (lf 1080971124630487086) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1548467) (lf 954848888546983964) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 1130512368188047382) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 101164465258508) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 1108015260235563022) (lf 2483134469)) (node (lf 30239724216359) (lf 10201579544) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 1135002771931070510) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 14497022107) (lf 7449927751) (lf 7449927751))) (node (node (lf 42333143932939) (lf 13087637548) (lf 16376070176) (lf 42333143932939)) (node (lf 91276186993368266130636814) (lf 11677581358) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 43435743043599) (lf 129752774959212) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407344877742) (lf 16846340340) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822230220957885309074) (lf 1080949679992627228) (lf 1108015262517264432) (lf 7822230220957885309074)) (node (lf 9002857885867424759956) (lf 138553498501216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1540282755446259734) (lf 134149814837260) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 1139548160517701820) (lf 882806691161735176) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 237595) (lf 918841539252813888) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 774706002158518302) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 114359611818016) (lf 16980353237) (lf 16980353237)) (node (lf 3227941) (lf 6494001588452941152268) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3318163) (lf 118759605043220) (lf 1105927)) (node (lf 2751782921) (lf 10470015004) (lf 2751782921) (lf 2751782921)) (node (lf 44535120437257) (lf 1080962875072053300) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 1130533261996294212) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828892453707908) (lf 639043) (lf 16376332320) (lf 918828892453707908)) (node (lf 8781505959783715618958) (lf 138550545711156) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716465226540220488) (lf 1130500272620437512) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 925777) (lf 6124958618387998687240) (lf 925777) (lf 925777))) (node (node (lf 84023517438318590189256710) (lf 1134993975838007326) (lf 8707755023276515573828) (lf 84023517438318590189256710)) (node (lf 105015777091735) (lf 864774695634141208) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 1130511268139532302) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 925761) (lf 972891877848776712) (lf 925761) (lf 925761))) (node (node (lf 846763051944411276) (lf 8456306755) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091053) (lf 918828887084204072) (lf 16980091053) (lf 16980091053)) (node (lf 15101321375) (lf 1130512369127571492) (lf 15101321375) (lf 15101321375)) (node (lf 3178801) (lf 135252279394316) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 1062931982679539734) (lf 11208351879)) (node (lf 59926672416805) (lf 11543085096) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 1080969472141819968) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 138005085470790) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95668115988614) (lf 1335422) (lf 8707655926492527198244) (lf 95668115988614)) (node (lf 106114751783085) (lf 117660629778496) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309182611) (lf 138005084962824) (lf 16309182611) (lf 16309182611)) (node (lf 16443662515) (lf 7674521149379438624776) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782210711) (lf 783720897659125804) (lf 135256306401350) (lf 118209782210711)) (node (lf 101717107974297) (lf 83571340017688) (lf 101717107974297) (lf 101717107974297)) (node (lf 778323) (lf 138001058529300) (lf 778323) (lf 778323)) (node (lf 3211529) (lf 8707502790911056789516) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140077751713934) (lf 8456355907) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 1080981565829988392) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 936839992360697894) (lf 1892581) (lf 1892581)) (node (lf 3440955) (lf 7674521152677973508110) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 972868788506902542) (lf 1204363)) (node (lf 88255274414894044227608610) (lf 95667712540696) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 55531042086981) (lf 918828887218683948) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693605) (lf 1130533260654116912) (lf 7315693605) (lf 7315693605))) (node (node (lf 10201669766) (lf 10201096216) (lf 792724797103849504) (lf 10201669766)) (node (lf 8707655931444491223180) (lf 11543363628) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 112158642389068) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324271) (lf 1130534364192292972) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 86321931657363) (lf 85766403588124) (lf 118759605190694) (lf 86321931657363)) (node (lf 11363464594523139899412) (lf 15033172046) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 134705007206597) (lf 936833944040112140) (lf 134705007206597) (lf 134705007206597)) (node (lf 1040507) (lf 1107975677413720072) (lf 1040507) (lf 1040507))) (node (node (lf 101715094462601) (lf 1080962874132160564) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 783712101901647900) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 138005085077526) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 118756651302924) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 972859992816402452) (lf 4630814725)) (node (lf 100617059360903) (lf 95667980976156) (lf 100617059360903) (lf 100617059360903)) (node (lf 126458200121538) (lf 1008901980485697582) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040911047) (lf 130854233006190) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797121270128132100) (lf 12080930868) (lf 118760409694240) (lf 9887797121270128132100)) (node (lf 97318524510351) (lf 131953073193006) (lf 97318524510351) (lf 97318524510351)) (node (lf 61028197523471) (lf 1130480481410842632) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946257) (lf 630578716770140168) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 89620801191966) (lf 936856486981271620) (lf 1237015)) (node (lf 1499191) (lf 16912466044) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 138005219213324) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523849841) (lf 134152767733768) (lf 8523849841) (lf 8523849841))) (node (node (lf 1302683) (lf 963877535526600768) (lf 1302683) (lf 1302683)) (node (lf 8389107765) (lf 9297978755151535980574) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 16375832608) (lf 16980353181) (lf 16980353181)) (node (lf 3211559) (lf 972868788372684812) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 972886381095862292) (lf 4764803079)) (node (lf 3288670217) (lf 98966650126366) (lf 3288670217) (lf 3288670217)) (node (lf 5302231115) (lf 1135007169977581622) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 138005085454404) (lf 16040943787) (lf 16040943787))) (node (node (lf 43433863536651) (lf 14362894422) (lf 16510779424) (lf 43433863536651)) (node (lf 35737416622125) (lf 112162400469046) (lf 35737416622125) (lf 35737416622125)) (node (lf 15034097868) (lf 1130511267736879112) (lf 15034097868) (lf 15034097868)) (node (lf 132507192107185) (lf 1098956383530893320) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118207768879251) (lf 95668450738216) (lf 1107999870696423492) (lf 118207768879251)) (node (lf 100617327796375) (lf 1080947480969150488) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509781) (lf 118757658837006) (lf 123709622509781) (lf 123709622509781)) (node (lf 3187075) (lf 1062968268442927112) (lf 3187075) (lf 3187075))) (node (node (lf 8117414155484147122316) (lf 963882476215304259) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592287) (lf 95665967710248) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600452128) (lf 1062939682415673380) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391797) (lf 8781532961585907662860) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 1107975678353244182) (lf 13356032135)) (node (lf 90673421184014633310388236) (lf 12885426216) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344237589254090412032012) (lf 1080976068271767624) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091597) (lf 1062963871671484496) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3422724115) (lf 878288798956634136) (lf 936849888569327652) (lf 3422724115)) (node (lf 105564995961004) (lf 12885934144) (lf 105564995961004) (lf 105564995961004)) (node (lf 51132995510293) (lf 1130481581190922252) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664576213) (lf 738665108095631368) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7896026205551489900690) (lf 918828892922937388) (lf 1099008065410007120) (lf 7896026205551489900690)) (node (lf 105565532897460) (lf 963853888912998424) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827037) (lf 936833944576983060) (lf 1827037) (lf 1827037)) (node (lf 3457291) (lf 5534689831825006821388) (lf 3457291) (lf 3457291))) (node (node (lf 35736342749209) (lf 1135023662652096579) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691389105) (lf 6641611587432091074604) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876131) (lf 1130533259983028262) (lf 1876131) (lf 1876131)) (node (lf 3375425) (lf 1107967981234864142) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p31713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c52976c00d003a18a428c8432a5d70a4c14383b2a5d3003400c92e78a3a0cc409c52e590ae1f0a971c58b09414b8631e871b25bf182435b45418a8214f42cc52dda49a21922adc2ab047115662ac85890ab54b6e03f9206a5b313b42ab52d78de618a430952d58c52146492b485f8826217a969c18d21354b46018802d1f5d4ae6206843d02ae4ae440a52cf90ae1dea966c1a124910dc6321807308890dbe1b7839f06e14b2e0208718a59301840f18156a58f084c95d52c584260aa411c92c381ca1f04960c87d0f114afe008800d02f54af6006817ca57718d4033823a887f105421f52b990ee1e3a19ec07908850ce619e839706714ade2d792b58baa179a8f3c07f23cd4ace0b285d90aad4ac609485b90a514abe2a1843e8307010404b801701a105fe0c1801902fd4ab6782825d21311c3610a804b04551c2638685fb0e111a4e00f80c3234d1a3e34985f90d1d1f2e43c87caa557098415d52a98c5a08ca953c5130b314a96379870683eb0e6c1ca85d703e9092e1fa83f704954a8e1f98368a543040c0be529f8d4a131440f888510514a761f8840290db1ff44364221842200dc13d8220a537040c09c5299814e03ca38cc0a701a11c5638a86030e314a461f88404a37706fc8dd859896db048c948448787de121a44dc0f304ce029c15145ef96da1cf45b745ed8bde15fc2f647fb91360e4c40187faa52f0d2494ac8950fd721fc3f55293882618a421a85b90a464642948c5b923214a3e1ae855483bb06f40ee528d8bae179a945c0a7019d4a260e181bd019d4a1e05380f0a50b08641338028a4bf017c92f528387de1002940c63b24ff103421d527d882610c40078466a4f71034035843ca4f30c441d9522f834248ba93bc39b075a0a6a93ac051026949ce10b86410c2549c63598774a4df042c29e84f8a4db0e6c2cc526b8c8201c4123526985522ada3dac08f0f6a499e44187768fb721f43ed52658ca608e4931c6b310c91f5e44087d6a4c34934417525f881a10ec047925d901e22043ba525b8032007c078525989622c0a41cc87f1071495e20980470865495657d8a5303f629c2929c6130e4e1be42cc525183f62962927c40b08494936440880ea4970844110524980de0262923c1c7147540ee0c7818d2075491650c81fb1449490e0f18a58a4830b3c358523fa47e33240c48cc4a47f063c0c68d6e8deb1c9c37a523d8816186422a8424a4771e0c3db523985120eca37ac6f50b3148de381873481af040c09a40d381a6003c06b416387ea058a91ac1b907c605140f341e983720f9c07181e883e706fc0f9448784ca0bdc16a4481890215d424352338a6a48c63b587a68e6f1d3439e8caa881316ec39b413d8e4a1cd439b86f30c46184a09bc137002204f2203c215008a18ac1978230814310241ca8406813f0284006809ea45f01bc04f522d80a210ba3b1c4f5004e00642ab85550c86110a3b0c00b0ec61d82915c65d08cd472e055848d01a1111e03e84468f2b0bdc8e5455190fe1e52223c4150aa2190c22352298c360882913c217244d1eee20a87baa44f0d64124451f8dc203da288c5110a3e1662912c3672429488e18c83b2a443014409c5211837a484290fc1030301110620a8440a43b104c10a8053005121ce4408872a437359c6b28598a43318b402984309017215c405521791061ed290ac6f30e2d11062a284408f7715142224769820a0eca160c7690f7502ce0e180b2857b0b0415e83b2a42702bc07852118b320e740ef520f882a1102906c4150885482e31f92098c8e0b42903c415240d47f61cc82d48f4747f43d151a38eda1ea2415d1a31055481e3238442a40b19141245203842e092a900c10302f51e7e2da879ea3ff0f540ed51fd912221628fdc12f024600a20edc5b903b547e620a8446a3ef10548fac647088d478e0de91e2a3e7085c323824a8f0721f43c151f1879a10128f0c1bd23c1209e448882690df21f443747e58de61c123b8c7710fc947be2d991ed87a647ae3928736a3d3220c40351e78c8e092241fc891107d47963cc885a8edb1db4415484790ba211a3b5c76b10851fbe423885d0fdd47560de91d4a3c716f48f0c3cb03b9477e40588570f7147761e491c2a32716f48c951db8fc221fc3cd51d58b7e47528ecc8071106219a8ebc1bf038603c28eac3d903b9221e3f0887f110d474e3b587eb0691474613282d0a39f17dc389488b8ede222a8e6c63d0e25472e1e48400a3930dec8cb51c786e60e9c16c51c58432086c1d951c384ca0a828e0c72507ae1a1c39c51bf80da026c00780f0900320043ccc8850f3146f607681f4a377042c0f947df910a1f7a8dcc41708321662465c8cf119600a28dbc30d064546d62748504a36713a429a40c98192089415151b1862246be13283cf076546b60db85ad039d46ae1e88127232146a658180e314c91dce3b9883f0a69469e0ee81d907a204e28d2c30d0691058e0df816303e5217e31484328d6b1ecc359c8810f7903de35986010d6903d607a801701ed1f563b887d48ebf1d7c42f85f4a34721e444b47d190f21f423e7c8910f9d46860818028a33f06fc0fa519d89da14a23ffc7ff233722443d1519991321eae42e87aa911f22444475197878e10028cac3cf0539464e0de80cb0f3f0f540ee476f8ede1e7a0edc1bd0252076a8c8c1bd03b5) (ReplayFast.packedGroup 6 0x95c87292db2212443c82791050c66103478c84531f5e14b421e881310fa1e24881825721ca085c87f81ed21e606a4002907d06b201ec9139201048619040f082a70586442c80c84bf01d1001678c92d3220a18cc2068f1908a63ebc296843d102a21dc3c7880f11021dd4881825721ca092403b9019011a001484d4249a20a18cc2068f1908a63ebc296843d102a21dc3c7881310fa1e24881825721ca085c0f690f3221a000c0028159067e09241218641054e0b0c8859019097e039a887cf19005e4c0c886d1050c66103478c84531f5e14b4963843ca1374b2484d4faf9e324414229910304ae439410b90ff03da43cc886835900f6487c1248243209e19041618faf005e442c80c880f102612fc440887d0eea1e2488781870119443e0f690f31e32440c12b90e500f6085c87f835904860b0c80c82a702fe0784074510da21241f4887904f21fe4c140d492e922194c8e10b835b0c8a0912987c2170492091c1a882bca21f3c64882802f0316443c78c84532206095c872821721fe07b4879835b0c8a09149638faea60b3c64881825721ca43fc5ac910ea58f203c440877501192d6610b8b58a2073c64222910908a6441422c9103221e104c957c643255d4a9e42d8837910a20da400c80107f911162229108a42b19141ad92149bb301f48fb456d8dea166408584f88a4314849534445888a4c142b644458ada3c6487f91e70ada111483e8447221d1dee2058426888b3c6422292d31bb111162b684150ef6215c3e1930f21ca084c31a8239258e443c19f86432646442c15a901900f21112987c56d23eb105403f91f4a4bb1b0c3294dd981263c6211dc213047515b66ec856d20fa3c648828dd90a5a4b4c92e53078cb64c3a92ec633081a3c6402f925d087937668878dd921fe0d7438a52f184264cdc15a92f09bb3441487f930721ca41f478c92d320fa4d0487f8f1900be0244019802f1bb2440a9a0c77b10ae1f0c963833f0e294c8e31e9340a60f0d6c38a4faf85860b1480c933722151a4e10b93068ab7084c2ad41ed83da442498290ff1e321a4c22c910322123ebc82793031e3244243498459220643fc7d7904f005e07b48f3841504be022c3bd88570f864c8c2228643221d4c8e03f807921ca4c0480c4faf8a3606a42b5469383da44249828f191f5e413c87f802f26061a4a8f3c05d2646085c872469383da3c6412f91e712064c8c887825f0d2602428f3c1ed22123c6412f81a320fa016c049910f0d27190c34990e5042e0d6c8f353458a624cfe2be8843908621fc4274faf83da44247d793058a86443a7d7d10921fe06a40f68f19260a4b4c83e807d020606041ae910e8d2718d43bd88570f863ebc349532380ba016c872907d260f0d648f353059e32442487f81a904be286a980c63525e94aee05585989f5f01e48fc490f8c3218c4363865283db07b48844693a5ea40620f6cf19220a017c2298633081a07b4296843d267e4b4c83e856d8a8e443a0f6d0ff0ada439488286931e32243c83e8faf260a243c83e90ff0ada439488286931e32017c229825f0ad6146c0f691030066023a7d7c45304be024c0f6c05f0c66097c16d877b10ae1f0c97c92f5221e0cfc80c87bd07060e140f68ddb878e10126ecd04f221a1bcc314930696b31914980456da1fe441478c890f0ada41f2487cf1925a644143498f1908a6097c5ac46939e32017c229863304be061c99f86930eea220448790e521fe068c95d490f8c66103421e852d21fe443c322835b26811a4e0c3845304be024a106c3fb041915b602f84530c6610341ac81a300f6085c12f8dd90ada243c296843d101e22043ba9303209e040c047802b0066440c209851b085e00a42b780d70b621a4a487c1a30302040c982456d80be114c319840d06b2068c03d8ddb1bb24cfc487843d0a5a4c8c2b6856b030205fc88785af0022042c2eb86450e2e48542cc852b0bf63ebc248843090db1df44368652a68721b43be5341a42a4432991c1a9264615aa99fc45304be4972988c54f2621143e2878598888710540398442a67b105403f8442a643011c04d478591021e1243ac87d10e94c7613c861d08f64c723ebc7d705e11ef60d1932085e7084c17941558f7a22043ba808a801300240aa47f391221fcc1c952f58426094c97a533b8de61c4299cc4bf25824cde31b84bf24fd4cd60d39330a667085c8f3419983320272998c043012d4cbe0c3809ea65b175c2f54fafa09e3ebc6ec909b038e2d0c0ec85b90b6a15ba219c41308654cae93f92c181ce4b0440953298b720762993c3a7059d4c96020809a85e708e417987d78fae1ef23c5c8810f154c4e2099312a647147488653218a8e0d740bf531f86621474385531d8caa19b298dc0fd02b14c66302860700514c5e1a983b2a62b0a9c07952e5a5ca205a989c04d093e10c2988c5490b314c3e15f8289015a09b2986c16b0361497692e8092a6171bdc1d953098b1617aa430c88310c217d2397c6890d1a1cbc91c53078a460cc43855305a09e4c0e0c7909a812b195c34640938126000404a530186b6092297fc40b0066109a97ec6570d61487e0cd921ea5f71e643d25267a4ce201a97cc2130c7608ea97bc21704914bd61548238a5e70a9c07c52f1902e4b9411c52ef8356027a95dc40d042641f43de880f257610f419f910f0a5a)) (q (ReplayFast.packedGroup 6 0x8aa9c7c647048d4e369c08f691d563a9c9c5903704ae097c12e9127229e44dc88a80770586090c123835106aa17dc118822f06560a141d9538b805a4b1a9c3d3811ed24e1c12e9114a58f01649635389831a436a9c3d3811ed2453c9c38257224d4e1e9c08f691d563a9c14b825f226d0a5e14b828f045e1c342fb85f9064e4c3c15e8017048a09b41aa83b2a58f4b1c935429786560a5a9c2c86501d14e0e36d844f0ca54e068c492ef229d4dfe22491bca6fb011404d41ed83da49fa9bdc06d014e4c529bcc03704ea492a9bbc04525994dd62a292e6a6e720e442553718c5608c29b7c57f0aad4db62fb920ca6d709541548bdc89b3485c433865280c312c426c400980c21e143c5800901c94da60e38a3ca6cf018c154863505e50a5e14b822aa5934b2486d5365a5ee091c118909b045d4d8e3168230a6c305043ae535f87420a829aec62d045d4d6e147822ea6b3088c88a535780e64c829aac071012d4d4e036809aa6a300fc30d865310ce47a490b924f249611a413792caa69f1b0c8c652638c6a498a255c63504ae08e2252c4a50b0612aa9a6c63b00d60aac25787c4a62b18ec03586b3262a08e28ecc2cb0c82480a441c2cb1105145e8ec923689ef13dc37d810c8a1f145c28752258c8a4892418c37908010a2e145865b266d20be23486888be300e423a84d7106220bc8f4924d0be14b06032926b055a4b029a5c10324414d26188833484d709ac3095347855a1aa29a0c52308694cde054826ca6534be491b531d88e648f2989c2a7060521de01e80a308ea21da983c5b30e610d4e1a98180a60b0fbc20153038b5e149a8dec0632379498e96286db24c5108e2348422a46f00e491b50fd829610f280bc3f503ed30f615482389123027c61e9017187a4b9c44881ab21fa0012883c3cb2321406e1f881ee987b406c9738891220e0012615cc3d02a630aa980c071013549865748153165d2246448800525ce4982448d2e71122001297cc833101143f692c90fca5eb175c0f852f181fa00d40518760a20f496488352e98a46217a973c073241d4b96591875115e5405e0d5901688cb11940594dd79baa375c2cc5261835649828e3c3f3238d4b7623a924e8be3493c2f8927ea3b3476495c5263a4c64ae296bd2b90c3200f443391e90ef54b4e319927ea58b018c154863504714ae630c8652a56f18fc8fc5261889e43f226cc6330db649fc93084d8a5534b94915523788ea48f23e2c7c5240948a63128430a37b4aa431d82a90f89469e2eb919ea21316d40ec4891889e441a3e2c8190f8a08e2442c2c511071904123472f8c461cba2b6d1b90ad9220603492b890ff018c962487d837a469a407c635101d09260df824890f718dc978487988264422431c041012d2176036809690af06a4973485580b24c02429c6c12639214602e92f4909f104c96b484d842248a2401c725246d073e0db81ce8e5b1c74396421f8422087a111c211044507460db81d083a706dc0e941cd836e0732211c40b084510a6205842883d706e40f541e78372079a11ec213047910f6206843c8473084c11c47fd87ee46f239dc71f0e751fc640187f08f5b200c3d647a190061e823fbc85d0fed1ec63fe87b08efb1ff43be476790ae1d9a40bc857102d029643c80a4904721e441147e190fe1f823fac8850fe91d964428764903f221440f47f991221fe23f3c8910fcd118e43e8462906721f441947af90fa1eba3c0c8830f011d76440875c8de321ec37845f590c617d22bec8550af9212e427857c903721442be47f9909615f23fbc8530af91fd6426857c88c7206c23143938fee0e4a3bfc7f907251d963fa8392814b1dfc052400b8eca002a3aec75d00151d9e3b3800aa55318ec03584b124fd4a060de9328a4df18fc21f526b80ca4cda932c1a925d148b62af92b6a45701ac97c433d882a0cf2125c2170495489e10a92a8a43f085c93542218c3e088290cc41924dd48160359280a403105c91544098e4a10220f4c5d103d147ce209922c8f2b0fbc3ca444180fa11028f3c07b244d1eee03e87ba8f3f06f43cf410d8382043237ec7270df909b610c826c848f085c1234245842e0912233c41708cd075e0de81d683b306f40ec41df837a077a119c215046508c610a8230845b0854116422f842a08ba121c217048510be209842e886b104c21a47358e4a1cd2399c7250e651cc639287308637086c18d44f9883213e2115c215045507c60df81f083ef06fc0fb41ef837e07ba39cc7250e7110c62098430885b104c216478980f61e228e0c219260d46c603f91f2a21f104c90c510d8b764702885c06500d6404a884c499086143fe2768552854b0574014429f853e0e641524005a1fe001488451058c864832002d2ef0009203e12a880ea20701cc879c63f24190dc620a854306e143963129312a1370fcc8d8507d80e22d62827c1e316911f163fe87c4a03316042a94faf88ca129a78cc351076521de0e380bc908701b440a480f84260aac3639264900f498c32944ff90d603a227ec047259910ee0c0801f01e5109e05780f2884b00f4206886710ca220c4408807101e1094213843d087613fc27e85c908be15f44218534902b025c3c7c00f01e51e2610b83672409092610b824b03dd07b696e865281d31b6432940059e3243fc002805f23ce4412002cf192206) (ReplayFast.packedGroup 6 0x926124918e896b03ec3209381096a3da2124c2490662453a124d03702ae44dc9a39115209e092409c851d2311413e9c08f6904be01240288ff322ce497422c87b9259e4e72124c01921224e047b48157226e097c07d8641206e436c124818d209d3aa642085308c2b013421744ff89fe185430d8ea9222913fe9c08f6908a618cc81b805902ae44dc12f808f259e13fa99ec6d92571497630d93789d572c6c58c874315e121b63ed82f08cbf18cc22980310a3f186c25d415781f619049c08f691d563a9c1628157048e091400b800d04ba453c88a829786aa0d449c883b3050a197c136415781f6190481b93811ed2055c14b84b588a64cf48b94297a7023da402c939d1fe60a5c88a8031011d0a5e7558ea700960a5a146c0330121055e07d82c50c824e047b4903700b21dd4926824700fe45cc229863324fe12c428f918081f721b425a909102ae03ec7f9828d27023da443592cf273a40dc03a938d27023da414680fb1fe6055c43592cf276d463630d86310d8e13649bc486da31a0a340ab886d222a186c318925ca76f00b404753b185860c0a9cec02d27270164047522782060cb409c486da31a1b0c8c4886d259e21ac913486d896a42449c08f6910da015c9c6c05d00be449c8b99189271315148fb486d82ae4e047b480fb1fe600b4146808e896b055c9c08f6901f63fcc016828d00b612d4436534f8a3210ca25ac4b523114d1e027833326e149f61978230896b4b3c43584b5222a4d3c913c157231a18c41468653257218548b38ea9a31e14646ecc053086521b69c480908a4700b431886c5097721b404744b58c364e047b4805b02ae03ec7f9802d231a18c414684b5011d055e25d8157212112ee9c08f6908a645cc220918882af03ec7f993811ed200b4146805b02ae4e240454157a7023da422c91672312114c8b9845b23023aac75387750d6612ec2918157084a122490685f70c0249f20abc4950a2a055c21644bba31a4e047b4807f00f212ea291d3811ed2114c90791728977449c7529036884b14fc29c859881f74e047b480fb08b611648c09167275a055e314918e81f703ec88a861b231a18c4146842502ae12d6967886b24b91096212917327023da402d805d2122449c8c4815b8a8a37620abc4b5051a4e040478f6881f712d414693811ed203ec81b8059011e03ec81b918d0c620a343ba92cf0a4621cc43591370d8e4ae432991670be618549a393ad0966460207dc15b20d6012c10a84b5084a45cc20a828d27023da40538079005203ec94381e11d52489c04887750d661e2c25d852d02de055c8485227a7023da402d805d2122449c0b791f69d534e049c68f6882b74e047b4804b084a45cc20a82151d5240dc03c80a70052040c848805b096a0a3404787750f161acc07d928701e612ec0f082a70a5a12ac0ad9127067e4cca25dc07927023da407991f9054e191c25d4ea9809612d49138ea9226d489e9c08f6900b24634318828d0d8e0ab40478779259e1f6c43582f1257209bc8b392270666463a754d3811ed2016425a828d011e148e9c08f6900b2012c8c687750d66148c8938ea5856a12aa25ad3811ed200c4019911522ce18b49d684b5051e4e7225ad18d23021b1414686e9151910969c08f6900be4634318828d1d4a3aa425a802b009a01248b3906b0c324d3c329886b259e10940c58090897712ac89344b5896a12ea291ceab1d4e0a5e14b914e8977463481b84bf051a2a1225ad3811ed2148c8c09393231a4e047b4805f0c62436c9d8927f097612d421e8523230202d41468ea51d524edc835818f01221ddc8f49217276a459c24c928b0e3209bc1ea884d232244542dc862d08694ede8c6863127023da402f90db276210f493f84bb096a148c05a828d1d4a3aa48c792e922ce4ed48f488670d864ae29dac61927554ece28d91f2a763148c8c093811ed2017c14688190efa4ec4048818d031e453c848906b2312040c42b918ea7634e047b49393806200cc88a91670c5a4eb2291d3811ed2017c8c68631051a1b1425781ed272649fc30a8619005e204c8b3918f20d620cc29184d708d210d20f6c6310d8a12bc0f653af80a24ba29d6c04d10f14eae3bd924f2753168c2748483274f208c40d53a584ea0bc22adc6390ab54e8e1968230a743188492753978c7200b49cb52dd8c424b723e2c2a70f894e7e2d991eaa73b4e047b4802b006208bc88a539b8f864b3c04753998c7201749cbc2b5011e4e569388238a7270a348c693811ed24e1e31b84af24bd0a368c6828d270d4e360c790da851b003400793811ed2095c12f825d224e453c89b911500a6013c025916720d63fcc22c828d22e6017c9c6909106b2090c15382c3206e028c99c538da7023da40c5938b206e0b0c079428da7023da412e911504be44dc8a78257224e3aac7538647261e0a34195822d0c56463a9c3d18d27023da47558ea7270e3fcc9c69395222a095c12f8453224e453c89b939322e54e569c0825d1ed14e369c08f69271a061c0168eab1d4e095c12f825d224e453c89b9115057a006403f807b00ee45cc84890370316028c935906b10220cb43c0822b026609bc0e280ba857b4e4498785f7046208bc1938285057a0ecc1aa8242a71b4e047b48eab1d4e4e348b9825704be0974893914f226e44549c9c07f0c8e4c3c9c8c28d0656))) (q (q (ReplayFast.packedGroup 6 0x2e7c5d183bb061a1c7c13083930fd61d1c9eb8346986b02841bd83cd282620c42df91d52322512405a810f0cc630d43a38c3918a63184a278bf4986b313461a8c5d17de513e16e941ea89b198ca24544b879a1182a24c3cd23d5511e3268bf2a88b174c1f5944385761f4444b873aa84b174c1f59424a8830f1c1bd8402a87f01dc121543d8aca17b2a1dc7e1064150e65d081fd189950de1dd821d06492e7e61a81fd173d50d6313822e974f2e9c0fe8c948fab0aec3ea84c4911b0f048cb87a1111a503aa19c73523d61f1e31187c70d19408e0719022905b20b4a18c745161950be37c84f8a7cb1d3464d482d94ca20b49f2542d8e7a2dd2a15d2950e7550960a991998e7646640f5482d944e2994a128b09105a50a658594278e7a2c32a01c6a5161920b61e59413156616d458180e301ea464439a91eb28062c3433f86e30dba1a94580882d0bc240caa12cb070402289aa11c7d30575508603d8242a83f0eec186821d063e5024141541d8c4e08b29f2ca2703f2291a3bfc23707c606e41c9877f0fd61f449f247d38f561f4a443c8870641222ea07888b03a546062d79180a8370c3419054198a8647e2a0bc3cb08051f363e6876f03a5505631586270e71504e1f782fb080950462649404a81f19ac2d4872ca81b0f648f5540b87b2076aa04c7e10f91501e0878502a80b17542f554038bd617b42ea94018a3a15aa951c23f254519ce33e86730c2520c61f68830a79f4f3c53253ff8e7a2f1a9fec37b01414fee17e80a0a78f0f5c9e353f98b16129a9fbc62508651dc63b8883ca7eb1fac3d353f38ac617b29f8c62908614fbe3208244a7db01dc16a53cfa79e2bbc0fd8203148e2c1c1ea85b50eae2c249e293eb8ea22c2a9f4c74518d14f9e3d0883ca7cb0d140f182b6a7c7174407181eaa7c30a6c9efc62704614f3e9e78b0ca7bb2c1c0fe8a46a7b747542df829523d54b261e482f725914f662768554a79f4f3c3a38b06a7af08dc5f74ba398ba07f45d153d5846e0d1a9e7c745279e4f4e39e8b0a98bf1cf462f8c8f27a3054c84953cf879216cc8f5868116114f362ea85630bd14f2e22f84c4a79313842f653c78b664f1634091ea9b3f33dc0c68d9ea78713842f5482d961a174c1f585eb080a2c0c26483ef07da117c5598add23521a940a2882ca783468c26253bf87da10120b1c5d702c54ef618682370efe0ae63e882b88ff71c7c18687faa77718f438853b98c8610fa9d3c82b098120b641684c4a71b04540e75381a5f6073a9bcc40107420a72415c82b0e754d960989190a6b31cf464b47f78fee2262974c8390a011fee3fd873aa5930fbc20251d987de0b528e9c5b5220d46062ea9180a3434e9c23e51978776168c05c918f823a074a8c4c5af0bd1459e8b381d2a303157c2f4482da34607aa3eac7d5105945ce241916790461e728a7c847113144de3218442973318ac1164b5f97322d7c0fc8bb2a24f119c2cc48899112208c24151158f321e4a86dd0bf038e4162848c3ed06ea465a115c04f045541ae2da91e0a09f16d40ee503780fa483a230c3ed06f2100a1a1c62126f10d065158a1f01c62862139c059011509c6108840d0eee1dd490b86b3249a492c915927f087a09cc13883430682053c3bf876108c20292482c07712093fce03a91a09ed318ec11c4dd98f6a4de25adc07723b12d4e30d80310eee1dd490b86b3109a088c25583bb04c224025a4c0310f6a4972482c2cb01e5240631a805d095608ec18683e105761f443bf48838c6a186c36d86528567012406840fb87760c341f0826123a60e4a06fc2b301be03ec9c08f6910f2114c8b9487980f243ca159c2b315011fce8f4805d042600cc30c87610ef6493c23085a3098a12d63b6881a8567037c07d84b5020301dc44140df90f2037c8a7810103524622080d14f05664e047b4903700b204048b38033011e1dd43598009224e1fcc11d833f0c320e0c8a782b327023da481b80590202459c019808f0eee485c06f831d065a4d623f9c0090c6a449a3e3c6090e150ace9c08f69020211648b342af8c3600c431a80590eee1dd490b86b3109a088c42a84ab04760c341dd82af05661fcc3e3828090f3002425ad1272702095c7b4410181be0144974918e81bf41ac8c48009224e18d49c08f6904ae00bc109903700b212d404787750d661e2c255823b0566037c43c917281ff18b46ec40df805e01640478775249a1ddc206925f087a12f406f876101fa040407f83490fde14d243cc0fb27023da431f87bb087e424429680fd03164b2225ad3811ed200bc02c80fb08a645cc31f87bb087e424429680fd0316022c3ba878b25910b262ec919e82af003411840dd8dee0c6a004d3811ed240dc0ab913701f6190412f84b501ba061c049877521b60b2412392f7054e0cfc004904f212100260f1800889ff18b40299364859312d49c08f6902ae44dc12f903701ba061c0498775249a0164006807f22e618cc93f84b123020b240188033005a44548b38ff30c5a21e2164c07f22e618cc25a93811ed2055c89b825f01ba061c0499189259e21ac27f933d22cd0926123909b25ed037607d8641209e12d49c08f69206e01640ab913704be0924835802f011e1ddc07d9091031603f448089050ec22d6c06e80df16922d4c16481ee849303ec3208249209f01ec97b8359229d) (ReplayFast.packedGroup 6 0x36caa37c02b197a011c0228d171306342430e86d304b6213490b886721e6346c22586330ca525e6360897928de43cc68d546f916e00aca3649798d8222dc015839b075a0a844bc946d80be1b4c30b825f08a618cc25d4979805643cc13c86d304be51b43bb87bf0fb20bc4153946f00a235ec4bc8d59258a09cc6f9818b0c82480c6ca947186b238baa37c5970b0e12a46008e48a8db185c2cb81c10b1e161c2c981c323d2485c1108dd7243a392423d8459249d51966ac94651be551ae0e181bf28cb0b2c07c545f90e2202c927531b81e20b526c2d2170fb1300623d8a9c8d830eb41d186c123ae0b525ebc359257d26160e081bf030e062c6e88d8906b205ea360d45f18021b044c2839b075a0a8445b8bd71306070c0df8d8517a1261612f8cce8d83096c4c2839b075a0a8445b945f17ae260c36082210f6e21bc3ed946310a6070c0df9465130622dc02881c3037e03e41cd83ad054206f46a08a3d038e35124c2cc0107360eb415088b728be2f5c4c18d09197a09644c24c238a5a0cfc02d818b263526161cd83ad0542070c0df898517a130061cd83ad054222dca2f8bd713063004684825b0c3e1b04015924b0f6e1f6c4bc946319f930062c38597116e011c254839b075a0a84a2f8bd70d82260c0e181bf1846300411087b710de1f6c429946328cb03bc6aa5463855a0bc2600c047038606fc6e9847b1802361615680ef1a91308e023825b1846374a5ebc9830b2e161c6988de11b0a33c402384a91cb211ec12d8bd69b0b34c42cb81bd0b0e09645c694631b0a01442548e5908f62f5aa31d4631a61517e45b839b075a0a842cb81c1037a161c0e1921d009e12a4a2f8e591a62361423d8279173a518e0e38dbaa8bf161c2cb81c30382487425488b7008a0e6c1d682a128be09e4a318c2388f6300461186a5183d518e13c8cdd04be29da4cdc54306d9261615680f919f9260e4c194631a59260e13a82791bbd26064c082ad055238024c0c5970b1e161c2c98d4b0556486a4bcc1c3037e03e245bc39b075a0a842cb81c10b0e070c45b8e1d1a1e26046e7827b12f212a42098029042e379c128895c92f3373c13d81c1038625e423d8e0f082600a42ff84309303343c70e85970382161c0e18215243a00a42548e0f08f623524bfcdef055235524a1c1c1038625fa45bd46507360eb415088b70382070c4a1827704f2342410a802904f2070c0e082771a1248742c385970952342c1d683a323ae0b3c67e8981055219ac4c849819a160eb41cd83a30b0e0b3c67e82a923d6266a4bfc22f042a17f4014494387360eb415088b728ca51ac2c385970952475c4a149798382070c4bf89810051250e1d681c10746070c0df82cf12f2250c0148983128251b44bf4943837e26144c0894328db038c6aa847b19f951ae1cd83ad054207040e18413116600a2a33c25b04aa372aa32c1c1038634b4a328029042a377c13a839b075a0a84459546587360eb415088b71bfa34b40e181bf0826105472a8e6d007218ec03594671bbe09d4310824d249651943d954678bfa08baa32c6b3187a08e49798d60916f07040e18217005217f4a328d2d116e08bc6ef48b784ea22daa32d46728c951a612d84d91099519e13b88b6a8cb17f4a328279116d51961178d0892f307040e1897912ea00a2a31c2771a1151868eb8cfca8bf34d4315822d1a25200e2db83d3100513fe323807f09fd08b6197822c8cf702e40e846718ce219ec309545d8b7202bc0538599073a0772a2dd1d500922e9a61cc16f02ea00a2199c3331871516620984170941515e33c866f0c2551561fa85d902ee07caa29c6030bee1c2aa28c5d902ca07c2a22c4390a62130c3b68844a88717640b281f298c319fc25442838c524ebc21980c703bd09fe141838b04fd15862b08c60a87329140fe8a62812b1b7404a4b6d8c061814303870b16da00a2a07c65908cd22262d48889281d2e9e2df8ba6a79f0ee416f93cea81b16fca01c3d90e694fae2df940c987318ac119446b8b7e30e216bc57b08d6140a169c2d707420b4a9eec12925014f5e16e93cf84c20a029dec67f09410ed61da902798d22bba64cc4e90ff132562da85ea98d31d245864c618252149a626c5b5235530e60938ba787b246425cfc3d923aa126c204482da7d620b22f3c5d50ac6179a416cc670e7a31a21daca65279e20b4a188b9f18720ed41e683c716122e9c1bc8b0b15022b2462685ed09ba2a6c56e8b01043a0c34443940e989b15942b181a318992e9e53293cf105a50c45848b9f01422e9c17d8c950aca31845864c9598720f341e3870914ca50c458480a1174e0bec58180f501c6409a61cc82d286232541bd8c991872028264cc82d192a0dec05093cf05b632641308a9a993346a45328b0d288a500c58147dd8fce1f7264ad43116124f3c532882d0372504c2308b0d0e3e0fac5598b030d4a2a6c5408ac915ba098416e83bb2779318653285ed0dc22c0c07a80e30d4a40ca62fc6a5288531761f782d0989b1c2438a8c5f161930e65848ba785f62aca5cfca9b173e4f7458382db15022e9c1e585bf23aa464405a84612892043c0938add0cc6507c5644c3586f202825cfcb9f174e324c39e8c94974f1d1c3a78c9a974719141224b9f95362e7c648874719312e7e1e6883103720284a09840506f60f6c61a9439174e)) (q (ReplayFast.packedGroup 6 0x26368eb82ce8fb306fca4746ff81d20eb40e0839b038630643ec86ff12f2487414d948692f343cc4b9845908a6528a4b9cce10896337237fc0e90fb2195c60c8e1b075a07041cd83a90b26070c4bb84130c4a487414d8973197a333c6728275006e096c92e844f0f6e338467487830c7e21e495b8cc10a8625e445984690c2610b434886ff0df925ce1cd83ad0386070460c8977243a0a6c3ec8e1b037e097c22d84531cfa347c96880051cca084413a925d10f24adc3d987b91aba151496788b514b6028c02c8d9926c209ca3eccc190382070c3ec8973243a25de4bb845908b639324bbcce508aa33724b9c7d91832386c0e181bf12e632f46788ccf0d8e09d412d925d0f6e1f6ca3182f125e633024b9c1c10386097c22c845b08a6393473e8d1f25a23a0c0028e6508261b1c13a925d0f6e1ee43ed92cf05e20aac6fb8217271200a46cc8051180235fa3eccc191c3603a41d6839b29220a6c67a845908a61f646928d170c4a125c21685191a691f66a5587d91d2639643128497085a146475647d9a412097c36389770fb237744b98d5e92ef1b1c6e989731aa91f66363920904be0e6c1d4862528f6125c028842d0a320cec3ec8d731a8225ce13a925d1b0a518a3ecc3ad0746482416a802d04be06f43ec82751a92028c02c82ad171e02e46148973022a52a24b9c0b9022226344c787608fb31b1c016825f0fb21e0490b918d1a92028c02c82ad017625cc4bb8bff02221d823ecc02d0eee1f64600946305e2350c9c48980a95739247348625092e10b428c8e7499eb524460c8e1b01d232f46788ccf0d8e09d412d925d0f6e1f6ca318cc1241233842258ce919ba189424b842d0a3233d2a48cc190382070c90e94ab19ba112c670949119d152b605c8a92a957070c0e0921d08b2114c7288e49082a4abc7305209875a0e8c0e181bf01f2482419e54a98eee022aa53c90f24d63552a52ce93121e3942a51d0f31c91528668b94878c4a521aa4fc497293b1464216549ba906364aa4cce490cbe374aa4bce610de63972a4acd091a36197e02f865e9833386c60c949384be2a0260ccce91832524620a92af19f1523e1da8cca9833386c60c8cf1197a3384a4591d719815236035880ea917028c960c4bf25815066032932a983303a432b8cbd183233746748e1b0db2506467290f30dba3384319948b2572219435986330d5e03dc32082a719a201ac11c548b84aa3344a44c6410d5d506636c923723d2219ca0c92b904aa334466c8b5919f15066317863319f25064670518d84b6497260ccce9197a386c07483ad03820e6c0e1921d0536333c13a861b04b649748c6921719e2219c32b8c190d72194c319863519f233846688cf519b248562a1921498331894346849719ca1b6c60c5487892e0252a42d4850c8218f470454859d621914700547780be10f298cc65724e538961288dce9c374c6470d8e251c2651dc66a804728fb51f4707547784ae382c6f38b591c51389670d8e2528ee3352712ce1b263201146e782511c4951de12b8e25a40e379a70dd3191c4a386c68780e90852521466a845908b6383c70b849728ee10b2a42c1bd008635d49238da8a90707040df854502f9520630c861b1c1e014c6e74e2581d2188c712547f80be017402d8e131bce1a4c6c6536984ba382c9d18dcea6334c64074947b1c1e070c0e0936900521054709947d889610a2a3dc62528f3125c21854778a32389298cc1c303824c640149369842a373c10b8de704a222ba98cce171a1e165c0de8587037e104c70784a308ea24b44a886d7246e2024419847508aa36a45cec1fd09b52356251847511a922de3ba808e8d8307040e19318885306fc1da8da881d322dc07484291c1e014c0238dcf19aa09741cd83ad054222dc0748e1d1a1e10a47078e1b00a601446ba80470056373c11087b9259e33545ce86c11c26017c229808e8d831eec3604b9d99aa2e742298e130c8638a25cecdcf04f62f52360cc011b1910a60748d0f1c3a22dc30e847b085209ec6e7804519aa11640278d75008a3354015924f101220343c1877d173a023400386c101792e760278d75008a33540c78da8885303a41cd83ad054210a47058e25130718ac11644298b0e165c20d84a901d2343c70e847b116e00ac1cd83ad0542373c4c18cd500aa382c21483311c4910a621481a91c3510a623d861d037a2d8409b84fb085220341608221011230424c1c1bd173a010c6ba86c1838e36a2074c8b707360eb415086c11a5a03a4676804513064da2a3ac47515394da60218d83037a4da46dc546f837e2ee2605d1d71ac12ee61da8db881d3475c36088b717723954696845904be18646b0939d0eea4b3c74786b310d64b146fe80e90c663a9c736854323ed2ee60158053008e01444c18ddf19da360c12c8bb91d1e30046ce884d0f661acc60580930116114c02e8e6d271237f2605c1c1037e061c95f817d1c760cfc2a283591cda48ac6fe4c0180b6062c0454bb99a5a09643bb921724b925e605180be8d8325e41cd83ad054222dc3608c0128de09e42cb858728ea106c23d84a9037e2ee40de8b9d07360e8c66581fb080a302aa3ac39b075a0a8445b86c112f23004a378279037a33740288cc526d2332a600d46f04f206f40238043180235e49b48dae9803161c2cb8047095209e460054738896) (ReplayFast.packedGroup 6 0x36a412a8da69993095c12f8de6997b0e6c1d18cbd151610143ac8a7e997b163c2c385ea97b306fc52c8597075a163c1d185870b260b545428a7901c6353c6ae921b130212bc03f8d5897572eac0718bd891630aac3eb855a85df10044588cc1197a0bbc1538cc5837e03d2177ccc105de335237fc6d905e10bbe03b8cd104aa015c03c8ce10c7608e43e087db198a33b400681bd037e1bfc1778a59147607ec66548b1880222c4670807d1992335403f8cd105520e8c06c83ad059e38ca662c2790da60bc2458c401116201ec6648ce9197a33540de81bf1996078c9218a3904b6071c6678cc51abe336237fc26f0dfd38ce0df8ccb03c62972458cce9086e036466a8401075a0e8c66882cf01020aa465e81bd037e332c51f8a5d038e07e4662819d143d1bfe13a9435199d100607486ff080225fc4584e1b837a06fc45388ad03f623224bac03f0c4225d41a14d73a3ae3512689cd170896346a680ce51089639a25c6c5fd0bfe00a24bfc625008e51e2458ce1b1162085410b9467115d22c637f81bd11620114021897f1a262e3468492471ae52e3637f88b107360eb4022829b12fe29dc0218e1b171a09d46804b8d9a2625fc1cd83ad0dfe22c4022829b1c3606f40df8b8d1a2e027c1da844b1a3634948799209034233f49218d02971b09d45c64d1392fe0e6c1d686ff1162011414d8e1b1a2634146d78275231a1edc3ed8bd528e643cc9048dbb1a8a1b1ca314d13808a36924bfc6ff1162010c0228e1b04b634246b98da507360eb437f80450536071c70d839b037a0e8c51e82e9080a2912458c6ff1c3607040e180291162096c12a80970bfa25fc0df88ad037a229c2fe81fb11921b041cd83a3239220c411892f728cd25fe3608da51b4e36ac118837725ed21dea398dae8803100443b8e3316b23a2a4bad1df249d23568c6861b09b121de37f8401042e35ec43b88d5125b113c22a8e4891ab21dc200892d0c82091c15389750d2a1bfc10b8d7b046a235472492f30c66019405184b1265523560e181c10802085c4bf802912ea165c2c386ff1af623524bfc8771c361b6c20085970b0e1bfc10b8d7b094624b40808975075a0e6c022829b12fe11d491b8809101a20cc16084d7231a35242588dd490ef386c20085970b0e1bfc10b8d7b094624b40808975075a07041cd81c3082a00a40228043053625fc91b8809101a1e0c160918d1a9235cc43b8da492ff01140de926912a125d62008d1316b234ea496c6ff0802085c70d81c1038624b44ba8d1f1d061b1c4bf8415271e00a41538045000a096c60fd18d180721b43db497f92ea3a0c37f8401042e35ec7268d1f1c36070c0df8e650896522c0788d5c92eb1bfc20083ad0746070c0df897f008a1b044ba497f9c361bfc200892d0b2e161c10b8d7b094603a41d6839b053625fc0158043183e4e3c1538c0328ea374c72c92691d2636148c64c039a2e11546014c1f8b2e161c251910b183e2f64934847504b63422934c25b1ba5442e9b094751cfb39242578e5892ff07040e180290bfa182c375868c925b09bc4a1892d042e35ec4888455042e25fc903860c980706f46848d311a02188412d86db0c624b5c4878867242e088c08e8b9292ff35ec488897f1a1234c4310825b03da0194a30497f84ea11d46f0932925a125d698d8246925b347c13a8004922324b468b4401a3ae1002306c5970b1e161c2c98d1b04ea375a200c39b075a100414d8e7d0dfe386c488860d12ea09d48c687b91016300c91b897e980722cc6bd49759b960aa46a4460d9c3624441d183ad059e18341cd84010536300c303897504ea48346ea4c038dfe300c6bdc1c10386104c02380289807386c48883ad0736100414d8597037a161c251946712a124461d183ad059e100470d8d0b19fa342412682a914f1183673e8e1b075a0e8c8eb82cf0c1a342c67e84b124d118361d183ad23ae0b3c2cb89110736100414d8e7d0dfe386c2c3844f0c1a128c6018d7b04ea51d26bdcdcb2216352431d84b101460aa4995460d87460eb416781c10386011c36080290c1a22e435b89809807374c6aa8def04ea12c41548c0293232c0452380b91535254651d8a83017229da488d1d7122124b613a8dd29223182c1cd83ad08020a6c07485fd0b2e161c20984a30d1a1ae473e8e1b07460b3c488892d28ce25446f78633089e145a200ce7d0dfe386c0748597075a07041d185870386085490e804509461b04014840123ae0b3c488892d13024bf435c89511a9637bc2f8c44f096201942f849518c760aa46aa844904aa145a496c991132611d42588d549223342c67e84b10552264a200c4150dfe0e6c0de83a3037e346c7248475125a25446d981c703f207ec6bd8911136e06942005389842a01140144b8d838e2e324a1c045128539f68eb8df71a3e1bfc70d83ad03820e6c1d181c3059e357415488bd117200a4022829b1cfa00129b0cd1b095e34c2979ce591aaa04046f752d18d9a12bc26b52b7a3ae486a92ec3b51b5d48ee39e8c1a9d2739346e986cd2749055602e81550ab539f613a8a929abf07040de804f065a06a40994cf59a1638046f9948b1a95339601680331a2d33766d7844d1b650bb61768cdd15320b8457d4cdd85be0b9c55342ed95262afc1768ab0985348ec05f46b58d6a08e260cc031005a34225ffc04f0665)))) (q (q (q (ReplayFast.packedGroup 6 0xea465b933323ee38dc2a2899a8d6b1e0c46586b51855232e5ca8783075a0e8c0df88cb128601b403882cf1b1e382c6a88deb03c60aa452e4cb79c5e112c7154c0b8c4e0a641174943a64a1002465cb950382070c03784010082250c46582170052105492481a1181530ae6e882511bd52e566d587838b1e164c0df809f0356067c3c18b95042e2d646bd855723ee34041da8dc49763126c9444b958f062e5420a910b013e06ac5d88ddc981706fc04d83b5008e34025cac78323ae027c5ca819f0b1e164c0d585550f0607040e181bf076a34044bf921d176222423c1c09f033e06ac0df8071172a0ed43c18d9a972b33845ca86b51b491e0e04f81ab00da01c4039800d034a161c2c993291a021e0c9fb84070a512eee15a84bf18562eea4a1c29912852fa652581f914d11ad602286b49773491450b4b8d8382070c5c64b538736161c347868d0c461cd23c1cbb9037e2d4c5ca8be91abe1e0c6f94be984a2352a5dcc58f0b2e161c2c981bf000a375c6a48d5f1b492ec61288dfa972b09446d34b5384a237da465d4671c4a379a3e2c63d0d611e0e1288dd48d6b0a44a1a40bd8c5649f205bc05f0066023c92f87770eea12f425b91e9249a4eaca3b4009817a51bc0048d6100f201b43c14009a8de02f40048d9d00de01f43c14009816e33b435a8e55001239fc0de81bf0c6e027c6968db903c628e40e38d83034a38ea05bc7c5291606fc05b8a588f8b51bc05e807f00e21e0e736845319d902f605e8e550d6b51bc22c8ced1d1e4bbc71d40bd8d6a33b405e809a8d6b302c0e181c1082602f401482171bfa0eb41d180d91196114c73690f31d3a0b6415a88b8817b1ad469681c3038248746ef8037008e01446768d8304ba1f1423491d71ac2028c02c8db9031e071c04580bd0f061de23e2ce8f0f8a18a4750496994822a5405c8aca8f8b527475047b58c52527235ac0091cfe06fc31b8e550d6a0104676845917711ad60048e7f0f6a39b48798e9d0c62105431b8e550c3207040de81c30d8203344b58029067a09bc6fe82151ac2377c03182b5007e094435a47b5837e1ed45dc4637809a18da3dac0091cfe114c2258ced1caa010431bc4992511148e1d6839b037a070c06780d300960a72074c5190e1500260048d2d0a46013431b809b0c6e01c46fe87c51ac21ed473684b101d2377c227825117d11ed629180091a5a013431b807316d518de676845b0a46104c0048d2d009a18dc4b58dfd19da1ed43e28d6100b203a46ef8031196e06d4157808e8c6f25a43e28d6119da03a46ef80311cda12c42288e3b0c6e097492f46378c6e18ec74e8dfd1d4e0b14991496981d2002469684c9075a0e6c4b4496b8382070c10b807f00511ed6074825d1bbd148e26485870b2e128472a87c51ac203a46ef80091a5a148c944826f008233b422b805904ba188401f87b524951f160748ddf001234b426485970b0e070c0df8b531c3a148c13787c500f225ac0778e5509420a9c16382c3007e18849448e9d1bfa010431c8ced049e017435ac6b524951f160748ddf23ae01b467680771bfa093c5a98e1d037e1f145c5c2c701e91f16736863b00d6475c0368ced08a206fc74e84af0f8a03d24b5c0091a5a013420984c916a6387429180e91bbe07040e181bf00f203bc01482c705860be474e8dfd04a21b144b54b5381d2002469684c9075a0e6c16d8969853a148e2cb81bd0b0e070c06980cd009a1282074d46f01d2116c67640e981d201cc2278e6c81d30024696804b042a07040e1921d0052105472a84491cd902de0f18db8801302d40048d610a4602dc0748dfc8a47148c9c48ced0992165c2c380b5094e115ca5940b7a71233b411a948b0a4608549c48ced0012358426485970b0e02d425381c1037a070c05b921d1caa11d44b48b950052013ca488db8816f00b402e808f0eea493435987770426165c2c380b5094e06f40df807900ea39b46ce840d0c7648ac21e8153029e2ec45c580b70ec1148e9c48ced005a002465b81b51bbe116c12e861b28ea37f402e8523011e2d245a954758012358405a80e980ee03a41619474a7130024a318d60a21707040e1938880130024676910b096612c474e91031cd9442e26485970b0e02d425383ad073606f4a588e552216443c15154b188ea2c3aa48c1c71b05002626485970b0e02d425383ad073606f4a58800908020a8403f94911cd9002671d80a3296252d474e92db00b20364736845126720a9c00454b786b2090aa5ac0d9058a00269918008a963522ca5854b3a21e3952a58c45b00b237f49ce877723d200b426485970b0e02d425392371caa443c6ef86d7178552be1968528a953158c21f4bc3849e116c31a851e96d71b049064b4f969e2f0c0fc8b6a969f08140fd8b4ea92312c4885548b84ae37f297cd2f9249d51e630b82570ca551d60e181bf00ee03e2a39ca6f03f22942a31c06d23ad51869c78af9274b1d2459c538f8e8e1d6457f4da182a636829b0c3ad0746100403b82d119894cae2298e12a65325fc039809f0356340298dc97f00e635542258d58a5e7116472852d781c6292a968ce3324d312cc2588e70a48701fc9c751c98e922c92885ca4b153e02e45874e9395222a3c3a18a7e9c67165c2c785870b26357490d84af1ab136a656187431581018622780609abf078c2588a6899c3) (ReplayFast.packedGroup 6 0x39e05b802d01ce06fc1da8dba81cf18d402e808d001206f40e182ab0d8e156c40788b10f821f0c2f9861904de21d496786a9011e00ac06a849b093e39f472640b7805a02340048de71be63804363865f172a372a016c0b726c21ad40048bab016e039c0048657080201dc35a8057011a053468d8df3005a023c3ba86b309560a9c3e28e78829b100402b80b700ee01d4073814d001a0e6c0de83a3037e053c68786d91a0a101492a414f8c660364046802d011e497c3bb8775259e1acc926886b029e362c25582a701ed053e319843d0b92103426480090cae1a5404681b50a5e0ea4255922b054e053c3e28cbb0fe651ec73043a9811a00246f3947b267a37ba0a6c08d0d6a02dc07383a90ce2002432b92fd0f8a39e42008057029a38a436d8e8a8ce3100403a8077054e100402b86710dfa12ac6f386db15191bf620080570f864b3c0478093005a1e0a338cd1f1bee00b49cd84aa8753116c2298e6481cf002432b84010d6a015c1d4867101ce114c0468a808ce31ae420086b5003600740468009037a19c430986270cfa2eaca4a8b9317aa02e45f343a98d7218f473c814d811a34ec016862f08a6197c04792cf10d64ae46f28e991cc23ad428c8e45065e514a073ce790de639d205bc6b50802015c0468009016e05347098d591a36028c37f939d0eea1acc3c292c51be60ea407382a7055a39c4320891087533564709808d1a36002437f939d0eea1acc9628df30ef21f6c3138401001a1bf432b8641075230aa37fc45b0dfe399237ecd1b1ab2002473892691cca1bf437fc459105e392237ec6c7055a0024313808d273a1de43ed875d05e1053600480b70c4e1ad42008057001a02342298633183201ec5ec802d011e497c3bb8775259e47a4926886b029a353c37e8e331aca51eca5346fd9ada0024313801d0cae302c939414d880212c425f814c87531b7435882a7045e09bc37f414d8012189c00d814d075208d4a4280091c9a3a0c7458657109e3a1a1d4c00d003a0024a3d8e590cae525c939414d846a521431980090c4e003400e808d0752164c30c92b9249e1ae42348cb104620cbc0a686fd26323ac20a6c01b003a0e6c2c3899b0cae0532658c6d91c152f663198453011a00240da8cb119fa2f643bb877523d2493493f843d096e12f42588d1f28f633949da8d169833114c200800d011a002460c8ce5005a343c67e8d0b237a51ec68f4c198802114c02b801b003a023400485970b1e161c2c9808f0eea1acc60c8d4f1a96156c90d86571ada18f460586129833114c319840100ae02340478775249a1acc92f83a3075a0b3c004926b096230647108e170cae1b743e28e28983318cc046845324be12c400492c519ea37dc36e80f697a311a44b0c619249d214631d885092234bf436e8c2a8ebb09bc117414d827a1a2205bc6b50802015c0468009075a0e8c60c8bab011e1ddc90b8bd112220a9c167823f05aa01ec206840100ae023460c808f0eea1e1492692770c6610f405b8d491a12362405180e5029a054c4b0875c816f100402b808d011e1dd49268633087a10343c28777042202dc6a78d0f1b1a028c3b0814d01c902de30d808d0cbe18cc00481b516921b6c6588cfd016e528468f4bd19c2618344268dd49757114c22d845929563992488cc1924ee1ad404681bf122232f466c84530c1a35645d58bd099b3023435a8c191222165c2c7840100ae161c2c9808f0eea493453c8ced19b2375a676c40100ae30640478777242e32f467682e1109933b620080571692525266ccd4924d6378265ed32b1c26353c7108631097e497a488c6b51856306493b840100ae023400486570dba521c488932b1c1e023c30c877723d2493c35884690bee0252488cc2b00121b740468a7924ee2442615c08d19791ad604686b51979244653b82e115191ad6200807f0d6a0e8c03c83ad059e015c006808d001232dca3d89111b96379c6858c2b1bdd24462008057122238846f08d311cb230ae22c8b489223306493b840100ae33643e192cf011e30ac15a8bd119c211644884ce188b2383a66cc6390ab608e4668c2b51a9d3326700890f1bdd32de32b863f0dba1ac2615c4591aa9302e3798d6897b3024c9ce87828d6b100403c808d181630ac35a8bd89857343c20080791a9e01fc6f38057011a002461593970d6a3882615c459105e383a605c401074601e41d6807f059e023435a898114f120be24b910e8d6b0e8c2008079075a01fc167808d0012195c31f86b10dba32f2116cdf705523572046c009045a1ad46648cb7172a100403f86b504be1ad46648cb7172a100403b8627001a08bc1378c0b04620cbc196807b00ae0e6c2c3932b1c26353c6158d751a1e363405184bf096200bc0c58e211c2e023432b86dd0eee1e0439a882f017d32de12f825d1b9d1ad635a82ef19aa2e5412d8cce9857302c9958d8d1c2651fc12e86331b9e49fc3138b9510321004687877d001a00b40469369031635d2605c25f1c152e560258c0a93370eb41d1932327da2d62116c22d0011250e5ca8cd89197250c46547839a0a0634681422d8d6a1e0c66587831336189c1488dab045a36fa4cdc78313352e566f5824f1ba1266e12e8da49287095c12e8dca919733441288cce8f0706fc32883b4835f05ac0d746b5972a1e0c0df86b5076a01c410b8d7b0746)) (q (ReplayFast.packedGroup 6 0xd9e7248e4d1bde46f46aa40b7807e02da073cdcf1c1e00fc073422d845a385a0dac08d036a165c2c785870b26380472c8e831ce24dfc90d41b593020eb41d182d103690cce01f862124950b060de81c3019a1a0c06741b5837e03d455b92d11c6612fc732415980f2475a0aac2ad10d9053e1d683a3248105360de81c305320332088c077250d039e0468009037a070c06780cd08d209bc14c8dcf0c4202de92791df2495022e0458a21022e2902045c11d0232285a016c083011a00241d681bd074600b405b90e519c2114c22c897725e639241b3800d0056012402589791af2374c72c920905aa186c6aa8059055a2e3c073808b02aa1ddc3ba8def242e1e2c32391f72362088c3dd852d067e04440ac8d9281cf061c0c5949a816f00b4041808d001206f40e180e7016e00ac0198031029d02de07380b7005a00240a681b505820ea40da8415086e25ac02694a2858300b405b814d082a0234199896b009a01240258e0f1cb21b1c1604333805a039c0a681b5011a00240e081c30666487421480051d06385c6fb861b055d0cce6f791d700ba0ccc04744298c4a4eb2199ce0f13020cca0dac0090be60034944414d81ce02dc016808d001206d40a6800d00ae01e45d88e170a3e37da0a6c1b501ce02dc004814d07530ea46fb805d0852023422291d70a3f35749cd8854888b00241d4c3ad07460ea2214c009075a0e8c70b83a9931a32da0a6c1b50c32106c05b808d075a0e8c168814d1bce38849048cd117b90d9e5d88008829b475c4c0814d00b2023c199c775259e1acc43584ab199105366a5814d055f017440741b5816e01fc879807f075a0e8c8eb82d5248505362cb858f0b0e164c95b40e7816e00b404680e7029a00340268049009606d421486db055e51ac16086190666243c7588e3f121e3ab490a94a486670034433886b23d2485c967877b011e024c02d8187066635bca418d8086670ccc4c242c1837e374c6bc861b1cb218c4329886b259e024c6008e2b030e2f5c6c942af8db601340258415011a00241608dd31aaa186c02c808f259e21ac32986311cba39841578e588583012c0248415011a00240de8367247a11a4069826f07521ddc967921710d6213448782c08753023c04980591a82063c6a24367837e20343be808f0126016402d81871a8635b41b392be8667046411142c19bc237946f182af8cae1bcc3119272836b053400680e7016e02340da808f0126017402d81871b16520c6fd41b5805a0534025804d0026039c05b80b5011a4b3c43582c1055e01740da42afa59e21ac20a808d0012379c66486570c7e38143118e090de6184a0dac61b011a1ddc90b8223109a0eec967886b0eea1acc0da8883178612ac65a86c504c20abc48042c19ba6373c6e586190db618d4329414d81ce02dc20a802d011a00240e081c312d60534234849f0666111404787770eea47a435982c1247a374c6f7821510aa00a403c83a8888b07040e1805700ba00a410a8dca866700b4073814d0012127c23480b7082a25ac04684450666023a222c009093e11a40468777259e47a443582c1247a220c6f74333838206f40e181bf00ae01740148de71bde247449f86db247a20246d3883317390536944802c81cf00b40048033006243945ca8dd2816f00b400481bf016e195c0a680e7005600cc0188333093e4972199c1bd0386035414c90e51ba5053e2f980d505321114a3d8dd281cf020c0468009037a070c199814f019e2ec4066851f04de0a6440680e70889147e23489610be5053e199808d029e1ddc047805f00ba016402d8d591be63654a388b5a829f02d404680090b2e06f42c785870b26070c8f492170a5e147c91e846901aa09bc14c884d029e375a297d0e50011147e0df925c86670024046800d009a012c297833308d2147c8f489611c9217cc6e986db0cbd14be025804d001a02d404685970b1e161c2c9826f0a3e47a490b884d1bae053c6e9451f8a3e1ddc047451f838606fc02f805d00b25192199c1bd01a5053e30c840b011a06d402f8633011e497c3ba92cf249a21ac21e86b50e421c8c65982110ebd05360468009037a070c709805f0c6605340478777259e47a490b886b029e0b0406a94810ca61ae45a942c188d2126c24f8e17247a383a0a7c08d001209bc14c884d1b9d05360de81c3029d039e160884c816f00b404681c1037e02dc10b80e7066614bc73886310d8e0534487886b259e023c049805700b6061c6ca947102f5053604680090382070c7248413009a00a40a680570a3d14be05a808d001206d40de81c300be18cc92f808f0eee1dd496791e9242e4934435843d0ce232e437e86b51cb214bc24f884d04de035235ac5c90c6618649c186b5249d1bf665c85c90c6602d404681b5009a012c72c8de10c324e849c186b588be4eaa338c08d00121b1c257890f0ce2013402594988ce34a242f9c49b093e3932199c217011a00240e081c30056000c0198031005e14bc363814d25820ea403b8029082652646bc8299066639720a6c597037a163c2c385930386375c0a68e488a5f06f40e18e59029a37821d4c1bd038635540a68d4881cf02dc016808d001206f40e180e7197a053e015814e81cf01dc8eb40b7811a0eb41d182d1016e01740738e131c4221ec6628d4e829f00cc0188e0f1b9e053624f829901a9) (ReplayFast.packedGroup 6 0x36360a985cd06924fd40f34d8b85f64a0a6c4c7e10f4d360e8ed83229b03004400c80969aff0a8414e8d7b80964dc206bc04f01ad35e61e98cc9080535d61f782fb23e135ce1e98bb0981735b460580d09adf003409a411185aa04441684d6d802e00340684d69804600540664d658ba60fac0f34d61878e504a6afc3c71abb0dd42014d5987de5102232c269018611926aac07b05a5354610c821705a1353e9fa83449a97189c3454d4982e605b401443158e4e0c526a1c64125ed350678082511dfd34ee00680f298e3003c04b490198e21cf44804d318de6473c3824d2d89ea166268fc7a71a3715440c9491186222442638cc710e9232b2689c26119d9342e0878ba698bf173c62f41918f4e15440c8489991321cea5c9cb930501342603a817a83ef17640fb4d0387e2510215dc3e90d320aea67ec3f1233d33d62ec817703ed33c6321871299db1a6c4cd4ce589d2054c29a4ce18b2216142934cd99e0a095c8504cd5827e064a668c8370a0912ae27485cd0955333e88a8196998b169c6624cc9974e0cc4a064c0190c601046004bd997b2095c12e90e0998b045c0e74cbd851e0cd20b3c167254532ee340937897b33c4c1288f20844b0f3c1128bd89973181430586ae996b1f9c1a24195832a1e9a659c3c5235932c62c28882994b112c7a741958aa20652651c1f300ea467a639c09710c6010c0eb4c61a13e400c15a90aa987b1a946514c2b8d36329260cc07700f63fd2605c0110301300600b80ce844f19f41134bd9818a0a6a5ebc14506912f0e2e992348ab32e8c8d8824300f61562151c3a105450ade06c82b6976319fc2044bab8b0215525cec1a303e50a962bf93f882c30584152498d81962632189c1c1062646ba4e5c0ed13952e4e3e5879c96d7467c053897696a7048409680289693008c0784a41987207ca510c3a707320eb413549cb81d600a24e4c1f3237606024cdc1e907ce508a4c6c5bd03bd2616168898505a90ace8c882b303b909ae8e2826b0765261603b92f6930307748c880490e310c5618a83b292f317ec2fb8716916322c419d497783e6467c03a80f292e7013421a496b803e0602496c07104850c9e19383b28c1b16e4306491d87aa032c150491187ea0eca480c75118e5237e025935a8f170f443c548c382a617340f348b1874e0a8a448c29f05460994183488387a24642113c3cf05f2089c132829c8d571aac356861290ff09646ec46c58b761b1243dc63528f115d60de945c85af15d416b48778b3a141243ac25b169121b6032933883db113c0f6485584aa4d9a427c6332705145e22a8516901b115493142838c520a0a2b0c4ed0ac1201e0178c00900316ec63040e781ce25ca3fec3d727b51fce1de938c8cbf097432f47d980ba3a92390c03725b90d4e08483528de3018c61e41bb8e421bc2052c1bb0149118e20784628cf70f0433d41d1878a07423e2c03f27411f060358f688f1716e49b247858a8e48923c1c25525891d7e20a92ae8ebb0fc48d34723837e1ff2194c3cb03b50a66313829881bb0ca406e42c18c520b0237fc05326b91bf61e6939e8d8b1c9424b848924da47aa360c3f1288519ee2d5867a8d6b16ac400867a8d4f175c2b285e88cef443c872829a8ce30774a2d80d08c1b46440ee80a723f517ce09781de8a93169408b83c5039d14be2d884dd0bc90a0e21685bd0505147e321854923f112ae91981e6893b17340a381e6891f467c1da41d18b5a0742222c68708110a66025829904650d36247849d0b310d2e1a6838f069510a632a86a687531c84391875e81bb041406e436780ba12aa160c051268108b601f86210ef5070e0e1825f04ae40720e1ced704aa3b620daced7049a3b520a7d015203a093c76c414d83f2080452840e788a6116472440b78c4a527a02bc807047100b601680b700ae33a205bc08d00ae02dc20083a300e20eb403682cf14f201cc0048a811a0225fc116844f1cd102de1d480570012163c2c98bb1029a43940a786c100e601c4036806f0aaa224468081c3037a0334137928908d200240a6808d01ce02dc1b3414f80120ea4872814f013502de31080b6829f0ea49448009038606f40668677029a0b045d8805700e601c40368d01029e06d40734155837e22b446f8da11185015e0aa805700e60ea45b54155885200b4177800921ca335402b808d037a25dc24d8bb101a60034015804b04de43cc9048ccf109a33c466087b70d8e0552214c02d0fb1015e0168009037e015c17790e512e6523a02bc009037e0ea421480570802439422283b51b6636dc28f84b11ae5147e0e081c31392272c0144445925a39942258e4c80af10a41d4808d00120eb41d181bf00e201b4167844500ae37cc7328d59258a0aa436d87c10a5e1f6c49682f10c4a4394137822f0c19015e214806d037e015c6ae844f0a3d015e2148445074601c41d6806d059e01bc02b81bf0a5e103404680090896113c7268df71b32189492b90e504264b1428d8d1f0f7e4bc46bf452fa3522aca222c06d1c26385c6a7844f24b110a61d4808d00120eb41d1897f17621004038806d059e14bc214947d1c2510a60378071088a37cc68d8db31b2a18d4214452f80da06fc98d851f876a3512222c06f00e2111443b936b1b4d111631981bf076a112c6898def1b2610a605181e310fd0ea600680410801))) (q (q (ReplayFast.packedGroup 6 0x3f68818fc70c6a343c6948fc90bc24cd47ca8f85076a07847d38f8f0cd244540c480fd059a0fd4440852d25c23f3a7d3d22f1f9134a6037806d0cd23f22687d1031f8e343c688844b1f8a3f2402385e10bc6026c21780170a1648042cc482589ba034c36e86e10d723f0c4128fb71f9634a422984591f8e3f147e4863f21e610fc2af800d085d34a66878d111a523f1c31f90f3087e005c9008d251f9134a612b805d10f621ac967865f011e3e9c019910f1f89209641284532925345e1fd912e904b137406986dd104a3f9c31f90f3087e005c00692011a2d34962f184249a2f116469285e30abe10bc68c8d17084934962ea8fdb1a52349421784310a424576314901c904b3f0c26e80d30dba132435c8a9b16062c04523845f104a19ac58586fd15de44d61748a80904b16ac7f28fc1090621e44128f770f4221541fd867a9f87137406986dd0dc24b6c7e18fc71fcf3f8c7f284dd1f360fec89784591fb21ed47f34fc389ba1b840698fc308a62a02897ca9b16024256577866b0dfa2c2a7e1c25d04be3f0c7d389831f9919a62f081f1076a3e5209dc135288204ea333c667167619ac58b46678cd2199c58c4d418796075a02bc63500ad22666a0825d04ae42523d5c5d307d207a435287ab1131448e08b8d1b198944661e482fd0809344e0718d12a22b07cc1da4d7b8bae0fc40f94567865e35ea211c56709be13ec211419980de010c0cc454f8a9e4ee2885c05d04a6023a873c63b24f5214e23d803928be214a871d0992142093c78250a38baa4f6284fc043260135be00c8d6ea06716b41e29380a04347942ef501f879a1cca2cec59d0b8646d495385de94830fc4520501d8b5e157c8ce4cb399664bec0f350158fe64bec24e4ff5879a2ec2724c5191c913e5e3a38a569ed3038c9e04ced81c633b27a7c3bd039d3cc61f581ea9e5f1164229912e82af091412185f702ad33962e68ce480c30194030480d84aa20326fdc3e31bf53c8e1e5929c9e4316bc35343ad875a00b4331839b054109c603582709e37173ca224b6d8bee2db278ac5b328651fee1f287fa8d6b0f0435a4cb1837a0cb465883269c5311547a34e259c4a407c81982ab204138967148e2522312f3600f81348b8b17142e385c317993b6628c83369daf17142e38a749dab01f48fc4eb1802e00340664ead951e1cf45484ea78c8e184a752c04d08613a866b681dc92e7127c4b947898f12154a458c8b1085d3a767328e699cd23d1a74cc07d03e114ae797844b1e610ce619c852a9d1f007c00880d09d17041c09a4e6d842a39b2743c5bf0e713a0e12b8de89ceb39d47064e7f878e4a0a0a6c5db029939f67818257213d39e622c915c922306fc4884e7584be336a738cb5323210bce15582f29cdb086414e4e6988963d42732c45308b2455272ec6270d2139662df91d5014e19c2179c63905e53936726842e9163014c458414d829a28641038a38829b05340fe8a169cab29d41008a369c9b0f44096804d03ad39262dd84a09c8b19e433f84349c7f38fc52d4339a21e0ce271fca390cf6299a71dc625085925ce312897286770e7c1ca833a9c6f01cc9be4e338f46079a195c04526a50c9e19583269c5f38bc128825d1e4538be78a825721c538ae715825104ba3c9a715cf1b04ae439a458c3cf009a01444584e179c2e298a1d3c3a707320cea704d1f917a7180c27c4203a87208241018a3892d725ac5e94e01855a0aa48514bd3956238047048bd29c530ab415491229c4b0ad489a4e218c0617dc3824e1d94ba298c1718a589c2f296c16f8a5c9c273f2413d90f49c1f09543e04e0b87c24f52704c2dd14fd082e70282010416298a702ca19040628924b5ce0515260ba453c4889802e25aa1e1c66b07862222702c2df05c629da700c2dd153137f600c800d027537ee2e6815303d537de30785fd0e1537ce3ee83229b131bfca0e870d0949353e2c3944d0119064618681f9022a36246a7824f0321362618683bd03f204545e18d89063d353e1f581f9028a353a6f7c1471a3e12726a7cd4f178537ae386822b03ad379e1d98351059d3796a04831e9bc718ac38345618b7215821b0c5b903b90c6e1b0831a98e301b463880f09a77003c69d4de1833e07ca6efc00f001a03c218dc1090df60c6a6c6c30d07c6363261ec3e5187a4a549ea4ddd877a169c8c74dd18b7a04946e84dd9861a174c1f4815327aa4fd40f54a418bb229024c6c3d5131917ce2dc83d5018a17ca6ebc3e518792e665cc941d0e6506461f285d3028a06440f34dd59f2e1c3484c4dd3861a30fa6e8c0c703b1373e02687189b97190c929472d97861e9c3f5872c9b7309841dd876497af0f2c948491d8d062472396c30d17ad0efe1df872c9b6f180c96f4dab801e007c09c4da7974e516c09c4da587ae0eca6bfc6270d1130fe1de8c3f1b3132b63408d7f0e6532a61f28c3d02964a5a1a7c3e528560d3a621d4430e2911161eb8444987b172c39d4c2b987a30ac6224c3f823a360a61ecc3d18861a5c61f4c3d8d3230f239bc737195a1d146544d698cfe1cc21c9d43b0725200620984171ad22002655c6f30e2530ae6158caa99eb0fd467a4da18de6514c3894d9d879a100a68dcd1b0f35366e08e832286431f7c1904d99877a169c08e81ce91870f8c4614d958bee1c1a6c9c05326c5363e3cd87e1063d) (ReplayFast.packedGroup 6 0x346446f862b1cbd135e23b84d68f831ca4392862705221a4225bc25f04aa38b466f8df100e212da3c2ce2d08460cac66f82571be201dc25bcb591cc510f60008e4f084616341d284af0962396c6ab81011be2095c12a8e2d19be3844022885d1bc22e2a21bc6b71cb5019603284b125a5108e19b87251999092e01c87c480d3128419b8be6807b33bc12f8e1e8003092c00086191c590006125843710ce21948f484db1c86493419b82150c5601a40008e63249a1acc394872712ce2fd430986450c7a37c472d92050d4a1f02000d3470c5618cc19b87270e4a1c1427d877b1a52000401e843d198e14b42118565013d10de26d863304960cdc3928e4300d2194c3a6874517f901a69a3862b0c66092c19b87270e4a391c7168d77007a1c1427d877b100a493421b87851b0a36442968069087910de3198437066e0e941d584b71bda10f412b852d19b61c549bb836884970cdc6da8c131d6e18cc1258e531c0e3a6c4328e6b1736194c31e86c31d5d3a6e7298e0700d618cc359924d087a14b438a833f245639ae12b92ef19ed394e393864506b61c4a6dacc131d2d36066c0813889b73a5c31584da9b6333bc3d78cd69a57013c9d14ce1834e027226dc7270e4a4d1c26d4ccd97ea1cf45f944db99c21c12251cdb5199a11346d844a18b2a16142518b9509410cde6958337097a03fc26d8ceb0a3233da26dc4531cd6146473b44bd89b6338c2258cde829b0534a398a30866f34ac19b8d931ca612f404f81ab1c61394e69583371b26112c25e92ef1c590cde04f83371a5638c40d58e52866f112c1ce83ab1ca606ac0d38e2d25aa0cda729cd2b0b0a164425e8e3901fe101ca574d2b9d9a34ac07f858d082a08542c287290b2a0ec43168dcb1d36146475b4d2b8e4e394c6958e628cdb195435d866c9d9b116410a8ecd1c6e1ca420a858d0b0a16541d88dcb19f53b3622c862b26da01cc67b4c118e5218fc6088ec98dc21aba753c0332639383e3948727082a3a9a6f1c0ff0a363b626c2c7270c8a1c426a5c04f244d34e66098e0699e31c9c6784d35982633da695c6430a861c42694c61908b24bfa1d4c7290751304e39387251825345e39387251826389a687c6532686442a609c32f1bc5304639483af074a18fc43c82cf0d6d2e6e39387110e2614b419f92a921cd2206234882580960a3c38c47af8dc61eba3ebc7290b2a0ec42c685851cc6392c20a8dca8f8b11ec92747af8e521c941488d4a851b116414644db88a6116472544d98aaa1c52101c20314de2be40fd8a50897b39ac2258e52896f38c40358dec875318fc35b42ef8bee1c42165c7290e4e0854209862d0c25092e30c8e5e843f11cc30e92f909b508361e6873481fb209426e80d30dc2083417780fd043e3b242258ec71d961ed4767421f997e18fc879843f002e48046928eca81fb209426e80d30dba0834766861701fa1ae410f8ec910f24b6c75c82cd1d85087e41284dd01a6083410f824b076a3afa125c82509ba034c07e875d15de44d454d421f904a137406986dd041a3b3430b80fd0d72087c1258ec305962aca125c25500d6015a10fc82509ba034c36e820d1d9a03f454d8b0105be4252106c4dd01a6209407e86dd0d72440c125821f00da4c841d4820d1fca3f047ee82550c3212f2106c61701a60ea42ed84b71f7e095431a865310ca21a43d786b304aa01b40698fe3262a383c00782a7013203d40c381e1041a3e7a25bc61701a60ea426484b704aa1f1425ec06d0c66194c4329315001e4d4a25bc0d3096e0cac7d243a980da4c841d484bd1f7a112c7dd44bd897a13643e2d2ef1fa5136612a861700da112c26c87bf242e3f847e881ab080e02647d5802b0cd309dc92544d980da383c15380f3001e02640d58fd0897b3f8c2258fda87533f942258fdd0cd23fa210fc24b22061374069882501fa1b7435c821f0752136402384310c523fc488184d9008e10c4314910f097a3ed226cc7c508963eec26c8f988f8b3ef47cd84d987f6215225ed10304b609dc26c8fbd0f061efc90b8333097a3f6226cc44b097a3eec3c182a90fad12f602384310c523fb4023842f0b5e10c431485e10cd2142c00b92011a6a34e42cc43a99ee6112c7b88f750f6a3dea10fc4dd01a6132435c83a904b6186c25b8635059a194c7bb886704ee485c10f44b78c36096c7e08fbd04ee18cc26c821e8753137435c83a91f823ddc7d982cd221e18647ee43a98d72185c1d48fbd1ee60b3603182cc875313741d48d171ed90ea630b84dd0d7201941668d171f250b3612a82a900ad092e88184dd01a6209407e86dd0d720b345ad8d0f04960ea47d98d171f210ea6319840d01a61324108825b0c36194c433886523d2485c92683a9043e09dc6958f7700ca4b4c21e84b7097a220401f877b27521f12440c8811fd1087e6088b9b1826087c925833308be16ac1de803b22ce11fa687c24b089622047ed8047086218a47f6481584ee3ec2125cb5b1fca3eb430b88151f360fec1254b5b80e24df2125c25b04ee092c199488180e219a47ee8617102b4c040158045008e3eac7cc825b04ee0fec925824b9b0a0bd207ec6e109ba3b148818fc701fa3edc038824b08963f147e48669808e02642b2842e84971b8426e80fd1f6e0b3432080711f9217847ca83b50496123a166c07116b60b2c07a81631029)) (q (ReplayFast.packedGroup 6 0xcdc12b805d2732203c6b188251c3d00060308039082a00ac00384c909420cdc3938215172a189c3e087c5007a19cc707863f000211d46998d111a1a18641574001842a189c00087d681270aac2114061807200ac00384c909420cdc5f380610f82095c96d8dfe80c3018401c802b042a387c12b86271c1e37a2030c25f005700ac01cc001012638c2015c0070992128410a802b007233bc66f8b950c4e1f043e280bb197e383c66b86b90c62018466940bb882a001c26484a10e521c9c10a8b950c4e1f043e28e0f0c261ae4317863f1a66388c701806184aa145a01cc4db008a0cdc2c683a506e24b3488a8dc8805700ac0308038812f06ac04e4061808a018474a8073013a06ac7204061842a1c9c39484150c7e184c3158073008a0cdc2c683a51d2e21e404e848f035636b201cc02b082a1ca4393821519e618fc01c8612805700ac69a8cda807318ac67b402b800e1afc34a86630992128419b8215008a00ac16d86e9007211cc63f403985b6185c03986bf0d2a10541d7839d074a161401c806105aa355c92182cd1be10186053928b012e00a408f919080730b6c33183af073a0a8468c847704f23082015c02b008a001c35f86950cc6132425083a5042a383c1178039051e384437491d108e6328461d86a5193900e600082150fae0114117826f0b1a105410a85850e5216541d88dcb0c2e001c239866d10e2202c91b8d3e805701cc9b64007805601840038001007202ec7184039807202ee71b832b19e500e660980011ced001e00080070072024e6098e768073000471840078056018400386170126304c01c8eae80af095c02b40398e5218fc35b86af00720a9c35c92db0176097c74140bb866e34e402bc05d00ad024e01580610656390201cc7290c7e3b22015c061007202ec7068061007202ec0158093000e336c06b91e9000e185c19b858d074a38b4019824b12c234542348825091e36b206bc6bb066e219c43d92db1bd902ee0158093000e1aec05d886710ca1acc68b8c1325b633dc60980d70fb2381a06bc0070d2a47a410f86310c2e0cdc178825700ba08ec19f80d685e337c46a6824b00f24a64686421f8c2e0cdc1d783a5054e0b641b38df1049600cc686888112c1035e6098cf11d6d02ee6098007066e33dc75b887b1ca6381a015c093000e1aec30b8001066e392c6718e31005647a4433887b1bea394c73d402b866e092c0158d1c8127000471b80450d2a0cdc1d783a516b64d4c6fa8d5b05b20ad4559403980c200e471b8061007218c400386bb0c2e0cdc0498cdf04be194c43286b301764b6c6f840bb85560d9a049c061000e185c19b88530176024c65f856719ed024e19b86bb0e4a00cc12f890f10ce21a48f487db012502ee19b82db1cea243c432887300c200e431880070d7619541d783a501ae087c21480bb0d51087e15382ab2486334a06bc337121e21a43ed886723d2018400386bb0e4a00cc049c09312c102ee34a86a525b60b445ee4093951e2a443358a850d4a0bc201cc0070c2e000419b8e4b10a63474718802b8ace39da003c001043e392c737800719c638c42038e76800f2e5468e80390f5e385419b872904be001c4878e730dba1f1401584691bea2584933910a80571b74a4440078c322e5468e8039066e219c43591e90f024b3c015877b0126023c13784fb030e001c02d80bb1b2e071408b80d71af9108e129805d272a442a195d2db1821087e10f87af1d461ebc20a87290b2a0ec42c68585042a18ac6e580de843f108c96d821f1bd2095c71b8db0843f095412f8e3719a500ae19b9435007a00ac5e840619d12000473384150e5216541d8858d0b0a08543158dcb1d1900f639487251cb9000600084a1084610f401e8e890c320cdc394862b043e38643e088df1d02348423d824b101221bc195826f0cda3a145ac8df904ae0182195c9831c69087e12f806199ce101c71a403d8be2087c21e832b08ea108c39487270e4a201401e8b950c4e34443c28cff24e6018425884b6807b17c421e832b08e6108c70f803d04aa38f46ff907d01bd17c621e832b08e611d400084a10f8234bc46f84d58c563a8a195c32b0002128419b86d718fd0cae10f800109420cdc35c85f106562e543e084d519fe201621181010f0a012c4028de904be4d4c66948058096108c12b825526a6335a3c2cd1104aa3432195c5f10d72087c211800109420cdc39486ed16b213543c288251a1a095c1958cbe8f0b0ebc1d28cff051e354c3868cb101a513562588065193e204c419874709a917c635c80010f0a1bb4394821f16b210f42f89237100a49344f24b59858a190435b49e5866e1c9c4fc90e70a5a27949dd8e4693cb108c4fc8257182635ac1958cf68f0b000425087c10c4e087c211878513f2095c4fc842304aa27924fcce07182637b24f2ccd71c1a101c71347858e4e1c944f29318843f10f400084a1066e1e1410f8e9f172a34cc23a872519021cf464149e593d21cf44f2421f93f21e1421e8b5919e600cc35c8337043e17746de4b59887a11cc3c2800109420cdc63d84b10656359a4fcc43d0f0a000425087c51d3e11cc3688b168f8b1ca43928d7e8f0b12bc19b8725190a1cf464344d793ea1cf44fc44b793ea1d044fc443d8002393c21184a1066e10f43c28d5700ca204c41984b71c221f0472b86d109ae) (q (ReplayFast.packedGroup 6 0x1d1c47d4027875e266a003c0070b6611ca003c1550baa18143078711004e025c00384db003a00541da809b126a113c494409d889e116c7a1402782aa17542c78097000e0f3426d87250c0a17f400e801501f2009ca2583ed06ea47c4118930f013a10dc44c8966804f181430787111192105486990cd21ba009c36484af1aea27c207cc1550baa001c1e684db0c0a183c20183ef07da1c6c013c027003a06143029203004603e4464841520f2433486e9011177642920aac5eb012f001c37e8663079a136c392864d119217848dc83a31a9e00b420186e3012e36ec361896c812f193400e8015076a025c20a841301cd001e20b864d002a008c35484a30992178426e80cf1372106430f84070ac61aa432684a30c0a183c38884190c561784013801d000e46e40df818502a9001e01183a5073a10f4a09800688331aa432684a30bc2105c011801509ba033c4dc84c9003a026420384ad0c15101e2038419100912b625e81bf119e10f48dc44a389ae17ac2ea85c10d524cb420b864d0c0a17f4013801d0c1e128c2b287110e0a182c3158185095a256c50593d1136518ae302801d07da11841bc839701420dac17d8246895b1c7c0db88c9082a1cf45008a0913aa169c21c84e922d645d429884ad267d128e2f585d5265a105c31584a30d1212f445346899192105486290090966432a315d32d0c55182e49d893c8947009c00e817d1192128c25884af1ff6182c80744a3804e00740be84a31fee402c305c7d9097b22840fc88ac8947009c00e817d119212fc84590d103c622b221ec415082612f220cc4150826128c48691b8882f182c2fe83cb232220cc20b84190d5e1a2220cc41920d619342fe860f00724c7c050829506051066326860b0bfa183c1f792c9282e1a2c98f8038882f20cc1e5919120d606f43268415003a005420980230dfa105c96480d1087a33842f091b9097a27443c289d4882f1afc37e883311de23ec00e802301e61d744c9873f082e265c45e44178c9a232420b84192436178436a902e932f038c456473f8e7e27d235fc6fd106606f400e802311f6265c07988ef0d7e264e34c869713251afe32688c91d3e1cfc8dc89f50bc21afa4cbc8330796464483581bd0c9a232420a801d002a104c01192c901a210f467085e123723a7c25e86c313a11afe46484150d7e1a5c3528996906720cc23949bb873a1012464c8c908e526e617e89ba92771cf449d48c9997223243058605079a504c35b48c9937223224ddc01d080246e41ce83af00020a6a4dcc74911f50b5e274811705ae1fe2203c64d1f3a178c2f08d05080d135626a89b4936f0f1c948491b8eb21d1c4e24809a81a14745d347af8f5e202448d499b80020a72486c415082624324bec001075e0e7417b829c92ef051c7fc4437886e105420990bd08964312494c4131252112c4a5c4531e8924d620a841322b611647aa4929882a104c2149152924b331408b8cce921b337466547a38f4607a247fc67f27d51e8e3d185de91fb0d7405048f5822a064a419c83323a9237e2d391b490f716fc1ec93eb176221ea399c3d70d021cca440c3d72789200622288008f8316ec3e0487b8d0219c2439cd9927ce1412438c089032d21b613080e3133521a62db88538d025122419c01500463fd4068868127d5077e1ec81de904b43e487482531e39204e11b911d21d6096479548098f5e252c10288fe900b24a44e380b912f91f6647e8935028e246a3ebc74912791f163a4875114291f0620b841327791ebe3d7890d03f224923d7c1ff03f623f23c2c73f13b11dee2c785e889b716cc39284170832136a374c24b07691b4617b91dc8d7f45f48b884b120691abe8c9868a89b706fc26d46a991ea1d3439e8a108cd317542aa464d88ee233a164c3f10591123e2ea848f137d18ae00e8b488c3f007400a809a8c1b175c2f8c5b50bd114ae30f86688a2f16cc95a44db8bae166226ac9b7083a26ea25bc57f232111de00a801d013611da250c2751fd111de20984151cca11da247c439137111de20a84131cd111ce47a873d11f510f62d89458886f10542098455089e42ea214c4591949108e1fb81f2880f341c8dc43b186aa3c621d4c5f70c021a3219bc119022a2e5a195cbe11722045c5aa42f180b2116c047423b8d66493487e823a859b186c32942cb814621b2157c3cb2825092e2eb85e8843f3cbc295420d8796183206bc163188502ee23a897480d3187412540578a4e4fc4294403d807a2fe43258bee807b19343288c90807316cc1064001807a00046c98039065e38e201ec039000218b42c285911c8634ac29480fe807300046c9839d0756378c00082cb007219146c9832f1d6d00e64fc80011b260cbc19b80390e7a39ac5fa40398002364c19783370e4a39ac5f9402b8b1a16142f5400792ee0ed2000c03925b6000401c802b000e0cdc03486d10c2e00f47088df100ba015c40782a70752396a034c0010056001c26484a1066e1ca43688617007a37c412b887b00ae219415386b300d211dc68c88df104a17dc6ab87d9086d01a600384c900d100f619b802b0002001c3688ea723d2219c43d89f8800300e420a87290e4e0854000803d1d3e18fc26a861280c3095c31a86db1a1d00f60008039042a00f46ff84d51c1d00f6000800700c2395c23a8d2f0c3200ac01984c90942) (ReplayFast.packedGroup 6 0xf8c17941cd8b4e0732195c5ab0655237e08e88de8cdb185c336442988aa10a2483c2e11a25232617e890689ff000427f47058abe1c123c2c8c90f090f162d783c48337066c6a54065889e019232cc5d31e610ebe1d083ae8927124c32c4027873a009a138c24d04e1248e65189c8923b0fcc6f3490b879a3c52484c88918151fee2e587fa916338ec45846af87a21aba396c3e30e59241e1eb8cba90ff0fa462f4037806e21fa15ec00105791a263c58e4c864f000419343af875e1a22481c3ed23e122461ec910d0d0e032c4c69347112123ae132891c8c230f5c30848a98e4a3692251c0371852492a155c4a318c2403c155900080cf019c2ad90dc904b23ac3a288f68ef7198c9f546118d0239b22ffcff5079a16fc42982b2894b16cc2ff86110cfe137446c84a501d21cc2303c4f9224d16ee08a8f86895b1b7437182d28957038c34d84cf205d11ce1288f248813161c3bd43fd83f622a21a4c4e90fad0d1e16f83fc85e7054c25541df827e14ca0a8c5bb1ad103be0a2912281ab16fc0ef402591ee184406a83ed0c0e1c4c0a880ef07de0fc41ed821700360094050837b02f60bcc23985d3068e257c481814521020aa41559198868f085c10a83471212051483f824d21010d1e10b82dd046e241c0a2908085e70bcc10b911d210608dc4a2814512110bce49f8903028a420a0a8c0ef01aa0fb44bd896307da0fbc4c582dd13620bcc0a8873d081200e44d742f387da18443038713042a43ea0a8c3ed07de262c16e89b1042e004c39e84090e8a26bc37e89ab0e0619fc4d28e451346054488b841d1341054612780a107da1c0c4d283f112920dec198890b174e248c1e081f9124903be06a83ef07da0fc40778941128e25244a28151127d03be07788f682a3085c10a82dd046e087487040ef81aa0fb4460861101aa0fb430387130372174c41283ef003600841f880ef0e3e0f6c1fc8217117e22cc1868db911261fa43a2873b06924f541a3869502a20bcc256482581aa0fbc45c47078d4a038ca1244098e8e26a206ac9bb0026086400d821b00421c1c1e688c9076600b4200866308120352383c5ff0c2220944598935078e0f2c3838013042a00840668928926b086410d8935076524a6494827b04f243e2494cfb504ee3f32412c02d238a24ec1e388bf0bfe18443838217042a24f44ae88251252446c1278f34927b17fc3088707127a25bc39e8970927b085c10a821d104924ee009801b013524d6009801b004206f40668400925309641268f2892371b8c2f6490d9e7a063c82b48fb91f606340c7903e91f73ba40c48ef891df0e748c848e7802600849e38bb101a123662d9852f09ba19fc9fc48cf8b66092a464c1bd0e4a0f648e248bd899e4f2a333c667153a2a9c3328aa8915b0b546a8868a819f005c00680ce84630fc42eb8ca31af61d740df8725079a1bf48f88403238208c2453c15307c64692450c3f7234d222e1fb883290e70f2c2da904f232235ec3e0875c8e47175c39148338bae469c00381f2906316cc2f448059a3e079a400c3d30e691f667b481e88faf169c08e88728f8b051c255448f88ae123a05fc279017d1f060538049000d1ebe8cf839503b91e162d985d707b24644827945b234e07cc05380068e7f18f48f586570279135e0c584d68e4301e4907471b8f0649c413947058baa43fa2e3c5c71c66177a36ac641058a0ec412246c9809a25cc21a86290e71196632c80ab08cd001e0038ff2841b001c10646bf800e2902357c0071ce11aae0038b528d53001c6a44161800e0582345c007139509ae003826a8d13001c5104673800e19ca338c0070d5519360038c388c3f001ca2b461d800e47ea309c007250904f6003813c8c1f001c3094029800e00a2302d20d0c02119a26dc51b033a4d2a26cc047085d135e018805b012113562c6859119e21362247c72124ce4eda23bc2c3296d11ce49f894505ba250220cc63305991056369861d007e09dca344413872a46421e2c4ed0abe14920e6c11703990cde3928d4f07650cae1e280b9111509fe12d8275183d055610e827e812f025c8378f050316410a04bd03b1dc6062477a4023866e0caa001d4190006497a00ec0112579005673e825f04aa3c02003c41908e600743268565000e025c00a84130046105450189d90c3e1d5c3eb8a11278e200406a898902aa27a220ac749012d055620e80b91f31001e20c864d0c3e025c003891b11ce1f5c3e281fb09b61d244ad4097800e26d423b801d012e239c2b1856509ae181420a860f08262714239871102aa1c942d984d51cc2456c24791b889af001c26b462b9072208226bc47709ae187e00e8c4d0b6a15942398df728050556003847310021d144e0401d800e135c2398007003a386c32687250b66136c47d91b90f5e17840aa874511dd05561ec85b300464f1c3e08670803b193400e802308e6136c30f85e101e2055446c461f88e616cc39288c9082a00748dc8db31b76475c46c84bf1a89055646481548c172e9ca00940c8bfb200c2b444d79236239a251c0d9094512f65ce929c895f429486e82b5202112b6812911d056a44e2251ce0118c110f61f89118886f0fb488c4007800e106604b88e6882f0f04662440787d61272118c353076505560aa868921a212fc805415591921a2425784b1201d03e61e58830812f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x219c3df87770006430c01d8f11006600d495c86cf0dae1b0c06f90d321ba014c65b90cd00be023a029c2a7058a0d9c852403f90ce1ddc00190c300763c44019825f121e4e4c86e901110f24334319933c8077436497790b8806f0144218402f84be2214856400380064ebc86f4003a172000c856802f006b18cc01a90cc805f436400190ad209a37146e48037214a0184788803b005e4274029862d272213fc15e822f219a01dc03d828508a6404483c86d50316019a01dd0d9006e42940308f1104ba00fc7d1803b21b20184788845b21a612643da90de8077000c8568037214a43640308f1100ca221486e825d007e3e8c87280df0caa1aec30d904d007608444b282cd10ce485c43082230dde437c18e862901d1019686c92ed21bd018602381ab26a900fe00190ad006e429486c904d21be4b54788803f0122135c9ce90792022306423b403fa09a00fc22d878d21a6485c030403f88a64334349933323ea308c83c403780ca01347d18037213a094401f80631e2201749db80918c361ddc967921710d60184329806b8dae434a032d0df21b218a49a74063a5de436201fc037213a436401f92ef1e2100fe128823500ba114c22d90cd21a600fc007800d009a43cc7d180610f661acc11c82a701e612ba030d0d90442437c05b80de807f43646e28dc928f6037c01f826f04f63e8c9d684990bee18546b691cb0a2a10948fc403fa8f6037c128904d007608d486c8003215a37146e4884d0f661edc359886f04720a9c01f90dd095e19b419e846900b317dc218403f8dc218fc358843f0bf214fc24a403780a602f486f40358c6a18c485290dd00fe2212018d2db2149000e018909d006a000c01f9010806b00c484e8003202241346e28dc91e2200bc01a8059219a00dc22d80ff221e434c86c8515091210943904037a14a3c4419e80370c7e437202ccf11006a429402e825f209a00bc018909d08a6016486986db269a018486e8617011e037c3ba87790dfe1acc3ed826f06ce0bd415387490ea203dc3408b3e80b341340178031213a20bca3680de806f18d40494035a09a00bc01b80df006a51b48664035800600d480840378006404401b825f209a00bc018909d1b8a20bc869845b270e0242018c0032022413401d825b00c6019406f803110ce485c8c6884d1f4609bc026849f0e3100c67888031214a096c03590cd08a6017c02c88750d8e3e8c86e80a7120901ae0188035214901967888031214a096c01d86d30a56485c4338059006a433202cc453083100d603b92068007000c84e8031214a413401d8035054e0ab486e805901be487c7888003213a096c826803b0a561ee496786d300624294403865f20f243340ad90d880b3000c84e8031214a413401d8035055a437432082a704b6186c31290e51f46028c13a84a308d210c40068246806b00d4788805900d6037c8728fa304fe21d403286c708a6003486e90f3219901ae12d86d30a5609dc601406584b6186c051827f04ea128c36984692452037a01ac04700624c048524003a09a18b40018035005e3e8c7888b5b214a1e0c3e188171c6e433403293ad21a5000e0018f1116b6000c788862d214a1e0c3df87c30f02205c71b90cd00ca434c4bf910f275a037c2348fa3014602fa001c62d00a641346e28dc904be01ac0c590b920f2436400190a50f061f0c96782f12216434c2298495219a14fc81b400386b21a4c03d824325ee4334153862f0c82114c00184bf21b9024627f90cc80d7097c1398775249a1c6c852910f25b64334a36806501be125c8694067a58e437201fc05326a500de08090dc806300fc86180311e2200dc9ab90cc80c7011c9a9403f80c600fc869406380c6404401b90cd00ce21e486e406780c640440188f11049a18e4366845501764d447d1403f80c6404401f80311e2200dc866824d220601ac42687b30d66019c83c937521b101ae137827704ea037c7d1849b2595018e01f8063101a434a031c0311e2201ac7d180630552036420d8037219a01cc12682db046a440c43190dd05a6156c55987bf242e14ac19980df04de126c55a80d3083a2ae42b092e680d7018c0188f11006e433412683430f661acc2ad910321b900c604890c30c4200c402e8037219a18d422c841500d6203c03080df054e437465b90d28123017401b90cd049a02442ad878321ba21e4808409180621efc90b918d0a563e8c87280de80d70174126845906ce1acc45b403780d6186c138822d1e2200dc048422d8c3609c4a46863b049a370c6e3884f21a608ec8c688d50f661ee436986b3249a202c06f8783240a439c4bf85c9218625d4116847908de22f427484b484e318ec1268453089e112c78890d3218608ec023809b231a01b43d990110d661bc211dcfa30122114c2258f112186436402084990136033c6b686150b720f5428d919081233e8c30d863b00d609346e18dc712923c4401888b70d6621441b39011054e029c079807520f208ec1388090916f00c445b49498c3618ec12693850d664dec3c19010909f18ec12691bd2022186c427894910ca4dec7d149498db623524a3c00d241d2516055848d2401250617c91c2927f0f64743493d86f21c5224ac43108661254244850b0b3124d6008800d0301235612d88d489ef158c0d384f70e2124a682b818b1e7914de2e5853685e7) (ReplayFast.packedGroup 6 0x1294165c71f0b960b2a252c05313f615941c6c231066f1cf4503429787da3572029c053095e16ac0db82970ac6157c2058411081e236c44f84a5022e22ac28181f9106a20f43d08cc5071a0cdc47c44af80a60a5c2b1855f0816104446988db113e169c08b8503107a1e8425288ab03f2152420b88f3088a22d2252c2970abe236c0298563113e045c0e2846f081610346bd85450a8e05bc8ad927520c5128e49b84d1125d014e02984a30992175464a84a3124e132c49744a380a6229423782970abe102c208840f0b6a41ac88380b5021e236c2d1847f0c56140a029c8a511a616d42ea88cd0c96014c476449b8b6212562ea8052850b102c20882848523174414844778816104420785a908ed11e63d0867a852f17542f8829711f111be23688c6852f1754236829710621cf44e142978e3e1754237829708161044206840f11a6233445288d7099620c40db85cf11e608e440d88291046130423e847f0d4a198c33580b511761b4445a44778cca468223ac1b7125d0a5614a89390b56278a237c5d5082911b63a488f88597104420682ca883318a49d644158b6217a21ffc4d111d90ff6026885e86cf10fc90785f7001a10c21b1c43107890d8603e920c86bf155419ec643067907b61ea879f0182464406281ec86ab10bc216800d26d90d4611c8ea8868717e423343378ba61fe2199c5cf13d90cbe2168e3b0c521cc2180d3730a050bd623e862b0a010bc6007843085d3251c21742cd8e2a000a165c239108214ca162c8350a010af62d985ea85771d144f742a783721044207857d0f5a079a14bc59b0bd10a562d685a912550a46206840f098223b434b88f884ef169413b428d8816095c08791d312563fd449b42858b4a140213fc745140909de2058411081e1c74974884a84e7104420681470a6509c61e3927884af141c2b98508849b24043ac890104771d3c3a38c788473103c20887f4845f15cc2b88530845b19d403442238b661ce2110c5d701d207ca10dc4971c7508661ec8e58842f00a4099813901820d8210ac3d503b908461088215168604745b84215822a04645d2421197422d9c08b8c4a841b068c1ae83828027004c3e0420980261cfa0f6c013111506d6009883282c3004c43940078026001a0adc013041904f600986be8277004c357410180261aaa074c0130d5102fe0098160817b004c34540bb802619ca05bc0130ce1024e009864c8123004c30f408f80261872035c013027901a6009860e8053004c0144067a6161cd2012c57f03e5004e009882480371a9443640139276004c4578217042a2f6400d80130c22004c01288af118a0ba44594065836a094c12c901280c7175c64a40618b6a179a02dc2610575014e26e85ea807f13742f64021a4321662009c013003723dc39e88f08027014c4578013042a0084412805b118a006c1eb83d307b222cc06688bf1146087484c8fa9041202e447184a511a1006e00d8725007e471200dc053115e085c009801b042a026c4a1403f80c2016c01f406187b6016c462882505b64f1c4738bb105fe22cc82788d107ee228c1fe86b480b7209402988af042e004c10a802105f623241e68ff50bfe22e445980cd0806234445183ed0172230411b8fb880a722bc10c821b00a60f341ff833680a723143a488f6807f238c3ac88c480774ccc3c440358dd6195c376402f86c60d7c1d94003a172000c861802f08b2018c7884031896e07ca017c031005e019485c40339ada4a62018c035219a00bc01880530006430c01d8f110066186485c803f0dc642b412f8061097500fe0298b08805f014c01a90cd0006430c01d8f11006600bc8f489611a5213ec90b861921a611d498e8fa301be00fc86c90b921be017c84e8223063a514c3dd907900b612ec018c6350061017e197829880a701ac01d8f11005e485c00190c3006647a44b084690db21b3c36190df00d242b201ac003218600ec7888033005e47a44b084691a5213ec90b863300be42b401a90a504ae436402992b900ce434c36786c321be01a606f90dd0c4601a404a40678066133c92f405f8c66000c861803b1e2200bc8f48d2909f6097c86c933d00a718cc02f886510d649349679477051a14b40c3856a806b42e401d8f1100be000c8618033005e47a44b08619006a437403390d303da11d498e805280cf00d486e8003218600ec7888033005e47a44b084691a5213ec90b80650dc6019c7d1806907524ec434791e72022475483c82cb27160a9c0c582470602413400c800d07fe04ea034c003218609bc148909d04ba0cca033c6e3052a139c1d483090d1e35b497b8375121501962648003218600ec7888033005e47a44b08469242e037c23680691f46437c2b3909d04ba0ccc13783c301a64fac5f9403580763c4402f8003218600cc01791e912c211a46e28dc90c82040444282c5048a404400b800d06a20d5401a92d310321df403290d30dc2019c06f80691f464bac06840679b8a372432b872f21bd019600190c3006611d498e82f100a73e8c06f803f84ba2e5484e40358006430c01d8f110066258423484b121a61b84270402f80763c446e28dc90f7e204401f90ad006a095c12e90b9214a427496d90cd00ca43740178053002e003414b93ee80cb37149359011058601dc3c782bc80c3017402d90a50d2641e201ac03f215a)) (q (ReplayFast.packedGroup 6 0xfb41f781f915ca2aec517837b15a22a2418687451c162cbc3f488531b722a8a1a8cb3106971cf45994337974e004c8ea43018b7e214a164c5d105910a3615d8b330e7a2cc414693c70e8a2cba146cb3315460a34165c74915ed0a36599873d16620aec37e86630e8a2cbc7fa8b130596293c1e080b90cf61e743e5830105190cce08a943686034f5c54442cb96661d14597873d16620aec1188a6d079a0abc1668b1d15760fb4352840505b621b2164c69b01c607a48d188bc85772ccc153c74716590a5622f81e901c61a949e042318bae0fc41e68231097a20c2148c5b109ba4cb2146cd7515750a16314842c850719e480f4273822a46da117c3d904e60a0c11780d484ff030c063802884ef013494940938bb213b42dc81bd03e2467c3d78093074a4aea139c051275e4fdc49f422f92e624fa0f7c5d905920fc48ea8ba7002607ca0efc3f7017a07ba0e5c08f2501035e1ec85bf0d92035402882c1086a189449f403f81ae00fc47240d78e8e23e2012c3f1004a441a029c237069500fe47c80d700a600fc2d382ca81af22942378161115611bc0e585b1220e043c06b8053007e102c20881b904e620d428141cb81ae014c2e581cb045e09dc0ef892b0b6a0a120efc0d700a6172c237803f0816104413f81b9051a2074410883f1072077c2da9407220d077e2378411081a24640ef8d7a851b072c237840b081e11f423f86650cd602d48358937124210f448c427f81ae014c2e5871f039611bc205840f04e611dc40e847d08fe198c33580b520d624dc49083c905fa4d7c88c427788de102c20789e3127241ac0b080b512ae11fc0dc8273103908be02981cb08de1bf433185cb007e102c208840d081e140441a883b107e09cc4118533037211f409f8d7b129d035e029803f0b4a168c2e5846f081a103c06b86b9045e09dc49589e302c20abc146894f131e20d407186a5104e131a13bc46f007e169406b8ff511e508e613087d4845f27cc7fa89da81af0aec02985cb039611bc206840f01ae20d441384c30982036434b875d0522255206bc053007e16942d185cb039611bc206840f01ae21143b684c10d2e0a3450640d780a6103411740538e3e072c237803f00a6102c11c893301ae16d40b091070796254c08782770b4616944ef8a07176227b41488829106e095a13bc05308de05844a981b90b6a441c087803f08161044207830084731c7c0e5846f007e014c206840f036e169c13b8239105227b426184c101b21a5434b86a5140a26541f7941305f647f213bc0530665072e01f81cb0b4a23cc0e5803f0b4e168c2378277124e128c7fa892a84ef11bc1e681cb0b3600fc2d1805308161034883810f04ae20d441f8277045e277a13bcbb1119a0ffc46b41cb8992014c0e589cf13ae09dc2f585d7052a253213bc5b30e7a274a0e5c4c908de00fc0e585eb0b82175c13f89f712b2134426581b9141e279c7fa8277142509fe26481cb0bd6175c2e0827f050a0a9c165c1b7095d0a9e48c8295837212ba142c46f007e102c208840d220e043c2818835107e14c213fc71f08de00fc0298411081e27b44a984d1099606e450289df10963fd441c8285140d072e2da85b104fe16cc14a88d70b92132c4f1871d03950a5602989df099627b213fc1b71256132c23a42738822103c38f85cb0ff100fe01f88f8839710442068350807f00fc02988dc807f11bc13f906b016a072c01f80d7081610442068273139a14c4420873d0e8a207c4ff89fd0dfa23fc33189dd13d6132c24042738e7a0ca414a8957122e1d141f58273141a1dac157889513e62664352873a852b41ac40485ed173e17b437e90e500a6102c20684e1278e1b8c6b691f1241e0fb438a915a84ff00fc4938651123d072e01f846f00a60584498873d1e4208c449c40d780a6172c2e9893302c2254a01fc46f01ae00fc2e58337038a06dc208840d095e14c43b5889503960a544a783eb0e761d144f08d75131e1a944ed41cb81ae1cf40e580d7007e172c208840d1fea09fca25853110921fc43a289fd12aa26b440188a7133d09fe2e58411081a14c442487ad0e8a255448a81c987d607220e5c03f0b96104420689ff12ae0fac29888490e8a1eb450684dd0bda159448b81c983f2127206bc03f066e06dc0298d7b027e0b2c2d6827f01ae08c447940d78b5a0fc46bd840b01ae000c0e581c90aca06744ff89dd1f1a416c24f86fc84ff166c3ae80d90bae1044207928d106213244e98f1b13e500fe19b805313be27ec2d8803f12a61a9c029833713be27ec029846d137a00fc1c68952807f014c13f8745007e281213fc05308da26f42b28913054e16b45038ff504fd0a9e0fc83eb0ba606dc38f8411081e15f415387a1028a1fcc4d3899d08f30fb46af4337836e16ac23c8337096212bc25a8053036e16ac23c84af13f616bc2eb84a50bd112d602989cf0b5606dc38f8411081a103c4a985d30fea27b441484cb0986130406c80e30d2a121c4ca44b180a612bc4c3447980a611b425789bc866f16ac0db805308f212c42eb8d7b106204fc1658336896302e42d581b7095e16ac0db871f00a6102c208840f139e254c2e9881b104627b4265847e88f316ac0db871f00a6104420784a5095e27ec4a985650ba6244c2be81f908f112be38f8411081a103c2e59344894b16ac0db8d7b027e) (ReplayFast.packedGroup 6 0x16762ce8a328b8b0e1c35983848b871c84169c63f25b60b4a2cec7570e8a2dba2b9ca170172287228aca330e9a28d2281c6a716c913fe23b879e899b17f483a44c7828e11f623e87f2877315cc3b9421986020862103c6af0eb2081a1a3c7ff07720f741a344b584021452103c2070c8111f608a8d1a868b0c341a24321899a1e8a16bc14b236509c63f791b284db1a94654420785421424103826d271e08661ec85bf037a1c941f88f231af2086415991d50706406c054931684db09b4100852a84db120c2e282a1040e1d1c13684c705421aec241847d0a12081c1388c47100613fc6368d0b0b3909c62cf84ff0776051c16b821d0d7d09b624185090642176c401856900be4fac33781bd0e4a14ac595814705e62bb4848837504e20bec1369337002e035495090848643120c02f85c50b3e14ac35b8ad9028e0eec548821d0a060b5e2ef85c710b60e3c190420785ae081c7cb42d789060a843a3805f090614242ed814f01a612d440185691a4e348c52b85c30b3e1aac3cb879b0f3220e442d85df05ae2caa25aca570b86167c25a879910b6140c2ef46f1843a3e42377c41d20b108960a582248db70dd49a446d98296051c53046d78c0226121a2c3e106890c7e1c8831e8dab2a6433d8a448da7187c09c46ab8cf61aac0e68803184914d60a585348d9b137c37546c9843a2a42363c6250c52407a35fc75917c91aee3a38759181d120e9c7864109060bec1f791f10a111ade3a38aaa8d670fcc93c4665947202e452d44c78e8e1d645e244b58fe619ec60343ad86ea1992133c2650ab60eb413380010969120e241938f0a121acc0f784c68d67120c3a38e548d631d1c56144838906167c357c7471635120e3a38b1b0e8e140c9c787470a121abc2418a57271e07bc76b85df10b215e68cd864c890702e433d879d0f361e64411883910b628dc2ef85790aee120c33194490b6e2cac08b88768d5f0a8455546ab83a219ec61346a9828a2012353c2c917091a4e33d80b917251a2e26690208cef2d045ae811d16a919d65bb841d170d19ce525867b153d19c6a568a3e829f295c05c8aaa80cb01940a742e1921a42ca139c3bd04e5016e170805a84e30fb4138442187ca1082336c06d10c5199617b8e7e8c5f1e5413283ef05ee0eb41e4862e8843052c8d24023830e008a20fc1f920290ffe210841f07fd197e3a38b6e8cbb2c8455b8699164919563528ab4846708cc027804b01a9148e01685230759194e5618a7501c62c922b3ca790d4a2a12150d38f0c820bf41e4911901420e8432985090d02159c15046538c824e3c88c83a105fa0f2465685088c9b193456146418e8e1902326cb2503d229d2320c755167918ee3aa8b16853b443c33b829c8acf1a043998567232918e63a78747171118ce8e6863d25bd18c61f681ec8a47198c291462f864e0a6a316c57f25c518ae2fd91ce8c4f13b43158627013118ae02380430a4d189e037807327b117667328eda827b34ec1f885d9037e07cc09e80af0a81188617b826507924f84368461f83821da201ac6eb006a1ada12ac2551d85187665e81d684cf0a84313829a8167099c05943bf910e0efa1e7c7590e8e1d5463b40c9879e032230dc42d0c5222c21afc4ed0aa601f496c429f81fe0a7a0b2c1650bb20d7c9594619838234b2045c08b149a28b408a8ace8c2f2ac40f48af28c270f548c84611a3e618540eb460f8cba17fe05784668beb05e40b880288bcf16049b745b986220dca2d4c4291296454a2bed2db10f247422b8c01f09ea449a113c2271121057e0b4815e88ef030423b456188ce182430087128ab7099417c829a8a7f0e8465186128a6717641fb919f03e605bc05e452b8e8e29d21a2c237068902ee05d897c82bf057c01445158eaa29c2284c7470e9e2cfa283c7470e9e2f3a281cb1b099a2c9227fc4cd15e5085610a8b3f0ea62cf210ac7410e962cea059c0c10166160c10a44d780f200a2263cf97040e12f63a38a3689771d1c5a344b7946e1d2c51944b5876207b405b82d0896300640068138895f010c6c044a5a81a1f1c9f544a3833a4bd224ecb9f0bd911fe1fb878488fb1d1c6374477818a00a2085c6f9021613e223ac69b117900c60ae811f006111be067928688db0e545b54465883a11fa21ac4e100c5104613f91e287ff0e341ff440f824a03146a0440d813e38ba205c1811212040c88441ed8e4e488a01fc5b503d9002e01f800a87ff00fc2fa438d807e1d9a1a8c03f0ec10c5630a91f322110c4e1e8828c859716b43f9422785f223aa112c3e1234903b617c826507aa0fdc0df8227062a089405b82d5115a03b407582cb06250d2e05e84648597161409d42a78e12435a02fcb3300be0d44153823105950aeea1f824300f6406a02fc2bb00be0d2c17e8b2f0e8a2cca1a5caa306a229b402f82db16661d145978d7515762c7413080e310fd0556a1b940902a9017e02f82bb95ee1d24599428d8b6a413c8c8804904430fd411080a7234d017e15d828d20d6474c1a58b310dfa00e48f880a100be0fb41f78cc915ca2aec1c68329034a24f4a298a89048a204a1c6c2bb06962cc414680a119922b448f883ed15ca0c341f78abb1666058453683eb03721c7c5178145234a1d143f48b2f1b720c04551428d96661c7c15d828d149e06dc1a885b3046247c40508a6d07b6))) (q (q (ReplayFast.packedGroup 6 0x1ac42df940d27d621ec8ea83010c46514c385941d002e02a435b92f700ce0eec1ed83f10e8e14ac5768a9103720e4a150d38f0542142418e86b707af446417e83a107ad0a863638207097a0a8428483cd08c21b1c13780d3077635d435886af1f2e098405c81b703fa14ac36087150e8e2bb4548830d07c234f423e45db978605140ca42a18bb6142415086c728c2081c1e684bd0d824a7436ac93d00050a862ed82a128c11686587870715bd0a8628483cd0d8e081c18e84bd05425034194945308c232ac00142a18d8e0a8476b87471636295c55585a116490c8676b8747163629d4561832116491b1e28485db1fea5182187c30f15811a2e550821d150d08ae386822b03b1047608a811d16b90e4e1868261043a08dc6e683928a2b0eec10e8514899b0eec26645a18b421a2a2cfcfe3038e417a28ac30d0a290c862cf83208473117c11c44c18af6130232fc30d187918e647d90468c3b17443ec43df8b9646ca1e1c3df078517761e68d8a84030c741004207830e081a1ebc3d7195915c61ea861c838307042b840678e4e019a2bcc39923b1141e1e58ba723aa35d408780b527d611845438ab90cc6513c57144eb94be296452e944f14c112867fa86c7085909e62508e1304f22052250d111094244ca266c26105ba0d2a1f3c3bb043a506a18fc31f04f90f0e1f583e718610d2e186877e82bb02e454b414f829e2c6a086c45f078502fe32e86a50d2e2afa018cdd1006205741a580be80630fdc0ef81f3023e00c42c4810c88eb0c3423a44bb87a60dec6c544b78dc64faa25ac0751aa9120e36a8af0879f0fcc11f85b884770fbc6ed4215a58608f2100c2150ee608ec10086390402381429685db0bba0f3c25b880303fa15a425d8cc927d6028437191488417054c84742018402082c10384eb096908ee11d84bc879f1d1c5a842978ebe020211dc23b078e0a5c2848773042a14b40bf823b079e051c2ed84cc879f11e42838207100614b42ed856902fe3fd483a814b0eaa2ef211dc7590cbe0f3c3ac823b040d085602f82150af218ec28481fd08d2120c2358f968c771dcc2954579842a1dcc2848469090611ac3a382a114ae2aac33d85790f2d08569c782150efa1aba10ac63b0ee208523becff50a1113ae7fa8506847735cc11d430f81c62c8a0ddc4eb061e06ea3bcc6031b291dce3b987778e8e2b6210ccff504311dd618184048ee71dcc681938e8ee71dcc10384bc8ee714243b8c3d317621902345c68b0cf51da60fc82ca8ecf0f9c9f1425584be09523b2d2a50c461b9a3b0d41d0dcd04361cb810c830b004400681848ea738a47ab474f820649d23a5c2d7229e375a099c00d0265118e274933f19c9002e231800a85af172c16b474187d61f121a7c3bb04c20d3a39fc5190c591ce6130887e85a70b4c906447d8eca1fa470542718b9610840a58270852b174c14a43b9822a064c1dc847c8e630fac0a992971bad1aae6228c63046e2fea1dcc3b90f211a4e08e8d9923b650da23ac8df0ee211d22ecc0e30d3637ec3e992aa86e74c9c1b9423387b216fca0a82328ae733949188dfa82cb0594a284515a32e04746c7434f8d4a1fea1a3c34703d10ae62e983e902a6375c1a7889707220ae2029c15319ca1fbc02944a58fba229a23ac3bd1b3511966ee93e711bd0ea6071847484af16fc8d5940b094908261d48a310c42095c2328209146e1aac09ec75d0baa1c946ba85b30279119610485d90a29095e5148257146e082439785d50d5628ac6ba93c70dfa0af407a8341143e034c2b986dd0d4a3de212bc2090e5e46042ea85b520d60abc2f580b5076a132423282568ceb01249e386fd00723a3c37188570141119650c8a2d14560d0450f85d108be4a7c2324257a3a6043c83580b5170a2e1c33a8465104220e412b45d98baa09de27082bc841328a451b873d041208c451a420984ee1cbc34985af146a35d41e693c7146e03d4069857314560d0450f86a51efa08247bc4277946e1cf40b0872f055e1a4c51a8341055e058407a83cb20d64f1c01c88091ada09dc43183b5241e1762349ca290d261cf451b46938e5e28dc51a8d7504621a4c516805f143228ac50f81b907d61c7622f86a50e391cbe51b8745146500d671080348e3b168c38dc71f09d21fdc39d46938b96173c5bf46318d4a038c11c45238b923262232c5a308be132c232446f861a37641568c3c87530ea4518871b0d2502ee17e852304ca0fbc1e482670c6211bc088891d0d5a02ea38dd3c70df31aac51b46bf8c66000a349c62114620ea43498a371aea1aaa359c73d17051a4e5148a370d661a4a09ec13d10611aeea2a82308d27287435586fd0cc6287c1308a1714360f0434946b382c2286451b8a1f0f5628aa355c73d14691a9e9f5880912351a4e16e86928a5316bc294468d8cc645ca32dc39904d20aca310c6211449171e3a485c68caf1c0404846218e9228da2e1c5c3087d17f671d86ec8bbf02448f545c78ea22e22281c4870222377c31043a9946214542ce8a3307524b242d987250a06175c3ae8231027a17a2281c5030b8d0ea651983a90b8f1d145bd43a98e4a16cc1e686fd075200e4311868d0cae196c2e380d30ae61b0c7d045c7a0d605842e3850316c62d345bc890716c1140e281874516a1140e3a285028b8f06f41f78405080635b44c0930f05b1) (ReplayFast.packedGroup 6 0x464c059812502be0bf407c86330d99057e03387368167020419481250e12103c018805f0d8203d4059815f00ce03d453781a92072078c849412581020c048c9803100be139c36080f501ee04920d4c067157a2ce453787ab163d04960338abd162a2cd453784ab163d0206018805f010202462b185d50be1020612680670b7e220404084bc806300c40198d59012200c4626824c812311ac018c033012206a409282af006208d439e874d18ad08d662a874518b106a60d4823484af0c1456b423580622b1a0d4c031046904a634b873080630244019852d00620f2c19483ef23a6049423084030e121c540d4918a806302442da81290062047e08f873d0631047e57f8751167d00c60488031023e00cc395847f174e4f1c08782570e92298c56d834f07762a6212bcaff076e0bb41a78aec806314b408f8715012200cc01880c302ce2e9c8ea93eb12e60dfc12b40c38ea2030a12bd143000645340d383b508b23d0208fc11f0e7a1d4457f4129825215949ee85ed0bd2162429384192561047e0198091023e095c18cc74915f9095e12b8c7882cf059c3a2874918e9059e63c8757195d047e1f985b5037a0f64a058ba728b650349f5811f0c461c2c18c81ed04ca09a432d8029093a49940b3434f861a37cc4534125a3a6047c09283ef06520abc37e8039282e4b243e3885709390bb659f847f14e900c60188434812300cca3082af007b019c01e405b8b7e06f4a0693eb28a6124c02d4033812231340198aad0122313401982ed060b1cf456c42ed85da02440b08c4d00662b5c52f8ad928962b143838acc85db02446268033158e08d63a48ad8812300cc14c806700ca11ac59b406580ce2b4a019c2ed00660244032816108da04a46208749185d00ce11a852d00ca00cc048816302c20f84395831d0e2a0bb423681290e1231b462d8c0d18d63acc1a742ed80ca02440b181610a5a00cc38a83e10b6a175c395831d09f61c2423683052276127c17644cda5ea07cc251c39513010c162da81610bae0c1424fc60d033a4bd40f9839500c613744c0446d8b6a175c884846d23210f860328033012216d40b1872b063a0f548ff91910a5a1c54384918b0352454211ac7510065024603380330e56019418e852d049a3c8c194893d06f21c2415d91290e7a1aaa02dc6f5012100ce033806500662af40b08ac30e922ac2019c06500b6175c2da8033046a095c1ec8ba711fe4f1c4188981094508d6019805b00ca0f840318b9f04690f8602d843500c900ce032805b02c2175c57e8ba723aa2bfc3a2860d00c64fac57d819d173e1a0401981f080b7019c0328b371672016c3a48af880b7019c59c83e90b96502c5938ba7021e2c7c352873b1126225444b88370ed61f448da83df0b4604fc58a901b23263fd406c8aa500b62cd215cc74914e90196032875105720f2c230832900ca14b438a831d0e561c2407a90390e7a194a15cc0650e7a2bfa14cc0670e7a2ce2145c73d1585071639e874d1679030e3a68afa80cb030c0e280648187030c12b806481870a2c061806511fe4f1ca0591d5174e4fac05a810f0cc61d2458d8aab16564f3c2d183e08517019c9d2806484af1d2459f42358eae2cea0e2c7491585030e03287490eae2cf2040c7571669019603281c50102030c5608065038a020406183cb08c208d45df8bcb0d4a197c5da42358796118457587071645083e0338b3681870ca41e58ff508c2030c52e85cb0e3e06e455a8ab715722abc22f85a308c5054e0338abc81872e9c1e5846123aa4fac1808663021e02d418e80c309d6296a06ec1531ffd030e0dc83cb08c214b438a8ba7281a037439281bd23aa4fac14583b307b60c047fa83290b961c7c2d080c30a0e1c740018ae1099a2a12061ca9f0e0e2a5a040c1c500ca0c7412b820f01022b0418e8065038a095c1078081079611845398299061e509457540819ba216f4883811f23c6030c01483290a5a1bf401c944b173e127424f80f5033a06a40d39453087e028404082db046a142415c82cd076a16a455b84d1157d14263a28a70857302fc15c874515d10a6634c86a5194d095e03281c5041e095c1e58b3b15821a642308aeb0cbe2a3a12bd1d30072512c07b80f504ae1d1455f4257823e0494194831d04ae514c3fe80a1048a215c712420f838a01941e58067157a29bc2308ae70e0e2c7a0e2c065038a083c47f8afc841f464c176830501ea298c07b8ab115e602fc81141c580ca2bf4a058a6307d606e42e58af515622bc438e8af280cb019457f8b3f0b7a441c08f8dd123260f2c7fa847d0072512c24e877510ae0f6c05082db164a2aac53a8ac3167a17645764065967e019c57f83cb08c20ca40e2940d00ca1ae43ad889d0f620c746d08067030e083c0014065a7d65034194831d01ea194c07b87c727d647541e58ba708c2503414c83290ffa514c0508245034a06a40328e2517bd140e3648aaa897b019c57c447d80ce2ce21f0c7c9107246d21ebc3d706f64fea113c0cb044e1a1c3684393820e04e2190c26505ee140a150c0e31599081e1c180a084034bec3b441fd9496038c51f4067a71e019c32041db965215cc574406783b6019c31d41db83b63584100850908d607847fa8f9703fa0c820edc77700cf19049c780670a1212f47fa820680cf0a841e5846103b60abc0de831d0a12)) (q (ReplayFast.packedGroup 6 0x158c2f4800b063a12ac2d78155023628cc112870916762ca42d88b17111a2a9c1e48563259211845468559157e2ba411b912484e3046c51984ab04e2036e5298031167a017c11280da84e3055408d8a33001609c45948dd315d2512c1194271967a046c519815504e2000c39e871528962cea138d1810955046e08d823384fa2cea09cc4ed09ea04e20edcdef00bd046e08d815581c22bea08dc11b00be002c0a381db167a0fac0c381e1046637bc0aa81f915d21c540bf8a531012082a119c10f022a2e9c5294155879a12ac1f6840505b62a34005811b00be2cf41f585b32892198c6f781f914a641ac3fe80b502aa2a9a0edc4ab007216cca248623167a0f34392831d165209c408c8ae907da10143858a8d07be1bdc6a7884107661f7c1449437154d046e25585d5023607e40ed411b8956175408d81db94a60af45cf84e08237002c2558233022a36643cd8551151a21c4584400b89562b5459e85d307d6002c0708afb02362ba413e8b3b00721c0c0ed8b2914a60bcc02f82251466045c35442258baa158c41841db8956002c08d8ae901c22bec56a85b3167a0fac2e991ab23a628cc08786a88237038457d847915a9044e1f68311078e1c942d994492122353c91c830281c31d2459e400b95aa0784255800b07f207fc112400b967a12ac57d800b0072036a005cafb0956002c2ea8b3d0e7a2cec2d98831057a158c51981f914a62e7c27340db8e7a2cea005cb3d00be0fac2e98ad503c211e457492610e2a09f459d87031652076c1ef88410ed6211c41b889503761cec0058a3302fe07e45298cc9210d002e2748ad508f22ba459e85d30e3e06e425588e9189a510452983ef0b4e2afc8da84630a021c1c06d80e10d461a7c08d811307fe002a13ec73d167908ce8c08b28844b49546268a32843316cc40041ef8eae4fa20f3cddb040d07262a685610b31066e71d829e8307045c1954173983a072460b41618ba60fac0ca81e6821304240a9415b87821f3414041598b5a0efa07bc79d0f361f2c3f0831e811b023407b412589ba1bb2073d23f1ae2332c0c58d868047008c33b408d81ce165c0de858705860b1c17b82fb024a353c04686630cce475c75884a90dfe518c4654125824a36ec3618a8c824b06f40df8b5f0e8a2a42073c0e701ee042617d803c81ef0fbc1cd840481cf039c07b858f0b0e17a42b186d481cf05640df83b501ee0de42c7858701ce475c2f4800d0ac61594976843312f23ad2073cd010356039a07bc39b260903a61e58ff501d202f419486a7277e0e0a074cba71fea0f2c2df8735058203a48f5866f04661c9401281bd28b64754747933703060e0c42b83ed076247c4371812481d30de403340bd879616fc39a91d3209e01247478da710ae00c42f485d500bd019e14c820f00ca2e9c8ea810f016a019c0a98d750956106405e847f01220e0c3ca40bd897a0bac3bd941e80cf106414c820f23aa02d45d3810f0b7e12f4032830d004a127402e847f0122032c42983fd094612ac23e8145068a174c3f6876d0752103a02ec3bb04c20b7410e8de504f900960b0802503de0172012c16100be00c41fe8067004a017c0b080bd097a054c20786a51bae1d2c44a849f0fd61e2c1128064817b058423e406780ce2f5a053c7151e81019e17d802500be00c40b083fd097a103c23e84ab0d2e1d2c654849f061a1e2c032402582c2017c01880250432017623e873d041d00961f883cb00ce464c3ba805d20360fc40f9857f23c2029c0128049017a042415f8bd680cf017480d83f103e615fc8f080a7004a012402f8031079608244c0885d00ce02f4132810880cf058427180f700ce12ac251840f099e43447ad818d2115017602f803107e20f2c0de817300ba33f42bf858d23c2441c02480e901520ecc1a9840280bb017c018816d02e610441048161066e056c02e8d4108ee4b2c2b482e106ea14243848f63031e41a202ec17302b60cdc02f803102da05841e5801303ba1614236805d095e141c080405d86ea0d640cd856924421c24892933122263d8c8b18fed22f60174127848e895f15a4384914a88db05cc0b6841102c2138c293801302e6056c19b805f00620fc40b083cb0ad2101423c8f230dc637ac257870906b238ac8898fed230e09ec236452787e244640b9816d0822058427145098ad20a9a084c3f1079606f42848cfd03e6042400383b30b0a441a284c3f1079615fc2c6861f220d141e056891089f7189437644eb891615021b5c31121220fb41ba870f06d6090418142f58b460bd2273c5d52785019e0338c2a8413019c10444c180ce238225ec06715cd12ae0338b348947019c58a449f80ce2c9a24ec06714dd11fe0338aa488db019c5ed443580ce294220cc0671515103e0338b1e87fb019c51843e180ce324a1dbc067160d0946128911e875f291c1d78a4882cf1cf457e40c38186059a1d7c4cb14950dfe0679324869f41cc22090c485ab172439d8895112e1dac3b684c10a6102de05b83af05a90b962eb91a70aea06d20e6c1f9039901a6393872900d10b8e17282e315f50c663398b0e860b16d444142a58cfe054431683fd05490bb6018805f28a2128ca2141258166049211ac5b500624f3402f415f81560342092c067076a22645f740f989321852059c75308b639e2048c081259200c402f80910102) (ReplayFast.packedGroup 6 0x5620f7c3b701420dec137801b07e21b0411882910bae3c843848b9d0bda0cdc06980fd0ec23ed2019c37915ba0edc00d8a4700662fac6e98475076a1b045f640338b5e159479091810dd22ebc6c68bec803700cc1e5826308c207bc5bb942d006607bc5bb801b1fea1d145b941ef858e509c5868033076e474c0878025076a0fac0ed8b0d076e006c2de85d5092a07bc3a28c96858f00cc0128a6484c7006c01983b7004a0ed416685d503de098c9ff8bc884c7006c01983b7004a0ed416685d503de10542af856315ba474c08783e304c6326c5bb8c8d0b4a051435481930aee33443c9426395ba0f8c00d8033076e00941da82cd0baa07bc20a856323a6043c2e986a9285907be5cf82bc806731a400d81ef18ca23fc416401b80360ed40129026803731a457783cb05ae504c55983b705ae0f2ca0982630066006c58640338b6a12dc35385ed280a017c019856a8037009416b826305fa299416d8b03003648ea131c02514ca0c041e583b7080a0fb456e85b5161a098c16391810599098e131873d1901098e131845f0e0e1a9430e941100bd0c0616b83cb28262aca16bd43116110b261f682cc858f50341ec840501420fb46648da100050afe3a293e485770a341be8f04856f1a0c0924299860e00fc184428197862b72130cc05278e2b52005d3d304c20edc06d81e1076a2a6c96493c71566002c1648b0284c71cf46424261876e036c3a48745105a30249e38c6481b70edc39e8b0b0e9211a40f083b504c21e9406d820915de512c11282cc81b707841da840701b509861db846903c20ed43cc867b148e1cf4130826323a600e428e918127920b34353890284c71d24577426187c20fac0f083b50e92319c8e98329021e08246f7824fa302323a11bcc491b3231f2108c10f23a608420e7c43f0c0618040e742338cca299a101cf811d7606347bf41cfa41e005c00c860683770a0410441a98b1617a20a9c45f0c3904f62eb81bf0b661c946bd8231119e1bf409e85eb058e122c119412783fe081451c406788624574217406580ce00f202ec03d01220174093837b28820e7c2b8405d807a4ff4048403d85320174a30806508f200f2032d46108fa1d1421b80e0807b518421a847d0e8a038439e820f079a10640328ff5094600f423f80d3173202e4378403d807a053614c805c807b00f410183ed029a0de40d4403da8c20a640dd803d06ea01760fb805c807b083c0dd83f1086a019401e86b91fea017425183790b5610641fe811502a609848f8847f05b60d1410e80f682a704547fa84a30b560ef40e7879b0fc2054c24f8869286e11fa0a9c1151fea128c2d583bd039e1e6c3f087970f9e0d2461f8325124a017c1c8838f1aea093c12c8cf5056e054a0fbc74508f906ee1f881a985323674107415b878e1b6a0a4c563035902965d593cc80bb083c02e80e107fa51841eb8ff507fa11fc05284bb08d60dec0698345097a054c20c82371f722e8c7eb40a588fe3fd425184bd00ca019c1dd8435068a106410e8515093e16dca24866328361f8c3e593d71aea054a02ed461041e06a40c380e11fea01740ad8803093e130425e84a3093a168c01283f1086a11f408b83e5057611fc06980b90782105c3cb879d0ede223c41f882305ae017c20791230376117c2e78925027e05240a1873b03ee1a84352869d01b2054c08485dd08320afc80f8663090a0ffc13180a4857f0cc412f8f848577200c17e873301420cc415f415b81c206a402e8ff5097a128c0338065086a0c3408a83bd0b56360c7a7405d9fea0f340c3941304c2056c25e815308fe019c0328345086a0c3408a805d08310986180843d0299056e40183cd28263fd425e84a302a6127424f802507e210f42d1843501a6376c201847f022e02e416d82bb083209840ad82370cc63e0c198901e8353061c07081e128c2083c1e681a9029a504c180940d00ce21ec5d38cc9002e2ffc99882431c5e10620d4cd7503c206a21d8c0af0a1d07a60f48115206505b61fa891103e605b429f43a98dae119a1b9d20b24190d8e1b1818d031641121b1d071031e40f21a9c18d1dd50bbe09b850f231109ae2fd82ee80d301a4135434b8c96511a0e9c3f306e503de1dd80f703a50d1625180b908690cde137899086571c94061431186220d8a18fcab1040a28fa18dcaf5040a2932188c3c500a2407208ccad5022a0462181ca550e7a295a179c0e10eae1d1457f42eba0c6063c7aa42c78bc61502162d0190bd10b062af870506364f6215fc49f1fea128c1db856f09421bba116c68504590ac61c380968547146c3a7429f872a0a8a04ec5a908520272144d0771e1e062c824428191f618e4786818b20e9088e314822284fb038c9e0876684ef160c984402f805e5082138c5230589092e08a81f9196508ce2eb827682332b5408c8ba881c3038459e84ab001629c413e8b3b0a5a08c43a48afa81c3017c255827d167616cc392800b14e2175c0df80e115f635eca2482bd106213ac270415582aa12ac13e8b3b0b66002c1258a7082ab12ac0058a7104fa2cec2af823102a9036e8c0805e801712ac08d8a3301b608cc140805f023628cc0aa800b28962ba41388aa7151a12941f3427182aa2cf438f811b1466512c574828100be002c1de827125922a3455f8dd908de0d2c158865e8503046c51984ab0baa)))) (q (q (q (ReplayFast.packedGroup 6 0x2fc070421f8baa0b1208dca850d2e2a4205ec187017a08441e594130e8a046a05ec05f0422009419f817f01ba051c2da87150e8a1cf4070830f211e421c44088ff1992202405e40dd804a0cfc0bf805f0422051c06e821f004a038415780f50e2a3ffa10fcdfb0f4e1dac3d4876d0b9a41ac05a91d30446087c35e86cb0d72043c05f92c915562a44a0f8ad9026215cc5954223964a1344005421f964a13142bd853481bb1d1402f8025067e05fc38a80dd01c20abc07a4211946e1d1451b8211041200942da8a1901c20abc24a8a1f14561c1c02f4211946e1d1410f82111709087e0708a2304120094157834123260f2c1f6840505b6287451b8739143d08461048b811fea1aca107ca7f0e922a42093c12714c607e452240bf817e197434d8ac28377011c0e641b383660b8410441ad835a06ea101c64b001505b61c3816d070907de1f6838283df24a484240b38166002a0e8c4d3001507369148223086106de2d9803c805b4fac01641af843e002a0c9c439001505661f18145049503368cf81f31246033400988ee82ab14bc01e414d8bae00f2066c889126a033209fc2910079044e39e8a8e80671d7401940fb87ee03a68d3803c81130224005409d813a002a041ce9d001501ae20e800a807b5184019c14d07da00cc1ba803d07a2100a019c03328c1019605784d6806707dc070803d055e019401e81f701c211f439e820f0b7e214c1f680e91b39002e634800b15dd00b68f6813680370f1c1f885d719461d746bd941308f210ea005c3b700160ed409e942880170edc005813d00360a440ac401b876e002c09e8b0b0066002c016801b148e07444c8843d0e9a0552019c06b005a006c523813f076e002c6bd85d7006608240c9841480d70edc005813d005a00cc00d8a4716ea322c20b8c1b087a0d2c64b400b8106002c7fa82d68017299400583b701f6020c08980390dfa01ac016801b148e1f1c11b86b90b5619ec3f982608227020c1db844504de03ec035802d0036291c08982370b561fcc629874504c1044e041844514ca002e586800b1601020e07d802d0036291c04182cb1615020e564806b80d629940198083144e2c341f585d3076e00e438086fd005a006c52381af022e105c0e687410d522b740898ff5088a08b41b58c1682270edc00d8991278e4b24089874517e106be1db802d0036291c0db8c7d0cf630549e381ae836f3fd40d7c7451911020e0358a650066289c00d8a47005a020c09fc5491609020e01680330036291c5ba8c8b198a045c20b838b0712306c0418add0d5217446424083875a30dc84882db05fa325c6768c8480d711e403582cc805b0edc09f802d027a2992016c13f0f3620e43cb919b0066006c523802d1006020c5bb8c8d022e169c2828577246a06ba041c13f005a1e5c8cd80330e8a11e456e8bc304123fd45b9402d876e04fc016879b0aa200cc00d8c530e8a2b547fa8c490016084409b8082835f11e456e413f961a04fc07d802d0f2e466c39e8c51178e11e4140413f876e175c09f85eb0bda16bc0d7413f876e00b409f81af23022c3416684790e7a31420d7c3b71af600cc0c9c56b0a8e000a0b9ce21231504fe1db85d7082a04fc21e84e0827f006c4c8826281f700cc513402d805a0b5a06dc74501c101ae8c083b6805b0edc03591810066017c513801b148e045401685ad077a1e6c3f08551076e131c19288f5032e04fc6bd825d175d01ae1db831d0066006c09b8211005a1cac058402d876e0c74019801b005a084409b806b01631c24825406b863a00cc00d8137076e084437e8039079a4f1c7fa85b30cde514c035899101a63e32041c3b700663fd410493c7010500b607d83ed076e006c52383bd0f361f842a88797233600cc2d781af0e4a1bf41e693c71fea198c3378209022a0c8c192830b0d76064c06d85d50a2e13b4371802d07661664058846681b7006c5238b0d01b608740b98bb681b72f545f380db175d064e0198ff504120edc9e380390a3a020e0c98197027e020c0198ff50412006c4c880d3040506be1db801b148e1e6c2a88797233600cc5ba8115035e33546bd41af99362f1c0198b75076e101c12740fb95ba0edc3cd87e10f2e1f9c019801b148e374c139820916e21374148922d1696229c02f4033876e00cc8c082250ac61b041da80fb035e0dec85b8d31000506be01986c1076a06dc1db40fb87da0de4230816b035e0e5c0d8909f06d100ce01980fb2896056658682bf26b103ee07d8add00660edc00d8a47059a0ed41188f2100be11d415f8c8881f707bc01983b707e208c4a208c4f0e9a3142019c03301f62b241bd80a105fa2a6a07dc033076e0c7407d83b502b206de8c082250ac60a9a0acc03301f60ed454d82c9223103ee1db801b148e1b0421e81631e42305c56e8475182900ce1db801b148e06dc137803305f6056418e82c7076a1b04118829102c635ec790805f066e034c56e813f0e1211d469b80fb18650b1e540815904de0edc00d8a470d260b1c4c88b0509ba50f2163c159043a0edc163831d04de1b546ea4159876e05641da81ef058f09bc00d85d50ac614bc19b826381a63e7a0f7c3b5159211e4166415987e25104564403381420dec56483b701420de456e801b148e0f041868033043a07bc1da8dd3059a17548c082250ac614bc6458c7d0cd6) (ReplayFast.packedGroup 6 0x1b6036806f0332218c884406d8bae4bd40f9806d072a31ca043c03d010e4f1c012811e810f0f54146844d004a464c0408209010e1e7c2da91910bae112401f8307070a113e0448f2c889b00941074087804a00fc1fd8087278e047a225c02507091126336819903e111162d88fae88773b8c82a82d720a510a621490bc887344fc8a282d71e7510d62d7803c88573c0c77981891dc110a678582d72189108684490cf031a3d62180cf07060242ea20fc0370a420d4e2fb8353002e483220ec31d1e0d10661728ee4882f106418e8416883344fc1948f3a882f0b1479b43b983f2051c2e683b8882b09ac8c54411a2da0c2c7af403b8baa4ccc01d8668881f3d54194915a880f3d7c1ffc32922c10ff61858f0a86a717e4215846685130a241a9818f03123bea1a9c35320810ed61da8f0a87cf061c045438b807a158c0b58377071606c21f0c57f0b020f820b9c17324190f9685882cb215d0f8e2da803c87c34a3c2a943df8326130a1ebd13f05964512193c1bb01410bde104872f1fea1be2084c1bb26260422088c26507e6426c369408d85ee0fbc13283c9090e04440468ddf23860a6c19393de83bf0b7410e800481db03b40ef853312110f162e385ee877b0ef41dfc32920510ef69d685f7241a0c2c81643bb8062017a17ec0ab05f90ed619490bc86e30dc41da42198cae08621dbc30b20110ed678382cb1e110e46937809c80cb16bc27693d900ca16621b8c30b065242ea1b5c30b1f350bf62468466800b001487a4223844629a217dc4dd007903ce07a80f300ea35ea002c2fb05fa0014162836a85fb0dc487782fd092e43dc01e84dd0d9e03821b8c2fb06520daa17ec2fb05fa0dae78981ab21d90bf619490ef0f6a43e217dc36b1e260c2c87882fd06d60bec5ec8f131436063484b42fb86d63c4c18582fa86d70dac87792d521f10dae16590f106e243ea17ec44120f50bee96d90f085230034219418383062b0211cc2c1151d06ee0dd820385822a420ddc73d05f606ec1608a7883770a442e983eb03c2080c17e82fb05b606ec5918b191552092c11c41bb85f60a440f080f5040600f41e686fd0dbe1b8c0dd82c1150906ee07186a5205e0c74162902b03763b72148c20305fa0bec16d873d05220d2c1f4803d0eba04f406c8b2316322aa42e782398d4a0c9411c4291807a2b0409e8a5c840700f417e82fb05b63fd4148873d04062aa21a7c73d15810b8e39e8b2285ab1cf4555420395822c8c1258738834b29cc39e8a7483072ae451f8ab503062a4a058c08b0161059e31f8ed4814b069408f803d02ce02941018a250aca23641794203814a080c522803d0baa017c2eb8a630b82051c0fc83b910062b1a052c167007a162c05a82f309ba029457a811f0cfe054472485ec814b0bcc0b3803d0baa017c57f80a5144a00c4522873d08ca2bf46b98ac682cf0b540b382f285ab0bcc5788203148a16ac01e85d500be2bfc579845f0bae298c38f81b90b820b5457a84e90fea21040c9853085ab047c01e8203148a16ac16a8a250aca175402f8af3278e2a6405c81931fc6153c7f742d5807a175c5318aff07d6175402f841f158e082e401811e84072bfc39e91d515f9059e578803d0baa017c57985d714c6080c57a81670bc215945128193064a051c1a781f9148a202408f4203807a175402f80a5144a047c01893c701a5059e01e85d500be2bfc2eb8a6307d62bcc2bf8167006228940a3834909921e2c0c98ac70a6e0b5439e88490d2a1a9457e87f115621a9c21082a702220fcc56d4167807a2bfc06993c702cd069657a803d0baa017c2748aff0e3e175c53181b915e617040528a25006229140c985a70e7a14c457e8841106e1fd446f845f158e2bc46b982f2814b00f42ea805f15fe13a42eb8a6307d61c7c0dc8af30b82051c3e281f90e8a46cc52280e1108221243b587ad112a196439d811f097223fc3fa85a315e102561e4846080af06ac0cf803d014a015c1c8803d033e35ec1bc81ab127a080c1608bf705c6080c160820b17c5015e1c8837b034a00f48e9819f1af60de40d585ed237e13741bf838f25ce0ed42f4893d0b12015c98183b707ae35d437e892d0dc619e404a8397058238941b58b8e876f1c248c543b5872200f40d5837b0b6616bc384918b0356067c1c8803d071e24f21d6c193218d0e5e86382cb217d0e46160820e871f4f341c5c5810bce44dc33443898e7a29ca1bac2250e1108c61188a6a86d7167c16590db1fb507ee0fd8a7e86970b0452c4057808e10bc2d78056869317b401e40a58baa0d2489b80a4869306ac0cf8345807a0d062f393cc8353160c0d4433f84060382171c2c104062eca043ca7f05c62ac2005c08700150cde327800a8653116400543258996002a191c45700150c7622a800a810b0214005430b88a6002a180c45100150b96227800a85af113400542cb8896002a163c44900150b1622d800a85831944005427387d209ca137c5cd04dd098e2e8826284fb174413e40ef83f203ba15fc12f05c90a9e132865a84c30be413042a38baa0b020cdc615033506760ce82a2821715340854219843200f2140cff50ce909ce2e4871c84df06e423142678b961c6a131c3e90c6109861f98266849f068427b4133803204ca125c30f14e508de2e88158846329340fd8af484472bcc0fd8a4a817f)) (q (ReplayFast.packedGroup 6 0x54e5418a85152229e42b3815282bb00f49e3906b09ba001410481e102ba06040b08ad914ae2cfc100864c82c305740c0803d09ba0014104906b278e058404484c922320fb42ed8190832f1cf4187419195c20a545574181879207841f783210dba25020b0c3c914922c6c08d8acb0322362c1308ade82bb00f426e8005041202240dd93c720d6024e848815d01122c9452b809315d9057639e85db15d5045601e80b520d613740028209037613240a781c3011204540c0909102ba05140b081f9047628f4525867108be0b741314181837602d401e84dd20d6053c0cb83ed23e206020cbc0050376081a0aec15d1485045601e84dd000a08240e18089016a41ac52481f903aa25a408a81cb0f26065a0eac03d09ba001410480b520d629240fc81c30112053c0dd90910bb62b7a0e5c7df153a02d483583331491070e01e84dd150600f405a906b032b070c53b41818e7a0652002c03d046a13740028181058225420e1c0b91475065658c8a5501722aa20c0c005016a06ec01e80a100ae0de41bd81e1278e44641e492c9074203d414d81570302070c7564181807a4b240f093c70301001601e81e1000a4f1c9648195030306043294195837600f4050837b000a078496480f509ba44641d083c9053a4f1c02b8379032a0efc76d41958ac6159438a8709207100160dd803d0142015c1bd823509ba078407e80d30ec206540da8ead000a3b1412d8ec0800b097c12e8004836b06ec05083791aea089407a87151ef9065601e81bb046a03f426e80d3032a028402b837b06f23b3c7688715044a1d920cac1bb007a028411a84dd01a60dec07e8761032a06d47d08f91055a096453c8d751d5906d60f181e5037600f4050823509ba034c1bd80fd032a0de41fc84c90d721b9c331832904be21545418a7d14f612041868cb5103906567ca81e31f1e068c7e441818e7a092a0b7c5b30bbd05b62e680e308be0f7a096c61725f6120a090cda91561046e5878acb156a07a458c40ed89d209c2075c1270411036e0a2827c819b3ce41658450817f022477f825b1e05024e2e881f9028a065491a409184ca15f4167408f989a0242043c1bb186901b62d7851b0a16146419c4063807a01b4626820916362c9403191d302622cac2d1845f004a29d42da847915da05140439405099209f427082af1585021e02f817f0e2a368c137406d80da0abc06d406d88f2018c0438025011e00f462682090b6a1cf458c8a7315d602f40a29405099201b2047cb250e7a2c8c043ccc9014201d60dd80da80c701d405f81bb01423324040806305c62c92031c03d0376028466491d30262021c59580631521021e352834e81032c3c32a8b1a80eb0abc07082c1023501b622f827d05162b02025c03d189a082402581ff058229fa031c03d060a3134104809f0d1202240358f3706623d2a025c34b002700f4031801309ba2e7c01280c280270094009803d010216d41764013807a012c182812106260f44827806d00ea023c0438093007e11dc00992f5287e429c78290a104a62a442b386bf2169004e01f806d002601ec853900521420aa453c82531e09024e043808f00ea012c182812d07a2413c01281b5214d021e047807500960c14096831307a2413c2da8025037a021c0da80cd13020344484912d234e02ac1d28540811f012c189844a80eb012c182812d02420c4c1e8904f0bae009403a80ed05fe0304047816d00960f44827830502420094096831300ea03b417f808705b601b40c04075804a0a62025c16f01d601d4012803d0b6a01b4049800f018a516c02582b303ea0e1c01290a705fe0b0c8718eac812700f403685b502de03ac03a802504420df40c08d6d019a1c6420581f501264a6c8c84181889a4ab414790a682df03ac0128181007a097c53f816f036a00fc53c82e701c22a449e38743151d06d64b58719114105be012818128b605ba0c0c075004a00f4036818107aa0aea0c0c03d00da16d40758075004a35b44b588a107ee0a9c6e782db06e60dc20b7c209025f022474940eb807a442482783950f3e033408182bf00da01d430680c788820dc2047c5b5074a0e740da919080eb00f4012808700ea25ac39182db0b6a0a9c1fb85d700da0334450837313020e7407581bd0bd2023c02f94550a8248041d4408f841204bc0e5808f1b9e0e1c21d818f018d04be296856a818f3ce40c983fb15e501d603a8087007a03342da85d7004a07d445087af051a464415982ff1ada3a3c1be81811b56157c8964075810e00f4066806d0b6a08240128075130204bc0ea8dcf018e0e1c79b818f20a503362da85d70999031e097803d00da021c012841b0612031c11580cd28aa0df49999421089e0b0c45040cd921247d41fa8359234e113c16182fe818f16d42eb80c704fe1234110810302de104c0664309804a0e1c20b422b804a08ac22b830910123a4a184c60d007908ae01e80870b6a08ac0128387081904be01e806d0b6a021c11585d7004a413c88487af072a040c18382bf0bd20ec4097844905fe0c2416184dd0882114c22a8457950e01ac54144558412022416584731e2d114e1c384519e6e0c2c89e4449804a00f48ea806d0891113e895830b1e5911261c383c5089e3a4a1d8d04f073a0e542eb85b50f5e44240df81b5076221f215fd2210a260afa183c0630079) (ReplayFast.packedGroup 6 0x60637e803c82df4f1c01e416da09e00f20b5d06b0079058e0b1803c82c34bd401e415da21200f20acd22d0079055e0fa803c8253175401e41238bc200f208dc55f007904462b2803c8213158c01e41058bd600f2081c5e90079035e2f2803c8197178c01e40c58b6200f2060d13106523cca05fc0bf06520c747ae40bf9e9a0b148af408f85ca0c2c7ae407f8172291203dd0d5031e3d7a034c3a50056101401fc1bb067d00ae392811e804f16642878392800f00ac01e4001807a16d41ea9191007a000403483d504ca001c1f9861f09fd001e01e808f25920e1c01f802700d24a8400392f7007a1914047919301ae0822000c03d011e4b241c3803f004e01a495083d518e6001c0de83ab074a3614000836d0182032c06292f704122db405f4069807a023c9648007047e0df401381090236047a013c03d07aa16d48c8803d000e023c013800d00fe01ec25881390abe19a2013c03d004e13fa000c26511520ecc0008110804f00f400392c9011e0f540de8011003213d40828123020601a401341118ab6030a034c03d0baa1914323855c804f099497b83f303da0444034832b0cfa0be401340d781ae017a003d2c9023e001c01e808f013d046e01e808f0c15042638a914c81af1b648434007807a023c00392c90702089c9e380d709c2105a06bc03d07aa035c2f981cc800f0424a2d803d0212023c08d92c9070e1ff4003411b974e042601e83d50b6a04248c840bb817601d2084c03d021203143cf4109807a023c9648387000e0be496480c2800f00f41ea85b503ba03040de826507e607b404782d1059e001c1b7836907560c5c088821700f20a8c9dd40bf9b3e370205dc1d101c1017608480bf0176460426f84e502a2017412640bb82d602ec01e8563046a4f341a0814903620f841c5870f1bfa483205dc16b017600f2084d3f30079017602e83790212028205fc03d230202fa077d1eb02de08b427040bf817e0ddc1ba40bf817e158c98640bf8ac605ac1c74075963601d4565811b15e2018c524815914ce00f439e87451632038440193c703762c4454e909107822b7c077820906f60c9a03ac07502362bc203ac0bf041204a40ac8a6716361cb403a412982b2299c01e80bf041207e452485b5163604a43a29405002a0382094c15914ce00f405f820903f2292458d80bd00eb2b7c39e83ed00ea2c6205fc15914ce00f405f8b110aca2c6c0ab805f0e7a2c64a2585ed15be00541868b0f025203820abc03d163608940ab40bf82ba2b7ca258379017e2c620aec15d16321cf458d415d807a089411a805f08ea29220accb1b02362bc401e813d02af1cf458c411b8e922c6a08ac1bb11fa35ea086c2250079036602980d91531014e018805f05aa2aa4555805300eb0f3403a840481b7460401e405395560fc452d803d0baa1cf43a28aa901c2005415e403181b22a640188a9501b62a845558479021a2a5c1f783f11526296c0298a76821b00c454a80751bb503760dd840481b7036454c8031152a200c06e403181b628740188a3d007a0b54554944b027a2a5c5558a5b08ea1d1455080e10aca00142f640db81b6037616a8aa881b700f401c813d1556296c06d8745147a038447f906b23a60054a2d83271d1e215c2f640db807a0ee439e8a5b027a2aa206cc749155502fe19381c48177158c1c74093897e0b2c7ef408181761e5200ac03d09ba001410481e10126020400a906b055e018c32980bf017a17548c0805b032d02fe57080e3155d0056049808101b200f426e8005041200540fc80db03764b5c51f92c9282603f42bc4093807a13740028209002a07e406d81bb09920fb488c840523e20f2c52a8a491496043451e4081807a13740028209002a07e4264808114ae29245258a430ba60fac22f814503d61ea43b684c50d4a28fc6ba83028103020400a803d09ba001410481bb03c213241e5906b23a60abc031840500920a0407a83db0126460438484b125363ff4431818d1dbd024e104805f0b9a051c0f580dd0f522b8456f8aaf0eda05b2040c03d09ba001410481e101020abc2f880f50baa017c0bf8976810300f426e8005041200540fc81a90812036c0dd84c914ae29245258a430ba60fac22f814503d61ea43b684c3098a064c352805f147e17548c092c9282608ec04580d3073a0bbc7c44015802a00f426e809301a6036c002820903761324040823b013e054c0448ebe8103036c00a803d012603f426e80d3037600140f08081080a47c41cc80bf23b20b4463892db06d63afa05fc1e101ea04547b6408181b6005401e809301fa13740698fa103763e54002820903c213241f783ed01ea02047b68653055a06443968aac8127005401e84dd000a08240dd85b50796474c03182b3080a043c6d583db2302076a00ac03d09ba001410481bb09920f2404f8093055e018c202815307da02fc0ab801481274b2401e84dd000a4f1c10484c90126046c21b8158812700f426e8005041213240a98089278e06ec0494115832e194a06dc03d016a41ac26e8005041206ec2648115079205840ae81f9080a295c5248a4b147e0fb422f86a501b6290a0aec161007a1374264815d02a505861e481e11b16250436e808c82b305645928ad914ae2cfc11b8aec8237046c52441598ba606440b0829514962b340ac8b2282c328fc56081591559))) (q (q (ReplayFast.packedGroup 6 0x1e2c1c38f410ebe03320afc2030222057c11c8039079a1c0c3a280e1064e07dc06e415f8e7a080a092c08914b207fc0fc8a7f1476071428e80390225006e101801b011201bc09e8112814f1d24579401b829a00c4088809f0236006c09281f307ea0e1405341258236049438a844706ba0332092c441038d006e19f81c30222046c193801b0882083406440f3858a0ed2072c0310222027c001875f06e101be044820e80db10d40de92810c261664026815e8063039408d851900da00e402f851b038a044417b809f086a04140a6833f037600c41318367003a06940a380f3011201bc1b140f39dde3bdc0fc83ae806301b408d81110a32146c0728435020a053419f8327037600e402f82f7013e0494375820121ca49bc37f803101e6022475640f3843603cc0a8cf0b025f0b9478440f3831203cc3de80c881e710ac77882751d790396072811b0a3201b428d8111013e443c0a880f3078e037427040f38222027c036811b0a3200e428d81c5221e054411e81230a1610d409784e10376005488c80dd07320e6c13b811904f6070c01983590c1e02bc62e80f284f708cc07e86e6847b0c9c20183c90d1e199c004415185ee0fb41f8833b070605fc04b412f87060c9c270406d80da047c091850b0a3210d436282370e6a51ec1cd800f281e09da036c51900da047c0a882f281ab0bfc092406d822201b4105838680db0cfc088809f00da443c104811b0a36146406a8237025e044404f8e2f1d25035687280d5023d06563a88a8e825f47d409781879e760b9479c40d58412027c0b780d5030e022479f418794f628ec03a81950b75002e00583d681470c0416383231e1102161c3843880170c74172913c8013002400580851ea60b947ac4085858a0c2c8b44009801600240428411047a028c072827d0411028e14880cb024600240c3818f04f64ecc28d84990912028c13b429186164322144c2fb04fb032c0918109022210b421785fb0bf2003c008846709f209da13dc30b20c1097e17d8109022203e414c41f5886a040a042c00b0822002c11e8085067d062e0c992e4820f119c13b40a380a2041c43e8e8a810b0bec3da8f668017002c20d825f080d01ee00a811e80cf0d9c09482bf00ce003c006920d0c0a17dc216851103e9002e0058f491ebe0aec14885191ecd002e162827b0566002c03d8367001209f4148851b20ca062c220908880f70acc16280090a8a01ec13e842080f74ecc144400b84f60acc042800b058a45e405181291d22002415e807b057f107c8f942bd858a45e4072c2fb067d028e8fa91210c6a40dc1b3872124de423424c9031230a3fa415a80a301c901ee03d906685670acc9dc80de85670b1415991791d22002409482bd086a13b42cc848906a610c4007800d0c090af61aa8e9100120314244931101bd0ace16282b30577150c06f42b380120acc13e82910a3245fa148d20f052210fa15bc1090222063490782918bee0a42159c20902220424174427d8196048c24482ad04ee14e400cd20f087e00645e9427b87fe097e3af80de847b08f47a4830b22ad08f619482cb1ea5086e20c8ee681934cbc12d808f0192071e20782cb06163d32047c08f1eaa0b148b540c98006032428c851b05d60c2c7b5411984be51ea064c0030436037c0648f55031e1b3c070906305f64eca064c21b01be03fc07c8003061633ec67c8ed11e3e1b3c13d823d00a23bb40ae8189038e3bf451e80c90c360f9a064c0510246032c24482fb0b32150408c827d074e032211ec30b10be3daa10ac30b05ca3b9a109c08f22ed050e6db93ba82830e1c2dc838481cb03940a0814304290396109838d06a21f0c3c3823d028a0392156c4350246142c13b4091a5b60242154c2cb20110a9e86090bb097e401a151c37107f606ba14dcedb055a3d8214cc42d085e17ec2fc801109f20a2a146c129086a13b413b428b8246032c007800d08ce100413b42819e1a0ca485f427d8b261644286856c84ef1664034c39d00d109c65df873d178109be33f873f02a1098e27d843084c313c42b5425f801e503a0e0c1c1001e21f212ec1bf02c207cc03c872107ee109c212425b9eca0c2c8b74259808a451a129c01d035901ce51d925100e50946786830b218d093e1928074844f04a421a8626824f049c5dc407383f62eb2037c19315090116165914080830104084812900de01cc11380438b02040a020c0570212026c02080450086017482b910102ba451c99990b31faa0944923422588f601d20fec1fd147103be276822480770424196837700ae07942c0803b1c5500f6077803c822b045401e41b5836a00f2126c445007908fe8f7803c846f4c1c01e4149829200f201dc03b007901b6036803c846b08d401e422d871e00f2115d0a30079089e334803c844b4c0c01e406580ca00f2079c0f3007902f605e803c8423084401e401b803600f2110c49b0079087e294803c835306a401e4217881200f2103c21f0079080615b803c80cf019c01e406180c200f20fac311007907b6177803c827b04f401e41eba80a00f20f4c27700790496092803c83cb4f3401e41e3860a00f20eec3150079076e15e803c83ab17c401e41d1906200f20e6c24f0079072e382803c81fb03f401e41c5a3a600f20e1cd7b007900e601c803c832f349401e4191a65a00f20c6d4a90079) (ReplayFast.packedGroup 6 0x21e03a807f80fe2a62039c00b069101760ca80a4803304a40848155003101060948555220a155a00cc01901b610b4142805d021218ac8c5403b8c560bc40e44019821204a40e880410212020c00c8281007605a42238172807704240f2858102ca08d41a281490362190c9068dfd06f600ec0394045819e43ca020c109008208b40cf804480330424094808703a20062043c0ef045606640414019821203bc095843509da14943bc805d0252110c90680230166005c0b4835f05f6135495283432621002e00582fb011d002e00c800b010e047c08881b7065e028c05f809c814704440db832f0e4a04241dd8123014611049dc825d039e01d4118806b1cc1028e08881b7065e05bc08480a30dc608dc11f94532676071a051c1090776034c02f811105462bcc57a8a4500ea03640c9806b01723f62043c00b02120eec08881bb010e0c9c1bd80a30346070c07680cb002a037c0b78039024a35d41199453048a10fc0d7825514b103b61c886ea81bf0c9c0d181c3018700540d240718216040200cc00b02220424038818d056e483c00c81170c02005c061812301960bec083407180e20424051805f0222037c06582fb05120cbc0c58db281bf04440478e3b050a08dc08e408f80160444062810d011d028e00581110376128412f808f0bf901c60058370807b028c214400b8212002c973811105f6136409181ab064e017c0d083bb007a07cc03880750462088c0358193227901c6005810925ce044417d84d903560f9201ec07102a2042400592e702220bec26c80cb03560c9c02f83bb072a00f438a826b02c60fcc07a80df23d61f940768eab25ca064c1538f9b08f64322076c0750462088c035819322b1037e0d58327023e002c3718663021200f438a83f302c60d94038815125ce044417d84d9099206ac193805f077605bc076807501be03f422f822281db03d40a780ed05561d243388c2c81db08cc0dc80ec81fb042402f83bb022201d406f823109d201ac17a40df9f320b2c7cd403d872a0e7c038810900164b9c06581ab064e069c08880df01fa047c39a803d0cf21c2c3248b5b066903f600580cb03560e5407e40df872a002c06581ab01be03f68f5812e81bf037c30485fb07460e540a881090016044417d80cb024606ac193805f03420eec0b386910e6a1bd42ff81611fae053c11981b9000603b603a8231044609cc33840df83560c9c0af83f707460e540a881090016044417d80cb024606ac193805f0776047c39a86f508ba3f5c0a782330e3e06e400180750462088c2d1806b01d901c600580cb03560c9c36e8071072a026e8f5811e80e3002c17d81090776059c07e814f0dc21b7434a8151024606ac193805f034204440f9815b03720fac06f863d039a1c440ae942f0c1201c4145809a81bf000c06f8075046211c42d1826682cf06ac193815f82de047a0aec7150c7a1c4437d836882b70bec11980fc82a3042400582fb07760dfa0a2c24b0ea2298a005c00b035604be193811e801706dc0888105054a0cbc08492e70356002a047c2fb011e02fe08482b7017d023e17d8109023e021c38a808e823b04241668087023d045e15b80f2821b0a940824025804a1d245348af3027a0b8a05dc219047d00960f08025017601d452580a703760b8c0db8853024a00e41e680d9017203740fc94130142082455b837b130606d415081df1509037652582e3036e214c06c83190f2e1e6c8cd87e11aca0374570814511860824086805e81bb06ec043909104122a141998acc804b13241f181eb004901861f181ea804b132403082090176029c01280bd879603741f68a69017a2b82030c0610775043e27786f3043d042e162812e81e70ed4079841c82030ff486240cd8c2603440ae40c39b5e0b2c1948db325ce332a04acaf3040a292a018c3710062063c066404d809a01440ae403f87e205fa018c097088210ea011cce906523942010c18706160b148a240078036057c01f8095025205e40b880c300460f8c00381dd00420572011c03102be13f404a8545003600fc0bc81710186042c0bb810901fe0b04080815b0045040603981508063057c27e80950a8a006c01f817902e2030c085810901fe043c0448a3702ce022c0ad803081874ecc0ce84db00a2040413f80c2821f057c04a803f0212006c08780ff022e28dc0b38b41023a1d245aa815b16ad059e11781c50789045e0878a87022e28ec0e2820e812b006c2b580950036057c27e81a30402059c19f832703d207dc2164201812a059c00d815f09fa013421981f784d6023a010c04d092210cc5c685fb0041030e9fb824c812b00fc0c2801b02be13f40fb8e3b050a002437282370186025433341f783ee4fdc372833e83ef01340f48087067d07a608f80c503d2129c33f82f2830b006c2b5410b84360854162905c807f057c00d810b021207ac0db80c5085e4afc08f83f1007e079a085c18503d2042a0c2c15f09fa006c06282e9085a0a142fd85f70e2e084a085c00702be006c085885f030a06fc0a6856c8217006c0af84fd021617dc4bc87bb0425042e0038433002200340c281bf029a16640858e09042506263928e9282bf48bc220809c824b3fd442980d281cb29640fc8a3a817f4ee405f401b8222006c17b862080631d24512401b81ca00c4088809f0406006c092815f024e)) (q (ReplayFast.packedGroup 6 0x7c00e8011006e0bec002802300a20f8c01585990252483c140804b096100e600f85890085009e0138039086a007c0814039802e10d400f801d002200dc2c481290a4a00140418051087e04c443d8778804f10d400f8011006e040c094920f0105007e00d801f000a009c09380cb024601a400e8011006e00642b58619026a377c0278371000a032c96d84ad113200b4749401f800a009c093801f003a004401b82fb00360dc4302800f179900a605d811e804f006c00f80cb003a006401c8049004e472c055813b0001009e00e80390092007c002856b005206f4065812300d2004401b82fb004e012c1b84039a3aa047a014c1bd0196048c03482fb000a48340cb86010c0a0bf40e0401f802e007c43d811e803f00740028d6f041604ca00ec011006e006400282fb041200e409180cb003e049c00e8029012e039c13b8047002e48041b8800525b61d7c03c8054808f00e4091801d019600dc00282fb041200a40738277012e0064909804725b61d7c8798055a38e0e12023c037000a007c093801106e100a6002801f024e00e40088037018d00760028039003615ac2799219003200e40028037003615ac29d804d003a0bec1048097070a0e1c1e780470051013627a8260808f0064134859300d200142e2838707a6047a00fc0390196048c034801d006e001417d8209037a03340ec81e3002e007c0558599056214f40be4039803a004401b801905f6001401c804d008e0be4041802325b640dc03e854b241a04a4300805107c6015438c82fd01a2166405483a505b101561f181d724220e541cc85ff05b101460938280808f006401b80110072013400282fb096a011c078925b1a1202b41f982d106b206ca023c039003200dc008804d096a011a026c6ad06c2020a01cc03705f606b200ec03705f600e40d68005003a04a401c8011006e0bec140810307c603aa023c2d3010500e601c8441002200dc00282fb041200c41b88387008b012c07540398082048c03480391bbe004401b8019000a0bec1048097008a011c37091c7070e4b6c0f1812706e1011e1f980050412039c00682d303a615741c38241049213cc0f180d3016e08a402a4045800a0e12020c005030900e66ef800f006e00640028039030a032c091800505f6082429d8547012e039c13b84672402182430086610e260fcc1ad82d88073004401b800505f6082401c804103de111c0414041801a004401b800500820d7495f40418082147c0414039806e001417d82528023004401c804502520752022c0110072075401b8011000a0bec1048039009a48a42188629127e01742fb85fb01121c447b2403985f6077403481232766142c0364011800a049c17d8037002210bc00d80db06ce0942008c037000a049c17d800f0022048c065801b0f6a10b42b585f908ce36fc13b853b00050046028800d0022001417d8209035a0b8400e817b06ba04a410b8207020616140334037800a027a00cc00505f608242648075006e006400a83c303fe2ac45798aff0ba2117c07186a51056131200cc01914ba29d417d80390572298a01cca69000a08240dd806302d60f2c2028a5f07da2984186826d00be04a406d805b071100de17d807500320f8c0de8005041200dc52e8a690072298c0dd806302d60f2c0e2840514be29d402483ed0d4a2984186826d00be04a406d813904ee0774535894500d6430201cc2b9006f0bec03a8015007200dc0228aab164a0d1c561404585f601d400a87490073011c57f403782de01ea00cc2fb003201d401b8039002a194c022830f0e86011e2648ab1052a2bca022c16f0e9204b201cc03705f601d452e8a390072298c1ee804502de036470b86b4808b00e40a28018807300dc0d282fb00ea28e42d58a6908be13240b7818104661a3471f403785f601d400c8005099203ac00a8a5d14d2117c32981a507d21a942e781b702de00e4092823302b63fac3da8093274d006607a82fb000a0064075801514ba29a40d28a75036e05bc09286a50466056c7bc4019806e03d417d80190376005452e805725b60bec15580451ed9006601b80f505f600146a38d4500ce401c0238f6d019e30041948018808f351417d8d4700ce401c03a92db08f6403436e86e305562ac4338816f1b5100de002804700e6049c01b407385f6005402bc23302de069201bc03701ea001417d900900ae017c0c991c915e5015e02b83b71da5015e26c811b044d011e01b80f505f6011c02b80cf01f218dc75285f905fa0ab41de8eda80af00141048f6d1d720224072404785f6001460080471eda10c407586290506030a01bc05701ea0bec002807301d606ec00a81a5036e049401b8f6e80e73db4804900718020b5c769405781ea001402b812700e5015e17d8015011e08ca01bc0f5006e015c047c16f05f6001403980c301d501ce154900680af0bec00284c9046601d400a807f0ce2049c0a782df052a2a7a01bc0f5000a3dcc7b882d7013e3ae200cccc119864834907860105fa065c76d400b828e052c138400580160064039800527720bec1b392e722ca0ca47b24005806e001402b8258806f01cc17d8019000a011c21886290829001600c800502c61c5412d400584b6006403982fb000a020c887826b006e10b408787110c8a38aa002c01900e6017c1dd8a59150a28ec00281fb0759) (q (ReplayFast.packedGroup 6 0x140c10e8112800f0074001800107de0abc0dd8005000e070c09e80a10476079c1ae8709026e022c8364007801601d40018001055e00740dd8005000e03640069091026e022c00a87091f1602e4181400d800600041f781bb000a079a003c00b000600041578005000d002e001800107de0abc0dd80d3019e09943ca843d010202346a19287059d001e3ca80810c5e0e0a000c00f000a027c00080090016001c0938070800f00ac094800300120fdc00381f2801700ac09480030a8a108c0af801b000a027c0008009024e002c90685f701e610b437f8027041d002e0008005024e4b6c04f8017001a01e400c8cd9041d00060018009000a06f4005809f003e004417c8265053a000404883a50b8a105a000c0030016001404f801f00220be4132829d0002002401e401180160f8c75080090692001404f800b0026000c004801b005618440b6928700224b6c879875f0a8a471c1c284168023002c00d86110022093c002809f002600240168084803f0f6408f40198056000c0028385070e17d414b83ce801723fc08f4003801e00240158005013e002c001803100420e1c00f80c90e1e00a2001c009000e000c0a68025004603fc015800b037e001492185430a7200642068e93031206dc0b7832f069a0352011c02b000a027c00580030012001c04e84172486150c00cc38507ea0502005c003027a001400481bb07e2079ca2a805f032210d46ed80130b3604fc03a843d0412014c12b802301160c0c05c84650d1603da001c0030376002c00c802f059247c2017c0030032003c00581bb005e0f2c1648404805f06ec00d8005059a424409b80b08033002c0088009000a04a411081db0412027c1278f0b034a02240a9400b800606ec0508009000a005400c821100c20f2c02f840507da00bc38a800b01ea00cc3298ffe8033005400181bb001e006c07a8009000a00640628209013e00d40d280e503f202240fe8ede806703d439e800b04963ffa00cc00903d600ac0074015801e00240db80148007003c00d80050006049c08f88ff174e21ec0258daa8007006407a80110012047c0db816f03d60bfc0198143000500664b5816f006e0064749403792d605bc0088e1d01ea002401b824f201500de0718120806742a480184b3215500b6022803c8047014c0c182dd1d5900060258000803f007c10480231ae60f12011c01f0b390066011800f005a0062018c3850041006600c802a805f0d5c01f8384805b002419f402b803e0612013d35725b603147158015803e006c00a4025886a006c06b4023866e038200fc005067d007600d800e80230044592401583d615aa008c015002205340048105036e4b9200ac009003a0564008800f037604fc09e81c307e200942a38ddb002900760088009014e06ec09f813d03220fc401284351bb6005408a8714802b1c248c14011801200140088209018a07ac002801104120314007800905ee00549728b7d04de0412008ca6900222fa43a48af301ba3fd41714019818a07aa00ac00500222d141048b7f05ee1cf42748b4f17061f5c6b98b6880230044002820911fe08441e2401180120c1c05380610179003e1a48009801e001417d820900de0022007c00f00d2004417d81bb002a00ca007c011001e00640dd89b6803300440a681d1023d003e008814d03a201a40078005037e040c0d481ed086a1c240459068801f004c00840098022004c002809f001e06ec0048041023e0044a2a811b019606ec371800505f6082411b823f005a0cbca29838100621eec04b4009801e06ec17d80190012021c3a4814e8013006400786e300120bec00e910f044a3d1a00ec00f05f205bc0dd82fb003a34ec7498e2b25b601dc0418059048d007600786e3003202d414f80e90021006600786e11ec233ac3718011029a06fc17d8ecb019e034c147828705f20a4c44d8edb0032090c017901680333c9c71582b514f1003e0078019000a0bec104801d00464b6c97383670b861c8400f8e25063e0a02011c00505f6006400e805f001e00440a681f50046020c7a8910f1c76066c30a819304f22a7a011c20909b20e5c03a831b00d645540c98094803b003c00e802300d200440a681bf05f600140b084230ec60cf44218d3b00ca155c74581ac8047007400881bf05f6003c0a681d102ea111c9068601004617fc14681728047007400880fb003e06fc17d806900ce003c00c80050412027c060828105360c7a00fc011029a21e474c90f2803b0044a2a800f05f6007400f842d0bf617dc3898206803f0044a2a814d037e0bec21a828d03964f642ca803a803b001404f8082801f00440a681bf000a032c0078277003a007c0f8801b2431007e0658011029a06fc00782770032001400e804d0022053417d8209006e006c2b5921928aa108c1c28d3b026a025a00ec4f309de15aa007c0cb0032004417d801d02ae003c36e809a801f0bec0088019003a03a41fa814d03e2110403a800504121b9c2498119281e003c00b88890132046c1b8831b023e0a8c035816f00fe3b1a00cc01105f600cc1f88405073a006400ac015003b02bc307940f0dcd00661f88405073a376c0a681bf000a040c0d4843503da022c04f8ee8802b00440e181bf000a032c2a081848023006400880151aea0692008c011003e06a2008c011006e007c0418039004e) (ReplayFast.packedGroup 1 0x33f000600049648001000a06ec003800307de079a003c0010376424400e8001000e3fd438480091b12000c1578005026e0364045825720a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31713 : (runProg 6 (evenMask 217) (s31713,get4 s31713 0) p31713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h52 h60 h64 h72 h80 h84 h100 h103 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u59 := (R u64 (R u60 (R u52 Z3057 52) 60) 64)
  have u58 := (R u64 (R u60 (R u52 Z3063 52) 60) 64)
  have u44 := (R u64 (R u60 (R u52 Z3069 52) 60) 64)
  have u28 := (R u64 (R u60 (R u52 Z3070 52) 60) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31713 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R Z7069 u80 80),(R u1 Z3 1)⟩,⟨Z784,Z4668,Z784,Z784⟩,⟨(R Z1653 u80 80),Z5422,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2511 113),Z6434,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z139,Z3866,(R Z7330 u59 59),Z139⟩,⟨Z1119,(R (R (R (R Z4789 u8 8) u72 72) u84 84) u100 100),Z1119,Z1119⟩,⟨Z1947,(R Z5759 u100 100),Z1947,Z1947⟩,⟨Z2775,Z6612,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z415 1),(R Z4057 u84 84),(R (R Z7515 u28 28) u44 44),(R u1 Z415 1)⟩,⟨(R Z1249 u84 84),(R (R (R Z4859 u8 8) u72 72) u100 100),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R (R Z2157 u44 44) u58 58),Z6034,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨Z2979,(R Z6780 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z562,Z4336,(R Z7810 u59 59),Z562⟩,⟨(R Z1462 u124 124),(R Z5032 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2314 109),(R Z6206 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3373,(R Z6902 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3674,(R Z7111 u44 44),(R u65 Z29 65)⟩,⟨Z906,(R (R Z4738 u8 8) u72 72),Z906,Z906⟩,⟨Z1730,Z5477,Z1730,Z1730⟩,⟨(R u49 Z2532 49),Z6478,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),(R (R Z3976 u8 8) u72 72),(R (R Z7412 u28 28) u80 80),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1145,(R (R Z4806 u8 8) u72 72),Z1145,Z1145⟩,⟨Z1971,(R Z5813 u127 127),Z1971,Z1971⟩,⟨Z2804,(R Z6678 u58 58),Z2804,Z2804⟩⟩,⟨⟨Z491,Z4131,(R Z7613 u44 44),Z491⟩,⟨(R (R Z1329 u28 28) u58 58),(R (R (R Z4879 u8 8) u72 72) u103 103),(R (R Z1329 u28 28) u58 58),(R (R Z1329 u28 28) u58 58)⟩,⟨Z2180,Z6072,Z2180,Z2180⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6806,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z600,(R Z4474 u100 100),Z600,Z600⟩,⟨(R u93 Z1490 93),(R Z5117 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),(R Z6286 u59 59),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3458,(R Z6942 u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,Z7183,(R u65 Z62 65)⟩,⟨Z980,(R (R Z4755 u8 8) u72 72),Z980,Z980⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5571 u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2614 113),(R Z6520 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z281,(R (R Z4002 u8 8) u72 72),(R Z7449 u80 80),Z281⟩,⟨Z1179,(R (R Z4824 u8 8) u72 72),Z1179,Z1179⟩,⟨Z1998,Z5958,Z1998,Z1998⟩,⟨Z2844,Z6717,Z2844,Z2844⟩⟩,⟨⟨Z513,Z4194,(R (R Z7690 u28 28) u44 44),Z513⟩,⟨Z1374,(R Z4905 u84 84),Z1374,Z1374⟩,⟨Z2222,Z6102,Z2222,Z2222⟩,⟨(R u64 Z3267 64),(R (R Z6837 u28 28) u59 59),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4540,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),(R Z5257 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,(R (R Z6340 u58 58) u80 80),Z2382,Z2382⟩,⟨Z3501,Z6966,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3767,Z7260,(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),(R (R Z4772 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1886 45),(R (R Z5671 u100 100) u127 127),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2726 113),(R Z6562 u59 59),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z317,(R (R Z4029 u8 8) u72 72),Z7489,Z317⟩,⟨Z1205,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1205,Z1205⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z5994,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2876,Z6752,Z2876,Z2876⟩⟩,⟨⟨Z543,(R Z4265 u84 84),(R Z7749 u44 44),Z543⟩,⟨Z1402,Z4957,Z1402,Z1402⟩,⟨Z2272,Z6150,Z2272,Z2272⟩,⟨Z3319,(R Z6865 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z724,Z4607,Z724,Z724⟩,⟨(R u29 Z1564 29),(R Z5345 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2466,Z6386,Z2466,Z2466⟩,⟨Z3566,(R Z6998 u58 58),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R Z7073 u80 80),(R u1 Z12 1)⟩,⟨Z793,Z4688,Z793,Z793⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5454 u100 100),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2515 113),(R Z6442 u59 59),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z161,Z3877,Z7372,Z161⟩,⟨Z1125,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1125,Z1125⟩,⟨Z1951,(R Z5770 u100 100),Z1951,Z1951⟩,⟨Z2781,(R Z6620 u58 58),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z446 65),Z4066,(R Z7539 u44 44),(R u65 Z446 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R (R Z4864 u8 8) u72 72) u100 100),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R (R Z2162 u44 44) u58 58),Z6046,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R Z2995 u124 124),(R Z6784 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z566,(R Z4368 u127 127),(R (R Z7825 u44 44) u59 59),Z566⟩,⟨(R u29 Z1468 29),(R Z5056 u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z6238,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3385,(R Z6910 u44 44),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,(R Z7130 u44 44),(R u65 Z34 65)⟩,⟨Z929,(R (R Z4742 u8 8) u72 72),Z929,Z929⟩,⟨Z1737,Z5512,Z1737,Z1737⟩,⟨(R u113 Z2556 113),(R Z6486 u59 59),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3982 u8 8) u72 72),(R Z7426 u80 80),(R u65 Z226 65)⟩,⟨Z1154,(R (R Z4811 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1975,Z5864,Z1975,Z1975⟩,⟨Z2810,(R Z6683 u59 59),Z2810,Z2810⟩⟩,⟨⟨Z498,(R Z4152 u100 100),(R (R Z7630 u58 58) u59 59),Z498⟩,⟨Z1343,(R (R Z4885 u8 8) u72 72),Z1343,Z1343⟩,⟨Z2185,(R Z6076 u44 44),Z2185,Z2185⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6815 u58 58),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z607,Z4494,Z607,Z607⟩,⟨(R u93 Z1494 93),Z5174,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2337 45),(R Z6302 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3464,(R Z6948 u28 28),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R Z7197 u80 80),(R u65 Z66 65)⟩,⟨(R Z986 u84 84),(R (R Z4759 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1819,(R Z5608 u100 100),Z1819,Z1819⟩,⟨(R Z2626 u116 116),Z6534,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z292,(R (R Z4008 u8 8) u72 72),(R Z7456 u80 80),Z292⟩,⟨Z1192,(R (R (R Z4828 u8 8) u72 72) u100 100),Z1192,Z1192⟩,⟨Z2030,Z5966,Z2030,Z2030⟩,⟨(R u64 Z2848 64),Z6722,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z520,Z4206,(R (R Z7705 u28 28) u44 44),Z520⟩,⟨(R (R Z1383 u28 28) u59 59),(R Z4921 u84 84),(R (R Z1383 u28 28) u59 59),(R (R Z1383 u28 28) u59 59)⟩,⟨Z2229,Z6114,Z2229,Z2229⟩,⟨(R u64 (R u60 Z3271 60) 64),Z6843,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨Z684,(R (R Z4558 u100 100) u103 103),Z684,Z684⟩,⟨(R u93 Z1528 93),(R (R Z5276 u100 100) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2393 45),(R (R Z6344 u59 59) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3530,(R Z6975 u44 44),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3795,(R (R Z7275 u44 44) u58 58),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z4776 u8 8) u72 72) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,(R (R Z5716 u100 100) u127 127),Z1924,Z1924⟩,⟨Z2750,(R Z6574 u44 44),Z2750,Z2750⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4033 u8 8) u72 72),(R Z7498 u58 58),(R Z325 u8 8)⟩,⟨Z1212,(R (R Z4845 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u45 Z2084 45),(R Z6002 u44 44),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2889 u116 116),(R Z6757 u44 44),(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨Z547,(R Z4280 u84 84),Z7771,Z547⟩,⟨Z1407,(R Z4983 u103 103),Z1407,Z1407⟩,⟨(R Z2291 u124 124),(R Z6158 u58 58),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3328,(R Z6876 u59 59),Z3328,Z3328⟩⟩,⟨⟨Z748,(R Z4620 u127 127),Z748,Z748⟩,⟨(R u29 Z1568 29),(R (R (R Z5374 u84 84) u100 100) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6404,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3574,(R Z7017 u44 44),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R (R Z7080 u59 59) u80 80),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4720 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5464 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z6456,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z165,Z3881,(R Z7390 u59 59),Z165⟩,⟨Z1134,(R (R (R (R Z4798 u8 8) u72 72) u84 84) u127 127),Z1134,Z1134⟩,⟨Z1957,(R Z5779 u100 100),Z1957,Z1957⟩,⟨Z2785,(R Z6636 u44 44),Z2785,Z2785⟩⟩,⟨⟨Z465,Z4088,(R Z7547 u44 44),Z465⟩,⟨(R u93 Z1281 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2170,Z6056,Z2170,Z2170⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6791 u59 59) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z586 u28 28),Z4388,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u29 Z1477 29),(R Z5075 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),(R Z6252 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3432,(R Z6932 u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R Z7153 u44 44),(R u1 Z38 1)⟩,⟨(R Z933 u84 84),(R (R Z4746 u8 8) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1761 u100 100),(R Z5541 u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u52 (R u49 Z2576 49) 52),(R Z6500 u28 28),(R u52 (R u49 Z2576 49) 52),(R u52 (R u49 Z2576 49) 52)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z3988 u8 8) u72 72) u84 84),(R (R Z7435 u28 28) u80 80),(R u65 Z239 65)⟩,⟨Z1164,(R (R Z4815 u8 8) u72 72),Z1164,Z1164⟩,⟨Z1984,Z5879,Z1984,Z1984⟩,⟨(R Z2836 u103 103),(R Z6694 u59 59),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z504,Z4163,(R Z7645 u44 44),Z504⟩,⟨Z1349,(R (R Z4892 u8 8) u72 72),Z1349,Z1349⟩,⟨(R (R Z2210 u44 44) u59 59),Z6086,(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,⟨(R Z3205 u128 128),Z6820,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4510 u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1498 93),(R Z5199 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),(R Z6312 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3475,(R Z6952 u44 44),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R Z7212 u58 58),(R u65 Z70 65)⟩,⟨(R u52 Z993 52),(R (R Z4763 u8 8) u72 72),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1825,(R Z5615 u100 100),Z1825,Z1825⟩,⟨(R u60 (R u52 Z2648 52) 60),(R Z6542 u44 44),(R u60 (R u52 Z2648 52) 60),(R u60 (R u52 Z2648 52) 60)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4014 u8 8) u72 72),(R Z7464 u80 80),(R Z296 u72 72)⟩,⟨Z1196,(R (R Z4832 u8 8) u72 72),Z1196,Z1196⟩,⟨Z2036,Z5978,Z2036,Z2036⟩,⟨(R u52 Z2852 52),(R Z6729 u59 59),(R u52 Z2852 52),(R u52 Z2852 52)⟩⟩,⟨⟨Z529,Z4220,(R (R (R Z7730 u28 28) u58 58) u59 59),Z529⟩,⟨Z1388,(R Z4936 u127 127),Z1388,Z1388⟩,⟨Z2235,(R Z6126 u28 28),Z2235,Z2235⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z6849 u44 44),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z695,(R Z4576 u100 100),Z695,Z695⟩,⟨(R u93 Z1532 93),(R Z5313 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2397 45),(R Z6358 u28 28),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3540,(R Z6982 u28 28),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R Z7298 u80 80),(R u65 Z117 65)⟩,⟨Z1096,(R (R Z4780 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1934,Z5745,Z1934,Z1934⟩,⟨Z2763,Z6586,Z2763,Z2763⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4042 u8 8) u72 72),Z7503,(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1224 u8 8),(R (R Z4850 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u109 Z2116 109),Z6014,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2916 u58 58) u59 59),Z6765,(R (R Z2916 u58 58) u59 59),(R (R Z2916 u58 58) u59 59)⟩⟩,⟨⟨Z554,(R (R Z4310 u84 84) u127 127),Z7787,Z554⟩,⟨Z1411,(R Z5014 u100 100),Z1411,Z1411⟩,⟨(R u45 Z2297 45),(R Z6174 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3339,Z6891,Z3339,Z3339⟩⟩,⟨⟨(R Z772 u80 80),(R Z4636 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5378 u84 84) u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),Z6412,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3579,(R Z7028 u58 58),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,Z7087,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4734 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5469 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u52 (R u49 Z2525 49) 52),Z6464,(R u52 (R u49 Z2525 49) 52),(R u52 (R u49 Z2525 49) 52)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3885,(R (R Z7400 u28 28) u80 80),(R (R Z189 u72 72) u100 100)⟩,⟨Z1140,(R (R Z4802 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1963,(R (R Z5785 u100 100) u127 127),Z1963,Z1963⟩,⟨Z2796,(R (R Z6646 u44 44) u59 59),Z2796,Z2796⟩⟩,⟨⟨Z475,Z4123,(R Z7571 u44 44),Z475⟩,⟨(R u93 Z1293 93),(R (R Z4874 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2176,Z6064,Z2176,Z2176⟩,⟨(R (R Z3050 u124 124) u127 127),Z6798,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z593,Z4415,Z593,Z593⟩,⟨(R u93 Z1486 93),(R Z5084 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z6262,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,(R Z6936 u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R (R Z7170 u58 58) u59 59),(R u1 Z42 1)⟩,⟨Z959,(R (R Z4751 u8 8) u72 72),Z959,Z959⟩,⟨Z1770,(R (R Z5550 u100 100) u127 127),Z1770,Z1770⟩,⟨(R u49 Z2588 49),(R (R Z6508 u28 28) u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z267,(R (R Z3994 u8 8) u72 72),(R (R (R Z7442 u28 28) u59 59) u80 80),Z267⟩,⟨Z1170,(R (R Z4819 u8 8) u72 72),Z1170,Z1170⟩,⟨Z1993,Z5939,Z1993,Z1993⟩,⟨Z2840,Z6713,Z2840,Z2840⟩⟩,⟨⟨Z509,Z4183,(R Z7683 u59 59),Z509⟩,⟨Z1357,(R (R (R Z4897 u8 8) u72 72) u127 127),Z1357,Z1357⟩,⟨Z2217,(R Z6092 u58 58),Z2217,Z2217⟩,⟨Z3209,(R Z6830 u28 28),Z3209,Z3209⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4524 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z5213,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),(R Z6330 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3495,(R Z6960 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R Z7250 u44 44),(R u1 Z89 1)⟩,⟨Z1001,(R (R (R Z4768 u8 8) u72 72) u84 84),Z1001,Z1001⟩,⟨(R u52 Z1834 52),(R Z5652 u127 127),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u113 Z2713 113),Z6554,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,(R (R (R Z4020 u8 8) u72 72) u103 103),(R (R (R Z7472 u44 44) u59 59) u80 80),Z300⟩,⟨Z1200,(R (R (R Z4837 u8 8) u72 72) u127 127),Z1200,Z1200⟩,⟨(R Z2055 u8 8),(R Z5986 u28 28),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u64 (R u52 Z2858 52) 64),Z6736,(R u64 (R u52 Z2858 52) 64),(R u64 (R u52 Z2858 52) 64)⟩⟩,⟨⟨Z536,(R Z4251 u127 127),(R Z7738 u58 58),Z536⟩,⟨Z1394,(R (R Z4942 u84 84) u100 100),Z1394,Z1394⟩,⟨Z2239,Z6134,Z2239,Z2239⟩,⟨(R u64 (R u60 Z3283 60) 64),Z6858,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4588 u100 100) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1536 93),(R (R Z5319 u84 84) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2421 109),Z6370,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3546,Z6992,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R (R Z7305 u59 59) u80 80),(R u65 Z127 65)⟩,⟨Z1111,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1111,Z1111⟩,⟨Z1942,(R Z5752 u127 127),Z1942,Z1942⟩,⟨Z2771,(R Z6594 u59 59),Z2771,Z2771⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4047 u8 8) u72 72) u127 127),(R Z7509 u58 58),(R Z352 u103 103)⟩,⟨Z1231,(R (R Z4854 u8 8) u72 72),Z1231,Z1231⟩,⟨Z2133,(R Z6022 u59 59),Z2133,Z2133⟩,⟨(R u113 Z2933 113),(R Z6772 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z558,Z4316,(R Z7798 u44 44),Z558⟩,⟨Z1445,(R Z5021 u103 103),Z1445,Z1445⟩,⟨(R u45 Z2303 45),Z6194,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3353,Z6897,Z3353,Z3353⟩⟩,⟨⟨Z778,(R (R Z4648 u103 103) u127 127),Z778,Z778⟩,⟨Z1606,(R Z5408 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z6420,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3594,(R Z7061 u44 44),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R Z7070 u80 80),(R u1 Z4 1)⟩,⟨Z787,(R Z4672 u127 127),Z787,Z787⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5423 u103 103),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2512 113),Z6436,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z141,Z3868,(R Z7341 u59 59),Z141⟩,⟨Z1121,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1121,Z1121⟩,⟨Z1948,(R (R Z5760 u100 100) u127 127),Z1948,Z1948⟩,⟨Z2776,Z6614,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z434 65),(R Z4058 u84 84),Z7523,(R u65 Z434 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R (R (R Z4860 u8 8) u72 72) u100 100) u103 103),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z2158 u44 44),Z6038,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2991,(R Z6781 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z563,(R Z4338 u103 103),(R (R Z7815 u58 58) u59 59),Z563⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5034 u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2315 109),Z6214,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3375,Z6904,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,Z7114,(R u65 Z30 65)⟩,⟨Z907,(R (R Z4739 u8 8) u72 72),Z907,Z907⟩,⟨Z1733,(R Z5480 u127 127),Z1733,Z1733⟩,⟨(R u113 Z2553 113),Z6480,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z3978 u8 8) u72 72),(R Z7419 u80 80),(R u1 Z195 1)⟩,⟨Z1146,(R (R Z4807 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1972,(R Z5828 u103 103),Z1972,Z1972⟩,⟨Z2805,(R Z6680 u58 58),Z2805,Z2805⟩⟩,⟨⟨Z492,Z4142,(R Z7614 u44 44),Z492⟩,⟨(R (R Z1330 u28 28) u58 58),(R (R (R Z4881 u8 8) u72 72) u103 103),(R (R Z1330 u28 28) u58 58),(R (R Z1330 u28 28) u58 58)⟩,⟨Z2182,(R Z6073 u44 44),Z2182,Z2182⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6807 u28 28),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z601,Z4478,Z601,Z601⟩,⟨(R u93 Z1491 93),(R Z5128 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),(R Z6287 u59 59),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3460,(R (R Z6944 u59 59) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R (R Z7191 u28 28) u80 80),(R u65 Z63 65)⟩,⟨(R Z983 u84 84),(R (R Z4756 u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5577,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2615 113),(R (R Z6524 u28 28) u58 58),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z282,(R (R Z4004 u8 8) u72 72),(R (R Z7451 u59 59) u80 80),Z282⟩,⟨Z1180,(R (R (R Z4825 u8 8) u72 72) u127 127),Z1180,Z1180⟩,⟨Z1999,Z5960,Z1999,Z1999⟩,⟨(R u64 (R u52 Z2845 52) 64),Z6718,(R u64 (R u52 Z2845 52) 64),(R u64 (R u52 Z2845 52) 64)⟩⟩,⟨⟨Z515,Z4196,(R (R Z7695 u28 28) u59 59),Z515⟩,⟨Z1377,(R Z4911 u100 100),Z1377,Z1377⟩,⟨Z2223,Z6106,Z2223,Z2223⟩,⟨(R u64 Z3268 64),Z6839,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4547,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),(R Z5260 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),(R (R Z6341 u59 59) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3505,(R Z6971 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R Z7263 u59 59),(R u1 Z100 1)⟩,⟨(R u29 Z1050 29),(R (R Z4773 u8 8) u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1894,(R Z5701 u127 127),Z1894,Z1894⟩,⟨Z2734,(R Z6564 u59 59),Z2734,Z2734⟩⟩,⟨⟨Z320,(R (R Z4030 u8 8) u72 72),(R Z7490 u28 28),Z320⟩,⟨Z1206,(R (R Z4842 u8 8) u72 72),Z1206,Z1206⟩,⟨(R (R Z2080 u72 72) u103 103),Z5996,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2882,(R Z6753 u28 28),Z2882,Z2882⟩⟩,⟨⟨Z544,(R Z4266 u84 84),(R (R Z7751 u44 44) u58 58),Z544⟩,⟨Z1403,Z4970,Z1403,Z1403⟩,⟨Z2275,Z6152,Z2275,Z2275⟩,⟨Z3320,(R (R Z6866 u44 44) u58 58),Z3320,Z3320⟩⟩,⟨⟨Z729,Z4615,Z729,Z729⟩,⟨(R u29 Z1565 29),(R Z5359 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2472,(R Z6390 u58 58),Z2472,Z2472⟩,⟨Z3568,(R Z7002 u44 44),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R Z7074 u80 80),(R u1 Z18 1)⟩,⟨Z796,(R Z4692 u127 127),Z796,Z796⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5455,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6450 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z162 u8 8),Z3878,Z7373,(R Z162 u8 8)⟩,⟨Z1131,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1131,Z1131⟩,⟨Z1953,(R Z5772 u100 100),Z1953,Z1953⟩,⟨Z2782,(R Z6622 u59 59),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z447 65),Z4074,Z7542,(R u65 Z447 65)⟩,⟨Z1254,(R (R (R Z4866 u8 8) u72 72) u100 100),Z1254,Z1254⟩,⟨Z2164,Z6050,Z2164,Z2164⟩,⟨(R Z2996 u124 124),(R Z6785 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z567,Z4374,(R (R (R Z7830 u44 44) u58 58) u59 59),Z567⟩,⟨(R u29 Z1470 29),(R Z5057 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),Z6242,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3422,(R Z6914 u58 58),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3684,Z7133,Z35⟩,⟨(R Z930 u84 84),(R (R (R Z4743 u8 8) u72 72) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1755,(R Z5524 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R Z6494 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3983 u8 8) u72 72),(R Z7430 u80 80),(R u65 Z227 65)⟩,⟨Z1155,(R (R (R Z4812 u8 8) u72 72) u127 127),Z1155,Z1155⟩,⟨Z1976,(R Z5865 u127 127),Z1976,Z1976⟩,⟨Z2817,(R Z6684 u59 59),Z2817,Z2817⟩⟩,⟨⟨Z501,Z4155,(R Z7634 u28 28),Z501⟩,⟨Z1344,(R (R (R Z4888 u8 8) u72 72) u127 127),Z1344,Z1344⟩,⟨Z2187,Z6081,Z2187,Z2187⟩,⟨Z3158,(R Z6816 u59 59),Z3158,Z3158⟩⟩,⟨⟨Z611,Z4498,Z611,Z611⟩,⟨(R u93 Z1495 93),(R Z5193 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),(R (R Z6306 u28 28) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3465,Z6949,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R (R Z7199 u58 58) u80 80),(R u65 Z67 65)⟩,⟨Z988,(R (R (R Z4760 u8 8) u72 72) u103 103),Z988,Z988⟩,⟨(R u52 Z1821 52),(R Z5610 u100 100),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u60 (R u52 Z2645 52) 60),Z6536,(R u60 (R u52 Z2645 52) 60),(R u60 (R u52 Z2645 52) 60)⟩⟩,⟨⟨Z293,(R (R (R Z4010 u8 8) u72 72) u100 100),(R Z7457 u80 80),Z293⟩,⟨Z1193,(R (R Z4829 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2031,(R Z5970 u80 80),Z2031,Z2031⟩,⟨(R u64 Z2849 64),(R Z6724 u44 44),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z522,Z4212,(R (R (R Z7715 u28 28) u44 44) u58 58),Z522⟩,⟨(R (R Z1384 u28 28) u59 59),(R Z4927 u100 100),(R (R Z1384 u28 28) u59 59),(R (R Z1384 u28 28) u59 59)⟩,⟨Z2230,Z6118,Z2230,Z2230⟩,⟨(R u64 Z3272 64),(R Z6845 u58 58),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z686,(R (R Z4560 u100 100) u103 103),Z686,Z686⟩,⟨(R u93 Z1529 93),(R Z5290 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2394 45),Z6350,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3531,Z6977,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R Z7285 u59 59),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),(R (R Z4777 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1925,(R Z5725 u103 103),Z1925,Z1925⟩,⟨Z2754,(R Z6576 u44 44),Z2754,Z2754⟩⟩,⟨⟨Z340,(R (R Z4034 u8 8) u72 72),(R Z7499 u59 59),Z340⟩,⟨Z1214,(R (R Z4847 u8 8) u72 72),Z1214,Z1214⟩,⟨(R u45 Z2089 45),(R Z6004 u44 44),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2891 u116 116) u128 128),Z6759,(R (R Z2891 u116 116) u128 128),(R (R Z2891 u116 116) u128 128)⟩⟩,⟨⟨Z548,(R Z4298 u84 84),(R Z7774 u59 59),Z548⟩,⟨Z1408,(R Z5004 u103 103),Z1408,Z1408⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6160 u58 58),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3333,(R (R Z6881 u58 58) u59 59),Z3333,Z3333⟩⟩,⟨⟨Z750,(R Z4623 u103 103),Z750,Z750⟩,⟨(R u29 Z1569 29),(R (R Z5375 u84 84) u100 100),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6406 u28 28),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3575,(R Z7018 u44 44),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,Z7082,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4731 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5465 u100 100) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z6458,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z166 u8 8),Z3882,(R (R Z7395 u58 58) u59 59),(R Z166 u8 8)⟩,⟨Z1135,(R (R Z4799 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1960,(R Z5781 u100 100),Z1960,Z1960⟩,⟨Z2786,(R Z6638 u44 44),Z2786,Z2786⟩⟩,⟨⟨Z466,Z4099,(R (R Z7549 u44 44) u58 58),Z466⟩,⟨(R u93 Z1286 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,(R Z6058 u28 28),Z2171,Z2171⟩,⟨(R (R Z3047 u124 124) u127 127),Z6794,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4392 u103 103),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u29 Z1483 29),(R (R Z5078 u84 84) u100 100),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),Z6254,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3433,(R Z6933 u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R Z7154 u44 44),(R u1 Z39 1)⟩,⟨Z934,(R (R Z4747 u8 8) u72 72),Z934,Z934⟩,⟨(R Z1762 u100 100),(R Z5544 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u52 (R u49 Z2578 49) 52),(R Z6502 u28 28),(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩⟩,⟨⟨Z244,(R (R Z3990 u8 8) u72 72),(R (R (R Z7437 u28 28) u44 44) u80 80),Z244⟩,⟨Z1165,(R (R (R Z4816 u8 8) u72 72) u100 100),Z1165,Z1165⟩,⟨Z1987,Z5899,Z1987,Z1987⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6701 u58 58) u59 59),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z506,Z4167,(R Z7668 u44 44),Z506⟩,⟨Z1353,(R (R (R Z4893 u8 8) u72 72) u127 127),Z1353,Z1353⟩,⟨(R Z2211 u44 44),Z6088,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3206 u128 128),(R Z6822 u44 44),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4512 u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5204 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),(R Z6314 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3488,Z6954,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R Z7238 u28 28),(R u65 Z71 65)⟩,⟨Z995,(R (R Z4764 u8 8) u72 72),Z995,Z995⟩,⟨(R u52 Z1828 52),(R (R Z5616 u100 100) u127 127),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2651 52),(R Z6544 u44 44),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4015 u8 8) u72 72),(R (R Z7466 u59 59) u80 80),(R Z297 u72 72)⟩,⟨Z1197,(R (R Z4833 u8 8) u72 72),Z1197,Z1197⟩,⟨Z2042,Z5980,Z2042,Z2042⟩,⟨(R u52 Z2853 52),(R Z6733 u80 80),(R u52 Z2853 52),(R u52 Z2853 52)⟩⟩,⟨⟨Z531,Z4231,Z7733,Z531⟩,⟨Z1389,(R Z4938 u84 84),Z1389,Z1389⟩,⟨Z2236,(R Z6128 u28 28),Z2236,Z2236⟩,⟨(R u64 Z3278 64),Z6851,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z696,(R Z4583 u100 100),Z696,Z696⟩,⟨(R u93 Z1533 93),(R Z5316 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2398 45),Z6362,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3542,(R Z6983 u28 28),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3818,(R Z7299 u80 80),(R u65 Z118 65)⟩,⟨Z1106,(R (R Z4782 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1936,(R Z5746 u127 127),Z1936,Z1936⟩,⟨Z2764,Z6588,Z2764,Z2764⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4043 u8 8) u72 72),Z7504,(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1226 u8 8),(R (R (R Z4851 u8 8) u72 72) u103 103),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u109 Z2121 109),Z6016,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2921 113),Z6767,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z555,Z4313,(R Z7789 u59 59),Z555⟩,⟨Z1412,(R Z5017 u100 100),Z1412,Z1412⟩,⟨(R u45 Z2298 45),Z6178,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3341,Z6892,Z3341,Z3341⟩⟩,⟨⟨(R Z773 u80 80),(R Z4643 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5380 u84 84) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2491 49),Z6414,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3589,(R Z7029 u59 59),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3665,(R Z7088 u44 44),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4735 u8 8) u72 72) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,(R Z5471 u100 100),Z1712,Z1712⟩,⟨(R u52 (R u49 Z2526 49) 52),(R Z6466 u44 44),(R u52 (R u49 Z2526 49) 52),(R u52 (R u49 Z2526 49) 52)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3886,(R Z7403 u80 80),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1142,(R (R (R Z4803 u8 8) u72 72) u100 100),Z1142,Z1142⟩,⟨Z1966,(R (R Z5788 u100 100) u127 127),Z1966,Z1966⟩,⟨Z2797,(R (R Z6648 u44 44) u59 59),Z2797,Z2797⟩⟩,⟨⟨Z477,Z4124,(R Z7575 u58 58),Z477⟩,⟨Z1304,(R (R (R Z4875 u8 8) u72 72) u127 127),Z1304,Z1304⟩,⟨Z2177,Z6066,Z2177,Z2177⟩,⟨(R Z3051 u127 127),(R Z6799 u44 44),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z594,Z4416,Z594,Z594⟩,⟨(R u93 Z1487 93),(R Z5092 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,(R Z6266 u44 44),Z2329,Z2329⟩,⟨Z3454,(R Z6937 u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,(R Z7177 u28 28),(R u1 Z43 1)⟩,⟨Z960,(R (R (R Z4752 u8 8) u72 72) u84 84),Z960,Z960⟩,⟨Z1788,Z5555,Z1788,Z1788⟩,⟨(R u49 Z2591 49),(R Z6514 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z3995 u8 8) u72 72),(R Z7444 u80 80),(R Z268 u8 8)⟩,⟨Z1172,(R (R Z4820 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1994,(R Z5947 u59 59),Z1994,Z1994⟩,⟨(R u52 Z2841 52),Z6714,(R u52 Z2841 52),(R u52 Z2841 52)⟩⟩,⟨⟨Z510,Z4184,(R (R Z7685 u58 58) u59 59),Z510⟩,⟨Z1358,(R (R Z4899 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2218,(R Z6094 u59 59),Z2218,Z2218⟩,⟨(R Z3237 u59 59),(R Z6831 u28 28),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4528,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1505 29),(R Z5227 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),(R Z6334 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3496,Z6961,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R Z7255 u59 59),(R u1 Z90 1)⟩,⟨(R u52 Z1002 52),(R (R Z4769 u8 8) u72 72),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u52 Z1837 52),Z5656,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u113 Z2714 113),Z6556,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z314,(R (R Z4023 u8 8) u72 72),(R (R Z7481 u59 59) u80 80),Z314⟩,⟨Z1201,(R (R Z4838 u8 8) u72 72),Z1201,Z1201⟩,⟨(R Z2056 u8 8),(R Z5988 u28 28),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u52 Z2859 52),(R Z6741 u44 44),(R u52 Z2859 52),(R u52 Z2859 52)⟩⟩,⟨⟨Z538,(R Z4252 u127 127),(R Z7739 u59 59),Z538⟩,⟨Z1395,(R (R Z4944 u84 84) u103 103),Z1395,Z1395⟩,⟨Z2240,Z6136,Z2240,Z2240⟩,⟨(R u64 Z3288 64),Z6859,(R u64 Z3288 64),(R u64 Z3288 64)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4591 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1553,(R Z5322 u84 84),Z1553,Z1553⟩,⟨Z2435,Z6372,Z2435,Z2435⟩,⟨Z3547,(R Z6994 u44 44),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3840,Z7308,(R u65 Z128 65)⟩,⟨Z1114,(R (R (R Z4786 u8 8) u72 72) u84 84),Z1114,Z1114⟩,⟨Z1943,(R (R Z5753 u100 100) u103 103),Z1943,Z1943⟩,⟨Z2772,(R Z6596 u59 59),Z2772,Z2772⟩⟩,⟨⟨Z406,(R (R (R Z4048 u8 8) u72 72) u127 127),(R Z7510 u59 59),Z406⟩,⟨Z1236,(R (R Z4855 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2136,(R Z6024 u59 59),Z2136,Z2136⟩,⟨(R u113 Z2934 113),Z6774,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z559,Z4322,(R (R Z7800 u44 44) u58 58),Z559⟩,⟨Z1451,(R Z5028 u127 127),Z1451,Z1451⟩,⟨(R u45 Z2306 45),Z6198,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3357,(R Z6898 u58 58),Z3357,Z3357⟩⟩,⟨⟨Z780,Z4651,Z780,Z780⟩,⟨(R u64 Z1626 64),(R (R Z5411 u84 84) u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2508 113),(R Z6422 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3596,Z7064,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R (R Z7071 u28 28) u80 80),(R u1 Z5 1)⟩,⟨Z789,Z4679,Z789,Z789⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5433 u100 100),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2513 113),(R Z6438 u58 58),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z150,Z3875,(R (R Z7346 u28 28) u44 44),Z150⟩,⟨Z1122,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z1122,Z1122⟩,⟨Z1949,(R (R Z5766 u100 100) u103 103),Z1949,Z1949⟩,⟨Z2777,Z6616,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z440 65),(R Z4059 u84 84),Z7531,(R u65 Z440 65)⟩,⟨(R Z1251 u72 72),(R (R (R Z4861 u8 8) u72 72) u100 100),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z6042 u80 80),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R Z2993 u124 124),(R (R Z6782 u28 28) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z564,(R Z4340 u103 103),(R Z7823 u44 44),Z564⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5035 u103 103) u127 127),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2316 109),Z6218,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3382,Z6905,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3679,(R Z7116 u59 59),(R u65 Z31 65)⟩,⟨Z926,(R (R Z4740 u8 8) u72 72),Z926,Z926⟩,⟨Z1735,(R Z5493 u127 127),Z1735,Z1735⟩,⟨(R u113 Z2554 113),(R Z6482 u58 58),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z218,(R (R Z3979 u8 8) u72 72),(R (R Z7421 u59 59) u80 80),Z218⟩,⟨Z1147,(R (R Z4808 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1973,(R (R Z5831 u103 103) u127 127),Z1973,Z1973⟩,⟨Z2807,(R Z6681 u59 59),Z2807,Z2807⟩⟩,⟨⟨Z496,Z4148,(R (R Z7615 u44 44) u58 58),Z496⟩,⟨(R (R Z1333 u28 28) u58 58),(R (R (R (R Z4882 u8 8) u72 72) u103 103) u127 127),(R (R Z1333 u28 28) u58 58),(R (R Z1333 u28 28) u58 58)⟩,⟨Z2183,(R Z6074 u44 44),Z2183,Z2183⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6809,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z605,Z4486,Z605,Z605⟩,⟨(R u93 Z1492 93),(R Z5150 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),(R Z6294 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3462,Z6946,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3721,(R Z7193 u80 80),(R u65 Z64 65)⟩,⟨(R Z984 u84 84),(R (R Z4757 u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1815 u100 100),(R Z5580 u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2616 113),(R (R Z6526 u28 28) u59 59),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z290,(R (R Z4006 u8 8) u72 72),(R Z7453 u80 80),Z290⟩,⟨Z1181,(R (R Z4826 u8 8) u72 72),Z1181,Z1181⟩,⟨Z2001,Z5962,Z2001,Z2001⟩,⟨(R u52 Z2846 52),Z6719,(R u52 Z2846 52),(R u52 Z2846 52)⟩⟩,⟨⟨Z518,Z4198,(R Z7697 u28 28),Z518⟩,⟨(R Z1381 u28 28),(R Z4913 u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2224,(R Z6110 u80 80),Z2224,Z2224⟩,⟨(R u64 (R u60 Z3269 60) 64),Z6840,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨Z671,(R Z4552 u127 127),Z671,Z671⟩,⟨(R u29 Z1510 29),(R Z5267 u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2385 45),(R (R Z6342 u59 59) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3506,Z6972,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3793,Z7267,(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4774 u8 8) u72 72) u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),(R Z5713 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2748,Z6570,Z2748,Z2748⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4031 u8 8) u72 72),Z7493,(R Z321 u8 8)⟩,⟨Z1208,(R (R Z4843 u8 8) u72 72),Z1208,Z1208⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z5998,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R (R Z2887 u116 116) u128 128),Z6755,(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩⟩,⟨⟨Z545,(R (R Z4275 u84 84) u100 100),(R (R Z7752 u44 44) u59 59),Z545⟩,⟨Z1404,(R Z4978 u127 127),Z1404,Z1404⟩,⟨Z2281,Z6154,Z2281,Z2281⟩,⟨Z3321,(R (R Z6867 u44 44) u59 59),Z3321,Z3321⟩⟩,⟨⟨Z732,Z4616,Z732,Z732⟩,⟨(R u29 Z1566 29),(R (R Z5372 u84 84) u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2482 u128 128),(R Z6394 u59 59),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3570,Z7004,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R Z7077 u80 80),(R u65 Z19 65)⟩,⟨(R Z802 u8 8),Z4715,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5457,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6452 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3879,(R Z7378 u44 44),(R Z163 u8 8)⟩,⟨Z1132,(R (R (R Z4795 u8 8) u72 72) u84 84),Z1132,Z1132⟩,⟨Z1954,(R (R Z5773 u100 100) u127 127),Z1954,Z1954⟩,⟨Z2783,(R Z6624 u59 59),Z2783,Z2783⟩⟩,⟨⟨Z455,Z4080,(R Z7543 u58 58),Z455⟩,⟨(R u29 Z1255 29),(R (R (R (R Z4867 u8 8) u72 72) u100 100) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2165,Z6052,Z2165,Z2165⟩,⟨(R Z2998 u124 124),(R (R Z6786 u44 44) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z570,Z4385,(R Z7844 u59 59),Z570⟩,⟨(R u29 Z1472 29),(R Z5073 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2320 109),Z6246,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3424,(R Z6915 u59 59),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,(R Z7138 u44 44),(R u1 Z36 1)⟩,⟨(R Z931 u84 84),(R (R Z4744 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1759 u100 100),Z5533,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2558 113),(R Z6496 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3984 u8 8) u72 72),(R (R Z7432 u59 59) u80 80),(R u65 Z232 65)⟩,⟨Z1158,(R (R Z4813 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1980,(R Z5868 u127 127),Z1980,Z1980⟩,⟨Z2820,(R Z6690 u58 58),Z2820,Z2820⟩⟩,⟨⟨Z502,Z4156,(R (R Z7636 u28 28) u44 44),Z502⟩,⟨Z1347,(R (R Z4889 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2189,Z6082,Z2189,Z2189⟩,⟨(R Z3183 u58 58),(R Z6818 u28 28),(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨(R Z613 u80 80),Z4499,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5197 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2339 45),(R (R Z6308 u28 28) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3467,Z6950,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R (R Z7200 u59 59) u80 80),(R u65 Z68 65)⟩,⟨Z990,(R (R Z4761 u8 8) u72 72),Z990,Z990⟩,⟨Z1822,(R Z5612 u100 100),Z1822,Z1822⟩,⟨(R u60 (R u52 Z2646 52) 60),Z6538,(R u60 (R u52 Z2646 52) 60),(R u60 (R u52 Z2646 52) 60)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4011 u8 8) u72 72) u100 100),(R (R Z7459 u59 59) u80 80),(R Z294 u72 72)⟩,⟨Z1194,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1194,Z1194⟩,⟨Z2032,(R Z5972 u80 80),Z2032,Z2032⟩,⟨Z2850,Z6726,Z2850,Z2850⟩⟩,⟨⟨Z525,(R Z4215 u100 100),(R (R (R Z7716 u28 28) u44 44) u59 59),Z525⟩,⟨(R (R Z1385 u28 28) u59 59),Z4928,(R (R Z1385 u28 28) u59 59),(R (R Z1385 u28 28) u59 59)⟩,⟨Z2231,Z6120,Z2231,Z2231⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z6846 u59 59),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z693,(R Z4563 u100 100),Z693,Z693⟩,⟨(R u93 Z1530 93),(R Z5302 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2395 45),Z6351,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3533,(R Z6979 u58 58),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R (R Z7290 u58 58) u59 59),(R u65 Z115 65)⟩,⟨Z1091,(R (R Z4778 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1930,(R Z5737 u127 127),Z1930,Z1930⟩,⟨Z2757,Z6582,Z2757,Z2757⟩⟩,⟨⟨Z343,(R (R Z4035 u8 8) u72 72),(R Z7501 u28 28),Z343⟩,⟨Z1216,(R (R (R Z4848 u8 8) u72 72) u127 127),Z1216,Z1216⟩,⟨(R u109 Z2110 109),Z6010,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2892 u116 116) u128 128),(R Z6762 u59 59),(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩⟩,⟨⟨Z550,(R Z4300 u84 84),(R Z7777 u44 44),Z550⟩,⟨Z1409,Z5010,Z1409,Z1409⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z6162 u59 59),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3335,(R Z6886 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z767,(R Z4627 u103 103),Z767,Z767⟩,⟨(R u93 Z1580 93),(R (R Z5376 u84 84) u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6408 u28 28),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3577,(R (R Z7019 u44 44) u58 58),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,Z7083,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4732 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5466 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z6460,Z2522,Z2522⟩⟩,⟨⟨(R Z167 u8 8),Z3883,(R Z7398 u80 80),(R Z167 u8 8)⟩,⟨Z1137,(R (R Z4800 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1961,(R (R Z5782 u100 100) u127 127),Z1961,Z1961⟩,⟨Z2787,(R Z6640 u44 44),Z2787,Z2787⟩⟩,⟨⟨Z471,Z4107,(R Z7559 u59 59),Z471⟩,⟨(R u93 Z1287 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2173,(R Z6060 u28 28),Z2173,Z2173⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6795 u28 28),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4399,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u93 Z1484 93),(R Z5079 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),Z6258,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3434,(R Z6934 u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,Z7163,(R u1 Z40 1)⟩,⟨Z936,(R (R Z4749 u8 8) u72 72),Z936,Z936⟩,⟨Z1763,(R Z5546 u100 100),Z1763,Z1763⟩,⟨(R u52 (R u49 Z2579 49) 52),(R Z6504 u28 28),(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩⟩,⟨⟨Z247,(R (R Z3991 u8 8) u72 72),(R (R Z7440 u28 28) u80 80),Z247⟩,⟨Z1167,(R (R Z4817 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1989,Z5907,Z1989,Z1989⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z6702 u58 58) u59 59),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z507,Z4168,(R Z7669 u44 44),Z507⟩,⟨Z1354,(R (R Z4894 u8 8) u72 72),Z1354,Z1354⟩,⟨(R (R Z2212 u44 44) u59 59),(R Z6090 u58 58),(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,⟨(R Z3207 u128 128),(R Z6826 u58 58),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z618,(R Z4516 u100 100),Z618,Z618⟩,⟨Z1500,(R Z5206 u84 84),Z1500,Z1500⟩,⟨(R u109 Z2359 109),(R Z6316 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3489,(R Z6956 u58 58),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z87,Z3741,(R Z7239 u28 28),Z87⟩,⟨(R u52 Z996 52),(R (R Z4766 u8 8) u72 72),(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u52 Z1830 52),Z5648,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u49 Z2682 49),Z6550,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z298,(R (R Z4016 u8 8) u72 72),(R (R Z7469 u44 44) u80 80),Z298⟩,⟨Z1198,(R (R Z4834 u8 8) u72 72),Z1198,Z1198⟩,⟨Z2051,Z5982,Z2051,Z2051⟩,⟨(R u64 Z2854 64),Z6734,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z533,Z4239,(R Z7734 u44 44),Z533⟩,⟨Z1391,(R Z4939 u84 84),Z1391,Z1391⟩,⟨Z2237,Z6130,Z2237,Z2237⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z6854 u59 59),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨Z714,(R Z4584 u100 100),Z714,Z714⟩,⟨(R u93 Z1534 93),(R (R Z5317 u84 84) u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),Z6366,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3543,(R (R Z6985 u28 28) u44 44),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3821,(R (R Z7300 u44 44) u80 80),(R u65 Z125 65)⟩,⟨Z1107,(R (R (R Z4783 u8 8) u72 72) u127 127),Z1107,Z1107⟩,⟨Z1937,Z5748,Z1937,Z1937⟩,⟨Z2768,(R Z6590 u58 58),Z2768,Z2768⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4044 u8 8) u72 72),(R Z7505 u44 44),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1227 u8 8),(R (R Z4852 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u109 Z2122 109),(R Z6018 u58 58),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2927 113),(R Z6768 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z556,Z4314,(R Z7792 u59 59),Z556⟩,⟨Z1440,(R Z5019 u100 100),Z1440,Z1440⟩,⟨(R u45 Z2299 45),Z6186,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3351,(R Z6894 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R Z774 u80 80),(R Z4644 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),(R (R (R Z5381 u84 84) u100 100) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),Z6416,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3591,(R Z7053 u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,Z7095,(R u65 Z27 65)⟩,⟨Z894,(R (R Z4736 u8 8) u72 72),Z894,Z894⟩,⟨Z1723,(R (R Z5472 u100 100) u127 127),Z1723,Z1723⟩,⟨(R u49 Z2528 49),Z6474,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3892,(R (R Z7409 u59 59) u80 80),(R (R Z191 u84 84) u100 100)⟩,⟨Z1143,(R (R Z4804 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1967,(R Z5792 u103 103),Z1967,Z1967⟩,⟨Z2801,Z6674,Z2801,Z2801⟩⟩,⟨⟨Z478,(R Z4126 u84 84),(R Z7576 u59 59),Z478⟩,⟨Z1307,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1307,Z1307⟩,⟨Z2178,Z6068,Z2178,Z2178⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6803 u58 58),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z595,Z4447,Z595,Z595⟩,⟨(R u93 Z1488 93),Z5093,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),Z6274,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3455,(R Z6938 u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,Z7179,(R u1 Z44 1)⟩,⟨Z962,(R (R Z4753 u8 8) u72 72),Z962,Z962⟩,⟨Z1789,(R Z5560 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2612 113),(R Z6516 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z3996 u8 8) u72 72),(R Z7445 u80 80),(R Z269 u8 8)⟩,⟨Z1175,(R (R Z4821 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1995,Z5954,Z1995,Z1995⟩,⟨(R u64 Z2842 64),Z6715,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z511,(R Z4188 u127 127),(R Z7688 u28 28),Z511⟩,⟨Z1359,(R (R (R Z4900 u8 8) u72 72) u127 127),Z1359,Z1359⟩,⟨Z2219,(R Z6095 u59 59),Z2219,Z2219⟩,⟨(R u64 (R u60 Z3265 60) 64),(R (R Z6832 u28 28) u44 44),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4531,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),Z5254,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),(R Z6336 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3498,Z6962,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,Z7257,(R u1 Z91 1)⟩,⟨(R u52 Z1005 52),(R (R Z4770 u8 8) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1871,(R Z5667 u100 100),Z1871,Z1871⟩,⟨(R u113 Z2719 113),(R Z6558 u58 58),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z315,(R (R Z4027 u8 8) u72 72),(R (R Z7484 u59 59) u80 80),Z315⟩,⟨Z1202,(R (R (R Z4839 u8 8) u72 72) u100 100),Z1202,Z1202⟩,⟨Z2070,Z5990,Z2070,Z2070⟩,⟨Z2869,Z6744,Z2869,Z2869⟩⟩,⟨⟨Z539,(R Z4254 u84 84),(R Z7741 u44 44),Z539⟩,⟨Z1396,(R Z4945 u84 84),Z1396,Z1396⟩,⟨Z2241,Z6138,Z2241,Z2241⟩,⟨Z3317,(R Z6861 u59 59),Z3317,Z3317⟩⟩,⟨⟨(R Z721 u80 80),Z4595,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5330 u84 84) u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u64 Z2455 64),(R Z6374 u44 44),(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3563,Z6996,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,Z7312,(R u65 Z129 65)⟩,⟨Z1116,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1116,Z1116⟩,⟨Z1945,(R Z5754 u100 100),Z1945,Z1945⟩,⟨Z2773,(R Z6602 u44 44),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z408 1),Z4052,(R Z7513 u28 28),(R u1 Z408 1)⟩,⟨Z1242,(R (R Z4857 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2145,Z6030,Z2145,Z2145⟩,⟨Z2942,(R Z6777 u59 59),Z2942,Z2942⟩⟩,⟨⟨Z560,(R Z4332 u100 100),Z7808,Z560⟩,⟨(R Z1460 u84 84),(R Z5029 u103 103),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2312 45),Z6200,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3359,(R Z6899 u59 59),Z3359,Z3359⟩⟩,⟨⟨Z781,Z4659,Z781,Z781⟩,⟨(R Z1627 u28 28),(R (R Z5417 u84 84) u127 127),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u113 Z2509 113),Z6430,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3613,(R Z7065 u58 58),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R Z7072 u80 80),(R u1 Z8 1)⟩,⟨Z790,Z4687,Z790,Z790⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5442 u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2514 113),(R Z6440 u58 58),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z156,Z3876,(R (R Z7351 u28 28) u59 59),Z156⟩,⟨Z1124,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1124,Z1124⟩,⟨Z1950,(R (R (R Z5767 u100 100) u103 103) u127 127),Z1950,Z1950⟩,⟨Z2780,(R Z6618 u58 58),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z441 65),Z4062,(R Z7532 u44 44),(R u65 Z441 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R (R Z4863 u8 8) u72 72) u100 100),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6044 u80 80),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R Z2994 u124 124),(R Z6783 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z565,Z4347,(R (R Z7824 u44 44) u58 58),Z565⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5041 u127 127),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),(R Z6234 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3384,(R Z6906 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R (R Z7125 u28 28) u58 58),(R u65 Z32 65)⟩,⟨Z927,(R (R (R Z4741 u8 8) u72 72) u100 100),Z927,Z927⟩,⟨Z1736,(R Z5508 u127 127),Z1736,Z1736⟩,⟨(R u113 Z2555 113),(R Z6484 u58 58),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3980 u8 8) u72 72),(R (R Z7423 u28 28) u80 80),(R u65 Z221 65)⟩,⟨Z1148,(R (R Z4809 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1974,(R Z5833 u103 103),Z1974,Z1974⟩,⟨Z2809,(R Z6682 u59 59),Z2809,Z2809⟩⟩,⟨⟨Z497,(R Z4151 u100 100),(R Z7625 u59 59),Z497⟩,⟨Z1335,(R (R Z4884 u8 8) u72 72),Z1335,Z1335⟩,⟨Z2184,(R Z6075 u44 44),Z2184,Z2184⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6811 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z606,Z4491,Z606,Z606⟩,⟨(R u93 Z1493 93),(R (R Z5156 u100 100) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),(R Z6298 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3463,Z6947,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R (R Z7195 u44 44) u80 80),(R u65 Z65 65)⟩,⟨(R Z985 u84 84),(R (R (R Z4758 u8 8) u72 72) u100 100),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1817 u103 103),(R Z5607 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),(R (R Z6528 u28 28) u59 59),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z291,(R (R Z4007 u8 8) u72 72),(R (R Z7454 u44 44) u80 80),Z291⟩,⟨Z1184,(R (R Z4827 u8 8) u72 72),Z1184,Z1184⟩,⟨Z2003,Z5964,Z2003,Z2003⟩,⟨(R u52 Z2847 52),Z6721,(R u52 Z2847 52),(R u52 Z2847 52)⟩⟩,⟨⟨Z519,Z4202,(R (R Z7698 u28 28) u44 44),Z519⟩,⟨(R (R Z1382 u28 28) u59 59),(R Z4920 u127 127),(R (R Z1382 u28 28) u59 59),(R (R Z1382 u28 28) u59 59)⟩,⟨Z2225,(R Z6112 u80 80),Z2225,Z2225⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z6841 u44 44),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z682,(R Z4556 u100 100),Z682,Z682⟩,⟨(R u93 Z1527 93),(R Z5275 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),(R (R Z6343 u59 59) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3527,Z6973,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3794,(R Z7273 u44 44),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),(R (R Z4775 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1920 u103 103),(R Z5715 u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2749,Z6572,Z2749,Z2749⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4032 u8 8) u72 72),(R Z7494 u44 44),(R Z323 u8 8)⟩,⟨Z1210,(R (R Z4844 u8 8) u72 72),Z1210,Z1210⟩,⟨(R (R Z2082 u72 72) u100 100),Z6000,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R (R Z2888 u116 116) u128 128),Z6756,(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩,⟨⟨Z546,(R (R Z4276 u84 84) u100 100),(R Z7761 u59 59),Z546⟩,⟨Z1406,(R Z4981 u100 100),Z1406,Z1406⟩,⟨(R (R Z2289 u100 100) u124 124),Z6156,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3325,(R Z6875 u58 58),Z3325,Z3325⟩⟩,⟨⟨Z747,(R Z4619 u127 127),Z747,Z747⟩,⟨(R u29 Z1567 29),(R (R Z5373 u84 84) u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2483 u80 80),Z6402,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3572,(R Z7006 u58 58),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R Z7078 u80 80),(R u65 Z20 65)⟩,⟨(R Z803 u8 8),(R Z4719 u127 127),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5463 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z6454,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3880,(R (R Z7381 u44 44) u59 59),(R Z164 u8 8)⟩,⟨Z1133,(R (R (R Z4797 u8 8) u72 72) u84 84),Z1133,Z1133⟩,⟨Z1956,(R Z5777 u100 100),Z1956,Z1956⟩,⟨Z2784,(R Z6634 u44 44),Z2784,Z2784⟩⟩,⟨⟨Z459,(R Z4084 u100 100),(R Z7544 u59 59),Z459⟩,⟨(R u29 Z1267 29),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2166,Z6054,Z2166,Z2166⟩,⟨Z3045,(R Z6788 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z576,Z4387,(R (R Z7846 u58 58) u59 59),Z576⟩,⟨(R u29 Z1473 29),(R Z5074 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),(R Z6250 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3427,Z6920,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,Z7148,(R u1 Z37 1)⟩,⟨(R Z932 u84 84),(R (R Z4745 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1760 u100 100),Z5535,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2575,(R Z6498 u28 28),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z3986 u8 8) u72 72) u84 84),(R (R Z7434 u28 28) u80 80),(R u65 Z233 65)⟩,⟨Z1160,(R (R Z4814 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1983,(R Z5871 u127 127),Z1983,Z1983⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6692 u58 58),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z503,(R Z4159 u103 103),Z7643,Z503⟩,⟨Z1348,(R (R Z4890 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2204,Z6084,Z2204,Z2204⟩,⟨Z3202,Z6819,Z3202,Z3202⟩⟩,⟨⟨(R Z614 u80 80),Z4506,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5198 u84 84) u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),(R Z6310 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3471,Z6951,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,Z7207,(R u65 Z69 65)⟩,⟨Z992,(R (R Z4762 u8 8) u72 72),Z992,Z992⟩,⟨(R u52 Z1824 52),(R Z5613 u100 100),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2647 52),Z6540,(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4012 u8 8) u72 72) u100 100),(R Z7463 u80 80),(R Z295 u72 72)⟩,⟨Z1195,(R (R Z4831 u8 8) u72 72),Z1195,Z1195⟩,⟨Z2033,Z5974,Z2033,Z2033⟩,⟨(R u64 (R u52 Z2851 52) 64),(R Z6728 u58 58),(R u64 (R u52 Z2851 52) 64),(R u64 (R u52 Z2851 52) 64)⟩⟩,⟨⟨Z528,Z4219,(R (R Z7725 u28 28) u59 59),Z528⟩,⟨(R Z1386 u59 59),(R Z4929 u103 103),(R Z1386 u59 59),(R Z1386 u59 59)⟩,⟨Z2232,Z6122,Z2232,Z2232⟩,⟨(R u64 (R u60 Z3276 60) 64),Z6848,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z694,(R Z4567 u100 100),Z694,Z694⟩,⟨(R u93 Z1531 93),(R Z5312 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2396 45),Z6354,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3536,(R Z6980 u59 59),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R (R Z7296 u28 28) u80 80),(R u65 Z116 65)⟩,⟨Z1095,(R (R Z4779 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1931,(R Z5742 u127 127),Z1931,Z1931⟩,⟨Z2762,Z6584,Z2762,Z2762⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4036 u8 8) u72 72),Z7502,(R Z347 u72 72)⟩,⟨(R Z1222 u8 8),(R (R (R Z4849 u8 8) u72 72) u100 100),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u109 Z2115 109),Z6012,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2893,(R Z6764 u80 80),Z2893,Z2893⟩⟩,⟨⟨Z551,(R Z4306 u84 84),(R (R Z7780 u44 44) u59 59),Z551⟩,⟨Z1410,(R Z5011 u127 127),Z1410,Z1410⟩,⟨(R (R Z2294 u100 100) u124 124),Z6170,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3337,Z6889,Z3337,Z3337⟩⟩,⟨⟨(R Z771 u80 80),(R Z4635 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5377 u84 84) u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6410,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3578,(R (R Z7020 u44 44) u59 59),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R Z7084 u28 28),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4733 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5467 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u52 (R u49 Z2523 49) 52),Z6462,(R u52 (R u49 Z2523 49) 52),(R u52 (R u49 Z2523 49) 52)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3884,(R Z7399 u80 80),(R (R Z188 u72 72) u84 84)⟩,⟨Z1138,(R (R Z4801 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1962,(R Z5784 u100 100),Z1962,Z1962⟩,⟨Z2795,(R (R Z6644 u44 44) u58 58),Z2795,Z2795⟩⟩,⟨⟨Z472,Z4115,Z7568,Z472⟩,⟨(R u93 Z1292 93),(R (R Z4872 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2175,Z6062,Z2175,Z2175⟩,⟨(R Z3049 u124 124),Z6797,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4408,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u93 Z1485 93),(R Z5081 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z6260,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,(R (R Z6935 u28 28) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R Z7165 u59 59),(R u1 Z41 1)⟩,⟨Z941,(R (R (R Z4750 u8 8) u72 72) u127 127),Z941,Z941⟩,⟨Z1765,(R Z5549 u100 100),Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R (R Z6506 u28 28) u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z256,(R (R Z3992 u8 8) u72 72),(R (R (R Z7441 u28 28) u58 58) u80 80),Z256⟩,⟨Z1169,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1169,Z1169⟩,⟨Z1990,Z5935,Z1990,Z1990⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6704 u58 58) u59 59),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z508,Z4175,(R Z7680 u59 59),Z508⟩,⟨Z1356,(R (R Z4896 u8 8) u72 72),Z1356,Z1356⟩,⟨(R (R Z2214 u44 44) u59 59),(R Z6091 u58 58),(R (R Z2214 u44 44) u59 59),(R (R Z2214 u44 44) u59 59)⟩,⟨(R Z3208 u128 128),(R Z6829 u28 28),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4520,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5212 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),(R Z6318 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3491,Z6959,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R (R Z7241 u28 28) u44 44),Z88⟩,⟨(R u52 Z999 52),(R (R (R Z4767 u8 8) u72 72) u127 127),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1831,(R Z5649 u127 127),Z1831,Z1831⟩,⟨(R u113 Z2708 113),Z6552,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z299 u72 72),(R (R (R Z4019 u8 8) u72 72) u103 103),(R (R (R Z7471 u44 44) u58 58) u80 80),(R Z299 u72 72)⟩,⟨Z1199,(R (R Z4836 u8 8) u72 72),Z1199,Z1199⟩,⟨(R Z2053 u8 8),Z5984,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u64 (R u52 Z2857 52) 64),Z6735,(R u64 (R u52 Z2857 52) 64),(R u64 (R u52 Z2857 52) 64)⟩⟩,⟨⟨Z534,Z4247,Z7736,Z534⟩,⟨Z1392,(R Z4941 u84 84),Z1392,Z1392⟩,⟨Z2238,Z6132,Z2238,Z2238⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z6856 u44 44),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4587 u100 100) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5318 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2412 109),Z6368,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3545,(R (R Z6990 u28 28) u59 59),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R Z7302 u80 80),(R u65 Z126 65)⟩,⟨Z1108,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1108,Z1108⟩,⟨Z1940,(R Z5749 u127 127),Z1940,Z1940⟩,⟨Z2770,(R Z6592 u58 58),Z2770,Z2770⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R (R Z4046 u8 8) u72 72) u127 127),Z7507,(R (R Z351 u72 72) u103 103)⟩,⟨Z1229,(R (R Z4853 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u109 Z2128 109),(R Z6020 u58 58),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2928 113),Z6771,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z557,Z4315,(R (R Z7794 u58 58) u59 59),Z557⟩,⟨Z1442,(R (R Z5020 u100 100) u127 127),Z1442,Z1442⟩,⟨(R u45 Z2302 45),(R Z6192 u28 28),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3352,Z6896,Z3352,Z3352⟩⟩,⟨⟨Z776,(R (R Z4647 u103 103) u127 127),Z776,Z776⟩,⟨(R u93 Z1593 93),(R Z5404 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6418,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3593,Z7060,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R Z7100 u44 44),(R u65 Z28 65)⟩,⟨Z905,(R (R Z4737 u8 8) u72 72),Z905,Z905⟩,⟨Z1729,(R Z5473 u103 103),Z1729,Z1729⟩,⟨(R u49 Z2529 49),Z6476,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),(R (R Z3975 u8 8) u72 72),(R Z7411 u80 80),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1144,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1144,Z1144⟩,⟨Z1969,(R (R Z5795 u103 103) u127 127),Z1969,Z1969⟩,⟨Z2802,Z6676,Z2802,Z2802⟩⟩,⟨⟨Z486,(R Z4127 u84 84),(R (R Z7581 u28 28) u44 44),Z486⟩,⟨(R Z1328 u28 28),(R (R (R Z4878 u8 8) u72 72) u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2179,Z6070,Z2179,Z2179⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6804 u59 59),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z599,Z4455,Z599,Z599⟩,⟨(R u93 Z1489 93),(R Z5105 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),(R Z6284 u58 58),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3456,(R (R Z6939 u44 44) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R Z7181 u44 44),(R u1 Z45 1)⟩,⟨Z979,(R (R Z4754 u8 8) u72 72),Z979,Z979⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5561 u103 103),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2613 113),(R Z6518 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z3998 u8 8) u72 72),(R (R Z7446 u44 44) u80 80),(R Z270 u8 8)⟩,⟨Z1177,(R (R Z4822 u8 8) u72 72),Z1177,Z1177⟩,⟨Z1996,Z5956,Z1996,Z1996⟩,⟨Z2843,(R Z6716 u80 80),Z2843,Z2843⟩⟩,⟨⟨Z512,(R Z4190 u84 84),(R Z7689 u28 28),Z512⟩,⟨Z1360,(R (R (R Z4903 u8 8) u72 72) u127 127),Z1360,Z1360⟩,⟨Z2220,(R Z6096 u59 59),Z2220,Z2220⟩,⟨(R u64 Z3266 64),(R (R Z6836 u28 28) u58 58),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4532,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),Z5256,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),(R (R Z6338 u58 58) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3500,(R Z6964 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R Z7258 u44 44),(R u1 Z92 1)⟩,⟨(R u52 Z1008 52),(R (R Z4771 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u45 Z1873 45),(R Z5670 u100 100),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2720 113),(R Z6560 u58 58),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z316,(R (R Z4028 u8 8) u72 72),(R (R (R Z7486 u58 58) u59 59) u80 80),Z316⟩,⟨Z1203,(R (R Z4840 u8 8) u72 72),Z1203,Z1203⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5992,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2870,(R Z6745 u58 58),Z2870,Z2870⟩⟩,⟨⟨Z542,(R Z4258 u84 84),(R Z7746 u59 59),Z542⟩,⟨Z1400,(R Z4948 u84 84),Z1400,Z1400⟩,⟨Z2269,(R Z6142 u44 44),Z2269,Z2269⟩,⟨Z3318,(R Z6864 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z722,Z4599,Z722,Z722⟩,⟨(R u29 Z1556 29),(R (R Z5339 u84 84) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2457 u44 44),Z6382,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3564,Z6997,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R Z7318 u59 59),(R u65 Z130 65)⟩,⟨Z1118,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1118,Z1118⟩,⟨Z1946,(R Z5757 u100 100),Z1946,Z1946⟩,⟨Z2774,Z6610,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z414 1),Z4056,(R Z7514 u28 28),(R u1 Z414 1)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z4858 u8 8) u72 72) u127 127),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2154,Z6032,Z2154,Z2154⟩,⟨Z2978,(R Z6779 u80 80),Z2978,Z2978⟩⟩,⟨⟨Z561,Z4334,(R Z7809 u58 58),Z561⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5030 u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2313 109),Z6202,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3366,Z6901,Z3366,Z3366⟩⟩,⟨⟨Z783,Z4667,Z783,Z783⟩,⟨Z1637,Z5418,Z1637,Z1637⟩,⟨(R u113 Z2510 113),Z6432,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3614,(R Z7066 u59 59),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31713 ok31713)
