import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s30618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 57349) (lf 57349)) (node (lf 103914386137229) (lf 8855392005370522796062) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 1130522264866586662) (lf 1564735) (lf 1564735)) (lf 1990887)) (node (node (lf 84122371432583) (lf 3285391) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926672416781) (lf 7896071250339426730030) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638143173) (lf 135250333057104) (lf 15638143173) (lf 15638143173)) (lf 15906726059)) (node (node (lf 44531361898509) (lf 1179664) (lf 44531361898509) (lf 44531361898509)) (node (lf 11216124835161333661712) (lf 1107970729612066824) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 134704470319301) (lf 118757188632596) (lf 134704470319301) (lf 134704470319301)) (lf 9224480056519836713138)) (node (node (lf 47832447000599) (lf 117658213859356) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 1071941933398343700) (lf 135802102669479) (lf 135802102669479)) (node (lf 680011) (lf 17180917840) (lf 680011) (lf 680011)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 3522881) (lf 4630585349) (lf 4630585349)) (node (lf 855771350710796430) (lf 1425454) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 1044931880975925296) (lf 12819226783) (lf 12819226783)) (lf 15638241445)) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 131953475846196) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436432397) (lf 1153052356893474926) (lf 5436432397) (lf 5436432397)) (lf 7584211047)) (node (node (lf 792713258540826760) (lf 100065222246416) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1080969475564863632) (lf 1130511268005314572) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 65426915254295) (lf 8707836062781040951318) (lf 65426915254295) (lf 65426915254295)) (lf 13798700558169410289718)) (node (node (lf 118208171532435) (lf 98966515908636) (lf 118208171532435) (lf 118208171532435)) (node (lf 1405154423445291032) (lf 11141341222) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 9224371956932425629850) (lf 140753863966836) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227913))) (node (node (node (lf 13221666949) (lf 3244369) (lf 13221666949) (lf 13221666949)) (node (lf 125355869642884) (lf 1835104) (lf 125355869642884) (lf 125355869642884)) (node (lf 1153027620231151792) (lf 107762542051396) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7986798663)) (node (node (lf 774698310208405636) (lf 7084234350616960499728) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026049777679) (lf 8855401031261475225664) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966907023) (lf 90169349013516) (lf 14966907023) (lf 14966907023)) (lf 70926084202577)) (node (node (lf 29139004497941) (lf 1245208) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140480991253) (lf 1153006726154289164) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061472918) (lf 107763951239216) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17248985305)) (node (node (lf 31337759301641) (lf 95668115193886) (lf 31337759301641) (lf 31337759301641)) (node (lf 516147) (lf 15838961772) (lf 516147) (lf 516147)) (node (lf 778327) (lf 9445795916415010439224) (lf 778327) (lf 778327)) (lf 3391773))) (node (node (node (lf 13355786375) (lf 3473761) (lf 13355786375) (lf 13355786375)) (node (lf 3154485291) (lf 7896071249239915102252) (lf 3154485291) (lf 3154485291)) (node (lf 1468229559387742214) (lf 1130533262130511942) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 1621357445551800420)) (node (node (lf 96216999387271) (lf 6420178585559972954128) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781442908838841073806) (lf 747682759421771784) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430150867) (lf 107761669537806) (lf 14430150867) (lf 14430150867)) (lf 141303419363561)) (node (node (lf 99516071190661) (lf 8855401009271242670104) (lf 99516071190661) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 1071941932995690510) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384921) (lf 118760409858116) (lf 14564384921) (lf 14564384921)) (lf 2056427)) (node (node (lf 972861642219094152) (lf 7084333437505344225310) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056363) (lf 972867689868099620) (lf 2056363) (lf 2056363)) (lf 12987084341976450662480) (lf 3162407)))) (node (node (node (node (lf 1161938600137375748) (lf 3277113) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 990895282651873428) (lf 131951999451166) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 532543) (lf 1071947981182058534) (lf 532543) (lf 532543)) (lf 7315726437)) (node (node (lf 9731907717) (lf 3408241) (lf 9731907717) (lf 9731907717)) (node (lf 90673421184014633310388236) (lf 8855392014166615818286) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 127557845958852) (lf 1130533263338471512) (lf 127557845958852) (lf 127557845958852)) (lf 7584194605)) (node (node (lf 26939175837705) (lf 8855211853688846254096) (lf 26939175837705) (lf 26939175837705)) (node (lf 106114751783057) (lf 1130484879725854732) (lf 106114751783057) (lf 106114751783057)) (node (lf 121510330671253) (lf 91269531746326) (lf 121510330671253) (lf 121510330671253)) (lf 1675403389523623988)) (node (node (lf 84023517438318590189256710) (lf 6641602571436743295004) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802505322647) (lf 1130494776001740822) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810635) (lf 134154915053656) (lf 1810635) (lf 1810635)) (lf 3260675))) (node (node (node (lf 2483200005) (lf 3260741) (lf 2483200005) (lf 2483200005)) (node (lf 8191210140077751713934) (lf 105565330604086) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238779568176) (lf 1130534360165761072) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16443547845)) (node (node (lf 3020038157) (lf 3383707) (lf 3020038157) (lf 3020038157)) (node (lf 8707709976289488486564) (lf 105565330604086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7315529797) (lf 8707538817509052563464) (lf 7315529797) (lf 7315529797)) (lf 16175194347)) (node (node (lf 96766755192968) (lf 8855391997673941401616) (lf 96766755192968) (lf 96766755192968)) (node (lf 7717953587) (lf 137998105182220) (lf 7717953587) (lf 7717953587)) (node (lf 103366625961301253300994070) (lf 11006509092) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16577781943)) (node (node (lf 118209782210711) (lf 100066027552796) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 12349300792) (lf 12416639157) (lf 12416639157)) (node (lf 6510321693) (lf 972874282441506864) (lf 6510321693) (lf 6510321693)) (lf 3162383))) (node (node (node (lf 1543577607) (lf 3424599) (lf 1543577607) (lf 1543577607)) (node (lf 1324087980348203014) (lf 7895990184446622285868) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 6778691653) (lf 1130531062973005892) (lf 6778691653) (lf 6778691653)) (lf 16577798375)) (node (node (lf 1171471) (lf 5829873768000938803216) (lf 1171471) (lf 1171471)) (node (lf 97318524510351) (lf 131954281152576) (lf 97318524510351) (lf 97318524510351)) (node (lf 122059348295822) (lf 9395896332) (lf 122059348295822) (lf 122059348295822)) (lf 62129722695761)) (node (node (lf 46731190509573) (lf 7084333434206809341976) (lf 46731190509573) (lf 46731190509573)) (node (lf 64324987297813) (lf 16845488142) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106603545) (lf 127555160834096) (lf 48934106603545) (lf 48934106603545)) (lf 16443449529)) (node (node (lf 48929945329673) (lf 116558836432926) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548467) (lf 16846323828) (lf 1548467) (lf 1548467)) (node (lf 1843423) (lf 1071986461069115472) (lf 1843423) (lf 1843423)) (lf 3522845))) (node (node (node (lf 11208417415) (lf 3162467) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 8855392013067104190508) (lf 11745468587) (lf 11745468587)) (node (lf 1630343) (lf 1130537660177088582) (lf 1630343) (lf 1630343)) (lf 197919610052708)) (node (node (lf 11745239183) (lf 7822131135164449013776) (lf 11745239183) (lf 11745239183)) (node (lf 1450033) (lf 1130504670667014152) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 135249460641806) (lf 14430134419) (lf 14430134419)) (lf 141303419347121)) (node (node (lf 117108525670533) (lf 6641539521041959993372) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 10403086356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622493337) (lf 140750642741316) (lf 123709622493337) (lf 123709622493337)) (lf 1720445433782452286)) (node (node (lf 972878684850651272) (lf 6715425577628246376478) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575925) (lf 1107975678689460260) (lf 4362575925) (lf 4362575925)) (lf 1153045214564942040) (lf 3326247)))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 1138823) (lf 1138823)) (node (lf 34636696838159) (lf 105564659515436) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228243487) (lf 1153012774474874918) (lf 4228243487) (lf 4228243487)) (lf 7852630117)) (node (node (lf 1138699) (lf 3195253) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 123156980039726) (lf 97318390292645) (lf 97318390292645)) (node (lf 127557845958792) (lf 1071984265065775208) (lf 127557845958792) (lf 127557845958792)) (lf 131957302051044)) (node (node (lf 10035389073414974177288) (lf 7822203192758487072784) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 132504104607917) (lf 738675560435449868) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002018649834406036) (lf 127553416003606) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443547861)) (node (node (lf 118207768879251) (lf 7895981168451274506268) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 1130512368188047382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 130857453863016) (lf 1827019) (lf 1827019)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3211591) (lf 9463472261) (lf 9463472261)) (node (lf 1315106070263537668) (lf 123158187999296) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 11806492703664705568816) (lf 1130512370469748792) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 1892455)) (node (node (lf 95117487743115) (lf 3506559) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488437388) (lf 8855401025763917086774) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7315431437) (lf 118756383326216) (lf 7315431437) (lf 7315431437)) (lf 16040911023)) (node (node (lf 10134659219) (lf 131951059927056) (lf 10134659219) (lf 10134659219)) (node (lf 16308936883) (lf 1130531059214909452) (lf 16308936883) (lf 16308936883)) (node (lf 119311441649815) (lf 96768163708966) (lf 119311441649815) (lf 119311441649815)) (lf 16577896681)) (node (node (lf 7896026205551489900690) (lf 105563585773596) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288703129) (lf 13288824902) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305045) (lf 8560262124484747264048) (lf 15101305045) (lf 15101305045)) (lf 3522833))) (node (node (node (lf 2617368583) (lf 3359067) (lf 2617368583) (lf 2617368583)) (node (lf 100617059360903) (lf 7084360466799689891884) (lf 100617059360903) (lf 100617059360903)) (node (lf 15369674949) (lf 1098986071620747332) (lf 15369674949) (lf 15369674949)) (lf 16040911047)) (node (node (lf 25840603750411) (lf 6641530507245635469328) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403519221927) (lf 131955757547606) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978770662473870) (lf 135249326424076) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 70926084153393)) (node (node (lf 99516071190675) (lf 98966247473176) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447589) (lf 792718756098211854) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549291054346977304) (lf 135251742343216) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 15638143161)) (node (node (lf 84122774184073) (lf 6641602572536254922782) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 17181139072) (lf 1564851) (lf 1564851)) (lf 1826975) (lf 3473695))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 131952938975276) (lf 15772016811) (lf 15772016811)) (node (lf 14430036103) (lf 138003205521488) (lf 14430036103) (lf 14430036103)) (lf 16175145189)) (node (node (lf 96217938911367) (lf 94567664025616) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622097) (lf 85221278613512) (lf 35737416622097) (lf 35737416622097)) (node (lf 48933972369477) (lf 7969786151448175050766) (lf 48933972369477) (lf 48933972369477)) (lf 1153054011597586608)) (node (node (lf 7822122132367603810436) (lf 7895918118056491204636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424767508519) (lf 828747553519894548) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843417) (lf 135253218738246) (lf 1843417) (lf 1843417)) (lf 8657969217)) (node (node (lf 1286299) (lf 7084369466302363254814) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 1130504672680280102) (lf 4094074909) (lf 4094074909)) (lf 843877) (lf 3457325)))) (node (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 10551960982613777399822) (lf 100067235512366) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575599) (lf 891809493645049904) (lf 12953575599) (lf 12953575599)) (lf 7852564517)) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511141) (lf 8855301945472603127860) (lf 103915728511141) (lf 103915728511141)) (node (lf 614411) (lf 1130537662727225452) (lf 614411) (lf 614411)) (lf 130307833233580)) (node (node (lf 79724190736521) (lf 98965710602256) (lf 79724190736521) (lf 79724190736521)) (node (lf 1080969475564880044) (lf 1130500272888872972) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1761367) (lf 8707601875600417259542) (lf 1761367) (lf 1761367)) (lf 2023543)) (node (node (lf 100615582834823) (lf 7822203199355556839452) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558581) (lf 1071941933532561430) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 140753327095916) (lf 2056403) (lf 2056403)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 3342663) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 1736788) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197695665) (lf 1130531062167699512) (lf 141300197695665) (lf 141300197695665)) (lf 7047274535)) (node (node (lf 95118293082253) (lf 83572547584016) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026184060943) (lf 8265096213702441074752) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040681671) (lf 7969786148149640167432) (lf 16040681671) (lf 16040681671)) (lf 62129856946257)) (node (node (lf 7748434236364146507923) (lf 85772107743256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089971177462849682) (lf 1098963530625744908) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9076798002144061571270) (lf 129753513033766) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17249001657)) (node (node (lf 1253401) (lf 8855401011470265925660) (lf 1253401) (lf 1253401)) (node (lf 864792845495992472) (lf 14496784472) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826911) (lf 8707908134668730171440) (lf 1826911) (lf 1826911)) (lf 3326231))) (node (node (node (lf 4765048839) (lf 3539291) (lf 4765048839) (lf 4765048839)) (node (lf 126455515504774) (lf 7822239236948668891180) (lf 126455515504774) (lf 126455515504774)) (node (lf 1630279) (lf 138001997496390) (lf 1630279) (lf 1630279)) (lf 15503777959)) (node (node (lf 87420906365067) (lf 8855139796094808195088) (lf 87420906365067) (lf 87420906365067)) (node (lf 96218744414351) (lf 698139315229851656) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192721) (lf 1152998479011381260) (lf 62128917192721) (lf 62128917192721)) (lf 111225898279994892218925104)) (node (node (lf 117110136283283) (lf 7896071238244798824472) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025301) (lf 85221681266702) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384981) (lf 129754720993336) (lf 14564384981) (lf 14564384981)) (lf 1108019664322756792)) (node (node (lf 101715094446217) (lf 7895981169550786134046) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466539) (lf 828752501791981604) (lf 1466539) (lf 1466539)) (lf 106390194929471084095537232) (lf 3195173))) (node (node (node (lf 1188959098322862084) (lf 3195245) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 59926403964965) (lf 7822239238048180518958) (lf 59926403964965) (lf 59926403964965)) (node (lf 13356277897) (lf 130852286480464) (lf 13356277897) (lf 13356277897)) (lf 7449976939)) (node (node (lf 6420178585566483398790) (lf 105562780467216) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62126769446957) (lf 1130533257969762312) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135043605) (lf 96766955749396) (lf 64327135043605) (lf 64327135043605)) (lf 16443662547)) (node (node (lf 7822230220957885309060) (lf 95667980976156) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 85222083919892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 15838576720) (lf 778333) (lf 778333)) (lf 17248952513)) (node (node (lf 10478164980977407000588) (lf 7822284265248361283614) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559197) (lf 1130512369261789222) (lf 12953559197) (lf 12953559197)) (lf 1892581) (lf 3211569))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 90117) (lf 90117)) (node (lf 121506572181645) (lf 116558836432926) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592311) (lf 1044926383417786406) (lf 4362592311) (lf 4362592311)) (lf 1990891)) (node (node (lf 9731907719) (lf 3309935) (lf 9731907719) (lf 9731907719)) (node (lf 59927477723173) (lf 8855301942174068244526) (lf 59927477723173) (lf 59927477723173)) (node (lf 14564237449) (lf 138005219033168) (lf 14564237449) (lf 14564237449)) (lf 16040943819)) (node (node (lf 26939175854089) (lf 6420241635954756255760) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751783085) (lf 1130538755527983112) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 129752305074196) (lf 117112149942421) (lf 117112149942421)) (lf 2007157)) (node (node (lf 30238650327059) (lf 131951865233436) (lf 30238650327059) (lf 30238650327059)) (node (lf 100617327796375) (lf 16845553686) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287955020955674) (lf 127557845188696) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3195139))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 999886538786652302) (lf 117659824472116) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 864796144030826654) (lf 1130531061630828592) (lf 864796144030826654) (lf 864796144030826654)) (lf 16443613413)) (node (node (lf 24740957888523) (lf 3219847) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739076749) (lf 7822284278442500816950) (lf 130303739076749) (lf 130303739076749)) (node (lf 7315480645) (lf 76974940848136) (lf 7315480645) (lf 7315480645)) (lf 7584210991)) (node (node (lf 79724123619464) (lf 7822284257551779889168) (lf 79724123619464) (lf 79724123619464)) (node (lf 1466419) (lf 891797947766325260) (lf 1466419) (lf 1466419)) (node (lf 65426781003799) (lf 9003074039953478221846) (lf 65426781003799) (lf 65426781003799)) (lf 16577880279)) (node (node (lf 118209782145171) (lf 7084369465202851627036) (lf 118209782145171) (lf 118209782145171)) (node (lf 1405158271937314840) (lf 16845684774) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1810525) (lf 140753998184566) (lf 1810525) (lf 1810525)) (lf 3260681))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 125356406513796) (lf 1966192) (lf 125356406513796) (lf 125356406513796)) (node (lf 1153027620231119024) (lf 138001863278660) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7986798631)) (node (node (lf 774704907479523466) (lf 7895891089861657165840) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 91276186993368266130636814) (lf 117660629778496) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040648847) (lf 91268860657676) (lf 16040648847) (lf 16040648847)) (lf 70926084202545)) (node (node (lf 46731190542357) (lf 7822194189957278826520) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638464533) (lf 1153059502712422412) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 108863462883376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17248985273)) (node (node (lf 48929945346057) (lf 98966650126366) (lf 48929945346057) (lf 48929945346057)) (node (lf 516139) (lf 16846258284) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 1062968266563715152) (lf 6376054815) (lf 6376054815)) (lf 3440925))) (node (node (node (lf 10134610055) (lf 3490145) (lf 10134610055) (lf 10134610055)) (node (lf 3020251147) (lf 8855301941074556616748) (lf 3020251147) (lf 3020251147)) (node (lf 1468229559387742214) (lf 1071965573368102982) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 1621357445551800420)) (node (node (lf 9731956871) (lf 6641539514444890226704) (lf 9731956871) (lf 9731956871)) (node (lf 8781505959783715651726) (lf 1130494775062216712) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16309199059) (lf 9530114062) (lf 16309199059) (lf 16309199059)) (lf 132507192074417)) (node (node (lf 117108257235077) (lf 131951596797976) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759972) (lf 1130534357884059662) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384921) (lf 127556503011396) (lf 14564384921) (lf 14564384921)) (lf 8658018415)) (node (node (lf 972878684850667668) (lf 7895990176750040891422) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056347) (lf 1044925283906158628) (lf 2056347) (lf 2056347)) (lf 12987084341976316444752) (lf 3211559)))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1106053) (lf 1106053)) (node (lf 990895282651873420) (lf 95669054717996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309039) (lf 1130534359494672422) (lf 4228309039) (lf 4228309039)) (lf 7852597349)) (node (node (lf 10268778629) (lf 3457393) (lf 10268778629) (lf 10268778629)) (node (lf 90673421238059478307651596) (lf 116559910174766) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 118760544960648) (lf 1071975468972752984) (lf 118760544960648) (lf 118760544960648)) (lf 13429734148749317144620)) (node (node (lf 44531361882121) (lf 94567664025616) (lf 44531361882121) (lf 44531361882121)) (node (lf 132504104607919) (lf 698140415009931276) (lf 132504104607919) (lf 132504104607919)) (node (lf 134704470204565) (lf 108861718052886) (lf 134704470204565) (lf 134704470204565)) (lf 16443662549)) (node (node (lf 84023517546404981246148614) (lf 6715389547731715719196) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 792718756635082774) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 135254426697816) (lf 2056413) (lf 2056413)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 3293509) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 131953610063926) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241712) (lf 1130538758212337712) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16443547813)) (node (node (lf 24740957888517) (lf 3408255) (lf 24740957888517) (lf 24740957888517)) (node (lf 8707655931444491223180) (lf 7896161326730020814902) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436383245) (lf 96766150443016) (lf 5436383245) (lf 5436383245)) (lf 16175194343)) (node (node (lf 96766755176584) (lf 116557896908816) (lf 96766755176584) (lf 96766755176584)) (node (lf 11289920813158069854226) (lf 972862741059141644) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 103367511432038939215151126) (lf 118758262374436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577650871)) (node (node (lf 118209782145159) (lf 7822284264148849655836) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719513) (lf 16845832248) (lf 106115288719513) (lf 106115288719513)) (node (lf 761941) (lf 1044931877553176624) (lf 761941) (lf 761941)) (lf 3244303))) (node (node (node (lf 2617319431) (lf 3490135) (lf 2617319431) (lf 2617319431)) (node (lf 1324114369164197927) (lf 8855220876281263800364) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 5704818693) (lf 1130533261996294212) (lf 5704818693) (lf 5704818693)) (lf 15638257863)) (node (node (lf 17043571204107) (lf 85771570872336) (lf 17043571204107) (lf 17043571204107)) (node (lf 131403519221931) (lf 8855401042256591503444) (lf 131403519221931) (lf 131403519221931)) (node (lf 130855441318030) (lf 118756651761676) (lf 130855441318030) (lf 130855441318030)) (lf 62129722695729)) (node (node (lf 46732801187861) (lf 7822203197156533583896) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740197) (lf 738675560569667598) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348761) (lf 129754184122416) (lf 53332287348761) (lf 53332287348761)) (lf 17248887001)) (node (node (lf 48932092846101) (lf 131951999451166) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548459) (lf 16509747227) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 8781713156148537688168) (lf 15101321375) (lf 15101321375)) (lf 3359007))) (node (node (node (lf 13355901063) (lf 3195235) (lf 13355901063) (lf 13355901063)) (node (lf 11611234443) (lf 116559775957036) (lf 11611234443) (lf 11611234443)) (node (lf 15503909063) (lf 1107994370387132486) (lf 15503909063) (lf 15503909063)) (lf 16175145191)) (node (node (lf 96217938911371) (lf 7895918111459421437968) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737416622125) (lf 882790748243132424) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309182611) (lf 140747018862606) (lf 16309182611) (lf 16309182611)) (lf 141303419314353)) (node (node (lf 117110136348821) (lf 6715326497336932417564) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 738675560972320788) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777877) (lf 13288210502) (lf 1777877) (lf 1777877)) (lf 1720439936224313406)) (node (node (lf 1269787) (lf 7084360459103108497438) (lf 1269787) (lf 1269787)) (node (lf 4362575917) (lf 1153011674963247140) (lf 4362575917) (lf 4362575917)) (lf 140752589668572) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (node (lf 52228882882575) (lf 116559775957036) (lf 52228882882575) (lf 52228882882575)) (node (lf 516143) (lf 1130504673351368752) (lf 516143) (lf 516143)) (lf 7315693637)) (node (node (lf 1006739467) (lf 3277173) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292621) (lf 131953073193006) (lf 97318390292621) (lf 97318390292621)) (node (lf 127557845942408) (lf 1130534363923857512) (lf 127557845942408) (lf 127557845942408)) (lf 1080994218402152620)) (node (node (lf 10035389090457605750796) (lf 8855220860888101011472) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 132503030833297) (lf 747682759690207244) (lf 132503030833297) (lf 132503030833297)) (node (lf 9002984002601856041108) (lf 129752439291926) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16443547829)) (node (node (lf 87421443301511) (lf 8855211860285916020764) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076626847213796245654) (lf 85222218137622) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 135255500439656) (lf 2056415) (lf 2056415)) (lf 3391749))) (node (node (node (lf 10000343173) (lf 3227975) (lf 10000343173) (lf 10000343173)) (node (lf 10773348927599370608644) (lf 1572928) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 11806492703664571351088) (lf 101165472284728) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 7449944167)) (node (node (lf 95118293049483) (lf 3539327) (lf 95118293049483) (lf 95118293049483)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (node (lf 12249052440094292082700) (lf 129751499767816) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 1080995317913796782)) (node (node (lf 12013707411) (lf 85772107743256) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 1130533258238197772) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 107763280150566) (lf 135804250415255) (lf 135804250415255)) (lf 16577896633)) (node (node (lf 7896026202252887867526) (lf 7896161312436369653788) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526453) (lf 16845946950) (lf 12953526453) (lf 12953526453)) (node (lf 15101304989) (lf 8707836077074692112432) (lf 15101304989) (lf 15101304989)) (lf 3195157))) (node (node (node (lf 4764852231) (lf 3391835) (lf 4764852231) (lf 4764852231)) (node (lf 127005875364007) (lf 8855247897879028072492) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295801989) (lf 1107993270875504708) (lf 14295801989) (lf 14295801989)) (lf 16040911015)) (node (node (lf 81604190059559036492267526) (lf 6715317483540607893520) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015240155279) (lf 16844980251) (lf 105015240155279) (lf 105015240155279)) (node (lf 7584096337) (lf 140746884644876) (lf 7584096337) (lf 7584096337)) (lf 62129454063665)) (node (node (lf 117108257235091) (lf 7896026202248525037592) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916265447573) (lf 882790748645785614) (lf 103916265447573) (lf 103916265447573)) (node (lf 1549291054346960920) (lf 140749300564016) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 1153056760913527000)) (node (node (lf 101715094462613) (lf 6715389548831227346974) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564843) (lf 17181925504) (lf 1564843) (lf 1564843)) (lf 1843297) (lf 3490079))) (node (node (node (lf 13745036271623) (lf 3228009) (lf 13745036271623) (lf 13745036271623)) (node (lf 1417261) (lf 7896017207143898185774) (lf 1417261) (lf 1417261)) (node (lf 15503777927) (lf 127553751547984) (lf 15503777927) (lf 15503777927)) (lf 1908965)) (node (node (lf 10671480967) (lf 95667175669776) (lf 10671480967) (lf 10671480967)) (node (lf 62126769446959) (lf 137997836746760) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327135158341) (lf 9445525677347623534606) (lf 64327135158341) (lf 64327135158341)) (lf 7986913395)) (node (node (lf 7822230220957885309074) (lf 8855148809891132719132) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424767508503) (lf 882790749048438804) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101272217) (lf 140750776959046) (lf 15101272217) (lf 15101272217)) (lf 8657838145)) (node (node (lf 1302683) (lf 7896026205547059920926) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 882796796832153638) (lf 4094009373) (lf 4094009373)) (lf 942181) (lf 3359023)))) (node (node (node (node (lf 872488965) (lf 3408193) (lf 872488965) (lf 872488965)) (node (lf 86441664369572064459407374) (lf 105564793733166) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 1130512369932877872) (lf 12953575583) (lf 12953575583)) (lf 6778560549)) (node (node (lf 11476787339) (lf 3277175) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 105565196386356) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925323) (lf 1153059509154873452) (lf 1925323) (lf 1925323)) (lf 131957302001836)) (node (node (lf 97316511015053) (lf 7084369458605781860368) (lf 97316511015053) (lf 97316511015053)) (node (lf 1080961229026328720) (lf 828747552983023628) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106587159) (lf 8707610882799672016918) (lf 48934106587159) (lf 48934106587159)) (lf 7986896983)) (node (node (lf 118207768879239) (lf 7895990175650529263644) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813337) (lf 1098963531296833558) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728667) (lf 135255903092846) (lf 1728667) (lf 1728667)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 3391821) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 123159664394326) (lf 125906229436549) (lf 125906229436549)) (node (lf 869299194305118384) (lf 1130533261190987832) (lf 869299194305118384) (lf 869299194305118384)) (lf 7986864231)) (node (node (lf 95118293049477) (lf 6346364587667236257808) (lf 95118293049477) (lf 95118293049477)) (node (lf 25841409253391) (lf 8855392024062220468288) (lf 25841409253391) (lf 25841409253391)) (node (lf 13624729743) (lf 9445795890026731372552) (lf 13624729743) (lf 13624729743)) (lf 62129856946225)) (node (node (lf 1220629) (lf 86871619387416) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 1130537656284774412) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 135251071254566) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16577798329)) (node (node (lf 13745439023113) (lf 117658213859356) (lf 13745439023113) (lf 13745439023113)) (node (lf 516157) (lf 16846094424) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 8781695110963702595632) (lf 6510338135) (lf 6510338135)) (lf 3375385))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 126456052375686) (lf 7896026213243641315372) (lf 126456052375686) (lf 126456052375686)) (node (lf 179227241136199) (lf 972886381565771846) (lf 179227241136199) (lf 179227241136199)) (lf 9076870068535266164902)) (node (node (lf 96216999387275) (lf 85771570872336) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384938639) (lf 10402988040) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271053890756624) (lf 81373390077966) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 132507192107241)) (node (node (lf 86321931657349) (lf 8265006119719660945432) (lf 86321931657349) (lf 86321931657349)) (node (lf 103915996881045) (lf 137998239399950) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272279) (lf 135252279214136) (lf 15101272279) (lf 15101272279)) (lf 1153056760108089528)) (node (node (lf 119307280490633) (lf 8855211861385427648542) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466523) (lf 882795697320525860) (lf 1466523) (lf 1466523)) (lf 12986944728738600517712) (lf 3227941))) (node (node (node (lf 1188963496369373188) (lf 3162479) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 33538393350181) (lf 7896026214343152943150) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638143175) (lf 138004682096720) (lf 15638143175) (lf 15638143175)) (lf 7449960523)) (node (node (lf 1187857) (lf 116557896908816) (lf 1187857) (lf 1187857)) (node (lf 62125695672337) (lf 1130534357481406472) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974726248130400632900) (lf 101165002326036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443662515)) (node (node (lf 1237015) (lf 98966515908636) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 137998642053140) (lf 101717107957927) (lf 101717107957927)) (node (lf 761931) (lf 15972810832) (lf 761931) (lf 761931)) (lf 17248821441)) (node (node (lf 10478164998020038606868) (lf 7896071241543333707806) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058221) (lf 91269867634726) (lf 12685058221) (lf 12685058221)) (lf 1925349) (lf 3244337))))) (node (node (node (node (node (lf 155655) (lf 3178809) (lf 155655) (lf 155655)) (node (lf 846763051944411276) (lf 8855401012569777553438) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592303) (lf 1130531060959739942) (lf 4362592303) (lf 4362592303)) (lf 133056612319460)) (node (node (lf 10268778631) (lf 3342703) (lf 10268778631) (lf 10268778631)) (node (lf 59926403915789) (lf 105564793733166) (lf 59926403915789) (lf 59926403915789)) (node (lf 15637979273) (lf 140747891277904) (lf 15637979273) (lf 15637979273)) (lf 9224444023324234301610)) (node (node (lf 44531361898505) (lf 7084324422609508073488) (lf 44531361898505) (lf 44531361898505)) (node (lf 97318524526737) (lf 698136016963354636) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311307415701) (lf 135249863294996) (lf 119311307415701) (lf 119311307415701)) (lf 1675403390463148084)) (node (node (lf 47830836371475) (lf 1277980) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968418967) (lf 738675561106538518) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 129756868477016) (lf 1827037) (lf 1827037)) (lf 3219847))) (node (node (node (lf 2483134469) (lf 3178821) (lf 2483134469) (lf 2483134469)) (node (lf 999903581552459926) (lf 131953475846196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 1130533260654116912) (lf 1581121) (lf 1581121)) (lf 15906676933)) (node (node (lf 24740957921293) (lf 3416479) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812884109) (lf 7896071254737473241142) (lf 130304812884109) (lf 130304812884109)) (node (lf 5033730061) (lf 78074452492296) (lf 5033730061) (lf 5033730061)) (lf 7449927727)) (node (node (lf 792713258540826760) (lf 8855301925681393827856) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3691421747) (lf 1130512367516958732) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 96768029491236) (lf 65426780905495) (lf 65426780905495)) (lf 16577880247)) (node (node (lf 100615985488007) (lf 7822239228152575868956) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719541) (lf 11812429872) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321749) (lf 7969786164642314584102) (lf 6510321749) (lf 6510321749)) (lf 3293449))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (node (lf 1026919682631049348) (lf 7084333445201925619756) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1153027620096901296) (lf 972885282054144068) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 6912794663)) (node (node (lf 774704907278172292) (lf 8855121781696298680336) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 91277957943850287122169870) (lf 8855446067257749012544) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040845455) (lf 96766418878476) (lf 16040845455) (lf 16040845455)) (lf 62129856716849)) (node (node (lf 46732801155093) (lf 7895981166252251250712) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864357) (lf 698140415144149006) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777753) (lf 11811815472) (lf 1777753) (lf 1777753)) (lf 16443580633)) (node (node (lf 48932092846103) (lf 100066161770526) (lf 48932092846103) (lf 48932092846103)) (node (lf 11584834534455200006170) (lf 15973179502) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778271) (lf 1062977062656868432) (lf 778271) (lf 778271)) (lf 3473693))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 7181017131) (lf 105564659515436) (lf 7181017131) (lf 7181017131)) (node (lf 1761479) (lf 1130534361642156102) (lf 1761479) (lf 1761479)) (lf 197919140266084)) (node (node (lf 96217938927759) (lf 6715326490739862650896) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715618958) (lf 1130500272620437512) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 118756785979406) (lf 14295916691) (lf 14295916691)) (lf 141303419363505)) (node (node (lf 117110136316053) (lf 86871887822876) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 1107970730014720014) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272277) (lf 129755526299716) (lf 15101272277) (lf 15101272277)) (lf 1720445434319454302)) (node (node (lf 7969822186296669536392) (lf 8855220868584682405918) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9224227824150015983770) (lf 1071946881670430756) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1153045214564942040) (lf 3227943)))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 8117414155484147122316) (lf 98967589650476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 1098969578946330662) (lf 4228309023) (lf 4228309023)) (lf 7047258181)) (node (node (lf 10268844169) (lf 3482023) (lf 10268844169) (lf 10268844169)) (node (lf 90673421238057828838834188) (lf 8855401021365870575662) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 127556637982856) (lf 1130534362850115672) (lf 127556637982856) (lf 127556637982856)) (lf 132507057873069)) (node (node (lf 44533509398541) (lf 6715398548333900709904) (lf 44533509398541) (lf 44533509398541)) (node (lf 132503030849681) (lf 1130485979237498892) (lf 132503030849681) (lf 132503030849681)) (node (lf 9003002018649834406084) (lf 10066984982) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16443662517)) (node (node (lf 87421443301523) (lf 7084324429206577840156) (lf 87421443301523) (lf 87421443301523)) (node (lf 7010591510958326464662) (lf 882790749182656534) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 140751984918616) (lf 1810587) (lf 1810587)) (lf 3293443))) (node (node (node (lf 4630814725) (lf 3342661) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275589) (lf 1490998) (lf 55528894275589) (lf 55528894275589)) (node (lf 11806492703664705601592) (lf 882806692436803640) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 15369543845)) (node (node (lf 3020136461) (lf 3441023) (lf 3020136461) (lf 3020136461)) (node (lf 8707709976289488486540) (lf 8855392018564662329398) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7315529741) (lf 101164197019656) (lf 7315529741) (lf 7315529741)) (lf 16175194287)) (node (node (lf 1204243) (lf 8855401004873196158992) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 1130522263121756172) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038389123694614) (lf 135250937036836) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1112522164304265398)) (node (node (lf 6715326495144419672198) (lf 7896071240443822080028) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526455) (lf 13154607172) (lf 12953526455) (lf 12953526455)) (node (lf 6241820701) (lf 1062946276331094064) (lf 6241820701) (lf 6241820701)) (lf 3326223))) (node (node (node (lf 4764803079) (lf 3211609) (lf 4764803079) (lf 4764803079)) (node (lf 1324114368627269638) (lf 95669054717996) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 6778560517) (lf 1071964473856475204) (lf 6778560517) (lf 6778560517)) (lf 15638257831)) (node (node (lf 17043571204103) (lf 6346382602065745772560) (lf 17043571204103) (lf 17043571204103)) (node (lf 105015240155303) (lf 117661971955796) (lf 105015240155303) (lf 105015240155303)) (node (lf 130856783528078) (lf 127552744914956) (lf 130856783528078) (lf 130856783528078)) (lf 62129722499121)) (node (node (lf 83418980840614172431630340) (lf 8855220865286147522584) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740181) (lf 747682759824424974) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287332377) (lf 130853695766576) (lf 53332287332377) (lf 53332287332377)) (lf 17248886969)) (node (node (lf 48932092846089) (lf 1294366) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548443) (lf 16510050422) (lf 1548443) (lf 1548443)) (lf 1827031) (lf 3408159))) (node (node (node (lf 13356032135) (lf 3309923) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 8855401020266358947884) (lf 15772000427) (lf 15772000427)) (node (lf 14430036103) (lf 1130538759688732742) (lf 14430036103) (lf 14430036103)) (lf 16175145191)) (node (node (lf 10671480971) (lf 8855148803294062952464) (lf 10671480971) (lf 10671480971)) (node (lf 26941189365777) (lf 1130511267736879112) (lf 26941189365777) (lf 26941189365777)) (node (lf 1089988771796639890) (lf 747675608838094862) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1085498367919587504)) (node (node (lf 117110136283269) (lf 7084261378811794538524) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 747682760227078164) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 118760544075846) (lf 14564368537) (lf 14564368537)) (lf 2105473)) (node (node (lf 237595) (lf 8855247890182446678046) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 792724804284579878) (lf 4362575901) (lf 4362575901)) (lf 140752589668568) (lf 3375405)))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 1204363) (lf 1204363)) (node (lf 10551960965571011592206) (lf 117659287601196) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516127) (lf 882802294390292528) (lf 516127) (lf 516127)) (lf 7315693605)) (node (node (lf 9597722763) (lf 3309941) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125925) (lf 100067638165556) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 1130538761970434152) (lf 1663051) (lf 1663051)) (lf 1080994218402152620)) (node (node (lf 10035389090457605750792) (lf 95667175669776) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 132504104607889) (lf 1130494775330652172) (lf 132504104607889) (lf 132504104607889)) (node (lf 9003002017000365523092) (lf 135249997512726) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443416757)) (node (node (lf 100615985504407) (lf 94568469331996) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 137998776270870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826971) (lf 140753058660456) (lf 1826971) (lf 1826971)) (lf 3449251))) (node (node (node (lf 11074084997) (lf 3260743) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 117661971955796) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691389105) (lf 138001057972280) (lf 106115691389105) (lf 106115691389105)) (lf 7986815079)) (node (node (lf 86321394720901) (lf 5756068777307456864272) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189316623) (lf 131953610063926) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285802479628) (lf 135249057988616) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 1974385)) (node (node (lf 14161191059) (lf 7895909108658213191704) (lf 14161191059) (lf 14161191059)) (node (lf 16308953267) (lf 1071941932861472780) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164759) (lf 11140726822) (lf 135804116164759) (lf 135804116164759)) (lf 17249001705)) (node (node (lf 7896026205551489900678) (lf 8855392004271011168284) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416622745) (lf 1269840) (lf 12416622745) (lf 12416622745)) (node (lf 14832803997) (lf 9002983982254581809200) (lf 14832803997) (lf 14832803997)) (lf 3162391))) (node (node (node (lf 2617434119) (lf 3440987) (lf 2617434119) (lf 2617434119)) (node (lf 100067236438150) (lf 98967589650476) (lf 100067236438150) (lf 100067236438150)) (node (lf 15369543813) (lf 1153029267149291588) (lf 15369543813) (lf 15369543813)) (lf 16577781959)) (node (node (lf 9961448974183116652550) (lf 7084252365015470014480) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131404458762415) (lf 698134917183275016) (lf 131404458762415) (lf 131404458762415)) (node (lf 6510223377) (lf 1071933684510752780) (lf 6510223377) (lf 6510223377)) (lf 70926083956785)) (node (node (lf 99516339626131) (lf 100065759117336) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 891797947900542990) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509781) (lf 107764488110136) (lf 123709622509781) (lf 123709622509781)) (lf 1153056760913526968)) (node (node (lf 119307280507029) (lf 7084324430306089467934) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564827) (lf 747687708499165220) (lf 1564827) (lf 1564827)) (lf 70925010329681) (lf 3522847))) (node (node (node (lf 9739988966106397196292) (lf 3309929) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 98967723868206) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564253893) (lf 138004279394384) (lf 14564253893) (lf 14564253893)) (lf 1974505)) (node (node (lf 11745222791) (lf 98965710602256) (lf 11745222791) (lf 11745222791)) (node (lf 62125695688721) (lf 1044920334828765192) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327403610181) (lf 8707538824106122330132) (lf 64327403610181) (lf 64327403610181)) (lf 7852679219)) (node (node (lf 7822230218758660702340) (lf 86871887822876) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424633258007) (lf 891797948303196180) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101272217) (lf 14496235600) (lf 15101272217) (lf 15101272217)) (lf 70926084087873)) (node (node (lf 1269907) (lf 8855256897381701435422) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 1130511269750145062) (lf 12953559221) (lf 12953559221)) (lf 942183) (lf 3457327)))) (node (node (node (node (lf 1409359877) (lf 3473729) (lf 1409359877) (lf 1409359877)) (node (lf 105014031999119) (lf 117659421818926) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292335) (lf 96767425773616) (lf 12819292335) (lf 12819292335)) (lf 15906709733)) (node (node (lf 13624270987) (lf 3342711) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577765) (lf 116560312827956) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663115) (lf 1108016360619688046) (lf 1663115) (lf 1663115)) (lf 1957999)) (node (node (lf 97316511015049) (lf 7822239221555506102288) (lf 97316511015049) (lf 97316511015049)) (node (lf 8855301943827497320592) (lf 1130504670935449612) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 65426915254343) (lf 8707691947592964833302) (lf 65426915254343) (lf 65426915254343)) (lf 7986798679)) (node (node (lf 118209782161559) (lf 95667980976156) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558553) (lf 11007123492) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056395) (lf 140753461313646) (lf 2056395) (lf 2056395)) (lf 3178761))) (node (node (node (lf 13221601413) (lf 3457357) (lf 13221601413) (lf 13221601413)) (node (lf 98967590576260) (lf 131955757547606) (lf 98967590576260) (lf 98967590576260)) (node (lf 9445602264933595545776) (lf 1130534360702631992) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7449927751)) (node (node (lf 6346382602072256233604) (lf 6641512492847125954576) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34637770711055) (lf 116561118134336) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040681615) (lf 78074720927756) (lf 16040681615) (lf 16040681615)) (lf 62129856913489)) (node (node (lf 29139004465171) (lf 95667712540696) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638579237) (lf 1107970729880502284) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061571222) (lf 140748629475366) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577667257)) (node (node (lf 31337759301653) (lf 131951865233436) (lf 31337759301653) (lf 31337759301653)) (node (lf 499763) (lf 15570526312) (lf 499763) (lf 499763)) (node (lf 794719) (lf 8781713125362212110384) (lf 794719) (lf 794719)) (lf 3424537))) (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981531652230) (lf 100067101294636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 179226167271430) (lf 1044943975603830854) (lf 179226167271430) (lf 179226167271430)) (lf 1908841)) (node (node (lf 9731956875) (lf 86871082516496) (lf 9731956875) (lf 9731956875)) (node (lf 7010555477762724118670) (lf 16845438984) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 82472901722126) (lf 1728595) (lf 1728595)) (lf 141303419363565)) (node (node (lf 99516339658901) (lf 105563317338136) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859460757) (lf 972862741193359374) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101272279) (lf 140749837434936) (lf 15101272279) (lf 15101272279)) (lf 1153055660596461752)) (node (node (lf 119309428007061) (lf 94568603549726) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056371) (lf 891802896575283236) (lf 2056371) (lf 2056371)) (lf 12987084341976450695256) (lf 3309861))) (node (node (node (lf 1188963496839159814) (lf 3211631) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 26941055082509) (lf 100067235512366) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564253833) (lf 134150821412944) (lf 14564253833) (lf 14564253833)) (lf 16040960235)) (node (node (lf 9346855575561) (lf 117657408552976) (lf 9346855575561) (lf 9346855575561)) (node (lf 62126769446929) (lf 1098963530357309448) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762089264516544363790356) (lf 107762072190996) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880275)) (node (node (lf 30238650343447) (lf 100066027552796) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091751) (lf 972862741596012564) (lf 105015777091751) (lf 105015777091751)) (node (lf 778315) (lf 16375513168) (lf 778315) (lf 778315)) (lf 141303352131776)) (node (node (lf 10478164998020038606860) (lf 8855301933377975222302) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058205) (lf 137999850012710) (lf 12685058205) (lf 12685058205)) (lf 1990885) (lf 3277107))))) (node (node (node (node (node (lf 155659) (lf 3211577) (lf 155659) (lf 155659)) (node (lf 990878240020267148) (lf 117658348077086) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592287) (lf 1130533259983028262) (lf 4362592287) (lf 4362592287)) (lf 1876069)) (node (node (lf 84122371432581) (lf 3375473) (lf 84122371432581) (lf 84122371432581)) (node (lf 90671650296583557193433100) (lf 7896161322331974303790) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638143113) (lf 140754333728848) (lf 15638143113) (lf 15638143113)) (lf 1941613)) (node (node (lf 44533509398543) (lf 7822194185559232315408) (lf 44533509398543) (lf 44533509398543)) (node (lf 132503030849709) (lf 698139315498287116) (lf 132503030849709) (lf 132503030849709)) (node (lf 134705007206597) (lf 140747421515796) (lf 134705007206597) (lf 134705007206597)) (lf 13724904574675183108148)) (node (node (lf 47832447049751) (lf 6420241642551826022428) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 747682760361295894) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810643) (lf 130856380121176) (lf 1810643) (lf 1810643)) (lf 3227907))) (node (node (node (lf 4630618117) (lf 3195205) (lf 4630618117) (lf 4630618117)) (node (lf 999903581552459918) (lf 1474612) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 70922862534705) (lf 1071953478740197424) (lf 70922862534705) (lf 70922862534705)) (lf 15906676901)) (node (node (lf 1946296333) (lf 3359103) (lf 1946296333) (lf 1946296333)) (node (lf 6936768500368374268044) (lf 8855301946572114755638) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6241787973) (lf 81372987424776) (lf 6241787973) (lf 6241787973)) (lf 13503521126143666995246)) (node (node (lf 96766755192972) (lf 105562780467216) (lf 96766755192972) (lf 96766755192972)) (node (lf 3557187603) (lf 85221547048972) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215151174) (lf 101166076067876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577781975)) (node (node (lf 118208171532423) (lf 7896026204447548293148) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107974297) (lf 16845766704) (lf 101717107974297) (lf 101717107974297)) (node (lf 794717) (lf 9445525690541763067942) (lf 794717) (lf 794717)) (lf 3326217))) (node (node (node (lf 1006706695) (lf 3359063) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 7822203208151649861676) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1044942876092203076) (lf 1613893) (lf 1613893)) (lf 16040927463)) (node (node (lf 774704907479523460) (lf 83572547584016) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318524510375) (lf 123158187999296) (lf 97318524510375) (lf 97318524510375)) (node (lf 130856783528134) (lf 107761535320076) (lf 130856783528134) (lf 130856783528134)) (lf 70926084186217)) (node (node (lf 29139004465157) (lf 94568200896536) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325255864341) (lf 10403037198) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348821) (lf 118759067680816) (lf 53332287348821) (lf 53332287348821)) (lf 16443580601)) (node (node (lf 31337759285257) (lf 105563719991326) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564861) (lf 16846274670) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 1071984262045827152) (lf 15101321431) (lf 15101321431)) (lf 3490077))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13355835527) (lf 13355835527)) (node (lf 10994736874783114616842) (lf 7896161321232462676012) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1892551) (lf 1098987171132375110) (lf 1892551) (lf 1892551)) (lf 197919610052710)) (node (node (lf 10671497359) (lf 7084261372214724771856) (lf 10671497359) (lf 10671497359)) (node (lf 8781505959233624260750) (lf 828747552714588168) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 129751902421006) (lf 16309215443) (lf 16309215443)) (lf 141303419347177)) (node (node (lf 99516339626117) (lf 6346391615862070296604) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 698140415546802196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272277) (lf 135253084520516) (lf 15101272277) (lf 15101272277)) (lf 1720445434319323198)) (node (node (lf 972878684850667656) (lf 95668115193886) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548349) (lf 1098968479434702884) (lf 1548349) (lf 1548349)) (lf 123709958095064) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1204357) (lf 1204357)) (node (lf 1302559) (lf 100067101294636) (lf 1302559) (lf 1302559)) (node (lf 516151) (lf 1107976778201088038) (lf 516151) (lf 516151)) (lf 7047258149)) (node (node (lf 684626317392527492) (lf 3506545) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90673421238059478307602444) (lf 117659421818926) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044953874094915720) (lf 1130533264412213352) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 132507057823917)) (node (node (lf 44533509398537) (lf 7084333429808762830864) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751766673) (lf 10403020812) (lf 106114751766673) (lf 106114751766673)) (node (lf 8117540287063797563540) (lf 118757322850326) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 134706483601589)) (node (node (lf 100615582834835) (lf 7822194192156302082076) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 891797948437413910) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 129757942218856) (lf 1827027) (lf 1827027)) (lf 3318163))) (node (node (node (lf 78582687194285503361908741) (lf 3162439) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1315106069726666756) (lf 117660629778496) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 11806492703664705601584) (lf 891813891691561016) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 9003074085041038983332)) (node (node (lf 86321394720907) (lf 3473791) (lf 86321394720907) (lf 86321394720907)) (node (lf 8707709974640019669132) (lf 116560447045686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7315628101) (lf 9127460872) (lf 7315628101) (lf 7315628101)) (lf 16040943791)) (node (node (lf 1543675923) (lf 117657408552976) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 1044920335097200652) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 140748495257636) (lf 135804250415303) (lf 135804250415303)) (lf 17249001717)) (node (node (lf 7895918115861830975622) (lf 8855301932278463594524) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639129) (lf 16845930564) (lf 12416639129) (lf 12416639129)) (node (lf 761885) (lf 1071953475720052784) (lf 761885) (lf 761885)) (lf 3457297))) (node (node (node (lf 1543626759) (lf 3277145) (lf 1543626759) (lf 1543626759)) (node (lf 1324114369164140550) (lf 6715425585324827770924) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1459221260487139332) (lf 1130534361507938372) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 16577847527)) (node (node (lf 25840603766799) (lf 6420169578360718196752) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524477583) (lf 131955623329876) (lf 97318524477583) (lf 97318524477583)) (node (lf 130856783495310) (lf 129751768203276) (lf 130856783495310) (lf 130856783495310)) (lf 70926084153425)) (node (node (lf 86321931657363) (lf 95667712540696) (lf 86321931657363) (lf 86321931657363)) (node (lf 99517816152213) (lf 1130494775464869902) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549287205854937112) (lf 134152230699056) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 17248755897)) (node (node (lf 10330573028832560988180) (lf 6420241643651337650206) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2056381) (lf 16846340214) (lf 2056381) (lf 2056381)) (lf 14967038111) (lf 3440927))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 117659287601196) (lf 11745452171) (lf 11745452171)) (node (lf 15503909063) (lf 118757658394704) (lf 15503909063) (lf 15503909063)) (lf 1908967)) (node (node (lf 11745222795) (lf 86871082516496) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688749) (lf 1130512367248523272) (lf 62125695688749) (lf 62125695688749)) (node (lf 1744981) (lf 9445480641351349747726) (lf 1744981) (lf 1744981)) (lf 1153054011731804336)) (node (node (lf 6641530511650192507012) (lf 7822131141761518780444) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772698647) (lf 1130494775867523092) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368537) (lf 129755660517446) (lf 14564368537) (lf 14564368537)) (lf 8657969249)) (node (node (lf 253979) (lf 98966650126366) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 1130500274633703462) (lf 4094074925) (lf 4094074925)) (lf 140752589652184) (lf 3391789)))) (node (node (node (node (lf 80273610948740) (lf 3350935) (lf 80273610948740) (lf 80273610948740)) (node (lf 10551960982613777399830) (lf 1409068) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 1130511270421233712) (lf 12953575607) (lf 12953575607)) (lf 7852564549)) (node (node (lf 11476770955) (lf 3162487) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 7896071253637961613364) (lf 130303739125901) (lf 130303739125901)) (node (lf 876619) (lf 1130534364192292972) (lf 876619) (lf 876619)) (lf 131957302050988)) (node (node (lf 10035389090457605734408) (lf 7084360451406527102992) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 864788446912544912) (lf 792718755963994124) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002018649834291348) (lf 140747555733526) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1103514964915290292)) (node (node (lf 118208171548823) (lf 7084333436405832597532) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515577) (lf 1130533258909286422) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 135255768875116) (lf 1728715) (lf 1728715)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 3293511) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 131955623329876) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744817) (lf 972878684984377400) (lf 141300197744817) (lf 141300197744817)) (lf 7047274567)) (node (node (lf 95117487743109) (lf 5829855753602429288464) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060967) (lf 7896161332227578953792) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124504285399777292) (lf 140746616209416) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 62129856946281)) (node (node (lf 14161207443) (lf 8855139800492854706200) (lf 14161207443) (lf 14161207443)) (node (lf 16308920467) (lf 1130534357749841932) (lf 16308920467) (lf 16308920467)) (node (lf 135804116066455) (lf 118758396592166) (lf 135804116066455) (lf 135804116066455)) (lf 17249001689)) (node (node (lf 7896026205551422750854) (lf 116558702215196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526425) (lf 2056272) (lf 12953526425) (lf 12953526425)) (node (lf 123160135106716) (lf 9076770958549554233392) (lf 123160135106716) (lf 123160135106716)) (lf 3277079))) (node (node (node (lf 4764917767) (lf 3490139) (lf 4764917767) (lf 4764917767)) (node (lf 126456052433063) (lf 7084369473998944649260) (lf 126456052433063) (lf 126456052433063)) (node (lf 125358554259588) (lf 108862053679174) (lf 125358554259588) (lf 125358554259588)) (lf 16577781927)) (node (node (lf 9961448981879698046982) (lf 7822122127965194256400) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131403519221903) (lf 1130480481410842632) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965201) (lf 1107962482066587660) (lf 7583965201) (lf 7583965201)) (lf 111225898279995991998988336)) (node (node (lf 117108525670547) (lf 7822284261949826400280) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702591025317) (lf 1130512367651176462) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384981) (lf 118759604551736) (lf 14564384981) (lf 14564384981)) (lf 1153056760913395896)) (node (node (lf 101715094462601) (lf 7822194193255813709854) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056383) (lf 792723704772952100) (lf 2056383) (lf 2056383)) (lf 70925010280529) (lf 3178789))) (node (node (node (lf 9739988966106397196292) (lf 3342697) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 7084369475098456277038) (lf 26941055131661) (lf 26941055131661)) (node (lf 15637995717) (lf 138004547862608) (lf 15637995717) (lf 15637995717)) (lf 1925227)) (node (node (lf 11745353871) (lf 100065222246416) (lf 11745353871) (lf 11745353871)) (node (lf 35737416605713) (lf 1130531058946473992) (lf 35737416605713) (lf 35737416605713)) (node (lf 48933972254741) (lf 91269397528596) (lf 48933972254741) (lf 48933972254741)) (lf 16577896691)) (node (node (lf 7822230220957683957892) (lf 94568469331996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 1130512368053829652) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777817) (lf 15570108496) (lf 1777817) (lf 1777817)) (lf 17248952545)) (node (node (lf 1269899) (lf 100066161770526) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 891803996086911014) (lf 12953559213) (lf 12953559213)) (lf 1594336947366314084) (lf 3178801)))) (node (node (node (node (lf 2483101701) (lf 3506497) (lf 2483101701) (lf 2483101701)) (node (lf 122606218043535) (lf 131953073193006) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292319) (lf 138000521101360) (lf 12819292319) (lf 12819292319)) (lf 15638241477)) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 117659824472116) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436432453) (lf 1130538762373087342) (lf 5436432453) (lf 5436432453)) (lf 7584211051)) (node (node (lf 97316510998665) (lf 8855256889685120040976) (lf 97316510998665) (lf 97316510998665)) (node (lf 1080969475564880016) (lf 882790748511567884) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 48934106488855) (lf 972859988790345750) (lf 48934106488855) (lf 48934106488855)) (lf 7986667575)) (node (node (lf 100615985488019) (lf 8855247889082935050268) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953542169) (lf 16845668388) (lf 35737953542169) (lf 35737953542169)) (node (lf 1663131) (lf 135256305746036) (lf 1663131) (lf 1663131)) (lf 3211529))) (node (node (node (lf 11074183301) (lf 3178833) (lf 11074183301) (lf 11074183301)) (node (lf 125356406571173) (lf 1753174) (lf 125356406571173) (lf 125356406571173)) (node (lf 1153027620231151800) (lf 891820488761327684) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7449927719)) (node (node (lf 702640716170477700) (lf 6715299469142098378768) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 61027123585063) (lf 8265105220901695832128) (lf 61027123585063) (lf 61027123585063)) (node (lf 16040845511) (lf 7969669056758351577100) (lf 16040845511) (lf 16040845511)) (lf 62129856913457)) (node (node (lf 46731190509587) (lf 117657945423896) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638579221) (lf 1130538755796418572) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076770979996205891734) (lf 101166881374256) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17248985321)) (node (node (lf 48929945346069) (lf 94568603549726) (lf 48929945346069) (lf 48929945346069)) (node (lf 499755) (lf 16846225512) (lf 499755) (lf 499755)) (node (lf 6510338079) (lf 9445804919216218685488) (lf 6510338079) (lf 6510338079)) (lf 3375389))) (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 7822284272944942678060) (lf 1400875) (lf 1400875)) (node (lf 179227241013254) (lf 1130531063107223622) (lf 179227241013254) (lf 179227241013254)) (lf 1621357445551800420)) (node (node (lf 87420906365063) (lf 6346391609265000529936) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959783715651750) (lf 738675560167014408) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 96766553096206) (lf 5839167571) (lf 5839167571)) (lf 132507192107185)) (node (node (lf 117108525703317) (lf 116558433779736) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322458773) (lf 1130533258372415502) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777879) (lf 13153992772) (lf 1777879) (lf 1777879)) (lf 2056435)) (node (node (lf 828746454143238280) (lf 6715398556030482104350) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1400987) (lf 1130512369127571492) (lf 1400987) (lf 1400987)) (lf 12987084341976450695248) (lf 3326245))) (node (node (node (lf 1188963496839159812) (lf 3244399) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 59926672416805) (lf 7822284274044454305838) (lf 59926672416805) (lf 59926672416805)) (node (lf 15637995657) (lf 138005084799056) (lf 15637995657) (lf 15637995657)) (lf 15906726091)) (node (node (lf 26939175854093) (lf 131951059927056) (lf 26939175854093) (lf 26939175854093)) (node (lf 11216124826914795126800) (lf 1130537656016338952) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 102762974726248130400632852) (lf 9932767252) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16309182643)) (node (node (lf 47830836387863) (lf 116558702215196) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107859607) (lf 1130533258775068692) (lf 101717107859607) (lf 101717107859607)) (node (lf 778267) (lf 16509747280) (lf 778267) (lf 778267)) (lf 3162371)) (node (node (lf 85837127663780156267462668) (lf 105563719991326) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 972868789379727398) (lf 12684992669) (lf 12684992669)) (lf 1925351) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p30618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16d41034f278b2e164429c4f1b87b20b72413c8271146016478d4e719ce21f82792c02b09ee04bc227818b104a1ed645087b49e470d640b94f21859e38ea292c3770a4a3c2477dcefb106d3c7e31e845e9e3b17c4737486b902e2272415c8a310d617da3c7c78f1055225e45088969e3720c47464f039e0601da78cc01501893a56025807f8c863a5203ec07d000201fa78bc38104b538b60e98e2c9e2b19147374f138f821f32788c27107c93c3e26181289cf739ec4134f0d840205da785c0210a813c26322824e9c7f193471f4e8583820dbc742807c9e0f0ad41264f05906e3bec1264f038f4e205c41c8e8c9e030b4471d4eff90ea199277ec6610fd11ede31c836f0f6e39cc77a4efb90b61f9a778c8371de2197a77cc6030d653bde14f80c09deb18243324ef39dde1992778c85b10e93bbe732886e9ddb0adc12645418c2e13d4227453f8a7e163c2a04eeb89ee113a330c81710ee1982292c6410a4a118274cc039002a025c74c83e49dd33b0c02688750f4b01ec1cac85b0f490e4e1c983d107293b9e01881191b593b961b8824f1ce6199a3f2c7e50f5722643d54ee3801e002c0d64ee1801606ba3dbc63900aa093a1b5c8810f6d0d9e1b583c906cd3b7e0f785bd082a1d9c6ed82169dbb173423285389db716c42e385e69c1f01b47074ed9832e173c29e4ed78b9217aa76aca9b1da70fa41f58a549da31dcc5204cfb8062023c00880c0836b06d467d81c91aad06d60e381cd1a0106c60da801303613b3e01d823c9d9b101c2df8e529d9704c40b74ec98ae21dea763c5710d371ddc2f645658b6215942f346978d3617ec34b47f1911a1fc2762c4cf098e027407c4ec38c6e1992760c62d0489140e28185a09d7f19f435940bd812a02f275ec0ed002d3aee20f842104b93ae6316824502d6115a75bc131035d3ad62fc85fb0d651dee3bd85ec844b07cc06382249d5f205c43b47ef9d5e1fba759c6250d253ac60b583649b5f025407c4dad812a03026d5cdad1b5e1adc6d54eaf914a22aa752c1571d4905e620c81788bdf16142f74ead8b92179c2f7c589098d08962e882248bdb17bc2c285ec902b22cc1e2882310293aae1bc8ea9915a200e44f88029d4f18a422b85b50a1610ca752c5b508653a8e15482b104d602fa113c421044d082e0f8820a9d43172c2f34e9f812a02fa74ec1f703e202fa74dc4e30e01224643888a311213a661a6816e9d2f09ac00b4e6f809a39ba74ac371049d3a4e20c843a9d23038c0944e8f8f3a1e063c0882f08bd3a36322845e9d17016423048939102224a744c32d07c93a1e32986049d0b093c741cdeb0f393a062e484c89cff194c02f82589cfb01e43ecc7d91cf7228c3cf4e7990e61fee44c87fa9cef198c73ac24d1ce737ac4374e7191421fda41fce65107d39be22f8e6d80f239ae41788a10f3939a602d84c8908b227c42246fd8c0a1d7c37e85a09ccf0fb42164e65914220ba45fc8c3117e061c45b46f98ebe1be2731c5c90bcd1be637c85a09cc30d0c30780290461397e3068664900b0e843f088a110093976134809b01f1031e09881708187030c00680c69cb713540894def883e37ba729ce530bb939660f7840d02fa085a72bc6750de139562ef8e53885e39464318865103d393e0f9822482f309a418182e282e705cc00781789c9b00d43c2c62b088b0d5c1214443888a0f1c221478380121e143c14e4b8bbe39263b48e479bb22172702c3031c091ef644f87bc9c871afc31986669ad701340858e431ad53916307822e9c870424085804b008e01146a28ce31a6a0b3c720c65904b138fe1bf825a9c7b0a74283c6270481140628085070b4138ee32682589c731c842f986649c6f0cd41f24e358e2a1d62719c32d071d38c602081749c5f38a4403484f914221ba3c5c78b109e153a716c1310365202644088089c57010c00b4b638c4a115a44ace2b0cc91ece45187b290f7228443d478f8f1e22525b0cb6316c21682715c8711c53228c3ec47df807e0d7c0ba47918f221f7a04fc1f7013d0b3616682c707c9389e453844e9c4b2204427479b8faa177c3cd88669c470f2c1714e19802a06da3e5ce190f95388634e82e29c3f195c12d4e1d826206b270dc0f705c53866454885c9c2f05a40ab801682c7054c0b18016841316d410442278ba207cc07b82269c2b196412e4e1387f21102704c1f11c11384645188269c1f196412d48479152211a706c7c110bd382e45287ee9097219442547958f2a2122704c3f90415381e415885b0fb9213641388a31099229e41388a310e11a4e33e8692910f221c36b488b84d20b7a443c8a71152221a3cbc797111538161fb843a9c070ec46eb4e0184d20ab26ffc7970f5e044a6fec81b0f8322943e04dfb89be14aa6fcc32d1bef09a41fd83e49beb0ff40ae84329be7082c10383fd02e937c60b281e89bdf07cc0ca82249bdb1f5c6f5c8a10fc137a6459842b10431e6c41048698f0221a42fb4de7915e1fd644687f48fe722a43f94de58262005a6f1c1f3044d378627085109bbf20646eec8a90f95376e45887d390ca1f4a6ecc8a9114d375e1fa843a9bab10bc6e9c8a7115220623ccc7990f8d08260f8815f041110ce0f88208886310cc1dd84309ba307b42d483ed03f5178e0f785bf080e085a2f0c5e30af217826e7c39d080610c26e6c49b098d) (ReplayFast.packedGroup 6 0xf92812c0471db639ac03b50238da6198a012c02504fa08ba810c02b203f0d0c118501d9fda21c280dc32d083a0e4273cc2ff1cf2199a80cc5850a79405e1fd8e00a02b064409c5013806a017c7fe50118c420902807ce291f95403643a8666a017163c2f35009805a186c7758343105a1e44118500780ba023a802cfa10fad400e7d18662a00307440474fff8c3608bc703844e9ffb19343108ffb84b609641218df904813fe631682429fef18b41204fbd8c1a3ef27fac29b04811e2e44f851f0f1620d27f9c05d03ae023a44ace610c1e22527f8c05f011d3fbe2e685389fdb38a41184953872607141b789529fd7016c0474fe9805a183c33188711c5208bc7f3c2731dcd3f9630786649fc720dc43a86391cbd1f86016844f046213bc3f04f818c723e027f0c04b1eb13c163228059056e3c127efc65901d209627eec2db0ca609727edc13101b23ada451c2db11453f6620f8390913f015c44f4fd7882e10f27eac5dd0ffa217a7e9c0531db60ae47954fd1865a0d827e7c65704b13f362c7859709993f2e438865e9f931c5438984569f8f16542cf84c89f8b0ae435348a980be22a27e1c50b08ad3f062ff86909f7f0a7c37486969f7b3d6c7ddc8a70cbd3ee620d84409f6f16c47314cfb853e33ea7dac4390dca0c7a7d9c3cb04153ec6305865e9f5f1824364865e9f5b374c3b44fab8a8e153449f4f819ea61b4c7c04fa99ea61b4c334cdeb0cd13e9e2e9877c9f4b117c35e8ef09f4721bc7d0ce651d193e7e31b845f0c1a3bca7cec15902713e6e30586649f33185c22748778f5a21da3c3c78701a93e5e1fc84329f2b106c1104f93883e08827c8c099017d3e3e19781389f1b194c12d80171f170ccc09c47878f561e1a7c4c5910bcd3e1e1688e7e8cd321bc333c6690be2199a5efcbdd17be16827c2c5d104453e0e02e889a9f0339cc7b34e279ece18340158e269eef12742664f5380a23d4a7b6c63904993d9e3068662907f18dc369845f107e136a7a2c277067e1e22798c75d0dee1d6a1aec35d0a193bee0298efa9e0b3c147464f298262226a792c58f0b2e1322448c49d002d1c1e44887069e0f02bc00b4efb9d1a191415a8f049dcb172c6f14e998b660ff410547e581aa1f941264df39cc617247bc48a98996229616888a38ca60962450c7790885226e0d781b3083e22662e88de2909f398c2e4884e911b06fc792488183ee3a62436c6391dc921960f88df290c718e47b6485b8c123d1203fc63900fd21660f98f66900b012c402485380b23bea428c05b1eed21060238f52907b012c783452580b21492411c0591e6107ee0f681fa843307bc10c41fd83da07f20ffc1ed03fd07e60f681f8843707bc10d421783de085a10ac1ef04291f5641187d48f93208c3e447b190461ec240bc86510c51eb640b87ac8f4f205c3d3478d90b61e3241bc85b106d20ee446883c8f5f22343d747fd914a1ff23c4c8a50f1100be452802e9027229441d480d915220323ffc8a90ffd0cae440832a9023220444d480f91322102133c8a304cd1dfe450877e8bef21b42fb458390b2160a406c8510b051ff64298582878b204c1e247eb901e0f123c9c81107891e2640683c486571ff419542678fd6099a017c793005d00263c480088f0f1e1c004477f8efe00223c6c78d00113c7e0f88f289db7014c78f45558aaa3b6a784c0591e113a6e3af8e9a9d1b01647464e058832381209cc1f502711c063af8700840b07c4102420783e2081a106c1f104191a163b08684844707cc111422983e608a2110c1f30441387e0348e1e9c7f01a471f4f2180ca3c8270ac06d1c293dfe1ec83d3071d3df631b8ef308b53dee0c6801681b3036400b42b18c723da412742ab85560f2c1584f798b121332426c6ad0dd9154e2a0884d0aa53dde08e808e90af1adc32f482f8b060f1441788569eb700ac7ad4f7581d2049a7b9c03709113dc62c2884f8b121322230c63708c2213c7614df9883a37e23e3c7c7078a20be43288128fc30cec0ba44618fc220bc127846106da14640d9437b86f60f927b7c0f9062e36bc18f809b0dd20aba73ace43056e39d27b6c2b70d7e39da7b5c67d1b9921ae0158e5f114e3d6a3dcc72110d61ee203fc07f1ed339cc3324e1f8716387a7b3cebb04413d962cb85429ec70e047b0c65704ad3d7e12d825906f60b327aec4fb10be210e45288429eb7183477547e9809619947578f5886ef14841bb87e88a1337f421445038a12140a747c6371d1d38e607e8078913b18dc22f47e98c72093c3f4881710ee227471c4f59803a072403d4f5781de005a44fc51f08c1215629388498b06212444f88549eab0dfc7074f538c723c1a7a8c0990b413d3e30686331e9b1afc3314f4b821201e278bc6571e2d3d263118f478cfa1a42330c6610f4d3abe75787a69e8b1b2c3314f439cf601ea7a0ce8300e9392e26085a0800f001c06a48798b7a392a267c8a310f1132e2658591099d3cfe30b84f90e0d20161b8880500fd1ea645087a890ff226443f4e719ce20bfa79ec09101a9202e454880b0789053609781bf09ee00ac0a64f3b9e6a01da77dc51f1df53ce630e867d1e6f1b6c34a4f358f4e205c41c845c9e6705740624efb8c8a3bec798c36f1e11145e39583928a27144c2c385169e5f1cac29f4efb9df61182796c45f1e5703543d588329e53)) (q (ReplayFast.packedGroup 6 0x45cc56a8ae7004a18d431c8b011e2e2b82012c0270c1a07d40f8866510d621c456c8e111c52113c2a0802509de2bf456f8359007e05da8b9c60d03ea07c48b9866510d621c443a8e111c520e548b88ad515b2009c012844f0a822b7c2778afd007e0d7c0bb5173a2e61e7c438917122eb199c3698af0a2e707d40fb8e111c523d6c368866710ea0e548b88ad515b2009456f803f002d45c601081cd182301f43c9810f164d1b4631c86350c661ad436986d115e23c2c63e862318223d1c64e4c118c461bdc3978ca1182245be33e8e86a2db07d40f98531035d45ae306860f182a010c5eb51698c6a19928b3c079072a21d47cd5165809a458e0e6807aa2c31b6c7a3515f8bfe1a62140cba505022f0203ac049037601d2140cb0f05020f341ef82ad142d1fe671487f8a2bb0dfc771515b83ea07cc0dc81c703762f645c2915986fe06b28abc5bf224145567578078a2a7012c7765151857203fc17f4b6196c20ae415a8c0896c3167c2ca858d0b362d3415b8b608f031e043eb514f9d0601e28a6c4070859452e31b8e6ea29307d40fb8016a28f05fc10a50638cb201b48315145815a07f28a1c7610d0616828a0c5b5013a02542d083cf041544fe2d490a0a27b06840d38016a27716f40f685a90ff916061af8580a27309bc1715137883e173c0d48e4ea26b16a488d5133883e065411051318b9e065c111512f8b9e065c727512d883e0694110512b8b52446c70685dca25316a488d91279c1a177a892c5e10f63044c3d88866a247165c2c8853ca2430864147c7cb0bb90a2614783bf0511447e6ec8ddd082a43fc10c869d019213427b2c5cd1eca134288ec4e10b9a11942ab8edd0a763b7e38c817b1dbd446e1f980a503f9446605080c9024d445e2e3855d0bcd13fe26f854909fd086e20a821aa1c716142c490e2a2230fac17591108b0318ac12242e58b02127c27e42e185ca0f4c170511582be3c7a87cc3fd21f1444e07486ad061a0b8a888c2610515443e0cd81e6a21b15d434d510b8b8e17a2884c4e9027143ae1db90eaa20f0fd41d8843ea20b019412a51039c1e132a880c6a321ff10542e28768a1fb127404f50fb88320c2421d50f982ba0812443c4d3110d439e20c90e69df3180477c50f78b66398a87ac37f00d23872857c2ef215d086e6ed821a9c43032471050f38b663b5a878c3b3087d43be3bc90a4a1db15d42f650eb87f210fa874c41906161102873c3091c05439613082ef0515438e35680e90999435624e90d4a1c31a3c3468604a1bf10243b345678b62159c73150a78ef242aa295d08b0a55222644386d70afa429c44450c387fe02e4102814f02b642242c48081002e3a5c861811d013d435e05b90d6a1bb1db42f650db81d237ca86cc6a30ed1435e0588016a1ab037404f50d3865a0d92754c3791d521d9a868c1650a21433e40187cea19b194c12b50cb80ca0b8a863c3ff218d43262728138a18f16cc84450c5876e10ea861c0b9040a0ab4153815b2183189c12150bf82ba0d9284ac3f70606425285ec4e10a7542ee2378604a1730c4485bc779216b0edc22150b382ca0d92858c065002d42be3518886a10b17f484250ad8ef21102855c3b3088542a60358e1c910f221c3b450a7902612d2852c417075a10fa772c4211dc9428e20a87671bb60862850c14103f5427e1b4909d87b20aa284dc16b086542663b18c54a12f171c2ae85e8a12b106422050938e3e1d9a848c3251015423e1f785ab015a052c0ff4ee581ca3b92846c0e505c5422e42588b0a11302e41055087854e09b434850858c061a426ebc417074a375a11ec03f0479420e0bd8719072108fe310823e8757105c1d5843e9cb702a406782ed0432396c3d787d09cd7012c322807b1cd6118a012c61b004942060e88eb6a0ff188401a8240a0fb011c0818074a0f7071c81087d900f9381e01690351c0e15026f2c0631bc941e6087807ca0ef19141265075804a042473e5073872a01f2838c13306713f760328fdc9ad7183c00f879f0f3a38a46f58e4504623db41f7826105891fd600f81091cfa41623c9c07b1ad601f2162c63900963db4127832508160b143fa87929f3318e430790229e873d0c2a048a389f23e623f6c06511450af631c86648577183c00f8639008e1e7c3ce8e291bd6391411888411eda093c19283ef05760af440587ed051541be00e8eeaa0db00ec120506b8c320d2403a90698fb208c281cc03f20711f8630d87e0a0cf173c6f150658252030a1d1c42707453c3601c8f0ca0c718b40218ffaa0c309646fc825aa0bf00fc1ad823d07fe3b2a82ec03f0c560d7c121505b88ca24b242ac5bb09be215282cc60f0049415e316804308ad415603c900d872a4032829c7fb05fd414631b801f209f183c330504d803639ba825c02100f5412630786330d7e403c0124e398036011c71c5047803618cc08590458d7a198633080789dff0e5477f5043839a01f27d2c6331f49410630d8eeaa07f186c11782731b5940f60218ffca07709f417f4e4b8976392a776c63f1dd940e6310903786aa090a81ac3450c3208c2819c63d0036042c7375031865a0e42717ce2f074140be31f824ca05b3e843ce502b8c7e012c08282c1205301e4741824c9ebf01a47fe435185323d7c2fc824304820d2c14882cd07ca0df412a429985320d4411e50278522) (ReplayFast.packedGroup 6 0x2c7c79c8f81165d2b161e683df15be0a9c5da8025174a0a04562810d194307c463ed14918d702244658be3815a23c25a0c03722912bd6140867d079a0f7c56f82a70c3a3cda562c4590b3e16545898b1115e22b145974af19f463e62575c27d17b52b7e42a802495ab00d400b4a3187be0f540fb81f301f2130c16f4855806a4522361c45915f900960128af10d86315c42a8ba518d6167c2ca84c709923c543f68bfa804b0a045d280250d8628c42cf83df03ea0f342ca81f715aa31ac42a84c709923ce41538e2b0fda2b7c2558c3f1e2a2fca56fcb231e2a2c4a42ac1f503ee21547158bac95ab2e9401286c314620a042cf83df03ea0f342ca81f715aa12ac5758e2b054e2b1679c84c694632cbc57a8c5d18d607d40fb8a3122aa2f8a518c04d00363c7483a46c3804a2ef414086c3118718748b046c385022b7c5d283df0b2a0f542cd84770d863d547208e0f0ea23c5c171853d1fbe45cc6358a3118de2e4c640852103860ebc4614a31946231346228c53171a1b14290905b0dce4262518ca3109562caa518ca3109562cf2518c4ab166a2c2c362852120b61b9c3b18b408d8719d436146d1884e175c51846c3974a45dc635847b08ee0f341ea86d1087a2b143618c330dab12ac61646c38d8601f40e68bb88d8707c43d087fb0daa31e464286c3084e31f236ace6d0d8a1b546504e6d8f421fec0f88c7d084e12ac62a4c7d935e02b41804ac58b1a16542f28b27166a2c6c5958b410d8a109c2eb8ac48da345dc23d847703ee07d400b8019174a1b4458d8b1f165645c43cf8e110a821cfc59c46d1a2ee11ec23b81f703ea005c00c8ba50da231046198c6f22e21e7c70885410e7e31f2368cba522ee31ac23b8adf0956313436286d11fbe23fa5bec72b07212dc65be81cd16e12b7e7368adf22ef11dc8b9caf115aa12ac5754f2d8c3a0f6c2cd867d0c0a1d1c39d87009cdb2e946358adf050218747968b13009639b45d680790f3a37ac7769161166940ee6208bdb0d8a40ea7a0c04b1e823bb2796cba518d62b7c140861d1cda458400d8f2d009601e43ce8deb1dda31e47e9c4ab18993cb65fd8f2389562fca736c47715bf00945d283df03ea0f340fb8b2f15ea31cc60181091cda32442558c471c560a9c5f1827d15be23c2736c04b0212304600d914f1dd92eb600d8021163d2e165c28ba9120a0bbc4924ba985d60bcc4844b859206244c17c890e96bb18f4737492d87520d9242ac01f00362c422c0c03f0b011b4662683df07aa0b8c5a982b9143d118e7368462804b3cb45d28adb004a0a040f58c6b16ba2cac59386d317523c8c22c8b110c1e007c608879f0f420e54708880f10ea198c3198635166a1b44297847509862c7c26d8125089e169424f885512592d765ae917316ba0a043138f2d1e8e07dc0fa8b5d1c5619742498ba515b631ac5c28b5c973345b45c64b5d974a2b6c6358025175a45dc5ce8b9916b93cb65d28adb004a0a046358f2d00363f4c8b9914b22ef167c2ca858d0b362f7c3fa90490096011c6318bf70fda2d528bacc3f17362f6a8b9c65d03ea07dc8aace2b09193f4e56d8281174a0094796865d03ea07dc7e98b5d17c238ac2494b5d8fea41240238c8b09862d727e9c281174a009456d8f2d17322e741408ba515b600947968fd318d62e165cc81f503ee38ac00b803f22aa31345b98b851c8545663018698970b006c43a83950f2601d40dc916d1709455600d915910ea0e548aa84ab0f2601d40dc916d172545667a784ab18f13f4e35a8c6b201a3f4a8aac1f503ee38ac00b803f16f212ac5b94b8583ea07dc5c28b931c5641462558b8c9fa7006c3c98e3900f206e4024916d1fa52e6600d90590fea41243ee804700920e543c981b922da2e647e9c4c316893cb663586b516562ea47918b11003e30441ca88750d6a199a608cc1100f206e40248f2c9e472ea40fa81f70c4e38ac00b8b1f003200fc5838f23182201d40dc8f2da2da2c2a791c79f072a384443a88a31e9e3d9c59c8b350c6a18e433e8b3d16261bdc7434ba983ea07dc5918ba90c6e01347158b1f004232768aa8f6698d7043c0848b26975b006c8a54ba996222c8c5cdc04d20a12c0603c804d17612bf62cf8595098d2b9e02c886295c3024c07f8fd295bf130c0924ad980a63cb2012cba503ea07dc0128ad915aa2bac7158adf20b238a4438917495b32eb45d2828107be07d41e681f103ee38ac1538ad91622183c00f8ae110e221d471483950462304419d81b9038607245858b0700823b2a570c6670da62c9a56cc62515b204240fb81f51c562b841ca88750cce1b4c6944ae1803607d40f9879300f206e40e681c300962f645c2915917a92b6682c87f520921f74714804d072a21c433386b50da61a54570867d18c51b4659e8be90fea41240268047193a31ac2618b64804b2e94012828088c701342314025804a1e7c1ca8e1110ea199c3688e5e804b00948b9860d15b2384443886671e9e397c8b48ec30da618e46198ae11646318c6358bf71c720e047ee8b5495c32c9c63c8e3909862d6256cc0210c1a3d6c227854109de2ea457081090f2601e40dc8ad9009607c46068f2316d92b6656c8ae183e22c1c59c835902e606e40e9807b00922c2a56cc1f103e604243c980790372070c0268ad921ea05cc1ac8b9a95b32dd47aa8b66804b))) (q (q (ReplayFast.packedGroup 6 0x314c5808c4c962f1b4c01e82bb007600e40388bc103e22cd409480c304e62cf43cf83951c5221d47228f4f1ece2dac31a88a3162d2cf603c8047168d2cd60f9882d1c221e9c438807900fa3d9c0238049037218d45a28b6507163b8a597c14504612c5e5f28be917ce2c0633e86f70c463a1a15dc1f101f6043c0828c1516a2130c61386330d7a3d9c4388e29167a030a0f5c69500160b6c0f580fb021e04145188b5083d7149434a803900161e0416d81eb00f201f4025804903722db45c3916d03922ffa0f5c5250d2a00ec01c803d0f020b6c050839510ea2c0415d804b03d50aee1ca88750f3e38445e08bed17e62c9c5b686d30cfa19444518f67181a18d43118c0f0dee18120f5c60f0f3e38a41188e4507de0e5443a879d1bd607ac7cc8c471eda1af413082bb05892c065ed8bd717aa183436986390cc51a5616d8c7d0f0214940f881f7018a3a7413980fb0d2a39143ee839500f2012c5d046959d3a03ec5e081f703e20314151827318fa2f5c5ea86d300961fe403c8be50f3a37ac42086948f030b6c2928bc103e207dc0008019003e2cbc63e810f0da6031413982a317aa1fe458b8fa90d2b130c59a42db8a4a01c45e08afd0f020b6c00c8021003e00740f881f7018a0a8c5ed8b6b0c4a115c282849085b707c40fb82db0d2a03ec05f46958d2a452c62b469585b6043c34a879f16011a560878bc10b3e07c42ca858d0b3607dc71480c504e60a8c722914b17bd0b6e5e0867d05b61a525a5c10f0da62e6a16dc03b001609cc05b82db1c5239145ce42db85b620c444e8bb085b707dc0f9804d0096011c5fb8b5505b603e234ac03b007200f40f881f3018603ec34a879f00f201f4026804b009206e461f8b7517ba2fdc5c7860d20f645746174695978238a45a58b7322ea2f6c35a860f04621a541a4862318a12d2e708860d22962dd45ee907b11463d6c6178c670e92316a3c0cbc103e207dc60c804d0f022cbc03c879f072a38a443a8b3d018a45ac7614b3d978209cc1518e4517ad2cbe0f881f7165d1e0602681f103ee03ec3c08019017d1e0607d81f103ee02fc07d863703e200ec5eb80c304e61e047224b39818a0a8c6944b1783e207dc58b8be4966b07c40fb8b1716952cbe00c801f17ae2c5e15180c495cf18e40258e748a4b009479b8b9300ca2cf42928b1317ee30248198bfa8a4b00945c98065167a3cdc5978063008a09f431c8c0300362c5c5918b0b0a4a2cd45738e850c162c6c3998b38980718e4012804504fa01e43ce8deb1eda300c15b8e6f1831300e31c827d1cde318a597c025008a09f46108b2f180630446484b3d804a2e4c0328f3704fa2cf462e8b2f18063d8e00d8f14967b3d8c5e0867d04fa2cf431b8e6f175a18943484b3d9e6e0094022827d1832315c3698fd28a4b2c2c589852516793d8e7b1801b161d3d8e13e8025008a3cdc5c980650d6a3f4c7b18f1518053f4e62e8b23003641527b1c63704fa39ba79fc64510792e4e79b8fc6964f300c6048f4f17e5034e5ac8b93164e2fec79f801b01260ad40694f3f9c722c3a79bc46900493c761d483b5036139b601d8e6c9e2f0f7c1ea8f6321963c5a71ec0431c7908fe14e823e800f001c0c54e7d81d2048a738c03902451e3e3c78f3e9cdb189c15182409c830474264482f806a38f2109ce7b1eb108461088213105d034e069879c99430ad40e0836f20fa3a0c1244c9d87be0f340f881f7017e030c01d82a898fb07d40fb806d002d31ce30d802d1cfa08ba635c1c100f91f962b58490888b111412183550a211dfe160863f0fc9034e3d48deb0492034c0c1877e988f18e48274b7d8b8a08625a0c6090cc52c7e64e8c409623307463c8eed17f52c1e6ef842c95eb01b47204aeb903610a256ac60f208d20763f8881c958b167c2ca84cc90b70ad447948559d5e216a3fcc2b71ce23bb2140c1c30a3e39aa13ec025174a2c3c07f8109168e016c56d4025804a07d40fb8ad505022c9c5d28ac504fa1fb45ac80ff004a0f7c1e681f1054e31f23edd0590c1e403a140cba5004a0a0408683df03ea0f340fb8017006a0a9c0f88c6a850309f414087db11862cba3edcba5158a09f43f6802503ea07dc56a86d3160a041c0fa81f7002e2d0458f8033160e1f6c78b8b3d0c6a389c27c84f716721d2459547db80662c1c58883cd07b62c6c1b08343011223d213ecaf5004a2b145d283df03ea0f340f881f704fa1fe45938c7918e61afc57e8e41002e0acc01a82a71a5241644bb87db014e414a3fcc02503ea07dc56a8ba5004a2b1457a8b41229200cc57e8e410566215408684ab188e2f6c626903b0ff2416242acb7d163d09f642a827d16822bac0fa81f70d863c7400b803309562df65978b35160e1b4c3198e2709ee11f45954af58b3e00942ca847f098d09f6593827d1a512bae5758b1e95bf0ebc0ce8b7c958b0f7c1e683d515be0a9c57a8ac505be282c0f88979015a2c3a562cca1158a39b278ec59f0b2a16342cd8b2304fa2f7a57acca1158a2b7c5da8025174a3cdc57a8f1d17493cde7368f371fa62f5415b8be49fa72d047e98c03209230227e9c2b71fa53cde58982b716693c765d082b7178939b62618bb099432ed45d28e6d021a0f7c1e68adf054e32840124e6d87be0f3456f82a7176a00945d282810b3e07d42ca81f716262c142668017006e) (ReplayFast.packedGroup 6 0x2f6e0208eb8925b1c544964bd9882643625a3c5b5168d2cd620d8b34962716ec58946438c66190a5ebc60b22d1149630c852497530bc45d44bd58b86451a03ac01d00e92ec62e290a2975b0ff485f4ba587e242823c9c01b0f252e760168ffe973700ac7754b99807a3bda5b4c3f316d12d662e28b5896ab103c5aa4b118ade2c425c9c05920ed228e01588a283a7074c87a4b8f80ba42025c6c3ff21112e2e2da909a970f18841214b818d7618f415c86790d4d2de61fc820896a317445a842458c4e091234ac6290d292dd60218ff696e7010c7604b6d882a37746ec8b6c96e3106c8974b6d8b8a2d6410b871902f614f25b5c5a709a6177a5b4c5af22892d9e2d7842d1bfa45125b2c4330416025470b4b6182d20832496c32d02d624b25acc4150ecd2d562e0909296a717146ee8dd9042e0dcc3b34a3b8b5e28ea5a8c42101ee08a25a6c7730b7a17725a3c16b0e2a14425a2c0b921f12cb62dd85a90bb92cae5968b2b0b4106a60d48f92967b170c0bf82169673039c0914b35861e11020bcc5bf0ede177c43c885d0d3a37740bc8b2f81920862593c5d11647039c6f14b1b8bba2c5e72387669627151c6fd4b118b0a163c585c71521a12c160ca841f07192bf616f82e3012a42c2562c3fb213a0d8a51dc0a703f92346386860490af055474b424580760a8c12248418c4645ba404cebb1c9d1e9600f860f1dd11e0601c82011e323c3237bc04b1ed91b563068fbb1e151b3e31382a104811b0e7088e290fc11a560208fc28c87182442b45e580ba04c40e881b28b2b07d40fb82ba8a4b0d24118442780b23e921b7c6cf0ccd0b6e1b782b084fb018c0db41eb8c1a218a030c5d71475006600c8adb00c2020c213914880c3109c8a4842703d616542cd806100be021402d805d0a760b6c74e827c85b70f541ef82dd03e623cc45c88dd11fa05fc5c58b87056a2d120f5c2db08fa07aa16dc1eb05b6109e005803100490b6e2cf85951cd245220f5c01915b5034e016861b045d006616d801903ee07d400b80d303d62f0423b801918fa2e941ef83d5008a019c16e85251cda109a292c64b0bc9109e21386430a4a31045888021229d190e0f881f717ca31343218c728a4b07c40fb86c50a4a190e13980c48a4b1fe45ea8c7317e5034e0698ba50a4a009413e8045178207ac30e8b23003601e43ce8deb1f8e01945fb8eed22c2318a069c019174a1494012827d01a601140f5864b18fa01ac0338477175a1a543218b1316162c146508b1a8c873c8c36a864320a11a565e08f2d1589190e65084ab16a5034e0228c5718fa01ac03380d28bcb19f436d86b28a4b1b0c5e088c303d5109e0878780803300645d243a391a2071c3d287dc8033006416dcbc103d6230c57e4019801600940f583a308f6012c325803b007200f400c800b1782187416d842716d62de4087807918e61e741398deb1dda3ce45c04427809600ec00c8bc1084e1e7c3ce8e111bd63bb4292810f0bca41bc5f08c8b18e609cc79c45e580762f0430d88c317c91496694904118dd109e03c8f59021e31ba16dc04b17822dcc5ed8c41188a0b6c0878f591e8241ac3ce8c4d18a237ac33e86050dee314c321883d09862d4a1d1cba103d6192c0058025007600e401e8bc108f60e8c08785251e5a3c5c3a68c7919021d8c64243a383d6002c012803b174211ec01e80190d2a210458b81c900fa1e7c3d18e111c5220241d18c2d20822f621d1c00b004a00f401c803b0a4a166c2c6850f00320e8c5ed84f711462f9c39f83cd0b2a0f542c6843d0bca2fac21385d715710e8e1a188d1206a314439f83a318a92c5e6228be1186e2c0630d907a91a3186c81048bd960222f40a188d09603052c0a288b49083166c2c6800b004a00f401c850f0c962f041ef81f107aa3cb47078af505c63f7c47d88cb0286052c45c83a711e91a56005802500722da2292cc4116f234a4619900918dd0b6e0e48c45037206ec5cc42bb8076005a0f5cbbd0a4a2f040f881f703d60aec00c801f16710aee0f582db0a4a0aec34a8841164d1a5629282db03d60aec34a884198fa00f4620469585b607ac15d884103ea07dc34a8e2b1a5231e460e8bfb0c1e28c234acc1517e61a540258c1516a6040c03c8c1516c22c5a420c04500da210215dc1eb05b60aec58080451083019c60e884117f52c0615d81eb05b62c04593cbfb00963074261884196b2040c8a7884096030aec306844703d60b6c60e869516c22c040238b17163f040c03c4b178f3a0e546f588751eda2c9a580cb4d18f228c602588628d2b28c463c80fb0c661afc5fd804b163d0aee0f582db0a4a0aec58080fb18fa00ec0f8869510e238a406182731c8a34a2580c4c3183a1e060818b5885770b6c63e8525007200ec3068b2f03d601c40f882bb0f3e38a434a84c31a5239141399064857731f401c803b0c1a2cbc03c82bb09861a5663c8f4f17490aee0238b5883d70b6c29287810d2a00f401c803b03d60aec5d286d31602130c58b860d0cce2cbe00581f310e221d47088e29072a113c03c807d009206e45978b6722ba45b45b84b2f965e456a58bc1f317b62dcc3078c4d0c66198c43888751c520e54730807d00ea30b40dc915d17192c06369803d057600ec01c8bc1162e2f6c5b98b530c1e011c03c879f072a38a443a82310cc60d2431a863318a2)) (q (ReplayFast.packedGroup 6 0x3028fcc67f09a147de1b2803f06c547d6008800b018147ce2e28415042d2d4e20a8b5296fb10545be51f187fa47a28f7c577092547b66d681e90e8233328f5d1db006a0d828f4c15d20da43e265dc1cd1975479e38c91e588ca45ea8f1c4652163173485851e18c461a628efc69d01920b82881d10305c1322e01c8c8a8477059c11d8366a34319ac8d04c27984e1da28eec26f21f9476e1b091cb0481476638f876aa3af0cb4389870d18053c463b08f10a3ab333405e425f9bb2097c8e9c69d21fd097e20681ef1bba37645be83750192202c12f82e2a3a306940cf8016a327330c03482dc86eb103c2e28b5906ea085a62bc75f18ad333601c803b06cd330e8c982e298cf162424e8c669983330c6668ca31982333c8e7c01f0c1e08c47148871168141ae83591cca127174484951cd87d610ba3dec7cf0f7a073a85dc4cd0996126c85d4eb18e2a3ac20b5c7150b6a05aa836d1cb20da0d82811c5c5082a37746ec9022a3970d843158364a3931a5c6a551c78e32150a84cc5d1213147161fe816706ce00ec10251c3a1fa005a60ac32d18292f566ee8bd482d705ac6f051c186c6189c72d51bf8d3a22c43b55077a0ee1d528dec409085d3d066ec8b5885173d0414551bb80c606b28dcc15906c946de13082869bc315646f051b58cea1d728d9c42f1bfa465a8d8c41b1bc5226620d8898a35f1c4c38686a8a35b2bd426551ab8ba237ba44cc0c9113146a67a082869f9f0e347e78390a34f1de418d51a58b32162c28751a383d2077c2b181b6a343195c3aa519f9bfa10b2444c4d705ea104c3518888a32f16b48cb519d9b5e002c74f519b83263e128ccc5ad07da465e0a181faa32b11bc8bf51938d62096c16e5191828613fa8c7c45720ae00f4153518d883610fa81dc5c5082a0cb41c7838d0e3205ec81d518b814e07e28c4c591230f02cc04f51859d7a3e128c1c4670995460627387230e1a39a28bfd0e122fb1a143025027882a171481390fea2f7158c29f4ddb882a376a1c6c32d071945e672780631bc545de1fd8167017608128bac08f22e200cc10251739bb22d528b8c031011d45b675e8220a2d711942e684c69923173464851698cae019412c516391562d528b0c05b011e003407c50079dc6401a8aec4ed0b41456e2e1841516aa061c8135155869e0f928a7c7ff0f7d45260ca91491609452e2e88ebd045213340c988908d171744727868b1bc545261c8865704b20194110514787f608d40b38360a28b01740d951418e321daa6edc26905ba222c064869d1bb62df2888c00f036543d602f825a9bb7376c87f50d98b822f6270dc30704d2386a5f5c68f17d5386e2108e1a9bf715246fd50d182fa0de2616c5b51859432e2e28e58a18701a47b250bf8b9e19d42af84650922122401b808f00ba03cc858cf250a7542be7b08e1504aa01a429f50a39c2a44142655089865a3f4c6fc875f211142860d9832f02620d8284ec3d906d1426e38c8bb09c371ab470d509987a20cbc849cebd1bc542261968df9083a1d8460150838cea15dc3ae50818e2a05941b3507d8c9e1cb2468cf9911a20d9a83dc57703d141de38c869d0ed52ffe1fd8bff06c141d633a84908d17063475e427184e21a12267c4cf0d153246648853aa0d72074888506588ca122a82dceeb1475414e1f68a3aa0a300f4287504f80b6018c0f04c27984e22ca824c465099541060cd846d0a7d40ee5ac90279bb6085a811cb592106085a810c57703c9403e3e082f71fed3ffe0b2832f1f253fde40d842e9c4343fc7108b7c96a3065c5a84ff597a22f4c6fc4fdf8b4637d27ecc76104da0f927e9c3fb046e1c4c1b14fc38d3a1bb27ddc3c706c937b633a8dec9ef7064c7bd4fa982f604ec03881de9f3308dc6ffc71306cd1f466ff87d09f2706348644ebd81e63af27b6c41104313d5e07a8f569bef07d41978df681e315840f340eb81e203aa7b3c23502c20d9a610c0cf082230827a0c7f10f893cde6d7800b1b593cb615786e9054d3c8e1fd868f046e0aba78bc06904b13c362db85a08b3f07dc2cf84c7099a11a407c4ef782aa059c00b4eeb9bfa10ba758c3fd1d613b066ef82189d7344f47274be98abe2fa274ec3d907960d8a075c0eb002d3a160a880169ceb32141ec83cb1cb539a619887008f1f1e3c4514e5b86c60d9401f82409bdb15dc3ac468589361a12694c32f002d32860aa80169923165c2634c8b80760da2642c2df18de0b8a640c03d0925319e2198c67041531e601d901098df019412d4c6780720302631c20b086600e46d64c5d88ae124a62dc10b1989315e19883e498ab2ffc1b44c5387ca09b43024c51960e3962626cddf0851311e1fd834b204d311601e8456988300540d94c3f9bda08c261bc05f04a930ce18e8d52985f15b42894c2d82d608325b2c5b516c9309e410842c9843170c10c4c1d880e086260cc31f1aa5305620f83e4982300ec7fa4b8b87fa2e2a607c1870b86085a606c1650a2530265ba8241006a124a601c6050e4a094c1c74bff87b20aba5fdc34f055d1c9639287290c091aa635486ab0c092fde1968fd897e70ff42194bed8b9a13325f5c3fb060e08dc13482a897d3119429f4be78822396a5f2c413215d2f865a290c28eff01443bf483f820e20fa5a0c639168115ee0f8914085cb15ec1724bdf8096458a5eec6372045) (ReplayFast.packedGroup 6 0x1b3e94b846508ce130425d80c90eda174c33a8bbd0dda1a1c00c860323ee124c2a2874f0e6e1d0447091c1078e0fec36780bd11e20d9c70780c7072123861e883d9065a0cc484c8c8521c223828e0d1c106ca3f4c346817109d618128fbc67522b32d8c37648f18192349495688f311e223e445c88fb01ee1534942460388ca003c301874f0e824b648fb83cf07f616dc2d084ed0bfa456296cc00f0b6e4572301c00f0cea124c31285b725aa0f3c1fd86030b414b5600785b722ba010c02092d50e860da296ac00f0082010c2db836122bb0f74198915ca59f15dc957c3b503d14a5e1fe806701921db496792d50a8a11d43bc874f0e824b5c04a80ed01de4abc10592970b464b3296bc3fd1a523bdc1b252d5a59e19d43768b6309254b4e1fe81f100ce0814105834d0b160f9404d8ef6a5a3397494c52cfa59e1d3c3a091c4a59f059c1fe86750dda124c6228204a59b10548ab4cc582f60a3a464c8c911bd238606185a717aa27fc4e792b9198a3514655810b11c123265b488c8a507029c4b35281a3fa03125eac5bf22ae49fc20885dd150225245ea885ca0d727545b4896c9f3b0cbc7ce457f8b5226121e0d06b078215fc93f8411143515fe94089bf138e15fc4e0506ba2ae4a0c4df89c720d6270280ac32f2029457e2fc915ea0a303140b69050a59706c409c52c9880e10ba963c7090206041c65752c591ba23e446583ed1d991c3e3878e9aa5872dd4287835f0a194b060ac80169ac3124c22886989a63124c233850322fe1c3c1b24d259a8a34946a48d311a9a33146b08caaa57f003400580f8a57b0aac4798d451a9612b46624d75814e02a44bb4d6180962b52629c8f3018635146558d491a623534662804b15aa12ac6928b751a812f161fd8c52977b16a42d289b6976b351c6ba8d371b0633947c08d6097432aa46078ac2961f00e47424adb8f822da24f0cbc1178a2ed45de8ba115b62784587509f87f6427a95dcd830c6e35b2622c6251889180e34c860309d94a0694089c6a507455c94152b987da0fac4ca4cbda4fa238676688e11192237c20290e4994732f46518cc901fa32ba651c101020a328a95bc7cb042d32f66718cbd0216329266fc3ed13091c2666f87091a890a3e2df828f042d427684e81e8a56b3dbc1fd83169a0334046c4878f1ac14ace5ba925d09254ac60b081511d7931561fd803d00823152823cccb1b0635d46c38d371b0a32c44f0c6090096411a4e7c9cf13c14abe6a28d4109563312956d2ad1992042465752ad821a043c6514c5b9a8a316c655509d82a205847ab4ea39d460aac154803921394aae25d86fca553065c2b0853aa54f018c032838ca54b1224951c6250d31284647b8c0f11f923ce4798a10a5430ff40f8929f9a520f92943c8170bbd27864ea89e105da239a508ca1b250e284294ec43111e7282c479529b80c6016c0f2529998ae45fa94bc8dd138e0bc44e05283a506271a4e7d297139e0bc446f529785d60bdc47052958b7e101c949c5df0f960862948c7d304314a3e26a88dc8aff10141f58261239a15fc729528d960e0862945c41122ad15fe40c857f10154a2620291cd13b94a1e17688f8a24328a45179121138d4a1693f82f711b944862e1840d22414a0e93f928193820bac4df527f8b7e101c89044d18b2e134293dc39d11ed23ce93d88f294170bdc1788a0aa4fb0fac48545278b76149a620c011188149ee17588f09c4337646ee8269060a107471052798b6a2e3293bc5870e0149d607391308027004c0058176a4e7039c89951ff8e1647fa872cb691bfa47323f7d0e50fde2f62938c41f164d49be2088b3ca1830ab401f90c0a4db15bc935c16303d149a61d684429647174420d8b22a4cf0c949205265833209441c950d1881a43421d1c0210745498e2da820aa377496c8dd52618176497e0ad8204a28b48048a2525d806a023a92dc015002603e292cc4c30911495e3148716a19f0c9420690cea4ab161c76e4de99bd22d52929c715216549460cd805b03cd3ae62e78eb8a49f05ec38c80c90d3a49368918bec96c316d41ff80bb16c1476620791d8a4271074909522f882e48ba6d3c2c11b4d492e40c91cca49317345b6524788e201ba922c72309ce14e2921c7230e4e43828cdcebd2336005a37ec6550df943463e7880321a1490613083ef0f1148fe1fc8fb8a1a30c941cd90d0a47b189c348523b87360de291cc7c11749424620590908dff1bfc27483389ef316147bc4c278812309a275c4eb0e0148de39b87410e0148d63af833707c948ce6ee8dd91c4147662e091d8a0b70fb482d523188ca1242917c3ad0879431620d90c4a45b00c405f522b8bf21aca755c1811d5548a61998390a44f05fc0e752259bba37645be90ff01921a7417352238c961812910c3c90721487e6ec8bd886830d04143521d9bbe303a90dc56b0eb93aae207871f1d562d5290cc25105b90b1e1638f7ea42f37745be5215806a090a909cddd1bb2408c1ec8e20a4231cac0ce851715ea45ea907c7030ead48361f885ad029607ea905c4030859388620a8e20a41300cc0b74c0f881a303a903c4e11db14816324872c9ff3010c7fc50cf830e170c1bc90cf042d480e1858419087948060078013011d47fe3888604a3fb00ec01c8360a3f73c4c5b44709820a32aa382c7090be61c12888d1f52222)))) (q (q (q (ReplayFast.packedGroup 6 0x17ec37383070d0e00643468beb04d20fec248834b097613041e883d71a6117ee1838d4e8137089416980f7017a1db404d86e70dd215ac5c592bf1d3e23c438a80c91be238d438c924322d222dc56e409b844a026c033856b20e9026e11282d3017a03dc3bc86d50dd615ac72e8685257e2e2c74f8f2301f207dc1fd8e350e4a108c6ba809a8a0f164c2ce84c685a703dc05e822501921de428385fb0dd60b4c1678b8b0afe1db44e688eb0a8a1cdc2ac927f1c664482475d09b1c6917ee11280bd01ee141c38a8b8b23aa23c4064876d0b4e2eec2a28df10cea213471a8719116e1cac8af854511d617ec6b048eb9cea0f441e38e5a8a0f1de418b85068137124423380670e5a03e404d8c568a0f02f411280f70ef21c545c591d511e203243b685a7177615146f886d50dce38d438c88b70e56441428348b7976222dc2a588ea8dab19d437642c987ea3a4a0b6c5a911b503de05e82250e2a03dc1fd82c906c60d9c0b6909885930fec07980ed046a3af469491b881ef08945c5877901ee19d42b584910926119c229831701ee0b2462944e587fa30b205ec77901790d2e248806708ce397462b8604817b02f41d4834b044a1d343a786e909ca0c1c211910507f61ce45c5919d20ea124c60a845113c2019c96844e589ca0c5a1a5c74d044a02f45c586ed18de0fec3a7874d0e721c5483a849308a6019c2338e9f1cba3cb41a586d498df1d34376874f0752089405e915f18de141c272d0750926114c2328f571e3a13762728f9c817b0ed41d480f7220a08945c587790e9e1d3439c871501e603b405e84dd062d1c1e6bc8d7b1aee35fc6be86110c861bcc38344dd87f6124c60a84531a523a7c26e8f2d06d2056474b40bda20a2e2c35a80bd0dda124c60a84531a521b5674d90e0817b441456e88f30daa4acc22980bd1a491c3e198870e982b119c32d4bad83e630525b3c3f316cd09f60ae8bad03be0cb4197827c9ce73bdc2194d758b9a0fec72e8ec518ae46526a7c3fb01de09a480b82a9007602fa695c0a119970fb40fe4caf876a05748f690f89957189c34c4c859af235dc69a8d7b195e1824319865f1ce61bda62acccd1b592306460854d12451b566558d4d1aa2353c6a48d410c761b52283cf37257e23cc2838d2497c717bc1064bbb8b7a177442e885f1bba1f045dd4bd589d240525e3cbc7131a0bc44c34bc785ee0bb44cb4bbb96fa232256ecd471962361c69b8d891b06012c305886292b3257c404cd831962361469586670c1220224abc95912ae152c55b49598a9a151c4ac495f9f56257c2a58acc9267030c66548b59b0632c46c28d37239e34aa404c01f20390dde2de85dd10ba37745be88ee8593130403280f71d7a20240cf8e14844b1db4112877920ea19d42a285770abe1d3c3a0848d05920fec1bb86e9060e10a4301c0c920ae169c1b1832f1d7a167e5ea89cc8853010c62a437787f61bb4312918f20ae3a72164c2250cea123483a87410e9e15143bc876d0d6a0cec5ba83670082456417486e9062e03dc07a80ef059e4b5c05e8bbd258a35d4660422581921db4033846708ca180c17483770ef22ef421482c9060e167c2a285770e9e1cdc3a08bd5044a25944e385bd08120fb49478e54844b0fec0768d291fa60d940b884eb0449167e30182c9060e2bd421483770ef21bac2338067098212ec2e984930b3e22d482b92b4916b0fec0f980ed1a523f4c45a836306c21c349588225844a0f4c8bf48b59fa60fec3bc86eb0dd21db414d82911c5645fc3868c5709d60d9420087190276054482389330b7a1d9c45587c11ba228ca2cfc30707f61de41da83a90e721d0c45a92b51cba167c2118237253122d61fd81f301da34a426e8369044a05c409a83d71e19137611b82911c5613ac8bf42c986ee2ef43bc860301921db418b80f7190a10a43018779062e0ddc07b86e9059e0b2416980bd0dd6119426084bb01921ad419d8493208e2dd466084dd213a22d2508ca111775283e5078a1522b626fa499c9330a9a25fa45acd7517c622d226ecb7513c21db41da8f1d15ba174c5de85b71aea168445a8bbb09ba07b42de8b7d244a1f3442e87fd0942177a56ecb83178e2efc56e8bb7173e012456a442986ee180c37586e908ca130425d85d308520fec1838235257e07cc753874f0e82333474e82ae9d4f4b54249442986ee2ef43bc860301921db418b80f7085232162a292cd139910a63bc83770c060c5c07b85d30dd209c416782c905a62ef437582e908ca119c26084bb0eda1ad419d8493007a115402080430b6e2784823860525564b3c66092d50e1a35d41f38759072e22d45dd9225082a1efc40c81fb085223040a18922977722dc2a688e8916b235c2a688b4963716f458d43778c061bac374846700ce0ff43bc8c5b06ee2eec24987370e824b5c04d809501da03bc342820b256a0c5c2c382371cd218125ddc77907fa2eec07783071a523bdc8ed4bbb87fa3a9c64243778dd6019c2328c5b0ef20ea439c87430e9e383c2498c8501ee03bc16982c91e3a4a845dd8bbf17062b745d18bcf00920dda642c3fd20ae3dbc0768ef721320da262dc3fd02ce1b3c102849300761d3c3a083668d9f0ff40b3803d0409180e26084bb0ba64a5c36785770cea124c37686250d0e0064301845691e34ab462d46cf8ef21b3a470c32f22b9) (ReplayFast.packedGroup 6 0x30c65192c48e13026c384489b8c52115a448c0cf2515216e2038b3c8e0f101c7334429819e3db21a5cbed08e2224211bc779168e0d2c04d82370dca1bac26587071be207a40b083fb08ce10a2383c34b046e0c1c372809b0dd61ba45a386b50676132c57a870707f6119c232849311fa328c14d885b08a21c5442b836290b70cec4ac4707a08e0a6c45a4237968e0d2c04d87070dc208dc6f881e902c236241fd86ab0853119444d8492846f2d1c1a587070dba1ab404d842910b646bc56288fd046e4604354485b8852216c57a90748e0f026c112834b168e2ee4376870711a2132a383c6ed0d0e0064347868d1c6a1c943839103084523461a5868d168e119c4688492977335f47e6864b0ce21cd439f8d4e968f0ed4112834b168e0c44183809b0dca351c2658af51f9a1bac37486b50e860ea439c84231cd22ee437284cb0dd6119c232849312be11446984bb986762ee462388b49a8f164c2ce84cc968f2d1c04d8d88968f0ed404d8b4708521ab42328af511fa216e6728d4710b634da5a3c74d0696026c2338fcd168e1bb26c4c4911afb1b8426548098b9a14ea383c3fb2306124c870833118ae0a541b086951d3913068d784c086971de4404870703d205746be86e50d5a1b7433a8df10696124a6bec09b0cea202438381e7099601ac0f4815d02a205846f8849320ae030c34a8e9d2385226e82b889a89a3163c2684d61a56e177a680c6590c0933065458547151d329655e8547158532165038c6f8a8e280a5edc9fb0a8e27e2508d0571bfe115a499c5bf0f7e1f046ee885f0432041c2ef480981361ad450886dd0dc21b942148809171624cc83a846511f92026214907508ca124c35a833b20ae23f44044a119422026c26586b50cea2e2c49984650186328c47e4a119422026c26586b50cea11944af893291fb23f42a588b8926732c46728d830cce21d41ca8e391265284604d870711f73de41fe820b17e600e426591830cea124c2328bdb1137115c34a85fd0eb20d8c196872c90af0f64198917c8e0f026c38386e50e111c1e44d84ef044a1d3439c83a90e86026c35a833b09961c2470786e9116e1c1c1d48e0f17160ed419d846508d24acc78e80c3194633042568d1310ae32ca44dc3b50e9a1ce41d4874301361ad444d86dd0d5a1b9486688b7085222fe47d854d1171226e1128779076a1d341d4839701361db438482e90dd20c5c159889a916f0cec45a8d891b160d545ba86f31a01226e2658e0f0d6a0cec2328469256622d46428957086220646ee84d51421215e0e188be8e1310a448046039c3e14e2214c709258e32940878ce2844b10a42b5842911361b9437086dd044a1d3c3a087370aee180c5628235046e0fec23484c10d520d3c2758171002e3a5c05982ac89830fec5628365046e31ba214c89b044a1b941fd86dd0dc217440f99075092611a425c91af09822b1411b86a90ebe0cc41b285030851130637286dd235e1ce42148451116e1aa2214c42907f6415c26082a910ae427a44dc2250ba2026c44d87410e961cdc6b086e9099a165c7348d758996460c23a8d3f1a613586112889b0ba2026c3a59183099a1bb48708597066248da44dc09b1136089269fc7131a7d353e7348d309a7f08dc3174d318c0a09b48bf489b8ba20fec8c1867520ea1334249846508d2165c24d849d1136415c69f86e91a621d0c1d484291a520da471682229a7f1bb45a388d091371c5444d8cb891a31a3c82b8457008223425a3c7430e7239a487046118b7a3952112c6110ba2026c3bc87150cea15ac248846508d2226c65c84cd0dba1b942e887150ad619d4248846508d2226c65c84cd0d5a124c2288c09044a2d1c27186a89973165c2c48510913705940ac889b1f09184604d86110dba1744266849b0dce34fc95184930e821a643138cb89a7f1b742e884cd09361b9c3a786990c4a124a308c09b0ba234fc3084d4387e607ea69fd1b1044e0c5a698d0571a621c3438986049a63174465c4d25a50e22c258bcb170bbd33c686f876711f328a42058a1a91e7127426446118ef218442e8809b0cea1bb442688f319e215dc6f187091a7e107c45c927b11f133c633a85d109262dd48d78cb99bc632be1e883c706c531be19886a898a705740f44c2d885e47341f68976982b012c43646118ba2026c8d88227062e026c2e891b1044e0e5c3b68c150d3a1b843a183a90e721d3c1da90cd0c2130563a686ec8c2323cc85f8c151b5232e46d98db11b6e33c46d28db5020a011c30882b10e3e23f260ac957253a10245f5c5bd1f592eee2f089e19ca210c2475c015001e030245bc3311d350b4e2588cc88137026c16984c30dc21f922cfc13502e10b4e04d86e50b3e1b8416986dd0986180e248848d0e82415c562459f8136130c3a7907489830fec75142d38136130c37087e501361b9435686e10dba1de416984c1098603243b68caf0b4e12442a2855f0b3d17ee3a092d685a71de404d86e50d5a1b8436e82d30983130c246834ba0ae0892169c2d3195e0d2a25dc57709210d2e1fe87790136130c35686e10eda124424690bf0a8a1d0482b860302ce0d9a169c09b0dca130c35686e10dba1de439c874f11e6351c6a48d4b1aa2350c304851d1ef9089606192bc81ef102443c409b844a15ac04d40bd999a3a7a04dc225017a0b4c04d80f71716)) (q (ReplayFast.packedGroup 6 0x40d25eac6c50ff12ee600d8f4a9743007c03c4b47809601e259ac29b18f12c5e3228e8a96171cd439d8d5c95bb3bac6e84ac58a8e2cb2517cd2521bd28a62df876f0bbe391c5ac4a1b87f2498a508c3f5195e10f2507c5bd162d154e27a855293c30fd4657843e92b31a2450b492d88363ae247dc417075a10ea468c17d081a0a3a45bc3b70ef2420a440c00d0016022c936477b8aea1dea41fcf13042d20565d28f1316791dfe1928eaa88e70be48e6442b865a0e9c859436985f210aa1a5c261102a2f620b8c0651c7505462098b1a812f1db4239809702a205c41b482e908720c3437283a9107e02d408d83fd1ef210cc0aa84cb1716169c1cb834b0efd20fe1fe81230416039c2f7842325a51dfe2de895f0bba27845194369812e05c43a6874f06d22c2c094436982e21d343a1809708e61bb43bf80b5015e39b409480e306d11d2e2d7918a8e13014c41f46e9803e4592373c3ed17711b761fc918c8d5f054c7c9468d87fa24b2292c0290a4917ee1fb8b3489d70fc489f43df81de477219bc33709d509c63578270879b0f7c00c8687079a0ab2230c05908c105e620a8178842307bc108457f805a40fa26ec5c5223d13060318fda86d30ff477b8d2906d111ce0b883a902e213043a784730dc22c2a239c09702e21de4239831309821d3c07480e7084604ac1fd874d0dda1a1c346868f052e006462b849108ce1812260c4730bf6025a239c1710752025c239830d0dd61ba4372817102a21d3c26080e701c6037408d90a3208e48c424981b112be114c26e80168983025c23986e5061a428c0b8877902a21d3c39c87430dd61ba435a8f791f9a351c09184c1084622dc2bf923112bd15fe288905106a62202260c5d1164e13341e883c7093a322c062423787da08da239c097025605c409480dd08e615143a6857e88e7025c09480e902e21ad43a183a90e721d3c3a6910515ba1b7445b438d83ea48d20b8c171012e0c4c748809702e20c4c3bc812b0b4e0e3437086dd08e6151418980b1016e435c2608d2902b23f4c62e44c581ce04a2239c6ad0d3a1db4262438d8cea05c404b83130ef204ac05880b707f61bb4343868d0d1e0a8c14b8019071a038c2658d4708e62344870870d195d0e362d3876d0252032407380e9071a34a42a2836306c21a54249438d871a455c4e645fb862604a2262c38d071105c60b886e50dc2025c3b6812901ce12f426184c50b4e1c241e0c54509210e36204841314350e262de8e490bb905c60b88097071a046c06e80e301ce0c5418686eb0dd20ba40a886b507120ff462d8ca104090e2619d83c115ea11941c4849316ea256438a845325820d9a1c4c5a70eda15143a0873707122e8475b832d1f7638ca1e0c5a70eda124424685450e821cdc2af8b75195e0d9c5d08eb720610e3604b84cb08d211940b8830d15ea3f347bc83150dd60ba40a8838d012e132c2348123171602bc05a85fb11f50e36091838d24e22c9c7c283d1078e3104940438d8b4e1db41c683c1092600f45088015802a03121e0c7410712333478c81ae871b16f42b58715258638d42888caf0e323ca41c683c1145e1b56514915b138d0f062048c2d1032376467843898b7a1db42a287370bba0e4c42e88671bba37644108389081247345074389968e257472c83c124de2a920b8c09702520374071812b07120ff405a8d2902e241b21c4c0970252037409583890daa1b9c2bfcc8101890f0672c8a7710b629ea0b8cef72501005600a817087130e243438097158a037407180e901ce03242a2876d0ef21d0409580a1199a4b5c2bf83c087131d2c376427d87e607f20a8c27d02a21b841c48b0b89861242384c5bd0e111dfe095809684fb1d3c1c48151098a130c25e809701ce1514372876d0b7a09f45a2857f0e13177442e911f139909f607380dd0ac61d040958ccd04fa03121c4c1510dca2b120a8c097076a054407180dd0aee07a4112c1611d09054604b870906260c3437586e90ef215dc9188f791f9a2c2c6fa84cb15ea0ed407d876d02a249cc0f481e7024604ec0b080c5012216f4265877f044a1c641c48bd517b637443df8dd921bd2f6e81d896497ab40ec5ed477f99ca34dc3bf8d86844b1d647198713078e08920a8cf791bea132c1da812303d2079c0b0815100d603140db849d0ba213325d0c5bd0bba21744338ddd1bb220845d08b47257246f25d0cba125723b325dcc3f314c92d1e4fd8b5513e12b1609480968e1319d43848097076a1bb40958df1188a124a47ec161046a0d82468d29f18ae11cc3024709812e1c241fd83b50e821d2c7b386ed0252038c06e812b1cda34a41b14709876a1de404b87090d0e04ac09480a1012a032407380e90b4e23440f481611e6523463b68545078122d61da908090af004400580c48e130ed404b86ed0e961cfc095812903d202546668f32844b119c604849310ae089211bd19f03f9089634a8360813705445ea409781361c243728fcd046e1ba426587790e6e1d04734874f044a351c7bc86eb05d215143b688b503e20ff41058bf3238a169c0aa834b08ce35d423a80c118ce025c26686850b7218142ee862f10ce0d3c41083e5062e100420e8a0f239a28ca45ac09b0e121b947e682370dd21de439b87411cd2089437582e90a8a1db445a8d750b4e030c6518cbd124d22d62d382e9060e) (ReplayFast.packedGroup 6 0x1d843af8c4b189e189c328860483d7077435e81eb189639b431384f9095e2c842998c1704e62fd408682b71cf107ae31981dd0d7a183423e865f10e23844255823d1eb607ac59d905d161108f62ce85930b16166411e41eb8c66077435e860d0cbe21c470884ab0a8200045e18e6d0c4e13e42998b1903d62c522fac4f303ba323c6248e6d09562cc2297c2cf1a8d14a62558ad689e72ebc25481dc899f017480044b18e3e28b2251c04b18b911ae15b86f687030acc15b8af515c5092e01a8bb2821304240259028847315044538e5e83bb00d43b083e10b3a1d7c1f1859307ae162c62c8c431b6e31d425181dd18ee189c34884f921c214cc37e8c1f0c6219445fe82df190631ec15b8f4f10de11ac6f58a1d0e3e092a0eec4a304e6310c01a8c591b6e31d430685f5006a31646db8c750946310c0ee86cb183e0a6c59541dd89461d7c3b0803518b2194430282391b6e31d41c084f31886199c438886f09622ca414d8c7f188638444518b7b09622ca42c58599099e077429744cf9bd630d464184cf1c1e30e45fe44cf983e31d41eb83dd071e0e44036865703a204c486b86da870300d462c8db718ea13cc63f84a304e6310c306852917fa383c0368f5506da0e045ca8c830de618d42678c7b114a1fb460f8b5b0d96013c32f886f10ea225c1ca87210a4231c423e8af300422c7a267c60d099d14a601a8c591b6e31d425182731886183429485f598f6133e33c86b70c86133c43845299b6e31d430684b116520a6c60f86cb19e23922279c03518b236dc63a8c430ec216743af83e30b26162c315905d0a661bf43028b7b0c62194463d86b709e61d2475144f399062ff43068c351b4a21ac579847d18e1128e62184a3165212bc2588c76895f1d8465544a3806a31646db8c75188639b401d8ecf18ee090419d862b18fe128c1aa8b7b0f1e17d437986c719061ce464344a3806a316401d82410c5631fc7368c7718862b4c61a8b0d0a8a11f42b885770ad6128c257855f15e629044a08a39147e16f40e084f3109214a2586cc7f1886162c2cc852f98e2143458641dd879e14bc39b922f03b917d630688a30f1e38442fa8fca8a2b1d8491e44f98ec2189c14e8698887b014c44e4035806a2eba0edc6470a0d00d63b0875f006a1884742403583b600d409d858b0b3210f43158515095231fc27c8a38887b076c5a181db0952076c21e8c11165510f631b81db006a11641e783d7183e1b2c713848909f210f25a1c4a918e92cae2588b2883b700d43b083cf07ae076c63b86270d321a4414e86b50cea31d431b8e2709ee13e4638843d98fe1d243a0843c83bb0774643423d991239b459541db847a11640ed865d0911076e11e8459095612245a181da847b08f42558b4303b6323a5a1c7610ebe39b43138b310c0a19b4348423d806a08f42558c8b1ce22cea11ec3cf07ae18ac3a4874109562d0c5998c9b182208f25a1c761079e0f5c736869916860a7411e4b499d0e141a01acea720ba16642c580350ad6143259dcc991cda2cea01ac035176d2c3627a8a388db70ba4047805b00be2d2221ecc87047b10f40eec5711d3500d675384590ec212a425580350c42076c34886db0a0d076e31087610ebe2ccc6088c250c0a19343238c07008b3c1464b4035895212ac01a803f08b2122424681db03ba01140638eaf161a015c7554045895612a401f823d011e01147558eaf9cda2f0a755cf9f166108f682e803f1d55077601f858b047a05cc0ba8b8d240100d622c8e9106aa189c11e8b33091212340ee8035017205ca755c3cf0b16020c96b80af04153a9e5bd84a909562c265bf8e6d16113a8e1ab91a50e2d1e2e0e2878a9d3b0db428c85e49d373b445194e95809a00740e3807a904f209c4514035806a0d540ec8e93a40205d261cc371145928ae602871907ae0f7461c838f06e228aa748c03f206d3a2e31087610ebe3a1633786049cef0adc50f4e1f9b6e18b42998c051c3e2dd250ccafb15c60f841eb82df14322b926dbc6211b6d286615b8a188a5f1d7c32a852e9ceb01240e0904a9ce3229c4514d01a01a01f232bc131002e124c2c983d70a62075475b80ed1bc514ce3b0875f1a010e2e61d8d971932199c43888751c220e547858c6b19122e5c299838a86bf1b4c35e8c28848b0d7c122438b8ebe195c1c5872c9ccf1b4c5794e5d906e22726a7ce5d0cc61b4c6a74e5d983e31643288f4d18f539262618b5a9c5b198c7578b469c3f09cc69b804b184619446498e1f16620a8c6478c750d76043c3fc4e1f9a6e194464982730096308c08487f90d8a31d26ffd02d1eb1086e5ac85c5043536de3b0875f244536d601d829b1b67046c6d64db1803600745844da9980e30546cb4da59dfa3a5203fcd370c5a1d842ce83e30b26162c37e865100fe327c35b8d9680ff34dc3288da5192e302c304804b00fd369635b86bd18ed362600d810b00f114be297872c9b0f1c9c29c4d758396153a6a7c6bd183619446144d378ec21d7c31686049a4b199c72186d318f52d265d18ba71ea62d2213fc27f045d33c602882b518b933963b990de997b1de41d9920299431a244984c8b8c1a3b0a63cc3f90409319e28e86410e41317631c8e7698b700cc7384c2d87ee0c442204c098d4621e25edc4070b7e39523dec17d1cb20e6c3de42338052186411947d98fb2))) (q (q (ReplayFast.packedGroup 6 0x13642ef464982f61c6429f4643811a314a31ac4d50bbd18ae2de8ce48c2b391c2ec45f58836419a2f4c3b1059114ce18a90b68a5f0c542214529910a1eb406a451f8b6617a213fc61504fd14762c284328a0f16fc2068d6089e710846f144af87ea32f2222c3f508810e2e204842c870312b46b2437d806232021bdc6351f790dc61be837a86bf011c082807885bf012416f43018c1e198a16fc01f038201ea125c3f921d108f66878d0d0bae345a0f5c1eb1a1614846b841eb8a3e147468a41dd9c1a17620edc5b10bcd04263078bdc81f319f4915869080ff00b42274045808600d463e9062806b2edc01a8045090600d469b807f0caa12ba03fc10901f201fc32e80351c6a3fe2084c0f9008a00d4316858b0b32393412540f9a0ae00d203fc045006a12145df404581f200d4316804500fe3a4408481db03ba36dc70f8e3d191d077601a8d370c62318462f8b771cda38f4323864d003a2c9460d8c6503d62fe20edc109006a18b403f8e911ff20d5c02280f91a6e18c45ba82730ec21d7c0ed8c6118d22ddc7368e3d0c160074592850718361b4c27c8d4f17f221cc43a8e870ff60e5463282ff22a201d41598b5717220dfc88241db80fe00d423a838b20ad042601a804501f22dd41398d3715f22bbc7368e3d1b6e194456b8ae515ee0d7c57d810d070239e203fc045006a34dc31687610b3a0f8c2c983d70b160f740ed807f15de2ba429986fd0ca22b8c1c78b0306e2286203fc045006a34dc03f8659176501fe0ed8507008a00d45ba82731a6e01fc70f8c5f18362fe4323804b17aa319203fc1db0a0e011407c80351a6e18c403f8e6d03ba2c9460d8c3117f2006c3698109009621b415b8c6d0c9e31920eec65d0a0e00d469b863116ea09cc31680430ec216741f1859307ae162c1ee86fd0ca20e3c1af8445047a07746098c3d03d62fc20eec1dd17de302c6928e7910e621d415c87fb072a2d3c180879318d606e40e3927b039a2e245b78c010a6213020eec04b10da30ac3fc8c9e80ff00d45ba82731a6e31846128c3b180e194403f804b0ff2325a0edc04501f200d431687610b3a0f8c2c9858b1c7a318457c8c3b1b6e14cc37e8c8f00fe36a2022c045006a38f407c8bc2808b11643b080350ebe18b45a480351a6e01140ed8ae51cce1b1457b864715f5076e02280f90a0e076c36986c503ba325c6058e6d1ec613ca0eec0351a6e191c6478c051cda3d8c59841db8a0e03e401a8d370c623094736904d1631011607c80351a6e01140ed81dd184a308c7368647163240cc61441dd806a34dc02281db0a0e03e431881dd0c8e193c6478e6d047a39ba0eec2df006a18b43b0875f1e0a3a1464941db88b2076c57b404583ba01145728ae31e0a2bea022c0f9009a0b7c806850700f2006c2798e6d008a3092283c0f9021e042c6128e6d163113ce58c8f05166d0b7e07c8c07181639b48198b1483bb197407c80351a6e193c0ee804d05be301c5f78e6d021e08f482a42df806a013469b864f01f20b7c5d3804d021e3a3c5a342df8cba00d4316801d047a39b46cb8b7f10da3a4461d423d806a18b400d8db11d2211120eec0351a6e193c7fc8ae3160601644368ae906ae2bfc7d18bd681f300d469b86310c5a16742c9868703ba08f474580f915ee1b2430482df15de131c329900315c50b7e57283e107ae14cc3288ae30dda2bec16f8e7681f300d45ba868707c20f3c11e82ad0a0e13cc01a8d371ff2010c2ce859307ba166426486b100b6046404a80f9011e38ac95885159ef604e2283c50709e711e401a423d806a34dc279803520ae16742c9823d0a2a15ac72084908a2b08f401a8ff920ae34dc02183cf07ba15ac1c5849124a638d439487271fe245145d58b83177e1edc5d144af8c9e141a11ec03520ae3fe431687610b3a0f8c2c9858b0dfa11d41c58e3483bb00d469b8ff90c5a1d842ce83e30b26162c038823d03ba19b482b849107161bf471a444596622c5459f8c151639077611e8071006a3fe419d8d3720ae0e2c22286b9095e124432881dc895f191c324864d193e323461e8c0b039a2012222c23d006a415c1c584451a6e18b425784f39b6e076a257c0710ec216741f185930b16124429986fd14563252222c65d047a01c401a8d3708ce12421c5c0350c5a010c2c585990889092e7488510847b01c401a848108ea1f9482b41dd8d921ae4649403589e6092c6db803503ba1d843af823d1896323c01084ab0c1a2ccc2578c970ca218143158c990716301c31c804b09f230946da8b5f020a459a27cc639021e1b4c716438b847a1d7c3b0824b095e325c32886050c56326401a8c4b004236dc64781dd00da22943f68c2516be043c369804700f21e7c1ca8e1110ea3c2c5eb8c891b2e1cf41c544af847a092c6db8c8f006a07741f083d70d3a1af42578c0715ea13e461286ed05c6043c07488fe89f308f412584af180e2bd434e852e895f08f40ee8c4b09562ccc1258db7191e183401a8021009640ac4318b5f1b6a309211ec24b1b6e00d40ee875f1cda189c27c8515095e43842998651047a12ac5988b3716322c543068a30847b092c313853309f236dc01a8c49047a305c5738bf483d70adc08440359d1600d45d981dd09e617d40f58af915da39b429441eb83d608f45e181dd0ec21d7c73686270c0a19442558b36847b) (ReplayFast.packedGroup 6 0x33ba679c4ab19df12146b347db8da61f6a3f1c64500b22cf43f18831049e3a7458b4ce5821e339209ac01f040633a404a8bcd179e019400b813516ba392c6b84ce585823a0c8a946618d7e18cc0878b5d0cc235c40248cbd9eaa3452655c4ab074632866688ba31a0930d60e481c31a0a2e8c68a4b9f860e3802096c223044216145cf4005804204b400286c30f3e01ea611c50518892f5e0108f4296671dcc4ae4841860a049c20e8b030d5a1074182826905ba09445eb884121ae07d41f283f707ce028461a8b030d3a28cc59989cd1dca290c4c28a410b5e134c07b4b33948626142d781fd0f7e2edc9094841883a1d7c18283e1160609a416e884118462ccc5134bd7883a0f24199833521ae2f5a611c3fb1845327e1f68e5285b70fb440c881b1bba1f042f181bf03f5015602a82da99170ea464544b98b2212e25bdc75f16f50a5601a8294977300d48314b318b5a2cc25abc03516ad1ade1fa86b68eff012c5dc439b87361dfa5f3c5bf17cd326e01a903c993300d47af4c97806a3ff264ac76f15dd133e01984ce8a7b173c29e4233869208ca649c5c50429323e01a90128c43188490a43e1879e0f82646cc412221322e20e91d69913173485d4c8787fa39ca470c6a91a610f6e1ed88e0988f00d46234c83875242221a8c03506a132061da92528e030cd4380455789c2155c5f74c7f880e2c6263ed21312f12dd63b98a328ec322d45ba87608ff31fe42ee4c7b878e2c9a571c3ff15c531de5be82b921fd04061f684070b7e201421781011d81033e05380ce95bb0fb456e44b98b2e12e429c4611881218425d7c3f1147518463b9861095ef11945d747d189b22bda324c4650c91033e21480cf0fa131d61d7921098e31a8c8134c6d8626049a635c0e71be531a63958edc98cb1f042754c618b7e396262fc3ed233e466262ecb7d23be43fa62dc5bd0ed131662a68b7e95d31a7457482b9056e33ba629c3250695313e3e3908e989b1ddc8794c4b8e3e30ea575c78915d5312629c853b0e3205ec7544343868639840e58e2e988703f465b4c3da44a206261dc325247530e61cc90ce986b107413482e303e20ffc1f28333066a1654618c0b30176005a615c06300d63dc2614cca1121530962a68a6a98470cb40fb875f006a0f844208362817f004400580be960f2c1c10b4c1f865a0e9c1b24c1b880a0bac8724c178b4e13545ed4c1582fe152c1474c1381ce3e12606c42101ca0882605c77d1aa5302685884cb02f6301e34e9026980b378c8bc8b64980716ec5bf453d89d2068429e4c018a962cb25fec5a9169910a62df842897f30294145913497eb0fb4052900f04f92fc63b98afe97771dcc5dd4bef88ca20222cac2690b292f5e1348b03060a165616e8e010b2a0a9a5eac269016603bc87e4bc9876a078a294c5290d4d1b6e1f686db07152f0e6ee85e2977f138476e4bbb88122c6a150c37f186d0a5614a82a107c92ede3b88a3288c7007c08784629767022c0428016975f3c9476e4bab8e5606748bd4ba7804e113a5d1c095007237925d0cde3173f0f1c1054b9594661dd452145ff8bfe0ea419686010bf2300a5c8c67d0d312e2601486631c4e21c40a28fec80ff186c27b807e963f011c58f46f98c362cfc73d807e8a031be42808716970735fc674810519692dfe2d285dc96f70f741e7803506c21c5a1b8c5bf256e176a12bc65305a20dc412b4b778c72012c307801f16ee093c5bd807b0736407415e4b7b8c1e3bfa5bbc6390c1e3da25b7c29f1b652d7e0258d6b05812d6e0828e6e96af00fc7fe4b4f80d208741c38e1c96931b4c0878d008427084c8374b4380ae3e9259fc01f009201ea59ec13103a200cc3614b378732482a599cb33166e2eaa59dca550d122a8259bc34517910b060258ba080a30b040288c5c966700d45cf4933880e0fb42d481fd0f8224cc7fb4b31828607e2595c2fd09b239520fbc41d04d20cb46fc8df703ee0f348fe8017254e4862594c3d907960d8255fc0b51e0d256e62d8017015e05ba4abc95712b51656313916e804b1654012400395b2000c7374ab9801e3b824adcab9157e15244ad4b25874e406a590c2e9163b0e5c9094b1985ee473257dc26915f52c560729132961b0cb48114b0989b20bf45dd4b0384d20c141714aff87d22bfa324cddd1bb2178c3248ce495ff0e7c2164afb8842423257cd27f1d9a0ae41c4438b87da0e2a57bc76f18112bb63b78aec95e70c0c1534a31882e28c2577c5bd17b12bb62098c0895d333cc6d38dbe95cf34ec6cd82c119d12b9620d8c2c95c702e41534ad782fa141a31ac5bd0c692b4e09d81fa94630e948184a2b882a2cf250ec7790cea1d6a1a5c4130695286633a86ee91ff1064185843a90db1a245f243e187c221b207bc77301ed14be1d8852e914f313442d472187ea1c82336c66d09d513ce07284f2912f12ac2548cce910b101c2394873880a10ba169cd5f05a635e2436c035055121ae046812890c70fe421d47cb8b521f2a402c5a907da2f6a3fdc54b0f6e216a3fcce5108591f9656d885e8f7b05143de47cb8bb6383427547b78f96176a3d6c0351ff51e3e20f819520611d8638a856f18191ca618a90a68e430e947eb46c787ea1b1a37ec5cf25511bde04681e88db737f40fd46c7865a0e941b246b7883643c2336ce0d0bc1195e20983888ca3)) (q (ReplayFast.packedGroup 6 0x1bc6c9801d005318dc1418d70803b000c0008d511a0a2f345e780291a76120c65a821d003a34b4021862d05322ee41a88c11048235c4032806919a20a446748d1504ae03f40dd8280843b000c10e87491b3d087668285251c5221c40378fe51b2501166c48d7e80530114696821d196a01bc6c98d050052000c23a8d7f1ae201845ad8ce8843b120c001404580023544021862d04822f341218c47182233443c28d9f000601bc6c98d05008a120c65a40458c16012c0118665056221bc43a836d1bd60e54126807b00f238e415981b9037603ec6748d15043a46ea001c0011aa201bc6c98d05179a362c0018cb5008a35c413f8d5b05060a8469680430f0a2ee46cf8d3b0c161fa2150c06f1b2600046a880451ae20a0c6c58003196a341430782a10fd234ea150c06f1b26000c65a860f000235440228d7104fe356c1418d05003a3d540368d15114a2bd40248d9b059e35fc5c19044850718e43198d3b1b3601b4452427f808a35c40378d931b16000c65a80011aa2341413f8d2d16ee22541a18d3b0c660db46cd82d11c2909fe0378d931b16000c65a80451ae200046a88d05179a2ee469d86391fc20e5443a8ef50cce365c35a829d1afe1af47598d9a808b34140018cb500de364c02680451ab601d67478e94808b01bc6c98d051b16000c65a81c9003a011469680430f0a367c3058ee8808b07243d240039b16000c69684791ae201bc6c986370c1e341444a8d5b1de601bc6c98637006e00046a8889f1a2a3fcc08e843d19d1000e0008d51105e365c3168c1119a212b46bf40018002120c0018d2d20ae01bc6c980011afe1b4c0228d711b1618dc0018d2d0c5a010c03a8e4d0482367c139860b0cbe21bc732889f1a2a3fcc07d86d31cf20acc150825b9d1a34ea03ace350485011623c8001800233a40378d05196a007402280751ae232d469d804b1b2635fc08780790f3a37ac2358ce480eb32d40228d3b1a0a00746778d7e808b0004674842700de364c35f900d1a0a35fc00e810f16ba01d403e8d711a2a071c7aa8d5a80070004674806f1b26341401487d70c1e34ec0018cb504b6365c312804510e238a47228e6104e6356c5c88d7f0cc2366a022cd93008a35c40848d7e808b364c261804484b71f5c69d8d9300521b2c13f8e2910e20c0431984268007364c0018e2910e2183c6bf8bdd15e1000e82c8e451fce3342000c06f1b260004696860f000632d423c8d711afe10f47778bdc80070004696806f1b2634140148b1f00061e7c1ca8d971c5221d43128e4504e62e44022cd9b0c661afc1804003800234b468280290fba09fa000c06f1b2634140018001004600746688cb504b618b40218bcd00be011473687ad1ae2365c3298d9b1702397444140038c5a010c0378d93179a000c65a828300be01143d68d710ca6014c6cd889d15c220cc668887f1cda2e046cb4283800632d40378d9304b734ec7a987e7106e11e421e8d70800701bc6c98d050206046c0e381bb1ab634540018d3b1ea61f9c1ca8b4680070dfc7aa806904aa096c6b882b30c62000a08dcb491afd01be6808d7f023633a4029806f1aa234140838459179a12142408cb51b16007478a81c91a7601dc3cf879d1c52399422f845d0be207ac0348e3f1936356c80f8d2c80df12040374281a04a366a037c06f090a32d2037cd8b0236341400e81c900de33a40388b831a02011c03b879d1cca3a348128d3b1e02366a037cd051b16072400e811b19d2011c038806f1a2a01ac0348d711a762e0c781406f9a0a362c0e4801d023605ec0388d8b050211dc037428199d2011c038806d1ae207ac5c18f3a8237341408d806300b6019c0328d15196a35c469d801d0501046e14184771ae20b5c6968485196a2f3464d8d3b0236341216bc2d71afd128e3a38d5a85af0b5c69d8d051e423544014848508ee32d46b8810f16ba109e3f68d9a85af09e46bf42c599e6356a140c281050712046c5427980c2364c2428cb5003e12046c5804b04f21e746c4807b186a334213cc0611b2611dc0ebcfa11ae1046e0258dfe80c31f5c6a8806119a2025408d8b991b2e1b240eb8cb50c72183c331886f1f422bc20ebc06119a21f5c6a8811b012a2e646cb86c90c72183c0648bcb0096007c5a084a310e221bc43a8e291bd60e547228231049e01ec1418279064a102c3f582c51006109c61d8d710386042e23a8d8a80c303243eb8bcb00c232d4025810b15aa2d7a030c60f0fae354408e803708f235c402c8fa51b360b5c24188511b1635c402c860f1f4a366c3eb8d5118e6356c0eb8fb50a7e07ac6d185ed00c131ce31c8853112a34140e88d1495e311e46b847d78fae32d45788d7118e611e46b34c739afe31cc6748af11ae233946398ce90fae32d45788d710c7e1b142558cd11fd211fc6c94ce58986366a639cd7f1f02364c5788d710fae11fc65a47d79a1a364c3eb8d67009635fc0878ce518e6366c25482731e72365a686c7d71ace186c00f8d0b89f235fa3ebc04b15e235c46858d930c721f5c7768f531b36130c6744d0b95e2340623b8d708faf37ac3eb4cf38ea2362a3eec7dd072a2c7a3a2d0350e8a367a578ccf3196a2bc46bf4cf39afe007c677c10f1e291f5e00f860f0f3a1f5c4378079045e0bec3314af199de2bc46c94cef9df633a46798cd100623e8408c87d70afe) (q (ReplayFast.packedGroup 6 0x7465a80031a0a071c0dd8d5b1c7e345200ec01d19a235fc00084ab1acd00760008d67179a323c696861b00be38ec32690f5083a0db40018d050062007479087ed05b2046457e847f011e35c4243818f1b16345402b8046803b33a400e805508fe35c202acd15009e00046b38bcd191e34b430d864d21ea0db40018d0508b2011c026c4871b15011e0f5888c803b2f346478d2d0006341471f8d5b0002359c002c4872012362a001c64d00022f345e780030a32001465a848700be43d4019847f1b1638ec20e81eb026207442678b8f0706005c2608de304de163c2c2859107ca027c100895b06ba031a002cd7f0002359c0028d2d095212ac6cb8e6d19a100160238d151afe000c00e80051ab500760008d670c3600845e581c1003a0b7c37c84ab1b3e1e7c3ce87a109be33447148e65101e12a41178d97094e127c139873f1e72368c6cd86c1009a041476d84db0baa175c4248526809b00046b380210c3608bc13984a91b2e3ce46cd803919d215fc04a80fb026a0312023cd7f0c9a00046b381311c7e01a478b8d5b056601346b8847b1b1607340238ce91746006a023c0011ace00840238105095601ec668879d00721ea479e8016809b2f340348b571a5a38fc6ad81310002359c6bf802100e2116402684ab195633445c1803900f2122c3cf81d50d8500763ec82de800700046b38003207234b40168e3f1a2a007465a84871b1611fc6b8805708ba20c47088541008b1d1c6cf401d800640e46968d7f000b00046b3802d1c7e34543a687511b461d1c6c585d71b3e070c2a94003800632d46ad80011ace2f3400e8d7108f601b47078d8b1afe2d5c1b681cd1a5a01147908d510956043c6689043174600e43ce8d1503ce1ed40248005031501160008d671c0e367c65a81cd1afe2e0c82187a31c4a1cfc6d185d70aa100760018cb5009a2f3400e80651e421fb45ab8d511b3634b431e84631afd00760018cb5009a00046b3802117063cd403c400380be00cc71d82b3000604c4267847f002e03ec06d8d71012233a40298f2b08b9000e02f8e3b0566193487a841d090e362c0198d5b0002359c68a8391038a0ccc00b809108fe35fc6b88057000633a404a801b89563342001c45d106620d43d58e2501aa13542a84001800632d400084851b2500060018cb51afe006c6b88001003a34b402a883710ea04246a88045115234ea022c055106e0112000c01d1a5a006c6b88003196a35fc02a883710ea04246a8860f0002018408e8d3b099e3e1c68a8b431b35015600e8d2d000632d46bf84831b16006c6b886370002227c21e8d1519d2133c08e81191aa21f6c668401d8002007482e8d9e803b006c6b88637000632d42418d8b003a345444f883710ea35fc7d88faf0da6365c71e8d50803b18b40018cb5003635c431b800100822f345e7813100ba07447158091003a34ec04782410486417c07d8e97069e0f941c38b4f186e33a41598ad8803b000c65a80010262074400e8d9f0c16017400d84611ae1007628587de8037000c23c8cb48007000c6c98d010002000c6c9801d1a5a40e46ad8bcd0082015468a8c991a7604c42408d8b039a2f3c0378ce900c62e8c6f28cd1013a006c3c98e6b0f3a14646f58f0906da06dc10f850320ad01be00e8d2d0006364c5e680010082015468a8c991a7619142408d8b2072356c0e6806f1aa22cd46688d7f00362d6a037cf3f020641cc3f340558002000c6c984811b16007469690391ab60734038817b03ce015429f81eb127d015600184771b25007600f80031b2611dc6b88d7f003a34ec3228b5b04f233a200ec0010006364c2408d8b08ee35c434a8d9f003a356c71f8d1503d6070c0268f35167d007630c801f0dd20d148344003800634ec00e865d00e200046bf849100aa141482b8d2c80ab000c69d801d1ae218dc00f8b5b19d2019407e8b4b1aa1000e03a8002808b21d400086951b3e182c15e400380e2000c69682c11afe01845c14003808a000c00040458c7200046ad806f16ee35446968075008a334414d85811b3e182c7cd805510de34547328ba300e22e0c746807d1ae2073408540758c7200041ca88751f361a546cf404580960112037cd5b000201bc668811b1a7618e45bb877f1a5a0e5482e8074823700746b8804d0fea34b410e80691a2a070408d406f8002074c037801d80da00720e9cd5b1a762ddc696905d1cda367c6cb860b0d9601546788d15174633a2037cd711ab601bc10e80691a2a07040e982571b1501be6b88d5b00de366c31b8d2d003e1fb46748b5b1afd087600e821c84af18dc0008c231afe365c42a9078843b00040e98d8b0a0a415a0e9c0710cba0f0203ac8751f36367a037c637000201bc6c581cd1c8621bc43a8e65072a227c76d87931a2a01d467440fd81fa22946cd40fd803a35c4038865d092201be02680010a0a35fc7d290330c1233446228d96803b2f346bf801d1b3618cc35e806f1aa22ee4696801f060221d41ca835f19d20b3c57a407597463342037cd7f003a11d46c5865905d22d240008041039a070c6ad8d150262074c1bf80171d7609740759138803b35fc23a8d8b0cb200044528d51169207340e18d5b1a2a074c1bf84bf1d763f746f140038c5a3a42000c01d1ae200046ad800300de364c6828483196a013403a401d88ea000a000c0011aa2) (ReplayFast.packedGroup 6 0x3c5a00ec001000a32d400d8d5b1ace39d468a80211afe0d7c674807b1b12071c650401b80060004002848d1afe009c6a88d67196a008400d801d005221d41ca84a9095601e46cb8cd109ae00ec5c14029800600040138d510036359c72f8d92804f001465a80011ace00840168875072a2c7c67480271a76000c6c9860d1afe123408784ab098601e403e8cd11b3601243308d151ab62e8c01440458a3a393a016c0031b26011c00186671b25009e0008d67000a32d401080031b26183468540059afe00b46cb80051aa2009c69d87d71a5a000c6c980011ace12ac7c08cd119d20a8c773402d800201146b340278002359c6bf80270952365a013c0031b2600146a880270c6e35c46bf86d308fa362c3198d9b0002359c33e866710e2384471484ab19a239b4696802d01a6150413991e11b3d009e0028d510006364c01380478da635fa013c0011ace000c6c9860d0cc621bc7328d7f095212ac6cb8cd1004e11f46b8843d19d23fa477382a31a59009e0008d670006364c013860d0cc635fc2558cd10952365c24f88711c22113c2d584ef1c52017c0028d51179a362c244823909e22e6c32c8d9f1a0a011c69680d304622cf47f4827304f609d419d8d1519d221643c08107009a02340ec88dd1ab60cf4108404d81a609cc31180310fc204cc7078af5083a3c4434c40278002359c013802d19a234b4736804c800b00046b38005009b365c022c4a91afd00164178d2d008a366c7c38d3b000a000c6c986390002359c016804d1b3e08e46c5847d00a9013636f8f48808b00046b3882f1a5a00b40018d930c1a18cc022866310e221bc7088e291cca21ec06982731afe12ac6688031023e3fa48fa8ce91db601446b88d3b08fa196487a8ff11b16096420e823917360acc6cf8d050d4e188c0ec8b3d0cee181437d8390808b000c6c986bd1afd00ee0008d670006364c306801d1b6a2dbc8258d2d00722e246824029838e341200ec04b009232f469d401b800600a46c940058002359c0018fe31b25000e0018d3b003634b43eb8d51003a32d40028d05007607640008d671afe12a46cb84ab19a2047c67d403b800a341400d8d2d003a32d40018d3b0002359c6ad803b1b1611fc6b888530fc6345201dc01d090e32d2002c01b1a5a007465a80011ace00ec0028d5a8077006c69680011ace1d446c5807f1052224c27b87471b3e0d24382401b803a32d4026801d196a11fc6b880031a7600046b3801b207239340308d04803700ec2a2801d196a11fc6b8907f000634ec0008d671ab6006c28c853f162e20c441a8e111c4a0114682905d0262133c6cf90d70c2e13d45d38cd0808b13dc6ba401b803a32d40018d3b08fe35c40008d67008a341400d8061904e367a00dcd5b1afe151400d8d510e7e368c22185ed0da1006e000801b1acd01166ad80031a76007465a847f1ae2191483f862107f600046b38bcf20ba367c27a878b1a2a17945c78f7f175900ee00e8cb50a8a11fc6b886210676000c69d80011ace01740428d1503d614fc74688310f660534682903912a6356a00ec01d1ab600046b380031a76018401d8d050392012c5eb8044807700ec030801d1ab6000c69d80011ace40e469687d71aa21b8c3a38d9f00ca13d46cb8b9d0c3a09cc34940658fae35440008d670c3615140258021179a2f3c6cf84f51e162f5c5ce8825105a06e40e18273050a37ac3d387911a2a33441608231026200e407d833b02de05d418d820104060acc16a82cb0a1a09241f284e306da41c201dcd9b0076365c33c80011ace184c0018d3b0c7e018400e8d5b009600845e58065207234b40368d9f09ea3c2c5eb8b9d104a20b40e18deb10d21e44126824f0dea08c415f9241100230ea036c01d094501960018d3b00c200046b3803b1b2e184c682804b042500ee6cd8061003a356c0018d3b009600046b3803b1a5a40e468282131eb2185c3ce8d9f1bd60d5c8a9823f1aa100ee6bf8061000634ec02580011ace186c1098d050fae35442558cd1053e00ea030c2c5003b000c69d80011ace008400e87e7072a20dc5ef8d8b08f6015200ec0031a7600046b38021003a209441687a717be362c23d81d6808f00046b38b9b095212ac6828d97048a334200ec0031a76012c0008d6700ca01846b8804719d20074696847b1b163c2c6cf905d1a0a084c2f88613107a365c6a8829d1e7101960308d71003a34b40018d3b0002359c2618d7f1b36454c00d8d5080c3007469680031a76012c0008d670042208c5c98f091a2a0acc1b6806110721e9c74a807b00f234140dc80fb007e04c40328ebd237501960388b8280c3000c12d401d800634ec02580011ace0e8c682801d0f3e38a40698273007635fa02ace8d1ae1011e69d8d9b15ce40ba01dc0011ace000c69d87d71aa2008425584a919a2365c01c8f3916de366c8158ce8803b000c69d80011ace00845ef8d8b08f635c40018d3b200a1d12001c047003a32d40008d67000634140158bcd00c201546ad8b011a5a01b403780650fda325c6cd803b16ba04ac6b888b908f607a2037c01d00c201540368003008e04a483d88b880db000c68280011ace007465a8d7f00c201546ad8b011a5a006e59a801a80c335fc65a810f17063c846a84055803a32d471f8d15009200046b380470006341401580770f3e38444518044808f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17561f48b368337066c2ea462d98620832314d0e111c219c469f462387fe161c274807f086602ec0ba460b8b7e182c2ef461d819204ca075c0eb0c370274309c85d1bb243fc34e8b590e3237748f9817b16fa0324309461782f62fa2309c4651ec9182e324885c8be33a5c1e780168bcb165400b40eb81d6169c31a811b90ba376420485bd0bcd03ae2f289ff0ba6046c07586b509b21df411385e905fa30622f4c6b50ba6169c3be8aed044e157c4a48a7f0a9a3632075c5e9023644dc1ff80eb017645dc102803f0be2089c30145f187fe174c2fb85f1156a1df41cc860987723572075c5e901d617dc075811b226e1494301c951153a16f462c8867104229d41788dcf152917de2d383e90812135431a861110ce0bc44108aff129d17c61348307054d14962e782810522461429283d322f23a5a075c5cf0842378c72781a101d517a62de9137013a21746ec8aa9081e179e2af81d88bcb143c4e645d58322005a2d5c76f141116560c8814f03c515fe8bb857e8b23158400b8bb3221d163e762819b1921160639d848e8aff057404d90f90166005c0cd857b8ac62f222a9c76f126115463b7896282370ffc2da855900fe046c21945418166321a293d13d1d2e0f3a292c3cf22790a4614082908a3b1dcc4934515873223da287c4a70a1744bc1e89131032e03b48cd8239221114162df879b0851140e0198e928a0325842a68aca89ef336466a876319ad0d0670583e9080a09841a0924089e3089c54040d781ae1a8443b866484af0ea480d41b380d206ca022c42104d20ffc253804504ae03ac7bd91891bc501160c6814f0089139e20d84e38ef243aa067c4d5019d136e2d483ed0c21135e5768a8e897f107458644ab8b4e0122253c3ff24c1128e3a081e8890f0edc7024483a18a0edc8d3918c890302cc2c38515233511ee1fb83b711fd11d618185e888d71e342fb44638c0217e438b91a0821f0fec0f9832d032a107c8998fd92562043a230cf132269117e0ae81e2889f056c05d8c78887b1dc456844278b66011a201c75f1c6d0436203810c87c309ac8e843438ae246d2169c3f70685015602a82d281830df40608dad1eed0f3e24e918687830bdc04941b39bee37e40d943a385fa18421cac7790729044608b82b902210e561888444870f0e74628410d880627ca080c933020203fc0869294852b38041538595066a0a521c1c47d09950e06882825500d23e52084d0e1021101968bb8df521f205742c380b31ef601941e8813923350dfe8688e5886eb10241798dd517b10dce17984051ca90dbe20a81ef1bba37641ba880a86d31de450e86750de23cc4377864f21c10d7e134841d1bf2376c62b83e104a643821aec3ad24250d5e1e5922e86a31f945b5434f86060ecc16443458f9a22ac5ac91f30e3205ec518434386220cf63bc922e86032afc92f42df8ada04d216cc54524990b5e38a86c6859f1c0430242c58e4e1c8c30242c189c2492214cc6a9229508061d688a083a710140e941698b82309a08dc20102d20a645d18b6500ce046a15fc62908ae1b3c38b42bd98f6082215dc09503c2413c018801685632ecc0f442a182ba026c87c8abf033602040f041d98ece1da438c869d03b10a761928c488133173c5c584e10b6a07c414e8de10866143c1038711078e0f3c22985011c9e026489e429d8b9e13840ab8169053215ec89e801708da046a14cc5cf09c216d40f882231bc62e8489e83d71ea10a468bb8ebc850b1de4188923e8507065c2b1815d17910a0627481a102aa3e3a13fc3b704f715dc50e4279831e066455f412d825a036606f80d884eb44cc12c80d884b7106c3454257884203ac110405f84b2107c2da82211bc6067c2c88abf00be095a12cc0df2259095e70b8f1e849f0fe420d8c04849b1de435b42458ee610b2121c3151c2509060bd9220847f14845ac4239829e466a118c2fd20b508be2328edd043f1cd4248421d811a065c76c873903cd084e38184fa842311944048c912162139c27486e124b21aa422a8ebc83d712742448491006e44f20ecc4651e4e45aa0ebc5b30bcd074e178905a838304ec0f4414d811a048a09ac08d03c904ce2328c088237173c85e410f865a0ea48e587252061042e204826107d62baa084c26907920ccc15482bb173d041e6ee8dd918ed04161798775100903f604e80f59c1a2eba077cba5229e30ea06ac8211b9d034e6ab83731a1d017e55f8fb3013d015602a805e818f0fac1b4409d8b4e18d2049c3eb0c210246137809e810b005c0b781750166498a03fc3ff041501f638f8bba80f7136489440798cfa47e203bcbb7148501d608c917080df188c33f860480db081410383c700cb161472740619cb2377c6e7405f912e331a02ac2d3112e0e02028c22716460c62026c5710bd9012620987d0808f15c4731403b82f6471a016cceb1886334a014c6ad2092119407a80ef0ab2089c01384e10b9a491429c90bd0e5600a401691ff0c0a1144289402d8d5a3732014c1631c39009e27085590b9a11bc6c340218ab22efa00ece0f0c05006e377867d0de100161c3838307c9000e02780930f0d00060008d670006364c0138d511afe00141ca8875095212ac1b78d9719a23efc6d140058036356c0018001000a12346bf80271aa2359c65a802106be39d46748d15003a012c69d8659059e) (ReplayFast.packedGroup 6 0x841fb820b0b0e31a401083f70416162c2c4858718f245dc292857f0b9a46041a781f10c161c9c30e84710a2a46ec5f680f91d6a03aa30ec57f22ee149401083f7041631e42c38e1d17dd182e2c38679215214e20bad25b257e05d201fc03f004242541b54609855a189c153460189c2188a01fc1f100420fdc01f82690606106470288fb0e721d3c2f8c5e91db9145e12881ab0a2d17a62cc86ff07c914ee00b8c31013d0f3e13583ce807f00fc51045158a861cdc29d403f89aa00fc2d385050b4e02165768a08807f00841fb85cf08362dc472791790c7e068463c8085007e0dac1348af286d7169c26a8a2115da290a0d6c56117dd00b63568a1880432dd4010402780e211942af9074804306b401680270041046e6ee91f2804306b428a855f0042046c01685e9076a0daa2f4c8c11b1914560108188835b046c493811b0042360426c8ac88117134c5764021805a3e9c0d680210ac6022a0d6cfa7005a009c0108fa7005a157c33a85cd012e119428a8489006e06b22a0c489006e12421b5c54f230215041b5454f8e2619c43ae45418e4e23821b5c7570eb61c4c33588e0811719d428a836b0cea1454045411b8236240228ac465012e13d67b980528237008408d85a709ea0fb451d87c110be18d227ac5a709e9046e08d802d0a2a009e8c080270c5211444704515844e00842a085a709aa16f428a85de8a83153c2a0458f85fa28222a7c85f0f82414a2a0c5a90c69145642e8dd90a1f143c4de44f589aa157c30589748237046c27a450f95de267227ac021177a18d2277c5bd0bbd13a61788872820316a408042118b5216944d541a78b7a28ba05fc6010bf21c9c38b87528133158404c402d89d200b40d38021017e0842274c1a7005a1464232855f0cea12442448d731b2a00dc22b86071ef909760b9850f1a0d069e0168021034e0974108c559042213a488e88e689d3169c27085cd0c6a21745b689fe86ef1354282421184220dae01485590b9a119433a8099248a122422886a88423084488e88ee8423135420485bd0b4e177c42f88670f822084829821084bb069c016855908ca19d402984530911084649c8bf11341069e010821104ba00b4045c5630b9a119433a90750912022c0d383070dca0262108c25d0ac600b40cb821084bb157c01685cd0042119433a9075091200dc02981ad835a069e82b84570d1e069a0d6c6e5011e324403184ca834f2134155919d0a29014e23285cd042244f407688f2805b00b427084ef004214642ac8fa708ca3b745f7872b017e36346b98053106a38942a781b91dc6069c7658d0680a71174746845b00a634f431e8ceb1fba36720d3c8351c4a153c0e58608817f13842ac8edd0e562fbc232802709de146437e81a1034e36341138d7304ba34f474688351c4a153c30481cb039a341c9048cb680af05ec813402d804211947d3802d0ac609cc28c8057017e06b401684651756008447785bf02f6249c1bb8407160e0fb446d40bf805a11945d585cd035a065c37e8be90b2e13a4264892701da2ecc25d83771615015e5f78be909d206e46c68d731a2e015c22e8831106a38942a780bf1b421ccc0f381e3011605da05fc0bf09ea341c6b48233808205da0d6cfa7031313546c0402d8042174c0b9858f0abe00b205fce111c52228c1198d6920ae34ba016c0210ba600b423281730b9a146439592450a8200041b68fa71b1a35cc320845b106220d470888110be2319a016c0210ba611943be8d7302e6341c6c68519005a345c09781bf00ae117441a836b0c360622016c0210ba616dc232877d1ae62f445e98d8d0b9a491428c802d0bd206b427485390b42126c162864d0c0e3df46ca402d817e018c02e802c8bef310c67545e9844e17dc26a85e90be72aec2a6895c8be317cc3798b9b1b42495c6b4458f8a1e15063be8d068a2b3e44264450f917a24aa236c4910916187c22b43778a2a23d214ec5bf25250a46267848a8453491432983390ccd03ae33b8bc4813311942c7407f881221744338b5310420912010c0210abe03ac03f8099124e1024477891907d208a4216839905222482114c5bd0c92206204cc0210abe03ac114855f0e320264477429188ca2eaa114d04124aa18b204cc61d176101fe287802180fe05ac5b085b50abe03ac1ff80991d4a10cc042846d004216f40b584e10e56173488e88e711ca238c20483990539026603f855f013101fe07588bf01d6169c11485bd0bba21744338ddd10420ddc06486930abe45dc148872b00fe06ac0d185f0852319fc38c807f02f647cc477407f8a7e19e4236854100fd08a614881a901d6169c2de867f0bba1c64433882104521a4e49384090a4f231c57f89188453157c114863f07fe149c92a820c845314f42e783ff045214fc891867907a611b4618820d013e3bda148d13701d60a442af85a70cfe1c643118edc8cff2c6c5dd840f123518b61ff815d013618b233cc587203119de1ec8bfa8ccf3f64326466588122fc2331cfd31789198601a91548c071acc07c86028cbf102447c452782ce149a31fc0b30c7d149e0d381a10a4d196675e84e91c962022329ce310066123a326c66f0ce61812237c46f0e4e14fa322c46d09121cd429f463f817644f231cc589013d18de302855f2489180e13682ae8bef17dc301463389a22022318c19d1649)) (q (ReplayFast.packedGroup 6 0x177c4338821056e17541f68951025a24e221aca8507cb169c2de841307bb177c42e83d59bb2179a013d137004d0ade07b86110d3a0adc15c84cb1c2a33b20d0c26103410f3e57f8a748673101419c436985d6184219cc2eb23990a9e1f6920a81ab1a2406a4281a1ae31b20b3c1150e4e2bda096c5cf050204b405a80af01b244f4111412d8b9e0a040b3812d227a036417e41a187e607b41928c4e82cf0ff40b3820481ab0bbc36b405388ca039c0298d7d0a81009e06a8027067200fc06a8a64804f035415383690b7a257405485a70b9a2a145f389ff004e1ebc43085db0a8a153455e84650cea155c92284890a8206842288ebd0d5241221b4c03f14c90ce61768a8481ab1dcc06a4027804e045a06ac03f141600fc2d3809d0126219c4a380d514b90a9e01f82a706720bd418e8b951aa50ce65ca803f054e0afc61942f585ea2a0c17d8a4485eb0bd41768a6285fb378c1e9863917410afe17e8ba905ee292a157d16123c50a9e2328fa70abe41d414d91610abe401c858429f8dce07f214dc55f0cea13d483a41099a4e2dcc6aa402584d2009200cc01902120f32149c54d12510a461888368849f16f445f88ef123224ac46387bd124108a634e9048835b2bb448a4175806e115a045c5a7011505563518656807f00fc480411588ca3f1c23285cd2092010c7928154817f066c0d6402584a202fc01283e482131a1c64e40bf866a094c08440bd976649aa059c6bf1af5010e2328f70807f008402190950abe00fa038c9370a9a26d201fc03f008601c4075403f80860084038803f08850216042875c807f00841db8071008600fc1fb80bd08820f5405992bf1d3e3fac47840bd8042010c1fb80711f7102162448491006e226a038c07100420c440474071804201c41888084811f1dbc52140718042106c02183f7087e00842e7841b1c9e17d403884e1011e133c7f980370a261ccc76e408f8b9e393c0d084e108ca3af476e84530b0101c601083ad0b9e106c72781a1076607cc1fb80711fe600dc232924506723f6405e407180420ecc1d685cf0836393c0d085f500860fdc2e781f308ca3af492283391fb2193405f848f08aa1812021c55f0042010c20c834f04d20fdc70283ad0e723b742cd85f08087010c1488020808700845b885cf00e20a4c1fb846501e64914021807524ba023c153803704da02f63268488808703b42328b7103e61de41fb80bd049e20245f485870b321cd432c848f008605d205ec4650ef20fdc39c874d1dba123c49684e120ae05d2038c293017a01c417480c90eda169c26a84b3022902f601087790eda0a6c01087790eda0214010803f0b4e11942e69245086e10e417482930ef21db41fb81f3226e393c0d08ebd0452197439f87350c9a3b7413685e9017a08d415784d514861a1c36c888f102e13ba114c48f09aa010411481b5836a329c65681cb19610a6e5b8808482eb00f422a8174852700842fa82918ef21db4042c4d5010909562fc8fc0849f10ec47d841b237508a62d38a4315da24f2105cb531aad02162d380850a0a2882101cdab0356371435f8dc883571aec3658dc682eb421c155403f804200fc188816b8ef203ae2e6855f0cea119437786f1248a1aac87040bb9c2a441486682551ec2430a02cc5bf0f6e10a201fc059007e1db401083b3088600fc3b6802100b20ecc36e816b069e0fdc2bf9177214a10fc1e883d31fa6157c22b80eb23762fa45f782c50b0e382414d829f13c202ec34240eb804201641d9803f0eda0d3c2bf86dd03e202ca05dc73124b1018e2988f7080b300840f8803f0eda016485a923f212a0fdc9178063016711942af8f2501d501e630482ad00f21a42031c4650abe173403191bb101242f4311406388ca157c2e681f107ee106c0768e4f049e24b431f81a1045231e202cc021060600fc3b683f700b202ec0598293214a24b40ba8daf0abe018c23885cd03e20fdc40490bd0bd2188c21a925082eb157c0f8803f00b20a4c01080b3017624b40ba81ab0b2a16420d5c02100b202cc05d892d060607c430080ea82eb0084181876d07ee429421a83b70bd2157c075c5cd08ca03ac2658d8702ab450c359405980420c0c01f876d07ee01641058c790b0e16242da81550dba05d42b18edd0e4e11948b581ad0522415c301415580420c0c1db81750a0603b449680410abe419202cc02107ee082c63c8ca3079e16d47b88503006611c42b183b70bc900fe02c8021007e0ecc0aa8442810b02144e041558abe008401f805907660fdc21d83d11fa605ac1e9918f0afe41948ba805d0c8903ae2c3846517de3b747b8872b237501662af80eb004200fc1d9816b23020d3c1fb8519035602ec14d857f214a10fc69789e108ca42bc1e882bf1ae634f41b08d6900b211740aa86c3106106ae010803f076603ac36e834f07ee15fc8528cd3041631e42c38bef2376133c2fb40eb8abe008401f91770a4a15fc21b85a7076607c41fb80eb01660a6c28a82031dee11c41ee81ab1e5d0f7614f829b0142008417483b307ee14e4397873506c60f7424d80c90b7a13543d885de893711c424d90b089671ebc43084ee89371c9c23885cd0a6a168424a849b0b7a135431b85df0c5e217c2238813096514e6010834f08e21734793853f2376132228ac5cd08660d841b385871a521cbc238853881d7) (ReplayFast.packedGroup 6 0x27a21e6c5950a62140c01083050482219c410885f0ba61df41e68bd30cca14ec4b445958a6209044ff453b875207da298c503048200842df85a70a622dac2ee8229080e01c603885bf0a7616460f587be8b03151439584ea85b70fb429d82db229a1efc0e28bc28a6314c42a1457f90ce27fc41084090afe10b41f689748aff0e744fb43cd8f82169c5d28ccb01420f3464189ee8a8716fc42e885f10ce37743e088211cb22aa42f181bd135114ee6e883ed05b6072c8a645319c422172289c40715fe2624442899e8a0714d401042418042106418482411c26218c3a7873909d703a457b445b87f2286c7528abe8483008422d85030b5609043b789bc84830c2420c85bf0eda11143b78aa109d61efc6ee8e5923e6090455a450388b6144c281845a8a4b2e945b48a5488b7008422d83090a4a25d42de8a090a862dac1a7885f18ca27ba292c4190a7614c41ec85248abf3174707803a8a4b16fc4de8b6b10ba37742928e59135114ee2df84190abe37749198e5907b209a4292853a8abf16fc2d387bf10ba2e945b48b6b15420d3c538445b80421de4184855f04d2116a2afc4192225156642e8ddd1cb22ad22a1ca0906a2277229dca5d06a22ad229ccba516d2274229ac0e90d5a4122298c5bf0b4e1054919885d16d601c2292c3ad20450e9620c8c2c85930e94164451589a621b2231c6891379014e12183d3214e014a145cb69015a0a2a0b5c1ed0f8e446a010c021011e05aa157c8ef21962482029c3f901722b8c8608c788043014c01041a98e322872010c02102d61db428181a90a26118c232855f20ea401c1574463882e1cac1d690a507920fd41c7839108c63c5a289c76d062a116a281c76d0a3201d418780ea89eb104c93344dd85b21efa120c3ad245e1cac12044cf882616f494583890bba032434e885d15d2132c2478e1487cb1a7450c416b87ca134c26a816b126205ac1f284d5122a05ac1f284d50b4e104c02981a911de22fc08a416b87ca134c0b58a93099e05ae010831502d609cc3bc845b88ca157c33a8e5700364a920b5c3e509aa134c2d3816b007e240c45d8909082606a4029890711be153408a416b87ca134c2d3802102d613744a68b2313ca105408a911d08b51376010831502d61de40758a4c82d705ac267c3e509a6169c01084131646258c5048115223a133a038c115223a01c20b5c02116460c542d3841302d6251c4ee81a9184a0452267c54d159d117e2d385df10c21ebc17680a908bd0f961f28a208973242c2f0885f0f8212ce5b488da893702a4941448f882e0eb491783c9204512264a7866d14e911c64f7866d12e911ae34489dc807737646ee85cd09ba47cc5ac85970075117e08980c9236111764ed8b6912e5116e2a68a8888ab134c26a88c488973a5c29d41a78ee6069a122c40904890dd63ba8b0886031dc41ba42f5801e0c0211cc15b04710b6e2d482da835315640d442bf85ea03ec15f41ab8d9a06aa1adc35b0cc111061d8845e887f151c60143438eee0d0a21cc40f087101d601f8a3e80b7016c03a42c986060b2221dc41d0bfd10e60c08c4a87bb0fcc5fc41f787f607da162c5c30ff5009e2d485da8043009c01085d709a61464232855f07ba19d40d485410912115c30382c487bb2e54013c021004e157c1ee8409087210fc21d855f035210242de85e71162205c62c89c8887f157c204893b087716fc2f381331162032494844398812157c2698167019228242df82190fa622c40ec43dd8abe014c26984d502ce039c01f89131212102419c85bd10320b666ec81d8854f16a41f687f885370e7415341758b7e22ac3e6885f16b243fc8f98b7d0bba1c6434e817b01920b62013c465004214644ae855f004e0a6c35a867520ea06a424481750c0e0b142a68abc858b35b495d8d831de2116a14dc5d30efa2e546c684d3045327f488e85f2804f008401380538abe119433a90750352014c14d84890a8221440ba86250de107ae20a84650b9a37746ec8219042e03240bd90491e4a1a748a08542822b455c1c480c90451014e2e784650abe19d426481eb23c5009e26a85cf09a624940738465022a4124264864f0abe12e2010c0210ee62a1401087730042009c4ae85a7172a27fc02985450a9a2af40d4c4e10b9a119433a8edd248a122422882c50d523732029c41106e205f40bd80531551008601380210352279c2d384070b7e0f720d4ca850043169c0d480270b7a2bb42ef885d139a041c52185bd0bbe219c4108339142e00841898d44886f0fec3e0838b233237441cb839d027627dc8698715140506f61f68dd1037a45320d4c5a70b7a177c42e8ddd0826283c38c81a9086b185c8f943cf8896112423543698b4e16fc2ef885d1bba257415bce59155106a601389fe80a71cac5f4402796ea10d4029803f004e169c48a83c11499009e21a8053007e009c2d3927d06d2242a029c43501ce06a402985a7081229f44a7839d0b7a177c433882107160f3c096899c80a7014c21a80e7035210dc0968ed30b4e0ada21bc5a725720ada029c435086e169c07381a900a603dc15b869d07d20fb47bc8b8d134110de21b85a7086a101407381a915da2ad42de839d0bbe219c4108bf107162a8409689bc886f169c21b843480a7039c824918106261aac35490e10ce21bc42af8052886f039c0d489550b7a))) (q (q (ReplayFast.packedGroup 6 0xabc50441b3836609640e18b230a9616ec2d385dd10ba37645aa9271154e3254144c22714ed06ce12c81f30386169c01085bd05122b044d684d306a2177c5768a6110be2a0418287c1084203942798c0d04d22e942c982dd03662a5a144cb2304b300842de81c30b4e0a2415789ff0b4e0abc2a585dd10ba217c6ec87c116aa096416d89f506a22e942698aed13a627a41a789de84b3169c2a585dd10be1f0415782b709a62bb412c42e1861223ea15bc97308ba2e941878dd713d90a262de85a705120adc56089fb06a2134c5b58aed14c221745408ddd1c42396455242898b7a0b841ab8a0505122daa1abc5a7156605f428384d315a10b862de8a0705c20c245688b6b06ba2172170c5a705c20c3c56884d316d62bb442f899b15b62922170c5a71bae2b442698b6b15da217c4cd923914e509662a585a70bb221746ec8b55055e27dc4f383091bae11c2125c69d1ef100ce20f8de304421614019420781ca464c606405f96aa2aa2019c25900be067c55f8865024200cc10341c38496169c01081c30b7a0a44561854b0bba21746ec8b55052b49c455442918b4e2b0c15789fe82af2d8410681570522385c74b90d48523038c04181248387169c01083150ef20fe4709923f067a10040d88d170386305412bc1811389070e3bc83151c26100422182570ef215340e18cb70106116c51a42578b4e36341c487510d3a1bba089c0e30225092e01082570496045c4d8424b822e092c56185971801092e70d824b1586300442e885f1bba1f04515906a8497169c5618c0110ba217c1258e210521095e2d3802104ae0a5459189ad132e152c0a8871f24e2268a14ac5a7052a0ada16dc2af16aa25aa15bc9ad055e25b214ac2950b4e25d4157c41518290a563bc83150b4e25c44cd84cf0a8a15344d986751432006c34e86ab204e47fc0be875d075a269a12bc02104ae49c42d382951802217442f8dd90f822d545d28b6915521de435b85fb149d0a56010825716462b0a12bc5bd0b4e095c600885d10be37746ec8a2b16aa27dc148c7c113fe0a2e18a877905a61c8429c425784ae2b0c1458545140e1de418a82950f820a445b48a6e852b22ac1f290fe8523169c3e08ba5153e0ecc14842898512281a145ca070b4e1774144c85d1bba09be72c8ab284af169c12b85dd0a8a2b0c20b83150ef20cf41d682d3088a0f2413788ab05121c645ac87670826278a144c75b07220e3c3358f1684df1f04292425790ba217c3e08b6915860c543bc82d3091e276211dcc8307c614ea0d1c72b083a07c41fe83a908760cb48c082570a2e3c4430281a31916472c11d801706c609bc1ad424f88122fd2125c5430afd09060558002822f1de4185841922260d5c11441158d120be408a40298152118c66740218042089c014411587d643941e1828a8227020c09440298052250206bc147027a000a039c2f707d6305a014c9cd00522dd403940718ee62992014c029011e01ca014c07100e61db4010830b005200fc125876d24d216fc2d38a17145a261472c8f13223500a603980710a3a01cc038855300421064039876d00e20c2c2229269004200a41274073848201c408a807309a613544764073822a0904010807111de169c2de85df10c21e5c3d7885f1026382c1598a09052a02a434482fb0512045c25a81130dae1b6430780730932035a14ac071007e2772149c40908e5045612080710b4e0a5426984d5082a44741498114852b169c2df86130bbd09064e680710b4e16fc12085dd0bbe13540108029117d09062df824100e200fc010885d10ce37744108e59052a0abc26a82b706d2102458c8a5c856f1cac8f9817b04ae137451942af9bba1054493927d048a10bc1cb82e924260aba14ac85d06161de41fc922f1bb237742af425d883a3a22120c0710b4e090412e928f09dd09761208071007e144a120c0710b4e00842df82410bba31642ef84d504ba0a5416d802911ad0a56010802911810976257877900520972120c5bf10ba376420a85e680e30f3403842298d5a0c34074910280e301c44e6407981b6038400b40718482169c01085bf0a060a5403885dd16d62ad472c817d081a1f3c4018229073a0e1c1de83790e3210d2038c2950a0616fc03885a7004221744338ddd1042396455a84d3056e221494a8a5d07fe02e41828e0104d2182406486910cfa0b842e68e0f00f10ade14a82410b7e21746ee82b6852b16fc2d38021052a16042ee44358a8a13aa14ac435080e140c2df8071004221744338ddd1042178c10c8aff02f6032414a872b04ae28342398a2489bb101c57f8a26852b10740f883ff04d202e41828295160510d628185bf0482169c2cd872b10ba377421a4025806a0092038c071079b09041e644378ee627fa1e6c503172901c61208021079a01c428184370a2616f42d385dd16d6151422e840909b910de8358e0d086d144e42f87c1037b25d45b489be80e3169c2df85350b32101c0de8b6b00e217720dec4070b7e217442f88671bba1f044108e590bc62bfc0bd81bd0a2614c42ac8885131514c63958531203516662df85a70b32166e5b582290bb916664d8859790be16563e08b6914c914c61cb83a9229a0fac4c443cd8a0614c41e685bd16d6282221bc9fd0b7a2daa1e6c5310b2a0f34433882108122bfc4ba88671042217c21b838b073a) (ReplayFast.packedGroup 6 0x19d483b8a1882af217442f8ddd0f8228ac0de40ef862a29bc50389bb16d210543df8ddd1bb247cc630817b15660eb419e841707920e4438c83e50ed5014e010802900a62dd43b685fb050a0b4c20d8a3f072a169c0ab84d511b62464490840f0e3e06040774157930a152c2dd87cb144d014e01085bd00521db42d3820107fe28fc2a58053086e07bc0bf841514560dc43e687d30faa135442188b10a3a02e41898e571432055c347869d0d522af48ec876b09be2aa438c8583066a127c17284fb02761c0c93b820c80a71db402982d3062227342a5876d0b4e05fc20a8a2b06e21f4c26a88b1057e2482100c02100521db42d38a3f058a26c421b8a2b02fe10543e68815040208f454d42c580521db418882d3074a169c16289e713ee25d4209871f030203bc85589ee858b0b4c1888a2b0fa622c415782bf87ca4762157ca2b0f9a1f042d389a904022e9433a8aaf055e2a5215bcddd0ffe28ac4fb843913dd014e1888052847b19d455e87150ad608f478e875c855f0ecc137c7152435069626982f917b5067e15f8b84806716544d84029804200a415b803304de067c2d384d50782285a0cfc5a709aa28fc0d3871f145a28fc2d384d5058a067c0f88c831441067e04e8867104221743f985a709aa069c38c840909d20bc41df8431072e2734196914707fa107c5fb8e33033e06941238e9705862eb4064859d089509be0148033013a217c3e09053130900ce48080290b4e09bc2a58bbb0e3e28b401482c904de0b5c2d3854b169a219c41082af08120b6c19c91cd05d2288401989cc85b70b2413785a7055e49c44ee42d78b4e152c5a6885f0f82285c5b4898485930adc01485a700420b5c16d82c9147e152c5dd871f12410b262d382e10b7a169c16480b909ca0bec40f8817169a2dac28042fb8812169c5598ad112be23446e784d315da0e2450382e9151e1a7457d42c98b7a2acc1ce82c9103e205c5b58ad085b7240415b832d00520b5c1fd85a7004228fc2a582af17762d3438c885f10860b6c05c84e50752451c17d836306c21c0c09d84ff14710bee1fd8035139a2eb41f08bf685b7169c2a58b4d10ce208420482db05d2337c21742db8b4e152c20483890d3a0abc16d854b169a21746ec8c9514850b5e15b8029004228fc16b85a705c3152c2588bba85af24042d38a3f0a960abc18985a708120e2434e82d705b7273457d8a2085af169c20483890d3a2eec38c82b30752273420f80e7235a38ca164c38b13750ade01482b7013a219c4108665144d0ade01485a7004228fc2a58b4d10ce208420485270052169c0108a3f0a962d3443388210cca2eec38f82af13de49c454a41578b6a02e41ff831302ad06ce4828b6911a900a60148a3281ab106c1ca402981aa06cc014429190ba37645aa892085131c7c29541b380420a440d982b7044e28fc164854b09aa169c16b80a905122a4c17d889922490a2626a85bd05110b5e5388aed14990b2626a87791b010ade2d38021147e0abc4e641b38366089c0d98291050a0daa0d9c021147e169c2de854b0bba21746ec8b55055e06cc4fb830307f223ea0d9c021147e0a440d985a7055e279c0108a3f055e012450441b3804206cc51f4291804228fc2d385bd0a96177442e8dd916aa0fe414884d312621de485289208523169c0108a3f0a960abc477829112622bb41138914852316f42d385dd10ba37645aa892107f243ba100c8430f82152c2d384df02862cc489d81ad894a13f2014c0d5035a09bc2a585bd0b4e177442f802909aa070e46d87c116d2242a014c0d504de169c2de854b0bba21746ec8b55035a030c25c81c31352080434b802913290a262e8845e840309bc0d680c305120c2c10042898a9612e44ce87790b4e16f42ee885d1bb2104c0a887690e321a744ca80a909ed070e2d385bd0a96177442e8dd916aa217c3e080a70a4a1d2c8948b310276297416b8a6a835b070c0d684d309aa24c20d6c26f0b7a152c2d385d910ba37645aa81c3035a0a2449089a9069e0a42144c5a7156a2bb453e41ad87ee06b418188fa835b09bc0e181ad0b7a152c2d385d910ba376428785bd0b4e176442f87c1014e1d2c07e8b3102760a2416b8acf15da2a2a144c48900922a820d6c5bd0a9606b4164828911b506b62d381ad12610a4607e8a9485131f2c48c41c386220fdc0e1841b215909be0108a3e838716f42d38021147e152c15785dd10be1f040e180c31192096626a849b1991070e0108a3f0b4e16f42a585dd10ba37645aa82af13ee008451f81b30b4e0abc2d38a0909a62bb44f383ad1c0906ce1fb85a70b7a152c2ee885d1bb22d541578311067a27da072c54b244d03560d981c30b4e00842de80e504de096414884d301aa152c2ec885d1bb232545aa828881ab13c426985bd0b4e174c64a86a3115e22c43cb881701aa1764530927912ad0a4655a8ac116aa1c7c1cd8181115a2a643ca8b8b1bf62aea12cc5bd0b4e096426982910a960abc2ec89f122e62172148c9fb15ae2a92137c0e5004249c4148425993fa0abc56040e58366070c59182588067039401942598b7a169c0108259056e2dac42e8ddd1bb209bc1578b5513ed09be0108a070b7a09ba15bc5a7156a103c568854b0e3e2c6a12cc3f90042096417084d30b4e2bb415b82af13cd0ade26985a709ad096601085a715a2)) (q (ReplayFast.packedGroup 6 0xfcc130816b0f820884191885f0456009c1b1871512bd06a603e801b03510a0626a912883530bd40108a3f118e104c2de82810a8a0a0c4ae91350f7e37643b383b303510a062de912b05010bd62d4896308aa2bb2141c54b0503257406a894680fb01f453a8283086a01f414084430875064e07385d1164e304c1e3818d03262afc17a82fd2335110e1f685bd06022892140c773086a01f414182810877304c0c6819306fe2afc4bd4281850610d403e85a901ce304c0c6819305020dfc0508ccb0f82206c19c8a0c86ff2c9c1e98c13167243541bf443580fa0392162c5bd0d461a2444340e58036254203ec0e5050610ec2218a8f058a169c21a8cc100fa29f2221c01b129d10ee096802088731d841f2c3fb07c910d620f832d074e452209cc3eb05d646da072c0e5050604e41de442b87f62c9c19a83d111f904e61fd8b27066a0f440b08235076a0d82072c77301c904b62b1813881bf37d487c80b5015e037a072c283025a039209cc13902c204e40cb808703c104b650b85a7080a0ce440c881f1bb2205c07385d11826064c62d8b4d0d3a1514266849d044a3dec04392ae81cb0a0c215812d171610d434e812d24e2039221ac01b0b4e101421a89451286151c1c4442b8856006c49c4435880a2fac19c442b9836006c4a343ad82da0eb472983eb11990efe38f8b5521162c4a127c5a90ee6093a1c3c26107b90a0e1de8283070e24642558a74870f0efc03a803f07f601941c344218eea16a41f68b2a870f16ec35a84250ba61df420483e5177a108448a838711b510863ba84d91656177c1f6885d243e26721dfc6b5084a067c18e87750ba6302a141ca21077a0a0c03a83bf12321dcc04e91ab10ba45cc54a43e5876a15bc38a8c8108561d743ab833124090efe4808773077d0f561da856f0e2a320421587570eba0cc4335872c877f0ef4141806500ea00fc1df82f1080a416c4de43bf87f60ed41df81650ade1c545888c81085632e46f683310e5a41f432a84c6877f0bc42dd8405177a0efc2a38151075a1c6438f878f13510efe4db83ed09d220646ec862b16aa1c643c78aae85070efc48c83bf084a14741de83d502ba0a0c1fe8bf3147e08242c28def0b4e49f420283e505d6241c148843e87cb16ec2178e531032151c6ec83e196aa24721eac90b1836236a1dfc3bf0ee6109476a84e9079b207c40b809c87870f0c77384a28787315487c43bf877a0efc51f83c31bea169c2c28def0782297438f84d5034d0f0626a83c087871dcc2de82f1080a4ae42d384d51ca90efe3b985bd080a0a0c95c84e907aa20621dec01b12810eb62d48c9e874b101c453439b831e48a21cac56f075e0792005c00f001606da1c8c06b035d020e0448083002d014e029908b23b10e2e1358016870f0fb418042bf8332063c86b40bb813602ec04090d6817702c404d819b01760afc86b4223811a04aa09cd1310136036206fcf7b0b0e1614727822307a2037c06c8b0f02710dfe0438f7a80a71704029436ba3d6077a1b4c3af2291054e199815321910d7e2548d40838307040ff435d89ea22aa181c3af06050526097814900050bee19a808705f503c604680f086b7107c8a4434185d60fb40f687c1068207fa103c30504d2081a1abc0e3002d0d3e70784d10ac6173400e8632866b2c9c60983d3031a064c7bd90d721a90cae2048de8862b0ebc13c81e68607067407842fb9826039c0c6819321ae0482170c56f222a057c13c81e2840f2c54210820685b709ac00b80e302990b5e040801685930cb48f842c58ade0ed40468df0857f038c92342b7811a41ea135c26b21a90abe2b091e2851b4874442428b88ca17bc88b400986560022144c5b10a210a161fd835e84af10243df87c1020e3fda121cb690f7e102458e8b66847b1c7c61c4221815a46a45b4410b85d60e64192810a841b02a434487ef0af22222100c5af199507e60738126839f1b146c841bd8926192c245415786de206208bc5c1060100a65aa81810511005601c8014803700a43b9801b011e00a2077c18102fe27c2072c0e718263de42658c4117e601ac77b405383021c7c6fd401b8052014c00d80e516ea00a43b6802108360fe412186b7214a28fc08b85a701de152c2dd85db10ba1ffc42381bd02ae28b20deca9d08722aba08bc3f9083616d450d8c63191a0882072c01b1466008451f85bd01ca1ca408b40e5804200a451f85bd0eda039408bc0ef0a96169c2ed885d1bba28ac4e640e58a960fe418a833d088606c415b83970f76039409d8f970b6a045c38f818100021cf46874117952a051455740e58a96039412b81ce8037014c00d81171465055e38f81811625045e0108b23147e152c2dd898501de169c2ed885f0f822da450b40ef89aa240200dc0530052008400d807113622b0c0778436803700a401085bd0b4e006c51f854b02ae176c26a88ef11b6242c077d1fb1455006e2de876d0b4e0c54077801b095e0ecc222872107a2100408b89dd12ea279c0568a191cae098434391af07e60fd45088365045604ec0fc87c50fe20a3208bc31514560abc3e9871f237e286200dc5a7062a1db40de81170cea395c00d91e0837b0adc3df852512ea26844d4871f06fd045e2d383150eda0eb40de897505161efc33a8a19022e37643aa869d13ce1c64209876a837b105451587d31162) (q (ReplayFast.packedGroup 6 0x217c08083bd076a0d840ba8a3e86c337746078ac5097e2a8a18ec31d044e25d41b084af044e282426c85bd22510d865de822712ea446c3e0881b13fe0d2e17b840923990cc63958630863b089c4ee431ba3e6000c5be42f59766030c1ef42efa43a31fa162c2f712ed0b0e00591db07a20cbc00581b723b64a6c0348f1a856343e447591f5036d0a862d2843f09be3d7214cc773157909be33a826e850f177442f87c1225609f449380a1061a049a124ca290a0e1c6430b40a79376303c4d4404b809630fc1244027814e009a141c773136109e67888c8a849b0fcc2d481fa848f217c3e0885d1bb216a488d8b5514b9066e2dd84d90c2a43620b3c5fd0bf21cb204cd15b155d025e1f985a90b7e07bc3518c950696409c455832302f61f04569836a80af28fc010c09700ae0264299802081330194510819b00420ec40b382470eda46042b1854f01320082123c03f0b4e0ddc48585a706ee10442df8021038637746ec8219042e2d6462d80c902f61c6434e85632499070e3df84b2833700841d8819b0eda14bc8c08563048d066e0108533007e059c4ba85bd13ba0a044774167807e05240104057811e2884126809700420fd40328057007e0c3c70183d11902059a02bc0210762015c0cd808b137a29c41308b6907e61efc3e0836f068a2ad202bc5a706ee16fc01081c300ae37d20e1c03f0386217c5b58930849b2884032808b1411091e2a78098846b02340f3419b8136057487c80af016a2afc0cd808103bd015e0ae858921f23cdc5f6869d00ae15ea0f9c08705ad060e5d181e682af282402488ee81d705545044097812e28fa06ac5450c8502ee60d89ba812f060c510806501761dcc05d80eb012e035401092b918ea285c13083391836055c4d440d58b4e0ddc01080df03e6242c2df80d5067103ae0758097812e00fa075c02101d625d4110cc1b13b903ae06f803f139e4a2440f8817013a23ba05dc0210ac60ed48c085bd01761db421b854f01d6037c04b89b1082201c45b487bf0d5237745978c8881d700fc28e8be700e102ee2d389ff06ee02ec4938033012f00841898c750136025a019c5a7006605d205dc5a706ee008406f8926812f03ac04b8087010202ec1c54107882216fc2ee83ad020e21720f9cb4500e906a62d485a512dd060e5ca8a3f0306290a0c6c5a5159d060e5108065031a0bcc0108563035207cc2d38183044202fc11a8167004108d62df92b90601088601f831d185247220f9c1a900420bcc06f803f0b4e060c93e84d317b506a60d482f3080a25d41f681f3085d06a601080df007e06a40f9c8191bb232520eac5a5140506a619c89dc831b288403289ff0b4e06a20b3c5cd0ac60ed404d918108ca059c046818d0976038c83286950c9a435c82b8f6b17fd06a620880210ac6059c06484d3053906362328167011a122c07180dd20ae08941b3418389b2141205fc4e10b9a1194046848b08a602fc24e816b81ba13220b2ca0109b223a20b0c18706e102662e686a9013105261fa83b502ba138c63c83d120d904b619683fd02ba43e413c836a821f16a420385bf10ba217c6ee87c10bc608640878dd0822319d425d410f8292332a06fc5630541008e2df8ddd16a6178c10c82370db6060c01140d583d62062011c023000501960328a20814f383489a406580ca289a037c85f087d019606a8065164601bc2e9877d00de04b41da80df03e6174c21c80e70ba22c9c609842b07a20f1c1eb818d06fe47f4062849d099a3be42768f0c814b104c4d7898d0ede01f617782c480df0ed406f80e70ba22c9c609842b07a20f1c1bf91fd018a41b424e81d103aa133404b854f235e396a032c0d500ca106c88383b50442096c006800f02c23d9c3a082b080cb035403e806f172a029401f8a3f021e019449384130b520124553871f09aa283a052cb95033e019449384130b7a16a40248a6304c244d4895816b0f7e15145538dd916aa076451f406f81aa0ed403e80650b5216f403780a5007e043c0b28a3f1552147455e871f0a8e029c26a85db10ba217c4308dd9108e1f043d791d916261d2c7d48110814b14740d48a3f0dce01c41309135014a0bb43e287c10fe2217c143822b116a2af42a384d5004d06a63b683b50136065c8c0856308de1b9c038854f0c0a098489a80a505da1aa43e283870fe21a1c143868504560f4c594816122d901be03e80d500ca01bc01f8a3f02ca043c2d481a882cb0fec1da81651ffe1c546408f991ece0f44198829883532aa455e871f0a8e0542037c07d124e29942098261226a0bb41ee87bf0cea1a1c6ec83171f86316a032c1a900ca106c8838b7107620fd40f985d30442043c1c0825b0ba2003400781611ece08d46f18f990e1a1c5439787410e7e0d840f48b7b09da16dc91683db1c962ffc25e865b00dd0886126841b0636380a032c41b220e0ec46fa815d21f201942c283c3236106a64d8806502ba43e41da81a9213200c483d41a9876a47c20b5c3a708260cb4899878f160a032438c82470ece379c161405f90ba376402f40d580fa03540b5801b12b905ae1d9801b1272008420d886307ea17448d88e4f22f203b477b8c791b6a3f4485040d581aa01f400d8b2312b903560d4801b004228fc2dd88c700361544010876d0b52104c599841b07ea03541d984d5014e11144a3827d05d2) (ReplayFast.packedGroup 6 0xbb46ee924b1355041e4488107124d025e0b2833b077a007402b8a2107ea068c1968c8103aa151c04b8533136e0fd41de832d1902037c495409787ea0ef41968c81136e0ef41fa832d19020ef41da801d1442025c56741d5882e0cb419d83bd076a015c2dd81d50bb9068e19d801d00ae068c2a383bd0ec202620d1c33b003a015c2dd85dd10be1f045108411051e061c0b28b691351059619d801d077a015c0d1816483c71d84535416582ca078c00e8a210822299495c8af883c70cb419d83bd076a007402b83f51902078c21f8a6a83c7105c19681d5a04621720b2c33b003a288402b83bd02ca068e3b0834482cb104412041399fbe2ef2087c339103a04e2004c71b0011037e2308c20810b11cc4c1403b9586061c554401d877a1d8411383bd00760ff40ae801d076a082c0ea808501be043c18685bd02ca17742a282c303c5059642e8dd913ee2d54503410f844e00741de803b010a043c4ee83b502ca07541de85bd01aa17720b2c86710420a4c504410f877a02148738227003a27fa042c227003a0ef401d81a302ca021451f810f087e280a087c20b10ce208442e8dd906962d544724085810a043c1de4165844e00744ee40858346089c00e81d513ba021451f85bb03d610fc0b285de83d7219c41081ea810b0ef42e981a3084a02120f5c34b052623b20d1c227003a0ef401d820b076a05744ff8df518f247d447581a323463b9c021413f83d2077c2a28cc481370634561401d877a00ec04d801d21c637d204dc03b077a3f7c01d801d077a0524105813f147e026c0c6822907d616fc2ee8ecd05ee0a420c6d15b155104fe1de801d021f00ec0ae83fd0ac6030633a86ad0b9a11940608be2813700ec1de809b147e082c8ad8a5c81370ef400e809b0ac619d423285411eae04ca00ec3bd00760ed400e81eb0416043c6fa85a3031a092456880d5027d09261f583bd1bea168c17c80d51d9906365378a5d077a37d42d18407030e0354147410f877a00ec10581eb003a28fc08782490b4a06341468aae8493101c2df813f0a8e092455a82ef125109261f58b2b125504fe1f58407051e3b340c3813e821f00ec1de801d041607ac51f810f068a101c120c28f030e2972114c5470131082e0ae83fd03e20cb420e8279183d07ae00e84250ba60ef4042c77d0ac646041da869708ca09c43268084803b0ef401d83b502ba0ff400e90f9015e02d48f48d29010241ea00ec3bd0076089c7ef83b50b7e007451f81a3064207ac42e8ddd181e484c55441eb887e177c55d84d91245068e1da815d18f247d447582c9036e15dc220401d877a158c0f583bd0ac600ec0d1809b076a05741fe82271bea31e420c84410b0e161483691f5234605ec00e83d91dce301c17341eb924e16fc26a85df10ba37746ec841523e61da4507924f16f904b61d3812c80ff101c1f585bf0bba3b343fc807f1642217203fc3eb0b7e1774766807f027f0be455a410f8b4a29aa051c7c110be2ff2011c5a90202101c011403b844e028c4ee80a300762ef41de8995121629ac8738a6512160acc08780e9169a2b142a2813314dd028e05182271399028e0518984801316fc2ee885d03de0a3c8ab880b009e0022051cbbd03d616fc2ee885f0f82350c13e80a301560fcc09f885d1bba0cec1de81b9041608a4203927f054e178c027812f00fe0e843c1880684530ef487385bf0bba21746ee8b7d01920a1a105cbbd03d616fc2ee813f00760acc49584af021e249a09fc1eb177a16fc2ee8867104200ec1de813f11b626f48738885136104fe0f58bbd0b7e177442f87c110ba377401d82b304fa350c055820b125604fc18d420b8b7e17744338821077a439c1058abd110a2b3a105c5bf0bba217c3e08d43027e09f4055885d1bba0acc18d41eb844e07ac4ba81eb0076089c1de820b11de280c2a38247140d082e0f5803b044e0ef450488ef21ce04544ff41eb83d6151401d88db136e151c10589ba83d700ec0f58241125612bc1148abc848300ec0f58bbd0a8e09041248229861a090c1144249895e0ef456182478cea023423284ba848312bc1de82b3124e24bc20383311242008c0e141eb8b7e00ec5de82b303d6091c55e8acf080e221417c881910362b746ee87c10bc6086413e812f0481091e2df85450a8e0d444988ad1041703a409941eb807616fc1de90e701a70d44498403b83d60c742df8bbd0076177442e8ddd077a0ed41058415163647cc38c817b164a262c0c38a3f0ac6034a105c31d0b7e2ef401d85dd10ba0ef41da820b147e12fc2df82470bb9082e18e81eb0b7e2ef401d85dd10ba0ef41da85630662082c52e41eb863a16fc5de803b0bba219c4108c7f225621746ee83bd076a07ac51f89b1181e106458689a883d700ec18e83bd076a158c19885bf22562ef44d4840d051e05ec0698b1a8077151418e85bf01f62ef41de81eb0492263c2a389910136119417a803b20ea217432889928493092451f83458a8e29aa124c249077a0cc45388a5d09b2141c514817b23cd092608084af14c907ae1a28361063a0d140f584af177a0ef419889bd1352136412441eb83d60d8651f8547136d07ae4d88c7f103216fc0f54345863a0d842578bbd22361f0442f87bf1bba16fc89484d906e228fc6078ac5068a2ab21b8c31d0b7e2ef42c8911a86c32ef488d87bf0f82))))) (q (q (q (ReplayFast.packedGroup 6 0xda405740d18b76261489485a903da017c00481070bbe217c43387c1104206cc12680d104f9041e89485a9122e02b4893820081d7017c46d40d580be242a052c0a5124d03461f7840901263d1412240af9242035448a40a5826a2482036c00f0ba601b45bc877d031201b402f893100be242c02f800f18524454050820907ce2de42dd87ef044e46ac032819f121e055c486406d80da089c03280fd137a01b41138065014a022c4c340a587de08344ce406d8ba216ec02f82271bde019405281ed00da242448980d5123d01b6113805f00da022c481406d89a6089c344806c814b23644668515119d021e00480fd14a101f626c85a907da0e8a036c5bb17ca245202fc00f0ade01b402f8a5d00be021c007856f00da02941138a7d082601f455a8533155102962d4800f0ade01b4113806514fa0ce440d834101420dfa036cb1500d9021e007856f057a089c03689a880bf0294057805f01a200741cc808714dd034600782bd24ea2642057c0a50b7a0074207800f0ade02bc0f680d1044e03ac27a88ab0ece1c6490380ba81d749d454740d1881e0e645b340af814a003c15e92751375029600782bd015e0acc0328b551166208405285d516462992052cb551156003c15e80af05660194192840b07de49040b281ed014a14cc4d840a5801e0af4057840b056601941928b55115649040f683ef02ca2c8c05240af844e293411385a7133a2d5400e83ef064a22b440188ab0f821c7c207800f0ade304c0bd8379015a02341cb81c080db0ebc068405f94de2dc4532400f844e03ac057800f07f2120a007c06d015e017c0078a3e80bf017c1138a8b00ca00248d5810714be296476982f102ad041e2d383c1157901b602f80eb1255017e07580af044e017c51f80af001f44c40cb85630a16003c0ad82bb00d9017e8d5890109aa019408385470b7a16942ec885d00be376420d8b5509c629f40cd8ab4820f151c2de85a50012102476981351ca60bdc52e40eb832602ba05dc151158502be05780eb020e2dc4113806507e202ec2de810f14be29fc89a912b082606843df410f8b7a16a4204824f148e13a417888190342394a05dc0eb044e01941f8810716e207b405780bb1222241c491841306720984085881b0f122474191841f15bd041e075822700ca03f4113806501d607b405780bb122224bc087890681d725fc057c0af0b7a007490687bf0f82376442f843f16fe15141138a3f16e2065c23281d90a7e1cac32f40afa35603ac0578b71136102be2d285bd020e177442e8dd9015d03ae2e88def0b7a089c032840907d2109405d81a3178e10bc40c8dd9025a28fc2d280eb0a8a07620d1c409025a28fc2d288d30b7a175407588190343151416c412d8b4a16ec2a380eb87d2109472987f9178e0e6446940d1883e03aa05dd271025a089c05d8b2324ea0342043c5bd225e10041e88197226216a436d82a702761514884808703c103460f6806501a22aac5338a8702162ada068c1ed01a204d452c8c1b14f104d65aa8dd30ba904b61138065017649c44d2812d24ea26ca096cb55116620842ea81a0817716941138065017648341f887bf0f82376440d885f026a10fc03285a503461024096842d1bde06541cb85b90bba151411a41a3a25e10040cb9131085a0e5c2de90df169a1c642a2853d03ce021e04380d8825b175453d833914b502ee591822724ea49c409689ad133602ec4c840d1844e49c453f8aa301a2458a0d0cb2313550596175815787320caa09acb23026905465478a6f082614cc03e8ad0826b002409a8151044e2c9c93a92710802298454081a1154905460328b51152d04d60f685bb0a8e137c00e814b24e2304c0bd83bf14ae423c3df87c30f822034422885f05ca1762096cc1302f60efc4be410fa35624741ae83e0815f02bc4d441078a8e28fa075c19503ce4524043833304e9035627a916281a3297c27a8aa2816b0bac4bb40af96aa26ea04dc4d31411025e00588571c32031200ec22700c900262d3833b003a015c51080650012025c04d80af077a1d8463740af8b7617744338821067227fa04dc0090676007402b806514420ef404d85330ec231bc075409b877a1d8419d801d00ae026c2a3800900ca280a04dc009067600740328a21077a026c0a4815681370cec00e80570b76025c004806511de44ac4ba409780120cec00e806513b900261de80091fbe02bc04b833b077a00241da801d00ae288404d80d101aa02d2068c8b50d1a139411580a1021e063205ac5470a3224ac6108ddd10320ce4652409b815e025c19d83bd0012007451080570b76146444885dd10ce208419c8927025a026a057c0af0676007402b854703c60ef2057c3bd001205741fe801d144210441da8891051e05ec48590f906d602bc05a813f065e0b5a04bc33b077a002400e8a21076a015c5bc8149059208a4208828f030e055455a4009877a00243b08bbc8013059419d801d1442015c04b81a306da041c004854701a20ef43b089b681a30cec00e80570a8a288420883bd076a16ec06882eb06722b7440c813b1bba085c0bd813481a30cec00e8057077a14643b08ca4801316ec2ee886710420ce44d885bb0bba217c3e082610dce0a7c0558411051e06148ab80d100120542083c09702ca0cec00e8a21077a015c08387610a8e10444958c2101be) (ReplayFast.packedGroup 6 0x28e0438003010a08241e583c7017a169c8ad80a3222629f205ec3eb0012174c3be86971b322cec05e85a7034902f611e8ab480ff16f4043807f147e169c35a83eb009e28e2051c40707d60ce40518af8809f101c0f7843f09be151c42e880d15f249fc1c48bbb051e125c24c804f0c7614a203fc08707d6169c03f80bb834a2b4203fc5a7080e0fac0d28acf0a8e2be403f8a928147017c40c4087801a2732042c3af05c101b66ee8dd9010900c620487f88007000c064803100da028c00689ff0b5202f40d980bb010d02f690b87be8177446c0d940a380060324018806d01d202f405185bf001202ec07540bd801a00c44ff40bb8f7e2a146ee8f6c815f169c1bb406d936200c6057806d0062040448040af801a2774006806d006210242d48bf511b901b6001806d0b7e032420382191bba20640748a1706722882036c06d001a00c400180e91836279a019c18f02a500c600180c9001200c405e85bf080e08646ee8819006623344c483e9058a10ba019cc7f119500c600180bd0b7e032420382191bba2064074899506722672001c00d0012000c01880330b5202bc4ea890514a202d62df84d501e902be0068003006200cc4ff85bf0502249a011c8ab0f9a217c01185dc810b008c51f4033936200c60068009006200cc080824f01fa2742019c003120100c6001800d0062030c12c800900e626241f482c5182d00c646d8003800600cc01880851362028e532856f0b5216f45b487bf0f8237746ec82c110be47cc5ac85dd0a4202ea019c031000615b405f80a3015e0fb42d381ef0b7a02342048a211836095c57c803319960284250812505d210bc40c8ddd101a178c28d8a14815f15b405f8979016a25dc2d383eb06723b3440c8ddd1bb202bc2f140a3801a25d411089e680674a545ed82b901ed00c6018830d10d500c60188ac9006600c406880a2815716fc2d485dd02aa02aa068ca650b7e0d42055c85d1bba47cc42f87c10b52093413e80ab025e377418d40a3806226c2019c00d13fe00c65218033006202342d485bf09a62dac402885f05d2028a018c5bf006102be3158521137500ce00680331411028e3e08d2b024901b600689dc806700344ee81150179000e0018abd00da000c042854700662b0a036c003157a000c04285bf042201b2042c00d13fd01b62ee885f0f8200244d8920d1535017e6ee8dd9004708fc8f9400380be03ec0dc806d00061ad404280a302a2284c003c3ed080e16fc906814b0f7e1f0412b8add1bba008c42f85e3043210fc17f804f000e1fda051c085012628e41f686b5080e16fc07d81b9241a052c3df87c115ba377442f82eb0bc6028c10c40938012289a042c977136e043c1f585a7080e16fc0f781b9010a0ce4175826110323b346ee8dd90a8e178c10c804f02161da43b3809310161a940574085821e02146ee881910ba175421f80d1130206744d440858bc605ec042885d087e03468f18980810b178c2df84070432043c1f586b501f606e404280a3887e376402781ef0ed21d9c31d80a31016024c1b780af86521ee2051c26304ca14a2042c3eb080e0212049c1ef06de202c193818a810b219c410914d239a17541cb8084800701b402f85a7015e024c00180a314d248343df87c11bba217c2f1843f02f6478c53640a387da16fc07d8b6b09a6217442f9295020a37743e080a30bc5000e02f806d0b4e02bc0018a370b4e02bc0498407241a052c3df87c115ba377442f82eb0bc610fc0bd80d1055e2a32068c407015e169c049814b15ba48343e0881b0baa217c21f82e902ea090c558400381260fb4001409387da00240688a5309a6024c5ed40d180120454550403180622daa057c5a7015e00c406889b50a8e04cc4dc40d18b7e2daa051c1fb01ae07f2001c4070b7e03ec44282f91032206c56e8ddd0f82051c09e85e3043207f405080030566023418c8124800f1ea43da80068127283417c8a2480db003404980bd00da00344e480d5001a277490687c11036151c19c89e70d5a4124503406d835201b405181068127024c00689dd022a2822049c00d0352259c4b982f909a6024a02fc00d001215142d380d102ae017c2df85dd10be1f04075405f8a8a27ac02f87c110be158c59689fa82af03444d840eb96d2297c9068a5081a303ac0ab84070b4e16fc2a283e90ff23b342ee885f0f82205c0f780d1241a07ec0fe833f142609dc1e240d182ae169c2a280d082af15142d385bf021e04b40a8c00914a904b63f285dc821f00244d040eb801a01b42d38545001a02f407581078b7a177443387c916d2275a075c5450147028c90640d5801a01b2068c4070b7e0fa476685dd0ff221741cb8399010902f60068964815f16fc2ee803190ce2084018408585d202d463e897c80db00244e1405f92da48344fc4031880e02144bb400f875e499420e839b002d0036006800f147e065c2ab400d815e003c02f911523ea08241e486af078e057c5bc806d044e424c006803d006249b461787470e161c443a183170d521bba057c0af017a135406a40bd815e1354068805f001e15bc5b487bf1bb22d5405e892081a302bc26a80ea817b06541d7913302a603b407980bc815f0344057805f0012295407e890a81eb03d42ef40d1932a02be02f806d0b7626140f6912901a2106c1db90b70ef20c2c8c680650792)) (q (ReplayFast.packedGroup 6 0x1e0c4158267089a08b43c4833f005d004e1f48012805b007448c81011341009e4ba88ef08422822008c01d0022000a010c7c100dd00760138021005a007421b402780422e5401384d50169009e010802d0136028c1de8057004e28fc03a856300b20ff40ae80c080b3008404d80b5004e01d403880a901863322013c0570042169c01680a3077a0ed42df808f004e176c038885d060e377411d80bc80af00842d3802d014602d41de83b51442015c0478058804f008401680a3077a0ed4013808f804200b4051876d0a8e09bc14c40278a3202d4010802d01460ef42df876d004e0a0c1fe820b07aa02e409c80aa8043023c01680bf0176019401089cc81770fd43b690e8804302fc1de802121720522010c0d10042033c4ca402186220b4c05f802d0eda0fd41de83b12406008405d827f116e1c3483e40cf816a00b43b680bf07ea0ef41d89203144210a402b802107aa03443e7879504fe1c640678a5d030e2c4c53540cf817e02d41de876d07ea0ec49018a21067a0ba406740d1816a00b43b680bf07ea026c1de83b1240628840108057041e09cc06f898507620fd40ae910707560ac40ef83d123d502fe513802d805a023a008c0d1029e08e405f801118610346253868b07a20ffc1028481086502fe2e8815b029e08e475e82fc805b174c0168e9a817b303c05cc773155100b605c830b0eda00b205dc76d143102e65ba8a210036250405c84e7017502e605d801b0172250205dc01b0eda02ec18890b5128102ee50b80b517ce273205cc0b50eda0edc572918d07920f9c1ad89851442285c0f6913504c21efc8488a2c816b026c480405d80ba06ba058c307111502ae206816081471dcc54d409b811e0ef42998b748127063c7c540858a8e024a039c3bd000f000c003830f076e013e2bb800d90d601cc11140079466026c0038003060a03a400685a9011a04940508ccb0f7e376471091d32205001e04d80ab09a6290c0068039037203ec35a8085011a044423283ed0b7e16a451c8007009e015c511408580060c4c0518087011a0214088845108ce11a447081630e160b7c76f8dec815700342df85a90bbe219c4108707072e217442f8ddd0f82178c6e8817b0276023481040a3880e00341f685bf0b520e5c9469119046d026e05589ff001a028c1748003062602ac04d84da8157029c00140a380060bec4e6407f874e07da006c00d0a66000c18982fb00fe0234042886b0446028c2bb86750922119c26186ed054a0a5c62290e1071a00cc211407f862609a435680e922261074881400d801a000c1fb830f130a2f8405c8205089e04840a7808706ad0036006800301720ffc102814f094e0b6c001400d936226f400680ab0b4e16fc1f480b1133a134c03f40b18006134c2df83e9252a177c0648867104245342ea8397108226a2055c00312ea029e0738335016e0532006c9bd001a169c26980a715da2882053c5bf16d621742d384d300060c146ec8ddd252a032407b8e2118ba1a741a780a6801b000c00689748147088c08990d68097151c150401f803e012a049c76f02a900a62e08028811716b48c840218a32008201cc2730071015e19d8056810f02c4135401b8372006a03fc77506e501b62bb821c80271dd4595400d840e0192001c0390026000c0068b790b4e01b4004899513ba242c05a8a5480db000c299803914e200e4006800313ba10542d3808b09a621e414e869d0192024c526403980060edc01c827b0e32028c043806d00fe44d2036c003076e00e413d87190a66021c0098b7916b237640e14039810e028c00980390b7e02ac89a912b0f7e447403640ab8b7e034a01cc0870146000c1db80130ada023420a80388147000c0098b791309024e20c83091c46028a009ca17002628e203fcf410f7d004e00183b7010e004c049890100fe186c51f407f8b4a10542df81ef0a8e137c03f915716360e241478fd50196033431d871b0cf606141e74013800614cc0094073811a060c37b4013948601cc0098003076e0fe487d854500060edc04681e702f600345108c71017900e62d485bf027e079c09d817b107e0932009c039010e004c00183b7136e0adc078813b02f6093408d87be8073021c00980ab00060edc078817b130a10542df883f2419004e05d80ab07de01cc001800d00122ef42a28361011a16fc1db8013056e079c09d817b031e05dc01c81fb0f7e377410a80c9024502ee039800d190902ae004800d13de16fc0048aa106a22682039c0030a6601cc00180ab017600340048c75017a07bc2df8a2707de28b45218c53144102f62de80be8157021c07d89850156290a039c0030a66290c05e85bf09a61a24001807301762f9451040bd80e6000c00685bd017e02ee1fc80a3876e43ea039c0090d2e003405e80a30176118c4de84d300e5028e05185bb140d028e4ba85a70136028c50140bf8136282443689e6817b27bc4d080bb8b7e169c09640a383ba423a009c3b7056e15dc046801303ce04c40db4003800628ca042c67523dd01fe21f885f1086137c00482a109fa0d1c1a4810880e715dc6e14003942e021c00180731201000e00180870b4e0fac0d28247148500c62de80308007000c2d383c08007240403f800304120f1c1f58009010a021c0f780a30b4e02ec54f8ab30baa042c40c8a8f061a097a05dc3eb0175) (ReplayFast.packedGroup 6 0x161c11785ec80732bd40b88490806b15d40034033801e0042018c5891f1100a655081451369007600482f30039008e04f81f280272c8c0118ee5002600a4019894b14fe2a1c018927114f100c63b88409073a2d5445988210536031c01889988067172c2b24031a18e291a014c0131dca1554545401380462504008802900663b9401a8013133a46643e0881b00621db414d4013802617b201ac029006616cc88b40339dca2a3a014c01100463b944a7854909be1dc401480319dca49c453e40238d6a029c0738b231dca008a017c463132500b60bf818113e9009e6ac8cb3038e340a012c00f0771006e0d582030d8a1b4c6e5400380061c22009c5c71826039c03185ea8023000c5638011005e445a008c003158e15c45618003005a2b24563801113fe009445885ed0eda436487f801b15090046001801112ba00b45648ac70b963b942b28a85157a1a8c02982948023000c0168ac9158e15cc01385ed0b0e16cc3b689b1002627fc7728a8500da2b0c1bf80a70142299437380110b821fba009c003158e15cc0138013005e2b0a009c003158e15cc2f6876d005a2b2401380251162440487f8013150900be0018587158e010c2ad8bef1dba032407385ed02f61c644ff876d043500b60018ec7158d009e0018e63158d00963e9802514562572012c003004a2af426f8ac710961e643e985c1011a15cc0138c930192048c0168aa90e3e14b422c884e805b028418a83af1362079c0f485ad057e04ec37381fe804f14640bd803b075e079a012c0030ace2b1a010c3ed0a12466200ec0031521003e003800f130a00743b88114801f26140078025004229bc0538a0680430fb42e28301151e00841828a14804b4434568400f803a2614886800f1dca039c0538023863221aa007c02313ba1dc42e0840907da15d401280e9004237cc17482d505960b44007402587da0c0452640238b82008c1f683011441008e182802181d221aa00ed10d1485006e34e90da803315a47db401381d2092a008cac90d122992007cc3d085d00260018ac6800f2904001c011044e00740018009077a004423a80070062004c2d4800f060e006400d89ff004623ba00dc01d0006002411d80108033000c1de8031003a001c004801108ea456c00c8aa90202248200cc30700660f8c03f400f803a000c00483bd002211d40078007006216ec00c801b13ee27fc2078026803700740018009077a004423a80070032004c018915b156a063403e89208033004400e8003001209a41de847507f6174c3be8bd117a60972009c00f002625d400e8003077a00c48ad800900220c1c003800f003200cc4d44013801e25d400e800300120ef40088475001e174c018915b0efa3fd44d44003803a01cc00980e50036004400e800308f60074001801b0026003c0088a9b005a386c4f7401b8026004400e801b0b5200942de8aa11232136403d8a5502f20082012c01b00260094550807d1535009600989188043089c4f7401b8026003c4d04013803a01cc00e801301fa2402009c985001f006c4a08049001e0084008801d0006011401885a70026008e26a8409003a283c38f89f68027004c008801d0006011413483ff13de07c40114013804200c4008801d000601142d385bb026a27dc00880250812004c4e5402382ba0e9c7e8803504b90086008801d0006011402b89fe801f01242d381ef006216ec008801d000609a41ff82b322b6008c42180210d6a0c1c007803f09aa03dc0d392950bbe00bc34e863b0e36032442e82e31bba017c1e891f30a46203433d86a710fa2a540ae83b51d6220ac1b280990892084a017c01d006207bc2dd803900220acc07b81a7252a177c31d871b10ba377402f91f3030a148c017867b101900fe007801d00060044018848703190086018801d22b616ec07d8003007e174c032842500b22ad426c8021145203dc94a85df0e321c7438d869f019a032c42e8ddd00be47cc1ba8185072e1df454a83e501320f3c0258577241d016603284d50022107401881ef0b760074001826901ee069c94a85df0d3a1c64064885d10ce0b8c1738ddd10420ba412891f3086205ec2918397101a0e6c24a8bd500b2112a032c031003a456c0018011001e2ad426c81790319003e0188415003a16ec0088003083a13542ef8a0f10ba1c646ee91f302f60ebc5ea839b001e01662bb8bb302b60792012c3ff03e22f54356830704d2107420180b104a6009487082a880af0074243800280930074039890080670c1c1424031803a000c00380748023004451040218b7a015a008c01b00660164032801d01fa00840088938804300c402c825b00de0164018801d000600cc07d80750022019485c8bbd009226140108ace806700c402c8b23118e00c402c8b2304b600cc037c3b7110100ce008801d000600c485c807502da24c4042892a806300cc008801d00b2019403783cd006101be00e805900ca03f44d84033802200cc00e8073118d00ce00e8007000601d402c806500de02948998195006603cc076816317660e52037c01d000e000c03a88db1256008600e8020802301640088940804300849064059803a01cc02c89cc804716fc00e802280b3288400e80af1201015e204801280630fa4274402f8196033400e809d10be169c20a85bf03de0fa47298031002603fc0818fc510fa))) (q (q (ReplayFast.packedGroup 6 0x1cfc01a4081801a0112039c00b01020aac03984c31ff2001a017c00d0016001c23680b7005d022e1559017170d01d61368072801f022c007810d00ea317c566408b830203bc0bf896b0812317c501402d805a2ac40be8a048103002c092407f937a2b3c0108a0880f7002c2624075926a01d44d3407789c2167a03ac18102fa25c202ecf8301b20172038c7350039004e11180950251001e009800680d7026400340698512001a032d0ed000d018e756800680c33a04003405783ae001a022c045000d0136026800680a331ac00340478ef6001a021d0c7000d01066f98006807f213c003403d9d42001a01dc565000d00de2e48006805716c400340278b96001a001c5b3000d00060038d4b1af2363c3698d65000636142f681cb06f600046ac40039aca00ac09d8d4b1af2363c30681b9000600fc0138cb3091a13e47aa8d38800711f46b7800300b6339a00fc01f000d00d676b80068067011c0034023801600dc0114031884e001a017d057055618947a34023807a04aa010c5c103da28ac3e687c100ae2cc200fc04324b20a2a00cc6691ea5003e4fd817d1549002e00385c90aca002c006c571000d002e04d80070d3600340078acd001e0034204803300f2002c04282e9257201fc217881b0f82465c4dd400f801e001c34d800f000e398c00c8587000e003c0218edd08ca047410f40198042007c00780070b8e006428f80230b46002c04e808500660ba434b80111b324ae4235802f2592206c3e0919903fa02b45354023801e442c0034021800e003c86e401f810a0044007800721ee007c0428076803f00cc04e82e900f5006600385b1212d003e2ae8006801b026c006800b013a001c174800f0ace0064501801f23321f0c422808b0e06102401083970685007e2b389750033216c3e687c1130a466451c400f800e3134006c0070ae2003c0038019023e3a6401a801900661a5c6c2800f00661a5c005800d02fe146404e8d131e3a2e3c6ac81cb1a05006600580190a92001c007800d013a0214019801f013600d442d8a1717163774567881900e1007e34b833b02fe170c28c82e91782008c6548b97039a072468e8cf507520d541ac8353069a014468c8d23059a0acc30c8d1b003e01dc03086d480471a5c0dc81b115723c74011806b07223adc09b803109263f241b3828920ad00c6808806300a1008e0dc81b1065a3c7455c86970026124430f901108ae014438a841d06ce3adc034838f0e6a01dc65d8dc08033001c019800f001600340bf85190372027400c803115723c7401180130922187c80884570e2a0d9c26081228047146404e800f001a002c0bf8019004600c201ac00d001600cc04d802f10b647ec50b403180661a5c65f8d1f095a348200cc00b013a0064687802383723c740358eb70369006600385ed001606e404e80330026124430f803d20221cfc3a6845706ce2e2c0ac8d0f10ae06ba009c5710915003e174800b001a03ec019808500263b4c42d83a51bba0e7c40c8aa100e22952006c09d1399002e4a0800b001a00d4003800f00f2021488683af00a200640a6811d01b6038493680a28033001c08f80190145003e03c8023023e0c0c007809a8047021400385ed0dd6014420e8007006217b41d78735058e0e6c73e811d004500360058007128200342ba8081023e04740038033008a00c401d81f3044a024a01dc3a7065a027c04883d3079647ac0e88fce801b25040058035074e001c0f3819900ca08940188075074e001c6f8800d08ee0102006c007001a124a01ac0351281002e00389410aea001c87b89410076002a03dc07b14e100ee01d80068017002c4a08085076a0094008400b800e25042ba800b0077023401d400b9282001c2ba809d0066002c08f81e7012e01e687b8006801725040468941010a001c88680510aea02740f38065001604c403c81228147079c0328493026208ca04ec0071d8e02141138050805f00bc344899481370214008406f823201ba04cc55b0085023e2c789c6810b3b24003407f887a2b0a03ecec7000d01ee50489bd080e4392031c27100c5010e0218e6280eb17240b5407387f60ab2000c739000101c63b88292801f109400740138022249a004c0130011014618c8033063d00362bb8ec9221a19bc33985ed0e6a1cfc046874d03ce0adc098800d00661a5c18c8227008a0234731803b04e230ac16781b6808315dc2f6876d011a079c15b8131027600340198031221a12448f7806b088e415c0208695002e115c3ac87190a6e059c2e48e6301ba43dc1c284cd0b46048c0bb83630d3a028402583e7130a07fc3df87c51bb220ec25b857d0ec9006e00d820300a2080c35e86c91b7901be5d181b480cb07a40da894080bf019402f86d3016501b60368d4b1af21b4c6c7406d80da1b243658d4480db358c2548d7680cb35240e78d7680c70ea4645836680bf351435e8d4c80b333fc2548cfc80af16bc42181430a92137c0d687fc80a725040b981b4801b15cc00640519b721ae46dd404b92b2290a014caa1028200a200ec5ed000d00261138b2300121ad4025801d0ee2302a025c0330d6a0142024c17f204d01162c3900a807f344c65981bb1a0500ce0038571061e004400390c700660ba42f6876d128217240ed898507da10248d98a38806700d41878007218e0234019803b9cc6) (ReplayFast.packedGroup 5 0x461e8841d2595003e0008037001a001c249811900523d2412a8ebf0d3a1a5c15282a30112007c043804d0eda015c0428013128200ec0058113001234a411d8363072e27340079026800f00dc0008697010e4214019858d0b16003402b804d0076002c08980130e7e1d34003864d0bde1a0423f812b00a60a8c15280b7195e4a7a000c0330b1a162c01b800d00ae011402680850026250401d800b0226002400d8001025204ac0de849301ba03a401c87350e7e1d340178053199a0e4c6948e69018a108c33140018036003400580210d3a001c00892590d62009c000801506be351200ac0370076003402b801d00163dd4050801f009a1db401985a30b1a162c04280131282044c004802b176a009402c8eb7002a08ec0168d0919ba00646884025837e072c01280350a920eec0b48aba803b004c0b9801d00b100ae830804a8003006c0108007006e00ec0068057004e002c0088f750d624964019858d0b16004c4a0811319ce00046c78d4b1a0600640b9801520c234e2013c00b00d9008600d802902320152008c00d003601343b6803700ae021400989410076002434e8007003e0084008401b801a00dc01d802308ae006c23c803f00c603a475a401b804600dc01d84570c3e0034005812908da130c00d8013128200dc00680570012008c01d84570c3e48c403f8a3c80130034028807d005616240098227004e002c00380f900f6304c07381f900d6044c2648e7f08f23ca40188009143d00c6018803d008e004c4a0800b06be0002023c00b1a8900f60098941007a0ad467080470952338a023c00b000100f669c8d35095234ca018c00b19b633dc15a8cf8805f002c094806f025500ae006803c8053002c0948383008100965608acb005e26e200ec02912c5005e3b6804c80270034023800b011a088c0188129003a004c015849106fa019c00b8079076a0ebc39c8049004a06448f24049808e0042021c231130900c6005804e805f102462f40078062001c33a804b000e3ce4017802b1282003400e8d850e9a35640e281cd0396344c6598d03026211fc044805d00ee3fba017c00d00e100ae005804f0e9a0192003c6750016001c0158f0f005d008602183ed0042279c50381171411008651c8021147d010e4dd804912e900d681389fd046e25ca015c8c3001a19d4005847f011a0224015805b007d00ae32382ab0116188403a86b2800f00340158081000e121401a4007801a191c46180810122001c22986730016013439a873f0e9a01a402780430e1e0564302868304da01cc86b80e300c1010e034802b008605bc0fa83370c0a00dc8a140918056003423b80358a1a)) (q (ReplayFast.packedGroup 2 0x26f4000807d03a62a4a002ca330066000c000840900850006480807d006e00ec000800500462d8a002c00d000e002c002812724b2017c5214005806e000434b8087001a001c24980830112007c12a80330b1a162c02b80450076002c089800900260464152829700523afc007817300220b7466180051f19) (q (ReplayFast.packedGroup 1 0x414c82d87bf1bba37640058a3f0b821da434e804101923074047400b800200dc03e858720a61efc5b68a08801301f4564400780fa2b2403e82270006) (ReplayFast.packedGroup 0 0x2e02140198005001a001c004807d000626f403e80010812)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30618 : (runProg 6 (evenMask 217) (s30618,get4 s30618 0) p30618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h62 h80 h84 h100 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4305 u20 20) u62 62) u84 84) u126 126)
  have u81 := (R (R (R (R Z4306 u20 20) u62 62) u84 84) u126 126)
  have u33 := (R (R (R (R Z4307 u20 20) u62 62) u84 84) u126 126)
  have u97 := (R (R (R (R Z4308 u20 20) u62 62) u84 84) u126 126)
  have u38 := (R (R (R (R (R Z5388 u20 20) u62 62) u84 84) u102 102) u126 126)
  have u63 := (R (R (R (R (R Z5417 u20 20) u62 62) u84 84) u126 126) u127 127)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s30618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z714,Z5294,Z714,Z714⟩,⟨Z1553,Z6424,Z1553,Z1553⟩,(R u113 Z2512 113)⟩,⟨⟨Z172,Z3823,Z172,Z172⟩,⟨Z1111,Z5536,Z1111,Z1111⟩,⟨(R u100 Z1858 100),(R Z6622 u104 104),(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u113 Z2714 113)⟩,⟨⟨Z357,(R (R (R (R Z4797 u20 20) u62 62) u84 84) u126 126),Z357,Z357⟩,⟨(R Z1227 u20 20),Z6022,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2170,(R (R Z7195 u16 16) u80 80),Z2170,Z2170⟩,Z2942⟩,⟨⟨Z522,(R (R Z5082 u20 20) u84 84),Z522,Z522⟩,⟨Z1395,Z6218,Z1395,Z1395⟩,⟨(R u45 Z2306 45),(R (R (R Z7467 u16 16) u80 80) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z771 u80 80),(R (R (R (R Z5338 u20 20) u62 62) u84 84) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),Z6470,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2552 113)⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1139,(R (R Z5648 u62 62) u126 126),Z1139,Z1139⟩,⟨(R u38 Z1928 38),Z6698,(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u63 Z2792 63)⟩,⟨⟨(R Z400 u80 80),(R (R Z4847 u62 62) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1253 u84 84),Z6064,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2199,Z7378,Z2199,Z2199⟩,(R Z3023 u60 60)⟩,⟨⟨Z551,(R (R Z5125 u62 62) u126 126),Z551,Z551⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z6298 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2328 109),(R (R Z7487 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R (R (R Z5410 u20 20) u62 62) u84 84) u126 126),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1656 u80 80),(R Z6538 u104 104),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u49 Z2589 49)⟩,⟨⟨(R Z296 u102 102),Z4740,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1167,Z5739,Z1167,Z1167⟩,⟨(R u103 Z2021 103),(R (R Z6932 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2848⟩,⟨⟨Z471,(R (R (R (R Z4950 u20 20) u62 62) u84 84) u126 126),Z471,Z471⟩,⟨Z1315,Z6098,Z1315,Z1315⟩,⟨Z2240,(R (R Z7424 u16 16) u80 80),Z2240,Z2240⟩,(R u124 Z3090 124)⟩,⟨⟨Z573,(R (R Z5194 u20 20) u84 84),Z573,Z573⟩,⟨(R u29 Z1473 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7726,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),Z5458,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6584,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R (R Z2650 u20 20) u60 60)⟩,⟨⟨Z332,Z4770,Z332,Z332⟩,⟨Z1197,Z5978,Z1197,Z1197⟩,⟨(R u109 Z2110 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2871⟩,⟨⟨Z499,Z5043,Z499,Z499⟩,⟨Z1354,Z6154,Z1354,Z1354⟩,⟨(R u100 Z2277 100),(R (R Z7446 u16 16) u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z613 u80 80),Z5224,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1497 93),Z6374,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R Z2460 u16 16),Z3498⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3585,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z720 u80 80),(R (R Z5308 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6434,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u49 Z2523 49)⟩,⟨⟨(R u100 Z180 100),Z3827,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1118,Z5568,Z1118,Z1118⟩,⟨(R (R u100 Z1865 100) u104 104),Z6636,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,(R u38 Z2750 38)⟩,⟨⟨Z365,Z4809,Z365,Z365⟩,⟨Z1235,Z6036,Z1235,Z1235⟩,⟨Z2180,(R (R Z7294 u16 16) u80 80),Z2180,Z2180⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z534,Z5089,Z534,Z534⟩,⟨Z1405,Z6244,Z1405,Z1405⟩,⟨(R u109 Z2315 109),(R (R Z7471 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z776,(R (R Z5352 u20 20) u84 84),Z776,Z776⟩,⟨(R Z1627 u16 16),Z6480,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2556 113)⟩,⟨⟨(R u38 Z263 38),Z3881,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1143,(R (R Z5661 u62 62) u126 126),Z1143,Z1143⟩,⟨(R u38 Z1936 38),Z6774,(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u103 Z2816 103)⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4885,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u29 Z1261 29),(R Z6072 u104 104),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2211,(R (R (R Z7403 u16 16) u80 80) u104 104),Z2211,Z2211⟩,(R u124 Z3034 124)⟩,⟨⟨Z557,(R (R Z5136 u62 62) u126 126),Z557,Z557⟩,⟨(R u124 Z1443 124),(R (R Z6306 u16 16) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2333 45),(R Z7660 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z957 u17 17) u20 20),Z5425,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u38 Z1729 38),Z6548,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u113 Z2603 113)⟩,⟨⟨Z300,Z4751,Z300,Z300⟩,⟨Z1177,(R (R Z5748 u62 62) u126 126),Z1177,Z1177⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R (R Z6938 u16 16) u80 80) u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z2852⟩,⟨⟨Z477,Z4968,Z477,Z477⟩,⟨Z1327,(R (R Z6112 u16 16) u80 80),Z1327,Z1327⟩,⟨Z2246,(R (R Z7428 u16 16) u80 80),Z2246,Z2246⟩,(R u124 Z3094 124)⟩,⟨⟨Z580,(R (R Z5201 u20 20) u84 84),Z580,Z580⟩,⟨(R u93 Z1485 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7808 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),Z5490,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 (R u100 Z1798 100) 103),Z6592,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,(R (R (R Z2654 u20 20) u36 36) u60 60)⟩,⟨⟨(R u103 Z336 103),Z4777,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1201,Z5988,Z1201,Z1201⟩,⟨(R u109 Z2122 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2881⟩,⟨⟨Z503,Z5060,Z503,Z503⟩,⟨Z1358,(R (R Z6174 u16 16) u80 80),Z1358,Z1358⟩,⟨Z2281,(R (R Z7452 u16 16) u80 80),Z2281,Z2281⟩,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨(R Z617 u80 80),Z5235,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1501 29),Z6394,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R Z2484 u80 80),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z741,(R (R Z5316 u20 20) u84 84),Z741,Z741⟩,⟨(R u29 Z1567 29),Z6446,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2527 49)⟩,⟨⟨Z194,Z3843,Z194,Z194⟩,⟨Z1122,(R (R Z5579 u62 62) u126 126),Z1122,Z1122⟩,⟨(R (R u100 Z1869 100) u104 104),Z6658,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,(R (R Z2781 u102 102) u126 126)⟩,⟨⟨(R Z375 u16 16),Z4819,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1242,Z6046,Z1242,Z1242⟩,⟨Z2185,(R (R Z7301 u16 16) u80 80),Z2185,Z2185⟩,(R u124 Z2986 124)⟩,⟨⟨Z542,Z5096,Z542,Z542⟩,⟨Z1409,Z6260,Z1409,Z1409⟩,⟨(R u109 Z2319 109),(R (R Z7475 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z5368 u20 20) u84 84),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1631 u16 16),Z6500,(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z2575⟩,⟨⟨Z276,Z3885,Z276,Z276⟩,⟨Z1147,Z5694,Z1147,Z1147⟩,⟨(R u38 Z1943 38),(R (R Z6786 u16 16) u80 80),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u103 Z2832 103)⟩,⟨⟨(R u65 Z434 65),(R (R Z4899 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1287 93),Z6080,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2224,(R (R Z7411 u16 16) u80 80),Z2224,Z2224⟩,(R u124 Z3080 124)⟩,⟨⟨Z561,(R (R Z5146 u62 62) u126 126),Z561,Z561⟩,⟨Z1451,(R (R Z6314 u16 16) u80 80),Z1451,Z1451⟩,⟨(R u109 Z2356 109),Z7667,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z979,Z5432,Z979,Z979⟩,⟨(R u100 Z1752 100),Z6558,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u113 Z2613 113)⟩,⟨⟨Z314,Z4755,Z314,Z314⟩,⟨Z1181,(R (R Z5858 u62 62) u126 126),Z1181,Z1181⟩,⟨(R u103 Z2029 103),(R (R Z6944 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2858⟩,⟨⟨Z488,(R (R Z4989 u62 62) u126 126),Z488,Z488⟩,⟨Z1344,Z6122,Z1344,Z1344⟩,⟨(R (R Z2267 u36 36) u60 60),(R (R Z7432 u16 16) u80 80),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,(R u124 Z3098 124)⟩,⟨⟨Z593,Z5209,Z593,Z593⟩,⟨(R u93 Z1489 93),(R (R Z6346 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 (R u103 Z2423 103) 109),Z3464⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨(R u93 Z1083 93),(R (R Z5504 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1809 103),(R Z6604 u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u124 Z2665 124)⟩,⟨⟨Z343,(R (R Z4784 u20 20) u84 84),Z343,Z343⟩,⟨Z1209,(R Z5998 u104 104),Z1209,Z1209⟩,⟨Z2138,Z7111,Z2138,Z2138⟩,(R Z2892 u104 104)⟩,⟨⟨Z507,Z5067,Z507,Z507⟩,⟨Z1369,Z6190,Z1369,Z1369⟩,⟨(R u124 (R u100 Z2285 100) 124),(R (R Z7459 u16 16) u80 80),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5247,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),Z6408,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2490 49),Z3531⟩⟩⟩,⟨⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨(R Z748 u16 16),(R (R Z5328 u20 20) u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1581 93),Z6458,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2531 49)⟩,⟨⟨(R u65 Z227 65),Z3854,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1132,Z5604,Z1132,Z1132⟩,⟨(R u45 (R u38 Z1880 38) 45),Z6680,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,(R (R Z2785 u102 102) u126 126)⟩,⟨⟨Z380,(R (R Z4836 u62 62) u126 126),Z380,Z380⟩,⟨(R Z1249 u84 84),Z6056,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2189,Z7315,Z2189,Z2189⟩,Z2999⟩,⟨⟨Z546,Z5108,Z546,Z546⟩,⟨Z1414,Z6278,Z1414,Z1414⟩,⟨(R u109 Z2323 109),(R (R Z7482 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z928,(R (R (R (R Z5401 u20 20) u62 62) u84 84) u126 126),Z928,Z928⟩,⟨Z1650,Z6512,Z1650,Z1650⟩,(R u49 Z2579 49)⟩,⟨⟨Z287,(R (R Z4735 u20 20) u84 84),Z287,Z287⟩,⟨Z1158,Z5733,Z1158,Z1158⟩,⟨(R u103 Z2015 103),Z6822,(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2843⟩,⟨⟨Z455,(R (R Z4919 u62 62) u126 126),Z455,Z455⟩,⟨(R Z1304 u81 81),Z6090,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2236,(R (R Z7418 u16 16) u80 80),Z2236,Z2236⟩,(R u124 Z3085 124)⟩,⟨⟨Z565,Z5179,Z565,Z565⟩,⟨(R Z1460 u84 84),(R (R Z6322 u16 16) u80 80),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2382,Z7673,Z2382,Z2382⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z985 u81 81) u84 84),Z5447,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1765,(R Z6572 u104 104),Z1765,Z1765⟩,(R u113 Z2617 113)⟩,⟨⟨Z328,Z4764,Z328,Z328⟩,⟨Z1186,Z5962,Z1186,Z1186⟩,⟨Z2050,(R Z7015 u104 104),Z2050,Z2050⟩,Z2866⟩,⟨⟨Z495,Z5006,Z495,Z495⟩,⟨Z1349,(R Z6138 u104 104),Z1349,Z1349⟩,⟨(R u124 Z2271 124),(R (R Z7439 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u124 Z3102 124)⟩,⟨⟨Z605,Z5216,Z605,Z605⟩,⟨(R u93 Z1493 93),Z6358,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2456,Z3489⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3811,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1102,Z5525,Z1102,Z1102⟩,⟨(R u100 Z1848 100),(R Z6614 u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u49 Z2682 49)⟩,⟨⟨Z347,(R (R Z4788 u20 20) u84 84),Z347,Z347⟩,⟨Z1216,Z6012,Z1216,Z1216⟩,⟨Z2156,(R (R Z7190 u16 16) u80 80),Z2156,Z2156⟩,(R u113 Z2927 113)⟩,⟨⟨Z511,(R (R Z5074 u20 20) u84 84),Z511,Z511⟩,⟨Z1383,(R Z6202 u104 104),Z1383,Z1383⟩,⟨(R u45 Z2297 45),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u124 Z3308 124)⟩,⟨⟨(R Z693 u16 16),Z5261,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1529 93),Z6416,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2506 113),Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z715,(R (R Z5296 u62 62) u126 126),Z715,Z715⟩,⟨(R u29 Z1554 29),Z6426,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2515 113)⟩,⟨⟨(R u100 Z174 100),Z3824,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1113,Z5538,Z1113,Z1113⟩,⟨(R u100 Z1859 100),(R Z6624 u104 104),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u113 Z2719 113)⟩,⟨⟨Z359,Z4799,Z359,Z359⟩,⟨Z1229,Z6024,Z1229,Z1229⟩,⟨Z2171,(R (R Z7197 u16 16) u80 80),Z2171,Z2171⟩,Z2946⟩,⟨⟨Z524,(R (R Z5084 u20 20) u84 84),Z524,Z524⟩,⟨Z1400,(R (R Z6236 u16 16) u80 80),Z1400,Z1400⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7468 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z772 u80 80),(R (R Z5346 u20 20) u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1604 u127 127),Z6472,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u113 Z2553 113)⟩,⟨⟨Z255,Z3868,Z255,Z255⟩,⟨Z1140,Z5656,Z1140,Z1140⟩,⟨(R u38 Z1930 38),(R (R Z6716 u16 16) u80 80),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u63 Z2796 63)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4852,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1254,Z6066,Z1254,Z1254⟩,⟨Z2205,Z7389,Z2205,Z2205⟩,(R u124 Z3028 124)⟩,⟨⟨Z554,Z5127,Z554,Z554⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z6300 u16 16) u80 80),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2329,(R (R Z7488 u16 16) u80 80),Z2329,Z2329⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R (R (R Z5413 u20 20) u62 62) u84 84) u126 126),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1657 u80 80),(R Z6540 u104 104),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u49 Z2590 49)⟩,⟨⟨(R Z297 u102 102),Z4745,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1169,(R (R Z5741 u62 62) u126 126),Z1169,Z1169⟩,⟨(R u103 Z2022 103),(R (R Z6933 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2849⟩,⟨⟨Z472,Z4959,Z472,Z472⟩,⟨Z1321,Z6100,Z1321,Z1321⟩,⟨Z2241,(R (R Z7425 u16 16) u80 80),Z2241,Z2241⟩,(R u124 Z3091 124)⟩,⟨⟨Z574,(R (R Z5195 u20 20) u84 84),Z574,Z574⟩,⟨(R u29 Z1474 29),(R (R Z6332 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),(R Z7798 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1050 29),Z5460,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6586,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R (R Z2651 u20 20) u36 36)⟩,⟨⟨(R u103 Z333 103),Z4771,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1198,Z5980,Z1198,Z1198⟩,⟨(R u109 Z2115 109),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2873⟩,⟨⟨Z500,(R (R Z5052 u62 62) u126 126),Z500,Z500⟩,⟨Z1355,Z6156,Z1355,Z1355⟩,⟨(R u124 Z2278 124),(R (R Z7447 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u63 Z3216 63)⟩,⟨⟨(R Z614 u80 80),Z5229,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1498 93),Z6378,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R Z2461 u16 16),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z721 u80 80),(R (R Z5313 u20 20) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1564 29),Z6436,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2524 49)⟩,⟨⟨(R u100 Z182 100),Z3829,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1119,(R (R Z5570 u62 62) u126 126),Z1119,Z1119⟩,⟨(R (R u100 Z1866 100) u104 104),Z6638,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,(R Z2756 u62 62)⟩,⟨⟨Z366,(R (R Z4811 u62 62) u126 126),Z366,Z366⟩,⟨Z1236,Z6038,Z1236,Z1236⟩,⟨Z2182,(R (R Z7298 u16 16) u80 80),Z2182,Z2182⟩,(R u124 Z2975 124)⟩,⟨⟨Z536,Z5090,Z536,Z536⟩,⟨Z1406,Z6246,Z1406,Z1406⟩,⟨(R u109 Z2316 109),(R (R Z7472 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,(R (R Z5359 u20 20) u84 84),Z883,Z883⟩,⟨Z1628,Z6488,Z1628,Z1628⟩,(R u113 Z2557 113)⟩,⟨⟨Z264,Z3882,Z264,Z264⟩,⟨Z1144,Z5687,Z1144,Z1144⟩,⟨(R u38 Z1937 38),(R (R Z6781 u16 16) u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u103 Z2819 103)⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z4887 u62 62) u126 126),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R Z1278 u17 17),Z6074,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2212,(R (R Z7404 u16 16) u80 80),Z2212,Z2212⟩,(R u124 Z3035 124)⟩,⟨⟨Z558,Z5141,Z558,Z558⟩,⟨Z1445,(R (R Z6308 u16 16) u80 80),Z1445,Z1445⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z7661 u104 104),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z958 u17 17) u20 20),Z5427,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u38 Z1730 38),Z6552,(R u38 Z1730 38),(R u38 Z1730 38)⟩,(R u113 Z2604 113)⟩,⟨⟨Z302,(R (R Z4752 u20 20) u84 84),Z302,Z302⟩,⟨Z1178,Z5839,Z1178,Z1178⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z6939 u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z2853⟩,⟨⟨Z478,Z4972,Z478,Z478⟩,⟨Z1335,Z6114,Z1335,Z1335⟩,⟨Z2249,(R (R Z7429 u16 16) u80 80),Z2249,Z2249⟩,(R u124 Z3095 124)⟩,⟨⟨Z581,(R (R Z5204 u20 20) u84 84),Z581,Z581⟩,⟨(R u93 Z1486 93),(R (R Z6341 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),Z7833,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1799 100),Z6594,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u124 Z2659 124)⟩,⟨⟨Z340,Z4778,Z340,Z340⟩,⟨Z1203,Z5990,Z1203,Z1203⟩,⟨(R u109 Z2128 109),(R (R Z7081 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2884⟩,⟨⟨Z504,Z5061,Z504,Z504⟩,⟨Z1359,Z6178,Z1359,Z1359⟩,⟨(R u124 (R u100 Z2282 100) 124),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z618,Z5236,Z618,Z618⟩,⟨(R u29 Z1502 29),Z6398,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2485 u80 80) u104 104),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z742,(R (R Z5320 u20 20) u84 84),Z742,Z742⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6452,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2528 49)⟩,⟨⟨(R u1 Z195 1),Z3847,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1124,(R (R Z5582 u62 62) u126 126),Z1124,Z1124⟩,⟨(R (R u100 Z1870 100) u104 104),Z6660,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,(R Z2782 u126 126)⟩,⟨⟨(R Z377 u16 16),Z4822,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1243,Z6050,Z1243,Z1243⟩,⟨Z2186,(R (R Z7302 u16 16) u80 80),Z2186,Z2186⟩,(R u124 Z2987 124)⟩,⟨⟨Z543,Z5098,Z543,Z543⟩,⟨Z1410,(R Z6262 u104 104),Z1410,Z1410⟩,⟨(R u109 Z2320 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3330⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z908 u17 17),(R (R (R (R Z5371 u20 20) u62 62) u84 84) u126 126),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1632 u16 16),(R Z6502 u104 104),(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u49 Z2576 49)⟩,⟨⟨Z281,Z3886,Z281,Z281⟩,⟨Z1148,(R (R Z5696 u62 62) u126 126),Z1148,Z1148⟩,⟨(R u38 Z1946 38),(R (R Z6788 u16 16) u80 80),(R u38 Z1946 38),(R u38 Z1946 38)⟩,(R Z2835 u127 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z4905 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1292 93),Z6084,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2225,(R (R Z7413 u16 16) u80 80),Z2225,Z2225⟩,(R u124 Z3082 124)⟩,⟨⟨Z562,Z5172,Z562,Z562⟩,⟨(R u124 Z1452 124),(R (R Z6316 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2359 109),Z7668,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z980,Z5439,Z980,Z980⟩,⟨(R u100 Z1753 100),Z6562,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u113 Z2614 113)⟩,⟨⟨Z321,Z4756,Z321,Z321⟩,⟨Z1182,(R Z5922 u104 104),Z1182,Z1182⟩,⟨(R u38 Z2044 38),(R (R Z6945 u16 16) u80 80),(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z2859⟩,⟨⟨Z489,Z4996,Z489,Z489⟩,⟨Z1345,Z6130,Z1345,Z1345⟩,⟨(R (R Z2268 u36 36) u60 60),(R (R Z7433 u16 16) u80 80),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,(R u124 Z3099 124)⟩,⟨⟨Z594,Z5210,Z594,Z594⟩,⟨(R u93 Z1490 93),(R (R Z6348 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2435,Z3465⟩⟩,⟨⟨⟨Z146,Z3795,Z146,Z146⟩,⟨Z1095,Z5515,Z1095,Z1095⟩,⟨(R u103 Z1810 103),(R Z6606 u104 104),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u124 (R u100 Z2668 100) 124)⟩,⟨⟨(R u103 Z344 103),(R (R Z4785 u20 20) u84 84),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1210,(R Z6000 u104 104),Z1210,Z1210⟩,⟨Z2144,Z7117,Z2144,Z2144⟩,(R u49 Z2895 49)⟩,⟨⟨Z508,Z5069,Z508,Z508⟩,⟨Z1370,Z6194,Z1370,Z1370⟩,⟨(R u100 Z2286 100),(R (R Z7460 u16 16) u80 80),(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5252,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z6410,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2492 49),Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3615,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z750,(R (R Z5329 u20 20) u84 84),Z750,Z750⟩,⟨(R u93 Z1582 93),Z6460,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2532 49)⟩,⟨⟨(R u65 Z232 65),Z3855,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1133,(R (R Z5606 u62 62) u126 126),Z1133,Z1133⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6688,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R (R Z2786 u102 102) u126 126)⟩,⟨⟨Z382,Z4838,Z382,Z382⟩,⟨(R Z1250 u84 84),Z6058,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2193,Z7327,Z2193,Z2193⟩,(R u63 Z3011 63)⟩,⟨⟨Z547,Z5109,Z547,Z547⟩,⟨Z1416,Z6282,Z1416,Z1416⟩,⟨(R u109 Z2324 109),(R (R Z7484 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z929,(R (R Z5403 u20 20) u84 84),Z929,Z929⟩,⟨(R Z1653 u80 80),Z6516,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u49 Z2586 49)⟩,⟨⟨Z290,Z4736,Z290,Z290⟩,⟨Z1160,Z5734,Z1160,Z1160⟩,⟨(R u103 Z2016 103),Z6877,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2844⟩,⟨⟨Z459,(R (R Z4935 u62 62) u126 126),Z459,Z459⟩,⟨Z1307,Z6092,Z1307,Z1307⟩,⟨Z2237,(R (R Z7421 u16 16) u80 80),Z2237,Z2237⟩,(R u124 Z3087 124)⟩,⟨⟨Z567,(R (R Z5181 u62 62) u126 126),Z567,Z567⟩,⟨(R u29 Z1468 29),(R (R Z6324 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),Z7674,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z5448,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),Z6574,(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,Z2626⟩,⟨⟨Z329,(R (R Z4766 u62 62) u126 126),Z329,Z329⟩,⟨Z1193,(R (R Z5970 u16 16) u80 80),Z1193,Z1193⟩,⟨(R (R Z2055 u36 36) u39 39),(R (R Z7038 u16 16) u80 80),(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,Z2867⟩,⟨⟨Z496,Z5007,Z496,Z496⟩,⟨Z1350,(R Z6140 u104 104),Z1350,Z1350⟩,⟨(R u100 Z2273 100),(R (R Z7442 u16 16) u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u124 Z3103 124)⟩,⟨⟨Z606,Z5218,Z606,Z606⟩,⟨(R u93 Z1494 93),Z6362,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R Z2457 u16 16),Z3491⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3818,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1106,Z5526,Z1106,Z1106⟩,⟨(R u100 Z1852 100),(R Z6616 u104 104),(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u49 Z2693 49)⟩,⟨⟨Z353,(R (R Z4792 u20 20) u84 84),Z353,Z353⟩,⟨Z1217,Z6016,Z1217,Z1217⟩,⟨Z2157,(R (R Z7191 u16 16) u80 80),Z2157,Z2157⟩,(R u113 Z2928 113)⟩,⟨⟨Z512,(R (R Z5075 u20 20) u84 84),Z512,Z512⟩,⟨Z1388,(R Z6204 u104 104),Z1388,Z1388⟩,⟨(R u45 Z2299 45),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z694 u16 16),Z5262,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1531 93),(R Z6418 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2507 113),Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3581,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z718 u80 80),Z5299,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1555 29),Z6428,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨(R u100 Z176 100),Z3825,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1114,(R (R Z5540 u62 62) u126 126),Z1114,Z1114⟩,⟨(R u100 Z1860 100),(R Z6626 u104 104),(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2731⟩,⟨⟨Z360,Z4802,Z360,Z360⟩,⟨Z1230,Z6030,Z1230,Z1230⟩,⟨Z2177,(R (R Z7200 u16 16) u80 80),Z2177,Z2177⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z525,(R (R (R (R Z5086 u20 20) u62 62) u84 84) u126 126),Z525,Z525⟩,⟨Z1402,Z6238,Z1402,Z1402⟩,⟨(R u109 Z2313 109),(R (R Z7469 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z773 u80 80),(R (R Z5348 u20 20) u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,Z6476,Z1606,Z1606⟩,(R u113 Z2554 113)⟩,⟨⟨Z261,Z3875,Z261,Z261⟩,⟨Z1141,Z5657,Z1141,Z1141⟩,⟨(R u38 Z1931 38),(R (R Z6733 u16 16) u80 80),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u63 Z2805 63)⟩,⟨⟨(R Z402 u104 104),Z4855,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u29 Z1255 29),Z6068,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,(R (R Z7399 u16 16) u80 80),Z2209,Z2209⟩,(R u124 Z3029 124)⟩,⟨⟨Z555,Z5131,Z555,Z555⟩,⟨Z1440,(R (R Z6302 u16 16) u80 80),Z1440,Z1440⟩,⟨(R u45 Z2330 45),Z7571,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3357⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,⟨(R Z934 u81 81),Z5420,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1658 u80 80),Z6542,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u49 Z2591 49)⟩,⟨⟨(R Z298 u102 102),Z4747,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1172,Z5743,Z1172,Z1172⟩,⟨(R u103 Z2023 103),(R (R Z6934 u16 16) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2850⟩,⟨⟨Z475,Z4960,Z475,Z475⟩,⟨Z1322,Z6106,Z1322,Z1322⟩,⟨Z2242,(R (R (R Z7426 u16 16) u80 80) u104 104),Z2242,Z2242⟩,(R u124 Z3092 124)⟩,⟨⟨Z575,(R (R Z5196 u20 20) u84 84),Z575,Z575⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6334 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7803 u104 104),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1051 29),(R (R Z5462 u62 62) u126 126),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 (R u100 Z1796 100) 103),Z6588,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,(R (R (R Z2652 u20 20) u36 36) u60 60)⟩,⟨⟨Z334,Z4772,Z334,Z334⟩,⟨Z1199,Z5984,Z1199,Z1199⟩,⟨(R u109 Z2116 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2875⟩,⟨⟨Z501,(R (R Z5057 u20 20) u84 84),Z501,Z501⟩,⟨Z1356,Z6162,Z1356,Z1356⟩,⟨(R u100 Z2279 100),(R (R Z7448 u16 16) u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u63 (R Z3232 u61 61) 63)⟩,⟨⟨Z615,Z5231,Z615,Z615⟩,⟨(R u93 Z1499 93),Z6386,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R Z2482 u104 104),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z722,(R (R Z5314 u20 20) u84 84),Z722,Z722⟩,⟨(R u29 Z1565 29),Z6438,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2525 49)⟩,⟨⟨(R u100 Z185 100),Z3830,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1120,Z5573,Z1120,Z1120⟩,⟨(R (R u100 Z1867 100) u104 104),Z6640,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,Z2764⟩,⟨⟨Z369,Z4814,Z369,Z369⟩,⟨Z1237,Z6040,Z1237,Z1237⟩,⟨Z2183,(R (R (R Z7299 u16 16) u80 80) u104 104),Z2183,Z2183⟩,(R u124 Z2976 124)⟩,⟨⟨Z539,Z5091,Z539,Z539⟩,⟨Z1407,Z6254,Z1407,Z1407⟩,⟨(R u109 Z2317 109),(R (R Z7473 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z903,(R (R (R (R Z5361 u20 20) u62 62) u84 84) u126 126),Z903,Z903⟩,⟨(R Z1629 u16 16),Z6494,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2558 113)⟩,⟨⟨(R u38 Z267 38),Z3883,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1145,Z5689,Z1145,Z1145⟩,⟨(R u38 Z1940 38),(R (R Z6782 u16 16) u80 80),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u103 Z2823 103)⟩,⟨⟨Z406,Z4890,Z406,Z406⟩,⟨(R u93 Z1281 93),Z6076,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2215,(R (R Z7409 u16 16) u80 80),Z2215,Z2215⟩,(R Z3051 u127 127)⟩,⟨⟨Z559,Z5142,Z559,Z559⟩,⟨(R u124 Z1446 124),(R (R Z6310 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2336 45),(R Z7662 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3726,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5429 u62 62) u126 126),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u38 Z1731 38),Z6554,(R u38 Z1731 38),(R u38 Z1731 38)⟩,(R u113 Z2605 113)⟩,⟨⟨Z305,Z4753,Z305,Z305⟩,⟨Z1179,(R (R Z5841 u62 62) u126 126),Z1179,Z1179⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6940 u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z2856⟩,⟨⟨Z483,Z4975,Z483,Z483⟩,⟨Z1336,Z6118,Z1336,Z1336⟩,⟨Z2255,(R (R Z7430 u16 16) u80 80),Z2255,Z2255⟩,(R u124 Z3096 124)⟩,⟨⟨Z585,(R (R (R (R Z5206 u20 20) u62 62) u84 84) u126 126),Z585,Z585⟩,⟨(R u93 Z1487 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3462⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),Z5495,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1800 100),Z6596,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u100 Z2660 100)⟩,⟨⟨(R u103 Z341 103),Z4780,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1204,Z5992,Z1204,Z1204⟩,⟨(R Z2133 u97 97),(R Z7099 u104 104),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R Z2889 u104 104)⟩,⟨⟨Z505,Z5062,Z505,Z505⟩,⟨Z1360,Z6182,Z1360,Z1360⟩,⟨(R u100 Z2283 100),(R (R Z7454 u16 16) u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3264⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5243,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),Z6402,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R Z2486 u80 80) u104 104),Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z746 u16 16),(R (R Z5321 u20 20) u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6454,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2529 49)⟩,⟨⟨(R u65 Z221 65),Z3848,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1128,(R (R Z5596 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1871,Z6668,Z1871,Z1871⟩,(R Z2783 u102 102)⟩,⟨⟨(R Z378 u16 16),(R (R Z4824 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1247,Z6052,Z1247,Z1247⟩,⟨Z2187,(R (R Z7305 u16 16) u80 80),Z2187,Z2187⟩,(R u124 Z2988 124)⟩,⟨⟨Z544,(R (R Z5100 u62 62) u126 126),Z544,Z544⟩,⟨Z1411,(R Z6264 u104 104),Z1411,Z1411⟩,⟨(R u109 Z2321 109),(R (R Z7478 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,(R (R Z5397 u20 20) u84 84),Z926,Z926⟩,⟨Z1637,(R Z6504 u104 104),Z1637,Z1637⟩,(R u49 Z2577 49)⟩,⟨⟨Z284,Z4733,Z284,Z284⟩,⟨Z1154,(R (R Z5703 u62 62) u126 126),Z1154,Z1154⟩,⟨(R u38 Z1948 38),(R (R Z6791 u16 16) u80 80),(R u38 Z1948 38),(R u38 Z1948 38)⟩,Z2840⟩,⟨⟨(R u65 Z441 65),Z4915,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1293 93),Z6086,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2231,(R (R (R Z7415 u16 16) u80 80) u104 104),Z2231,Z2231⟩,(R u124 Z3083 124)⟩,⟨⟨Z563,Z5174,Z563,Z563⟩,⟨(R u124 Z1455 124),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2362 109),Z7670,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3737,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5441 u62 62) u126 126),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u100 Z1754 100),Z6566,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u113 Z2615 113)⟩,⟨⟨(R Z323 u39 39),Z4757,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1183,Z5954,Z1183,Z1183⟩,⟨(R u38 Z2045 38),(R Z7012 u104 104),(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z2860⟩,⟨⟨Z491,(R (R Z5000 u62 62) u126 126),Z491,Z491⟩,⟨Z1347,Z6134,Z1347,Z1347⟩,⟨Z2269,(R (R Z7434 u16 16) u80 80),Z2269,Z2269⟩,(R u124 Z3100 124)⟩,⟨⟨Z595,Z5211,Z595,Z595⟩,⟨(R u93 Z1491 93),Z6350,(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2443,Z3467⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3799,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1096,(R (R Z5519 u62 62) u126 126),Z1096,Z1096⟩,⟨(R u100 Z1846 100),(R Z6608 u104 104),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u124 (R u100 Z2671 100) 124)⟩,⟨⟨(R u103 Z345 103),(R (R Z4786 u20 20) u84 84),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1211,Z6006,Z1211,Z1211⟩,⟨Z2150,Z7183,Z2150,Z2150⟩,(R u49 Z2902 49)⟩,⟨⟨Z509,(R (R Z5071 u62 62) u126 126),Z509,Z509⟩,⟨Z1376,Z6198,Z1376,Z1376⟩,⟨(R u124 Z2287 124),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3284⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5254,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),Z6412,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2496 49),Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3617,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z767,(R (R Z5334 u20 20) u84 84),Z767,Z767⟩,⟨(R u93 Z1590 93),(R Z6462 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u65 Z233 65),Z3857,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1134,(R (R Z5636 u62 62) u126 126),Z1134,Z1134⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6694,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2787⟩,⟨⟨Z385,Z4842,Z385,Z385⟩,⟨Z1251,Z6060,Z1251,Z1251⟩,⟨Z2197,Z7348,Z2197,Z2197⟩,(R u63 Z3016 63)⟩,⟨⟨Z548,(R (R Z5113 u62 62) u126 126),Z548,Z548⟩,⟨Z1419,(R (R Z6294 u16 16) u80 80),Z1419,Z1419⟩,⟨(R u109 Z2325 109),(R (R Z7485 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5404 u20 20) u84 84),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1654,Z6520,Z1654,Z1654⟩,(R u49 Z2587 49)⟩,⟨⟨Z294,Z4738,Z294,Z294⟩,⟨Z1165,(R (R Z5736 u62 62) u126 126),Z1165,Z1165⟩,⟨(R u103 Z2019 103),(R (R Z6886 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2846⟩,⟨⟨Z465,(R (R Z4938 u20 20) u84 84),Z465,Z465⟩,⟨Z1309,Z6094,Z1309,Z1309⟩,⟨Z2238,(R (R Z7422 u16 16) u80 80),Z2238,Z2238⟩,(R u124 Z3088 124)⟩,⟨⟨Z568,(R (R Z5188 u62 62) u126 126),Z568,Z568⟩,⟨(R u29 Z1469 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7678,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z988 u81 81),(R (R Z5452 u62 62) u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),Z6578,(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,Z2628⟩,⟨⟨(R u103 Z330 103),(R (R Z4768 u20 20) u84 84),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1195,(R (R Z5972 u16 16) u80 80),Z1195,Z1195⟩,⟨Z2083,(R (R Z7053 u16 16) u80 80),Z2083,Z2083⟩,Z2868⟩,⟨⟨Z497,(R (R Z5010 u62 62) u126 126),Z497,Z497⟩,⟨Z1352,Z6142,Z1352,Z1352⟩,⟨(R u124 Z2274 124),(R (R Z7443 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3104 124)⟩,⟨⟨Z607,(R (R Z5220 u62 62) u126 126),Z607,Z607⟩,⟨(R u93 Z1495 93),Z6366,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R Z2458 u16 16),Z3495⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3820,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1107,(R (R Z5530 u62 62) u126 126),Z1107,Z1107⟩,⟨(R u100 Z1853 100),(R Z6618 u104 104),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u113 Z2708 113)⟩,⟨⟨Z354,(R (R Z4793 u20 20) u84 84),Z354,Z354⟩,⟨Z1221,Z6018,Z1221,Z1221⟩,⟨Z2158,(R (R Z7192 u16 16) u80 80),Z2158,Z2158⟩,(R u113 Z2933 113)⟩,⟨⟨Z518,(R (R Z5076 u20 20) u84 84),Z518,Z518⟩,⟨Z1391,Z6206,Z1391,Z1391⟩,⟨(R u45 Z2303 45),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨(R Z695 u16 16),Z5264,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1532 93),(R Z6420 u104 104),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2508 113),Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3582,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z719 u80 80),(R (R Z5301 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1556 29),Z6432,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2522⟩,⟨⟨Z178,Z3826,Z178,Z178⟩,⟨Z1116,Z5566,Z1116,Z1116⟩,⟨(R u100 Z1864 100),(R Z6628 u104 104),(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2734⟩,⟨⟨Z363,Z4806,Z363,Z363⟩,⟨Z1231,Z6034,Z1231,Z1231⟩,⟨Z2179,(R (R Z7201 u16 16) u80 80),Z2179,Z2179⟩,(R Z2970 u60 60)⟩,⟨⟨Z531,Z5088,Z531,Z531⟩,⟨Z1403,Z6242,Z1403,Z1403⟩,⟨(R u109 Z2314 109),(R (R Z7470 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z774 u80 80),(R (R (R (R Z5350 u20 20) u62 62) u84 84) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1624,Z6478,Z1624,Z1624⟩,(R u113 Z2555 113)⟩,⟨⟨(R u38 Z262 38),Z3880,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1142,Z5659,Z1142,Z1142⟩,⟨(R u38 Z1935 38),(R (R Z6749 u16 16) u80 80),(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R Z2810 u39 39)⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z4857 u62 62) u126 126),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u29 Z1260 29),(R Z6070 u104 104),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2210,(R (R Z7400 u16 16) u80 80),Z2210,Z2210⟩,(R u124 Z3033 124)⟩,⟨⟨Z556,Z5132,Z556,Z556⟩,⟨Z1442,(R (R Z6304 u16 16) u80 80),Z1442,Z1442⟩,⟨(R u45 (R u38 Z2331 38) 45),Z7577,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,Z5424,Z936,Z936⟩,⟨Z1712,Z6546,Z1712,Z1712⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z299 u102 102),(R (R Z4749 u62 62) u126 126),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1175,(R (R Z5745 u62 62) u126 126),Z1175,Z1175⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6936 u16 16) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2851⟩,⟨⟨Z476,(R (R Z4964 u62 62) u126 126),Z476,Z476⟩,⟨Z1323,(R (R Z6110 u16 16) u80 80),Z1323,Z1323⟩,⟨Z2243,(R (R Z7427 u16 16) u80 80),Z2243,Z2243⟩,(R u124 Z3093 124)⟩,⟨⟨Z579,(R (R Z5197 u20 20) u84 84),Z579,Z579⟩,⟨(R u93 Z1484 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),(R Z7804 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1065 u17 17),Z5488,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R u103 (R u100 Z1797 100) 103),Z6590,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,(R (R (R Z2653 u20 20) u36 36) u60 60)⟩,⟨⟨(R u103 Z335 103),Z4773,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1200,Z5986,Z1200,Z1200⟩,⟨(R u109 Z2121 109),(R (R Z7077 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2877⟩,⟨⟨Z502,Z5058,Z502,Z502⟩,⟨Z1357,Z6170,Z1357,Z1357⟩,⟨(R u124 Z2280 124),(R (R Z7451 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨(R Z616 u80 80),(R (R Z5233 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1500,Z6390,Z1500,Z1500⟩,(R (R Z2483 u80 80) u104 104),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z724,(R (R Z5315 u20 20) u84 84),Z724,Z724⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6442,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u49 Z2526 49)⟩,⟨⟨(R Z188 u84 84),Z3831,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1121,(R (R Z5575 u62 62) u126 126),Z1121,Z1121⟩,⟨(R u100 Z1868 100),Z6656,(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z2773⟩,⟨⟨Z372,Z4815,Z372,Z372⟩,⟨Z1241,(R (R Z6042 u16 16) u80 80),Z1241,Z1241⟩,⟨Z2184,(R (R Z7300 u16 16) u80 80),Z2184,Z2184⟩,Z2982⟩,⟨⟨Z541,Z5095,Z541,Z541⟩,⟨Z1408,Z6258,Z1408,Z1408⟩,⟨(R u109 Z2318 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3326⟩⟩,⟨⟨⟨Z61,Z3642,Z61,Z61⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z5367 u20 20) u84 84),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1630 u16 16),Z6498,(R Z1630 u16 16),(R Z1630 u16 16)⟩,Z2574⟩,⟨⟨Z275,Z3884,Z275,Z275⟩,⟨Z1146,(R (R Z5691 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u38 Z1941 38),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u1 Z408 1),(R (R Z4892 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),Z6078,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2223,(R (R Z7410 u16 16) u80 80),Z2223,Z2223⟩,(R u124 Z3079 124)⟩,⟨⟨Z560,Z5144,Z560,Z560⟩,⟨(R u124 Z1449 124),(R (R Z6312 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R Z7663 u104 104),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3729,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z5431,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6556,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,(R u113 Z2612 113)⟩,⟨⟨Z308,Z4754,Z308,Z308⟩,⟨Z1180,(R (R Z5848 u62 62) u126 126),Z1180,Z1180⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6941 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2857⟩,⟨⟨Z486,(R (R Z4977 u62 62) u126 126),Z486,Z486⟩,⟨Z1341,Z6120,Z1341,Z1341⟩,⟨(R (R Z2266 u36 36) u60 60),(R (R Z7431 u16 16) u80 80),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,(R u124 Z3097 124)⟩,⟨⟨(R Z588 u16 16),Z5208,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2421 109),Z3463⟩⟩,⟨⟨⟨Z139,Z3793,Z139,Z139⟩,⟨(R u93 Z1082 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1808 103),(R Z6602 u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u124 (R u100 Z2662 100) 124)⟩,⟨⟨(R u103 Z342 103),(R (R Z4782 u62 62) u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1205,Z5996,Z1205,Z1205⟩,⟨Z2136,Z7106,Z2136,Z2136⟩,(R Z2891 u104 104)⟩,⟨⟨Z506,Z5066,Z506,Z506⟩,⟨Z1368,Z6184,Z1368,Z1368⟩,⟨(R u124 Z2284 124),(R (R Z7456 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5245 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),Z6404,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2487 u80 80) u104 104),Z3528⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3613,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z747 u16 16),(R (R (R (R Z5325 u20 20) u62 62) u84 84) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1580 93),Z6456,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2530 49)⟩,⟨⟨(R u65 Z226 65),Z3850,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1131,Z5602,Z1131,Z1131⟩,⟨(R u45 (R u38 Z1879 38) 45),Z6676,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,(R (R Z2784 u102 102) u126 126)⟩,⟨⟨(R Z379 u16 16),Z4827,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1248 u84 84),Z6054,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2188,(R (R Z7306 u16 16) u80 80),Z2188,Z2188⟩,(R Z2997 u126 126)⟩,⟨⟨Z545,Z5104,Z545,Z545⟩,⟨Z1413,Z6276,Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,(R (R Z5399 u20 20) u84 84),Z927,Z927⟩,⟨Z1641,Z6506,Z1641,Z1641⟩,(R u49 Z2578 49)⟩,⟨⟨Z285,Z4734,Z285,Z285⟩,⟨Z1155,Z5732,Z1155,Z1155⟩,⟨(R u38 Z1949 38),(R (R Z6792 u16 16) u80 80),(R u38 Z1949 38),(R u38 Z1949 38)⟩,Z2841⟩,⟨⟨(R u65 Z447 65),Z4917,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1299 93),Z6088,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2235,(R (R Z7416 u16 16) u80 80),Z2235,Z2235⟩,(R u124 Z3084 124)⟩,⟨⟨Z564,(R (R Z5176 u62 62) u126 126),Z564,Z564⟩,⟨(R u124 Z1458 124),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2381 u102 102) u126 126),Z7671,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z984 u81 81) u84 84),Z5443,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z6570 u104 104),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z326 u39 39),Z4761,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1184,Z5956,Z1184,Z1184⟩,⟨(R u38 Z2046 38),(R Z7014 u104 104),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z2864⟩,⟨⟨Z492,Z5005,Z492,Z492⟩,⟨Z1348,Z6136,Z1348,Z1348⟩,⟨(R u100 Z2270 100),(R (R Z7437 u16 16) u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u124 Z3101 124)⟩,⟨⟨Z599,Z5215,Z599,Z599⟩,⟨(R u93 Z1492 93),Z6354,(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2452,Z3488⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3800,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1098,Z5521,Z1098,Z1098⟩,⟨(R u100 Z1847 100),(R Z6612 u104 104),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2681⟩,⟨⟨(R u103 Z346 103),(R (R Z4787 u20 20) u84 84),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1215,Z6008,Z1215,Z1215⟩,⟨Z2151,(R (R Z7189 u16 16) u80 80),Z2151,Z2151⟩,(R u113 Z2921 113)⟩,⟨⟨Z510,(R (R Z5073 u20 20) u84 84),Z510,Z510⟩,⟨Z1380,Z6200,Z1380,Z1380⟩,⟨(R u124 (R u100 Z2288 100) 124),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5256 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),Z6414,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3618,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z768,(R (R Z5336 u20 20) u84 84),Z768,Z768⟩,⟨(R u93 Z1591 93),(R Z6464 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2551 113)⟩,⟨⟨Z244,Z3861,Z244,Z244⟩,⟨Z1137,(R (R Z5641 u62 62) u126 126),Z1137,Z1137⟩,⟨(R u38 Z1925 38),Z6696,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u63 Z2789 63)⟩,⟨⟨Z391,Z4845,Z391,Z391⟩,⟨(R Z1252 u84 84),Z6062,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2198,(R Z7370 u104 104),Z2198,Z2198⟩,(R u63 Z3018 63)⟩,⟨⟨Z550,Z5123,Z550,Z550⟩,⟨Z1425,(R (R Z6296 u16 16) u80 80),Z1425,Z1425⟩,⟨(R u109 Z2326 109),(R (R Z7486 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R (R (R Z5406 u20 20) u62 62) u84 84) u126 126),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1655 u80 80),Z6534,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2588 49)⟩,⟨⟨(R Z295 u102 102),Z4739,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1166,Z5738,Z1166,Z1166⟩,⟨(R u103 Z2020 103),Z6925,(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z2847⟩,⟨⟨Z466,(R (R Z4946 u20 20) u84 84),Z466,Z466⟩,⟨Z1310,Z6096,Z1310,Z1310⟩,⟨Z2239,(R (R Z7423 u16 16) u80 80),Z2239,Z2239⟩,(R u124 Z3089 124)⟩,⟨⟨Z569,(R (R Z5193 u20 20) u84 84),Z569,Z569⟩,⟨(R u29 Z1470 29),(R (R Z6328 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2386 45),Z7684,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1042,Z5457,Z1042,Z1042⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),Z6580,(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,(R (R Z2649 u36 36) u60 60)⟩,⟨⟨Z331,Z4769,Z331,Z331⟩,⟨Z1196,Z5974,Z1196,Z1196⟩,⟨(R u45 Z2084 45),(R (R Z7070 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2870⟩,⟨⟨Z498,(R (R Z5040 u62 62) u126 126),Z498,Z498⟩,⟨Z1353,Z6152,Z1353,Z1353⟩,⟨(R u124 (R u100 Z2276 100) 124),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z612 u80 80),Z5223,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1496 93),Z6368,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R Z2459 u16 16),Z3496⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3821,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1108,Z5535,Z1108,Z1108⟩,⟨(R u100 Z1854 100),(R Z6620 u104 104),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u113 Z2713 113)⟩,⟨⟨Z356,(R (R Z4795 u20 20) u84 84),Z356,Z356⟩,⟨(R Z1224 u20 20),Z6020,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2159,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2159,Z2159⟩,(R u113 Z2939 113)⟩,⟨⟨Z519,(R (R Z5081 u20 20) u84 84),Z519,Z519⟩,⟨Z1394,Z6216,Z1394,Z1394⟩,⟨(R u45 Z2305 45),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3317⟩,⟨⟨Z696,(R (R Z5266 u62 62) u126 126),Z696,Z696⟩,⟨(R u93 Z1534 93),Z6422,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2511 113),Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30618 ok30618)
