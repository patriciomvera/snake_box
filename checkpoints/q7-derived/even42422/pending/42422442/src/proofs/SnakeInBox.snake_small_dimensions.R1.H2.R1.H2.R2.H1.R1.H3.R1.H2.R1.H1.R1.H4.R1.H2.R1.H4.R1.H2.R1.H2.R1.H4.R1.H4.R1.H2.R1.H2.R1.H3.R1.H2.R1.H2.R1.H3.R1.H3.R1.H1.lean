import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s37776 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 9150593979034708475980) (lf 57349)) (node (lf 11745452171) (lf 1008900885470511148) (lf 129749620293640) (lf 11745452171)) (node (lf 59928820162629) (lf 98965710602256) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930667) (lf 7379562415175108132908) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1006739467) (lf 3490125) (lf 138002668584968) (lf 1006739467)) (node (lf 7717969971) (lf 900827140072210486) (lf 9076861011850404134926) (lf 7717969971)) (node (lf 16443416773) (lf 9371702681051725103134) (lf 16443416773) (lf 16443416773)) (node (lf 16577880275) (lf 9298023799943902789678) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 3219847) (lf 138005219033110) (lf 3422724115)) (node (lf 1007677) (lf 112163273179212) (lf 1153049058962374692) (lf 1007677)) (node (lf 17114603743) (lf 123155906297886) (lf 17114603743) (lf 17114603743)) (node (lf 135805189939383) (lf 139650057355316) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 125906229469349) (lf 878297595452440606) (lf 140750777180230) (lf 125906229469349)) (node (lf 1728707) (lf 1144037463741677664) (lf 9076861042636729712710) (lf 1728707)) (node (lf 16443547845) (lf 8265042157312772997160) (lf 16443547845) (lf 16443547845)) (node (lf 141304358969569) (lf 9371864829330008408128) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1335431) (lf 3375405) (lf 15033303136) (lf 1335431)) (node (lf 12684992677) (lf 864786796906020910) (lf 1062963868517138440) (lf 12684992677)) (node (lf 130306155323533) (lf 7527136352371890192400) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 112161729380396) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3020005381) (lf 3473761) (lf 1130511268005314572) (lf 3020005381)) (node (lf 64324987297813) (lf 1144014369366499382) (lf 91263223513110) (lf 64324987297813)) (node (lf 1761493) (lf 7084333437505344225310) (lf 1761493) (lf 1761493)) (node (lf 112434528969722038816768052) (lf 117659421818926) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10256777044239291965458) (lf 734173610343907344) (lf 1062940781927301158) (lf 10256777044239291965458)) (node (lf 2056363) (lf 1335408) (lf 9002947947960004640806) (lf 2056363)) (node (lf 1843421) (lf 9371954882630858309662) (lf 1843421) (lf 1843421)) (node (lf 1693419988130267192) (lf 7822284278442500816950) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 56628003266567) (lf 1135014319085289502) (lf 1130534363923857512) (lf 56628003266567)) (node (lf 8412634141899923931268) (lf 7379409277394614468624) (lf 9076870070726705397868) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 11275206696) (lf 15638257863) (lf 15638257863)) (node (lf 3227907) (lf 9150548936441364922432) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3309881) (lf 1008923971792142422) (lf 4630683653)) (node (lf 1360147563759845390) (lf 819754099167117364) (lf 1153011673955860492) (lf 1360147563759845390)) (node (lf 62128917192777) (lf 918813496337596432) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856897071) (lf 9150539918246993887276) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 25840603766799) (lf 3359083) (lf 936833944174329870) (lf 25840603766799)) (node (lf 65424767508503) (lf 1008911876090257472) (lf 936857579513495574) (lf 65424767508503)) (node (lf 778315) (lf 810734801861902366) (lf 778315) (lf 778315)) (node (lf 9298276040563618382004) (lf 9371954891426951331886) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14966579343) (lf 864780748316999696) (lf 129752774836280) (lf 14966579343)) (node (lf 16980123837) (lf 1008922875703066708) (lf 1098992666072973368) (lf 16980123837)) (node (lf 1925349) (lf 9297933724652820332584) (lf 1925349) (lf 1925349)) (node (lf 2089211) (lf 117659958689846) (lf 2089211) (lf 2089211))) (node (node (lf 8486322024707362447522) (lf 918841537642201128) (lf 1130538762775740532) (lf 8486322024707362447522)) (node (lf 57729259987013) (lf 756683909751963664) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139051561) (lf 6715398563727063498796) (lf 57731139051561) (lf 57731139051561)) (node (lf 3326217) (lf 9150503904843137646664) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 85221546491912) (lf 4765048839)) (node (lf 12953444521) (lf 1008913530995081268) (lf 140747017994254) (lf 12953444521)) (node (lf 14430150867) (lf 1134986279256981520) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913489) (lf 8264952088618760306734) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361898509) (lf 3178869) (lf 138004547862548) (lf 44531361898509)) (node (lf 35737953558581) (lf 109958679560259) (lf 1153012775078117412) (lf 35737953558581)) (node (lf 1663131) (lf 9150449838557864919070) (lf 1663131) (lf 1663131)) (node (lf 113039213253971786519593014) (lf 9298023803242437673012) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 417827) (lf 89619862257680) (lf 1130534361507938372) (lf 417827)) (node (lf 175926223011896) (lf 1135024764781297750) (lf 9002947964452679057476) (lf 175926223011896)) (node (lf 7852597349) (lf 7822239234749645635624) (lf 7852597349) (lf 7852597349)) (node (lf 1720444884832141422) (lf 1144014369366868022) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10920940896786378440740) (lf 878300894926897196) (lf 747687700647411720) (lf 10920940896786378440740)) (node (lf 128106595147973) (lf 9371720687753653223440) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425608) (lf 8264952087519248678956) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211543) (lf 1117002666804641864) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 155655) (lf 3326245) (lf 1135019264605814860) (lf 155655)) (node (lf 24741897609229) (lf 107213927350316) (lf 891820483057057800) (lf 24741897609229)) (node (lf 12249124497688531386436) (lf 9297969740255699828752) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 68726792478765) (lf 7896071249239915102252) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9597722763) (lf 3539285) (lf 138004547862536) (lf 9597722763)) (node (lf 16308936883) (lf 954863187500105782) (lf 91263223513108) (lf 16308936883)) (node (lf 65427317907479) (lf 7084324430306089467934) (lf 65427317907479) (lf 65427317907479)) (node (lf 2007157) (lf 7822320302841473335342) (lf 2007157) (lf 2007157))) (node (node (lf 3556941829) (lf 3441021) (lf 1044925283906158628) (lf 3556941829)) (node (lf 1548467) (lf 1144026466477916236) (lf 1153055656032239652) (lf 1548467)) (node (lf 17114587295) (lf 139648580960286) (lf 17114587295) (lf 17114587295)) (node (lf 9150697582724241866934) (lf 9371900851529957670964) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 125905692565637) (lf 864780749256523806) (lf 1130531063778312272) (lf 125905692565637)) (node (lf 46734412128261) (lf 138551552344176) (lf 1153049061915164752) (lf 46734412128261)) (node (lf 7449944167) (lf 9371846801737359360040) (lf 7449944167) (lf 7449944167)) (node (lf 141304224751809) (lf 12885819456) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1597579) (lf 3359023) (lf 16643981424) (lf 1597579)) (node (lf 15906349229) (lf 954858784151683107) (lf 140751447654408) (lf 15906349229)) (node (lf 8117504253868195217548) (lf 9150449830861283524624) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307497500845) (lf 9150503889449974857772) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835717) (lf 3162467) (lf 1044920335097200652) (lf 112711552835717)) (node (lf 134702322573477) (lf 918839882200645667) (lf 1044926379994693654) (lf 134702322573477)) (node (lf 1761481) (lf 7822203200455068467230) (lf 1761481) (lf 1761481)) (node (lf 139104664576181) (lf 138550143057966) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269907) (lf 878294295977984016) (lf 1130538757541249062) (lf 1269907)) (node (lf 4362575925) (lf 16643981379) (lf 9076861025044543668262) (lf 4362575925)) (node (lf 2105569) (lf 9298275992726942973982) (lf 2105569) (lf 2105569)) (node (lf 141303956300009) (lf 9150449851752004452406) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88859811120682653817520134) (lf 774711497837576227) (lf 140754334580840) (lf 88859811120682653817520134)) (node (lf 56630687899719) (lf 711647913478176784) (lf 1153056760912593012) (lf 56630687899719)) (node (lf 16040911015) (lf 954855487496159272) (lf 16040911015) (lf 16040911015)) (node (lf 3326211) (lf 9298167925027583557696) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 1117010363386036310) (lf 13221798021)) (node (lf 12819226791) (lf 864790088998453300) (lf 1153029266142167052) (lf 12819226791)) (node (lf 12396716465226405969936) (lf 116557896908816) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 110621361578709332567834670) (lf 1008900882047959084) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 9961448974183116652550) (lf 3342701) (lf 1130533258372415502) (lf 9961448974183116652550)) (node (lf 65424633159703) (lf 107215269527616) (lf 1098987168514752534) (lf 65424633159703)) (node (lf 1810643) (lf 7379517371482252951582) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 9372062977818008420398) (lf 2023543) (lf 2023543))) (node (node (lf 1843359) (lf 918813493921341456) (lf 138005219033144) (lf 1843359)) (node (lf 1135012671898681516) (lf 1117009266760155220) (lf 1099008059235991608) (lf 1135012671898681516)) (node (lf 1925351) (lf 95668786282536) (lf 1925351) (lf 1925351)) (node (lf 1711436586065756268) (lf 138550679928886) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1384489) (lf 1008898686447255592) (lf 140746883694600) (lf 1384489)) (node (lf 57729259986953) (lf 6420241635954756255760) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 95669054717996) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211535) (lf 117661166649416) (lf 3211535) (lf 3211535)))) (node (node (node (lf 108862792384647) (lf 3162439) (lf 16844488712) (lf 108862792384647)) (node (lf 11611218065) (lf 1116991674574110772) (lf 1153012773601722382) (lf 11611218065)) (node (lf 14430134419) (lf 9372080975723843518480) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992464) (lf 100067235512366) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1225023080250851340) (lf 3162487) (lf 17181925396) (lf 1225023080250851340)) (node (lf 66524816023607) (lf 13690830883) (lf 1062939679261130788) (lf 66524816023607)) (node (lf 16980386013) (lf 109961766567966) (lf 16980386013) (lf 16980386013)) (node (lf 136905775538359) (lf 7896107282434980642868) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1466531) (lf 1116999919636250640) (lf 140750642962500) (lf 1466531)) (node (lf 21475369016) (lf 1144031961552699459) (lf 1153049061109858372) (lf 21475369016)) (node (lf 7315693637) (lf 9150404808059149271080) (lf 7315693637) (lf 7315693637)) (node (lf 141304358887647) (lf 7527172407557188288576) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 128104447402149) (lf 864785690750451747) (lf 1062939679260966920) (lf 128104447402149)) (node (lf 14027399365) (lf 7527055287578597376016) (lf 14027399365) (lf 14027399365)) (node (lf 1117020816129196200) (lf 9371756731943835041836) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3375389) (lf 117661435084876) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 123159530176596) (lf 77978150488493595035746308)) (node (lf 11068316684945203691532) (lf 1135001675037114412) (lf 1107993268392067080) (lf 11068316684945203691532)) (node (lf 114912724082885) (lf 7527091316375616405520) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930637) (lf 9298023798844391161900) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1155085) (lf 3359067) (lf 138005219033096) (lf 1155085)) (node (lf 1482805) (lf 963870381587324982) (lf 891820483057057812) (lf 1482805)) (node (lf 12618104422856248672278) (lf 7822194193255813709854) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329415221) (lf 9298059828740921819182) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 30238650327059) (lf 3359103) (lf 140754334023716) (lf 30238650327059)) (node (lf 1564851) (lf 14228676692) (lf 1062940778772758566) (lf 1564851)) (node (lf 193520556818512) (lf 8265105202209998159902) (lf 193520556818512) (lf 193520556818512)) (node (lf 66528440393833) (lf 9298167918430513791028) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8412526037914533249156) (lf 10603749406) (lf 1130537660848177232) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 1144050655733727352) (lf 9076870055333542608976) (lf 97926681115941660810297348)) (node (lf 7986864231) (lf 8265060171711282511912) (lf 7986864231) (lf 7986864231)) (node (lf 9482770506747171569856) (lf 7896161332227578953792) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 872488965) (lf 3277107) (lf 139654620758136) (lf 872488965)) (node (lf 1433647) (lf 1008901980485607470) (lf 140753461166088) (lf 1433647)) (node (lf 8707854109071898083468) (lf 109960827043856) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1067481769849749676) (lf 117659287601196) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 918828891648401546) (lf 3309923) (lf 1130534357749841932) (lf 918828891648401546)) (node (lf 134153036538034) (lf 12885450816) (lf 1107976775717404694) (lf 134153036538034)) (node (lf 1843413) (lf 9150368773764572102686) (lf 1843413) (lf 1843413)) (node (lf 136905641205973) (lf 9150539919346505515054) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 19059408916) (lf 783705503086960656) (lf 107760394469432) (lf 19059408916)) (node (lf 4094074925) (lf 16913031292) (lf 936856480001851448) (lf 4094074925)) (node (lf 827459) (lf 7084324435803647606824) (lf 827459) (lf 827459)) (node (lf 17249018101) (lf 7896107283534492270646) (lf 17249018101) (lf 17249018101))) (node (node (lf 127005338443943) (lf 878297596123529256) (lf 1108015261108060268) (lf 127005338443943)) (node (lf 12027736550504384708614) (lf 6346436645261274316816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 9150548923247225389096) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3482023) (lf 1144019866925006912) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 1144037459111051360) (lf 1543577607)) (node (lf 16040452239) (lf 954862087988478004) (lf 1153049057351761932) (lf 16040452239)) (node (lf 123159329734856) (lf 136349106503696) (lf 123159329734856) (lf 123159329734856)) (node (lf 139654017663206) (lf 1116987273641852972) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 6420178585566483398790) (lf 3309935) (lf 137999849668628) (lf 6420178585566483398790)) (node (lf 135801968418983) (lf 1135014321366990912) (lf 1107999865461932054) (lf 135801968418983)) (node (lf 1827027) (lf 819742001116659742) (lf 1827027) (lf 1827027)) (node (lf 69827109511255) (lf 8264961099116549947444) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1843345) (lf 9664225296) (lf 891820488761327684) (lf 1843345)) (node (lf 17114341567) (lf 1144030862041055299) (lf 140753863868472) (lf 17114341567)) (node (lf 1990891) (lf 7379508369780556333096) (lf 1990891) (lf 1990891)) (node (lf 141304224719085) (lf 963870383332311094) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31338833174537) (lf 1135014319756378152) (lf 108856348934152) (lf 31338833174537)) (node (lf 57729796874249) (lf 7379472327789397770256) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751456828358694338600) (lf 783720900679024684) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408145) (lf 138551887888456) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40133315338245) (lf 3293511) (lf 137999849668616) (lf 40133315338245)) (node (lf 95669055717520) (lf 1144013272338382900) (lf 140747018272782) (lf 95669055717520)) (node (lf 64327135043605) (lf 7379454321087469649950) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 819750797209681966) (lf 1990771) (lf 1990771))) (node (node (lf 1187983) (lf 3342711) (lf 16844783638) (lf 1187983)) (node (lf 66524279119913) (lf 954875284275494988) (lf 7674728330355460833316) (lf 66524279119913)) (node (lf 1135030266232471756) (lf 9371846796239801221150) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 136905775440087) (lf 9371846808334429126708) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 55528894308389) (lf 1143993478645309456) (lf 1130517868967493702) (lf 55528894308389)) (node (lf 1597507) (lf 1117015860944044067) (lf 8560226107782356140102) (lf 1597507)) (node (lf 6778560549) (lf 105564391079976) (lf 6778560549) (lf 6778560549)) (node (lf 9445881521099734106334) (lf 9150485886046581620800) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1400875) (lf 918828892922937388) (lf 936839987327189000) (lf 1400875)) (node (lf 1044949476249747652) (lf 783705507516235792) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315742763) (lf 100067101294636) (lf 7315742763) (lf 7315742763)) (node (lf 3490077) (lf 139651667968076) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 14362214486) (lf 1335429)) (node (lf 11068532865973856010252) (lf 1144021519279570988) (lf 1098987168514752520) (lf 11068532865973856010252)) (node (lf 121510062301381) (lf 9150404794865009737744) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792233005) (lf 900814490990870572) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1140957189) (lf 3318163) (lf 698136016963354636) (lf 1140957189)) (node (lf 64324987412501) (lf 1116992774085738550) (lf 1108015258624950292) (lf 64324987412501)) (node (lf 1108007568553951430) (lf 9150359766565317345310) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528305913909) (lf 918829989012013102) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47832447049751) (lf 3506559) (lf 1130512369261789222) (lf 47832447049751)) (node (lf 1466539) (lf 15033172003) (lf 1153029267886997542) (lf 1466539)) (node (lf 1843423) (lf 9371909846634584522782) (lf 1843423) (lf 1843423)) (node (lf 1693419988264583272) (lf 9372080995515052818484) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 30239321546759) (lf 89620801781790) (lf 140754334384208) (lf 30239321546759)) (node (lf 125908377247941) (lf 6198817656675055681552) (lf 9076861061328427384936) (lf 125908377247941)) (node (lf 7986798631) (lf 9371864816135868874792) (lf 7986798631) (lf 7986798631)) (node (lf 3162371) (lf 9298113881832055013440) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 9298167936022699835476) (lf 1409392645)) (node (lf 61026049777679) (lf 1135014320159031342) (lf 76969572204556) (lf 61026049777679)) (node (lf 44535388905489) (lf 9298059812248247402512) (lf 44535388905489) (lf 44535388905489)) (node (lf 1957999) (lf 138550008840236) (lf 1957999) (lf 1957999))) (node (node (lf 17043571204107) (lf 3228009) (lf 747682759824424974) (lf 17043571204107)) (node (lf 1499191) (lf 963875879145439267) (lf 17180327958) (lf 1499191)) (node (lf 2040033) (lf 7379508364282998194206) (lf 2040033) (lf 2040033)) (node (lf 139104664461493) (lf 9371909855430677545006) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 157236471259158) (lf 810737552788455440) (lf 114359611818040) (lf 157236471259158)) (node (lf 8389107757) (lf 963886879429279828) (lf 140750776483896) (lf 8389107757)) (node (lf 876611) (lf 7822194198753371848744) (lf 876611) (lf 876611)) (node (lf 1040507) (lf 9371846809433940754486) (lf 1040507) (lf 1040507))) (node (node (lf 100617059360903) (lf 900812289282998307) (lf 140754334613612) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 7379454313390888255504) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243881) (lf 9371954888128416448552) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178761) (lf 112163608428616) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 1144050653250650224) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 963877534721294388) (lf 747675606019391502) (lf 8781505959233624260750)) (node (lf 123159329702032) (lf 9150539902853831098384) (lf 123159329702032) (lf 123159329702032)) (node (lf 139654017630382) (lf 9372080991117006307372) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 783713206245908614) (lf 3482023) (lf 138002668584980) (lf 783713206245908614)) (node (lf 135252682399922) (lf 918844288233209928) (lf 747687701855387684) (lf 135252682399922)) (node (lf 1728715) (lf 105563719991326) (lf 1728715) (lf 1728715)) (node (lf 69826975260727) (lf 7822284277342989189172) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1335331) (lf 963849490866397200) (lf 1044942876092203076) (lf 1335331)) (node (lf 12819226783) (lf 117655261069379) (lf 9002902928456405270596) (lf 12819226783)) (node (lf 1990819) (lf 810740299420041256) (lf 1990819) (lf 1990819)) (node (lf 9445872513899808129212) (lf 9298167919530025418806) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 57728185999397) (lf 783720896249823267) (lf 107756703105032) (lf 57728185999397)) (node (lf 12101532530700077023240) (lf 8264916043329066860560) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 128108608430249) (lf 7379508371979579588652) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195157) (lf 9371900862525073948744) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79791760605864921497911300) (lf 3293515) (lf 107762541953032) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 864791194952532022) (lf 8707800029585975410702) (lf 1466419)) (node (lf 14295916741) (lf 8264898036627138740254) (lf 14295916741) (lf 14295916741)) (node (lf 111830139851395719213236274) (lf 105564793733166) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14026940557) (lf 3449251) (lf 129752774836246) (lf 14026940557)) (node (lf 11511308769138242404392) (lf 1008918477656555596) (lf 8781587017975575740452) (lf 11511308769138242404392)) (node (lf 6510338079) (lf 9150503881753393463326) (lf 6510338079) (lf 6510338079)) (node (lf 140204310421687) (lf 116560312827956) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88255274414894044026257412) (lf 756694358199435294) (lf 1130533262130511942) (lf 88255274414894044026257412)) (node (lf 680003) (lf 1135030262339436640) (lf 9076734941847163109446) (lf 680003)) (node (lf 15638241445) (lf 7527172394363048755240) (lf 15638241445) (lf 15638241445)) (node (lf 9408965512754617893054) (lf 7822338327135587500096) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 90068884478223274941366282) (lf 13087637548) (lf 107756703383560) (lf 90068884478223274941366282)) (node (lf 15772262603) (lf 6715425569931664982032) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 819749697698054188) (lf 16040943819) (lf 16040943819)) (node (lf 3440927) (lf 9371900864724097204300) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90117) (lf 3195173) (lf 9298167931624653324364) (lf 90117)) (node (lf 15772016811) (lf 1008900880973979692) (lf 130849266139144) (lf 15772016811)) (node (lf 44535388872717) (lf 7822230214356251344912) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722712141) (lf 7527136367765052981292) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 2885787659) (lf 3244369) (lf 127553751547912) (lf 2885787659)) (node (lf 92487031301390908245950482) (lf 12215148598) (lf 90163711868948) (lf 92487031301390908245950482)) (node (lf 1098999269653364932) (lf 6420241643651337650206) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880243) (lf 9371810776238875213870) (lf 16577880243) (lf 16577880243))) (node (node (lf 115460667555987) (lf 3375485) (lf 17181925398) (lf 115460667555987)) (node (lf 417835) (lf 1117004870861127756) (lf 9076861023945032040484) (lf 417835)) (node (lf 15101321375) (lf 10604118046) (lf 15101321375) (lf 15101321375)) (node (lf 9372063017957968363734) (lf 8265096207105371308084) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 125905424130181) (lf 810737553727979550) (lf 140750776918086) (lf 125905424130181)) (node (lf 1613893) (lf 136350381572208) (lf 1153056757825585222) (lf 1613893)) (node (lf 16443547813) (lf 900812291967615016) (lf 16443547813) (lf 16443547813)) (node (lf 141304358969537) (lf 116561118134336) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1597575) (lf 3391789) (lf 136354475212896) (lf 1597575)) (node (lf 11611185293) (lf 918829992434565166) (lf 1071971067906097160) (lf 11611185293)) (node (lf 130306960629957) (lf 105562780467216) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 7896125292435443646508) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5167489029) (lf 3490145) (lf 1130512367516958732) (lf 5167489029)) (node (lf 93091568025198314593337380) (lf 1144021519950659638) (lf 882796790993436694) (lf 93091568025198314593337380)) (node (lf 15101255881) (lf 7379481342685233922078) (lf 15101255881) (lf 15101255881)) (node (lf 139104933028083) (lf 123156980039726) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10256777044238822162438) (lf 711647910458277904) (lf 1130533259983028262) (lf 10256777044238822162438)) (node (lf 2056347) (lf 917571) (lf 9076734924254977064998) (lf 2056347)) (node (lf 15101305041) (lf 1116979577060458526) (lf 15101305041) (lf 15101305041)) (node (lf 141303956300021) (lf 7896071254737473241142) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 88858040197222780681601030) (lf 1144001175226703902) (lf 1130537662458789992) (lf 88858040197222780681601030)) (node (lf 8412670170696942895236) (lf 7526983229984559317008) (lf 9076897092324469669996) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 138549740404776) (lf 15638257831) (lf 15638257831)) (node (lf 3260675) (lf 9371909865326282195008) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 9150593984532266614870) (lf 4630814725)) (node (lf 11745452199) (lf 878301994975412276) (lf 1153012773467504652) (lf 11745452199)) (node (lf 53331750363153) (lf 9150503874056812068880) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574767) (lf 8265105209906579554348) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 25840603750411) (lf 3178861) (lf 1044920335231418382) (lf 25840603750411)) (node (lf 30239992635415) (lf 1008913531800387648) (lf 1044943972181000214) (lf 30239992635415)) (node (lf 1007711) (lf 9297969747952281223198) (lf 1007711) (lf 1007711)) (node (lf 9150688575524852891828) (lf 1116988373153480750) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 999903581552459918) (lf 900799095143424016) (lf 138004547862584) (lf 999903581552459918)) (node (lf 12685058221) (lf 1008922871206674499) (lf 1107999865461932088) (lf 12685058221)) (node (lf 1990885) (lf 9371720700947792756776) (lf 1990885) (lf 1990885)) (node (lf 2056435) (lf 123157516910646) (lf 2056435) (lf 2056435))) (node (node (lf 8486285992611741450374) (lf 11275624488) (lf 140754334679156) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 9150341744470226436112) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 7084333445201925619756) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178765) (lf 9298077857433082495048) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 137998104625160) (lf 11208351879)) (node (lf 11745435793) (lf 98966986162228) (lf 7674584203072756809742) (lf 11745435793)) (node (lf 16309199059) (lf 1143993478645940240) (lf 16309199059) (lf 16309199059)) (node (lf 62129722695761) (lf 9297969756748374245422) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361898505) (lf 3195253) (lf 138004682096660) (lf 44531361898505)) (node (lf 31339772813353) (lf 109964249923656) (lf 891802890870915108) (lf 31339772813353)) (node (lf 9224371956932425629850) (lf 9298023791147809767454) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 113038991888536552793096246) (lf 9371810779537410097204) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1351843) (lf 79172353941520) (lf 1098986071620747332) (lf 1351843)) (node (lf 175926223011896) (lf 1135024762163740739) (lf 9076734940747651481668) (lf 175926223011896)) (node (lf 7047258181) (lf 7896026211044618059816) (lf 7047258181) (lf 7047258181)) (node (lf 1720444884832141406) (lf 9298276005921082507318) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 10920940896786378440712) (lf 819749693805658147) (lf 90163711868936) (lf 10920940896786378440712)) (node (lf 14027399367) (lf 6715398548333900709904) (lf 14027399367) (lf 14027399367)) (node (lf 1117020816129425576) (lf 810742498443296812) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3277079) (lf 1135017065582559304) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286727) (lf 3162407) (lf 1144026463994773580) (lf 286727)) (node (lf 59926403964941) (lf 1116987276527599660) (lf 936856480001851400) (lf 59926403964941)) (node (lf 12248998395249496195084) (lf 9371756716550672252944) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 68727060930661) (lf 8265006130714777223212) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476787339) (lf 3359063) (lf 130852286480392) (lf 11476787339)) (node (lf 12282388627) (lf 954863182198366262) (lf 114354578456596) (lf 12282388627)) (node (lf 65426780905495) (lf 7379472335485979164702) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528306159701) (lf 8265042160611307880494) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5704425477) (lf 3473789) (lf 1062939682415673380) (lf 5704425477)) (node (lf 1548459) (lf 1144026468625399884) (lf 882796790993584166) (lf 1548459)) (node (lf 1144037465621446814) (lf 8265096195010743402526) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9372063017957162926262) (lf 8265105214304626065460) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 6641602578041397330052) (lf 900827138461597726) (lf 1062963871671484496) (lf 6641602578041397330052)) (node (lf 55530505150469) (lf 139648916504688) (lf 9003074071839315427408) (lf 55530505150469)) (node (lf 7986815079) (lf 112161460944936) (lf 7986815079) (lf 7986815079)) (node (lf 141304224555201) (lf 136352327729216) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1597587) (lf 3408175) (lf 16912449648) (lf 1597587)) (node (lf 15906218125) (lf 954858789453594670) (lf 1108013059601661960) (lf 15906218125)) (node (lf 8707800064226900869260) (lf 9298023783451228373008) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127393965) (lf 9298077842039919706156) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 774698310208405636) (lf 3195235) (lf 1130531059214909452) (lf 774698310208405636)) (node (lf 134702859460773) (lf 918841539252813888) (lf 1062940778772611094) (lf 134702859460773)) (node (lf 2040023) (lf 7895990176750040891422) (lf 2040023) (lf 2040023)) (node (lf 139104933028069) (lf 139649654702126) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269899) (lf 774698303698001936) (lf 140748629696550) (lf 1269899)) (node (lf 4362575917) (lf 16644595832) (lf 1153051258119880742) (lf 4362575917)) (node (lf 17248821457) (lf 9372062969021915398174) (lf 17248821457) (lf 17248821457)) (node (lf 17249018103) (lf 9298023804341949300790) (lf 17249018103) (lf 17249018103))) (node (node (lf 88859811120685952352403462) (lf 774711505823563816) (lf 1071986464089030764) (lf 88859811120685952352403462)) (node (lf 12027664485213765386246) (lf 9150296708473952649232) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577781959) (lf 9298113868637915480104) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 9371954901322555981888) (lf 3350935) (lf 3350935)))) (node (node (node (lf 107763146522757) (lf 3522875) (lf 1144031961552912470) (lf 107763146522757)) (node (lf 11745419407) (lf 900818886352986164) (lf 8707800028486463782924) (lf 11745419407)) (node (lf 123709085556937) (lf 117657408552976) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503584176538450182190) (lf 9150593961442522431532) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 9961448981879698046982) (lf 3162479) (lf 140747891392526) (lf 9961448981879698046982)) (node (lf 11437233557518980268054) (lf 1116998268757737507) (lf 1107994367903711254) (lf 11437233557518980268054)) (node (lf 1810635) (lf 7527091324072197799966) (lf 1810635) (lf 1810635)) (node (lf 69827109511283) (lf 9372080992216517935150) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 12953313425) (lf 918841536031588368) (lf 17181139000) (lf 12953313425)) (node (lf 12953575607) (lf 1117009263874179139) (lf 1108015258624950328) (lf 12953575607)) (node (lf 1990887) (lf 7822203205952626606120) (lf 1990887) (lf 1990887)) (node (lf 14020088513050675347516) (lf 139650191573046) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 31338833174565) (lf 1008913530189774888) (lf 936826793187459080) (lf 31338833174565)) (node (lf 57729796874309) (lf 6641602564839673528336) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820872) (lf 7822203208151649861676) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3244303) (lf 123158724870216) (lf 3244303) (lf 3244303)))) (node (node (node (lf 22541129293831) (lf 3211591) (lf 16844505096) (lf 22541129293831)) (node (lf 12953428113) (lf 1135006073083625524) (lf 882783596854050830) (lf 12953428113)) (node (lf 16309182611) (lf 6346436652957855711262) (lf 16309182611) (lf 16309182611)) (node (lf 1657386792662171728) (lf 7822239238048180518958) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1225023080250834952) (lf 3211639) (lf 91269867290646) (lf 1225023080250834952)) (node (lf 66524279136297) (lf 13691543628) (lf 1098968476816965668) (lf 66524279136297)) (node (lf 14832804045) (lf 7822320294045380313118) (lf 14832804045) (lf 14832804045)) (node (lf 140204444672231) (lf 8265042163909842763828) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1351717) (lf 1134986279256350736) (lf 140750642700356) (lf 1351717)) (node (lf 1581247) (lf 1144031966183538774) (lf 9076861041537218084932) (lf 1581247)) (node (lf 7315693605) (lf 9297978760649094119464) (lf 7315693605) (lf 7315693605)) (node (lf 141304358887615) (lf 109964048269376) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15637749927) (lf 864785697394393132) (lf 140748494503944) (lf 15637749927)) (node (lf 128107132035269) (lf 95667175669776) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020815994978472) (lf 7084369473998944649260) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3391773) (lf 123158993305676) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 14227996756) (lf 1106053)) (node (lf 11068532865973856059428) (lf 1135014320024813612) (lf 140750642249736) (lf 11068532865973856059428)) (node (lf 130306155323595) (lf 100065222246416) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930605) (lf 9371810775139363586092) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1140957195) (lf 3391835) (lf 17181138952) (lf 1140957195)) (node (lf 31339638579237) (lf 1008913531129298998) (lf 936856480001851412) (lf 31339638579237)) (node (lf 14430134471) (lf 7895981169550786134046) (lf 14430134471) (lf 14430134471)) (node (lf 68727597867093) (lf 112161863598126) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47830836371475) (lf 3383707) (lf 91269867438118) (lf 47830836371475)) (node (lf 1564843) (lf 14362632278) (lf 1098969576328593446) (lf 1564843)) (node (lf 23623114846) (lf 963857189192777758) (lf 23623114846) (lf 23623114846)) (node (lf 66528440393785) (lf 9371954894725486215220) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8412526040113556504708) (lf 13087522846) (lf 1130538760359821392) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 1144050653250650179) (lf 1153052360450097232) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 918826690477129768) (lf 7449927751) (lf 7449927751)) (node (lf 1157564759124213952) (lf 8265096213702441074752) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1409359877) (lf 3391797) (lf 139654889193596) (lf 1409359877)) (node (lf 25841409253391) (lf 1008913530592428078) (lf 140753998102536) (lf 25841409253391)) (node (lf 1712209) (lf 7822320286348798918672) (lf 1712209) (lf 1712209)) (node (lf 1135037413930401964) (lf 123156845821996) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 918828891447050372) (lf 3342691) (lf 1130537656284774412) (lf 918828891447050372)) (node (lf 134152566751396) (lf 13087801408) (lf 140748628738070) (lf 134152566751396)) (node (lf 1745097) (lf 9297942726354516951070) (lf 1745097) (lf 1745097)) (node (lf 136905641205941) (lf 9371900848231422787630) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 19059408908) (lf 783715955024183312) (lf 138001863180344) (lf 19059408908)) (node (lf 499765) (lf 17046986878) (lf 1044942872669356088) (lf 499765)) (node (lf 827427) (lf 7379472340983537303592) (lf 827427) (lf 827427)) (node (lf 16712114409) (lf 900819988549009462) (lf 16712114409) (lf 16712114409))) (node (node (lf 100616656707719) (lf 810740302842593320) (lf 1108015258960576620) (lf 100616656707719)) (node (lf 1035945575462789314) (lf 6641584550441164013584) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1908841) (lf 1008898683024703528) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 9298276011418640646208) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 9298276029010826690656) (lf 2617319431)) (node (lf 96218744414351) (lf 954862082686738484) (lf 9076861010750892507148) (lf 96218744414351)) (node (lf 1008921229187940496) (lf 138548129792016) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1144045712696983726) (lf 1144008871808729132) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 711647915559436422) (lf 3375473) (lf 16844783636) (lf 711647915559436422)) (node (lf 135802505322663) (lf 1144019866924613667) (lf 140751447654422) (lf 135802505322663)) (node (lf 1827019) (lf 9150404802561591132190) (lf 1827019) (lf 1827019)) (node (lf 69827109511223) (lf 9150404814656219037748) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1843393) (lf 13087408144) (lf 1130512371275055172) (lf 1843393)) (node (lf 12819292335) (lf 1144030866671910996) (lf 140753998102584) (lf 12819292335)) (node (lf 1925315) (lf 7527082322370501181480) (lf 1925315) (lf 1925315)) (node (lf 9445872513900345131228) (lf 9298122883533751631926) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 57728185999399) (lf 1144006675268616232) (lf 114354578161672) (lf 57728185999399)) (node (lf 12101532530700077023300) (lf 7527046280379342618640) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 108807751488355205487591464) (lf 9150368781461153497132) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3457297) (lf 139651399532616) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134926016521) (lf 3342663) (lf 10402332680) (lf 40134926016521)) (node (lf 105564794618000) (lf 1144013269854871604) (lf 1153029266276384782) (lf 105564794618000)) (node (lf 1531287650685304900) (lf 7527028273677414498334) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 7986913395) (lf 9150404811357684154414) (lf 7986913395) (lf 7986913395))) (node (node (lf 14026940559) (lf 3375481) (lf 138001863180310) (lf 14026940559)) (node (lf 66524816023593) (lf 963882476215304259) (lf 7674737337554715590692) (lf 66524816023593)) (node (lf 1826911) (lf 112160789856286) (lf 1826911) (lf 1826911)) (node (lf 136905775440055) (lf 8265060178308352278580) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 88253503491431971867082756) (lf 1144003925214478352) (lf 1044943975603830854) (lf 88253503491431971867082756)) (node (lf 565315) (lf 1117015860944044099) (lf 8707800060372300988486) (lf 565315)) (node (lf 15906709733) (lf 7822284270745919422504) (lf 15906709733) (lf 15906709733)) (node (lf 9445881521099734106302) (lf 9298059838636526469184) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3154485291) (lf 918841537910636588) (lf 1044926379994693640) (lf 3154485291)) (node (lf 7181279307) (lf 9150368766067990708240) (lf 7181279307) (lf 7181279307)) (node (lf 109412288176133265261412394) (lf 7822239236948668891180) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3522845) (lf 8265096220299510841420) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 136353804124246) (lf 1597573)) (node (lf 11611234469) (lf 810743601377476654) (lf 1107994367903711240) (lf 11611234469)) (node (lf 130306155323589) (lf 9297978747454954586128) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824881924623630630988) (lf 9150485875051465343020) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3020038157) (lf 3375457) (lf 137998104690700) (lf 3020038157)) (node (lf 31339638464533) (lf 1135007172595253302) (lf 90163711868950) (lf 31339638464533)) (node (lf 15101255893) (lf 9297933719155262193694) (lf 15101255893) (lf 15101255893)) (node (lf 68727329300533) (lf 9150503890549486485550) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 47832446984199) (lf 3539327) (lf 1130517866820010022) (lf 47832446984199)) (node (lf 1466523) (lf 15033720928) (lf 7674737338654227218470) (lf 1466523)) (node (lf 15101321425) (lf 1008893185466564638) (lf 15101321425) (lf 15101321425)) (node (lf 13872496543863466164280) (lf 7379562420672666271798) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 56628540153895) (lf 107212987826206) (lf 1062977065811017832) (lf 56628540153895)) (node (lf 117111747289221) (lf 6346391609265000529936) (lf 1153052362060709992) (lf 117111747289221)) (node (lf 6912794663) (lf 116559507521576) (lf 6912794663) (lf 6912794663)) (node (lf 3187075) (lf 9371900858127027437632) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3178809) (lf 9371954912317672259668) (lf 2483134469)) (node (lf 1360112928808026126) (lf 1144009973803499566) (lf 882782497342128140) (lf 1360112928808026126)) (node (lf 62128917192781) (lf 9371846788543219826704) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574827) (lf 139649520484396) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 25839664226315) (lf 3260777) (lf 1130494775464869902) (lf 25839664226315)) (node (lf 31339772796967) (lf 963875879145463872) (lf 891820483057057814) (lf 31339772796967)) (node (lf 2040009) (lf 7527082316872943042590) (lf 2040009) (lf 2040009)) (node (lf 139104664330421) (lf 1008901981559586862) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 157236471259150) (lf 819734300642795536) (lf 138002668585016) (lf 157236471259150)) (node (lf 1024061) (lf 963886874261880899) (lf 1044949469739221048) (lf 1024061)) (node (lf 942147) (lf 7895981175048344272936) (lf 942147) (lf 942147)) (node (lf 1007731) (lf 7822338321638029361206) (lf 1007731) (lf 1007731))) (node (node (lf 127005875364007) (lf 900827139132686376) (lf 1130537662861443182) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 7527028265980833103888) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642341) (lf 1116985074618597416) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211529) (lf 7822338331533634011208) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 1144052852273938544) (lf 4764852231)) (node (lf 11745468585) (lf 1008905279020367907) (lf 882783596853772302) (lf 11745468585)) (node (lf 1008921229187940496) (lf 9298113855443775946768) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1144045712696983726) (lf 7527082325669036064814) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 783713206178758790) (lf 3506545) (lf 127553751547924) (lf 783713206178758790)) (node (lf 135252212596902) (lf 13422362691) (lf 7674593222366639472676) (lf 135252212596902)) (node (lf 2056403) (lf 7822284265248361283614) (lf 2056403) (lf 2056403)) (node (lf 69826975162455) (lf 8265006135112823734324) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 303139) (lf 1008895936393117712) (lf 1130531062973005892) (lf 303139)) (node (lf 17114325167) (lf 117660831318102) (lf 1153030369411907652) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 7379517376979811090472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9335178535360133824700) (lf 9371954895824997842998) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 57727112224777) (lf 878297596391964716) (lf 108856348950536) (lf 57727112224777)) (node (lf 12101532530700077006856) (lf 774698308261478416) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 136904835899561) (lf 7527082324569524437036) (lf 136904835899561) (lf 136904835899561)) (node (lf 3277077) (lf 1008916275210747976) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205152082650513412) (lf 3342667) (lf 138001863180296) (lf 9740205152082650513412)) (node (lf 3691421747) (lf 864791188510081078) (lf 8781587005880947834894) (lf 3691421747)) (node (lf 16443416787) (lf 756691606333358110) (lf 16443416787) (lf 16443416787)) (node (lf 16577896691) (lf 7822284274044454305838) (lf 16577896691) (lf 16577896691))) (node (node (lf 1712273) (lf 3506553) (lf 138004547862550) (lf 1712273)) (node (lf 11511308769138242388008) (lf 1008918473160097859) (lf 9002947946860493013028) (lf 11511308769138242388008)) (node (lf 8523604055) (lf 9371864810638310735902) (lf 8523604055) (lf 8523604055)) (node (lf 140204310323415) (lf 117659824472116) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99517413531813) (lf 878294296917508126) (lf 1130534361642156102) (lf 99517413531813)) (node (lf 1614019) (lf 1135030259721961539) (lf 1153035867104346182) (lf 1614019)) (node (lf 16443613413) (lf 109962437656616) (lf 16443613413) (lf 16443613413)) (node (lf 141304359002361) (lf 8265060184905422045248) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11745468587) (lf 954857689941966892) (lf 108856349229064) (lf 11745468587)) (node (lf 13758980235) (lf 7084360451406527102992) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 9150404810258172526636) (lf 16040943787) (lf 16040943787)) (node (lf 3473695) (lf 8265105227498765598796) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 9371954907919625748556) (lf 155653)) (node (lf 8633859947400709554314) (lf 1008913530458210348) (lf 135247849521160) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 810727105280507920) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722712109) (lf 105564659515436) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 2885804043) (lf 3391829) (lf 138004279394312) (lf 2885804043)) (node (lf 12282405043) (lf 12214362166) (lf 936838887815544852) (lf 12282405043)) (node (lf 1761367) (lf 6641602572536254922782) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 7527172397661583638574) (lf 16309182643) (lf 16309182643))) (node (node (lf 3556941843) (lf 3391869) (lf 747687708499165220) (lf 3556941843)) (node (lf 1414197357230571562) (lf 1135019267223158860) (lf 1153051257985663012) (lf 1414197357230571562)) (node (lf 17114587351) (lf 136350046027806) (lf 17114587351) (lf 17114587351)) (node (lf 9372063017957968363702) (lf 9150539922645040398388) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 99517413499013) (lf 819744752982736926) (lf 140754334302278) (lf 99517413499013)) (node (lf 46734412161093) (lf 136352529055856) (lf 8707908152260916215888) (lf 46734412161093)) (node (lf 15369543845) (lf 9150485872852442087464) (lf 15369543845) (lf 15369543845)) (node (lf 141304358772929) (lf 117660629778496) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1204363) (lf 3457325) (lf 138553498501216) (lf 1204363)) (node (lf 15906218149) (lf 11678277678) (lf 1098992666072973320) (lf 15906218149)) (node (lf 130305886822541) (lf 7822284257551779889168) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 8265060173910305767468) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5167751181) (lf 3514795) (lf 936833944040112140) (lf 5167751181)) (node (lf 93091568025198314593337364) (lf 900825483422752832) (lf 891803990382395414) (lf 93091568025198314593337364)) (node (lf 1843415) (lf 7527055295275178770462) (lf 1843415) (lf 1843415)) (node (lf 136905641320629) (lf 11677859886) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10256777044239291965446) (lf 878288798419763216) (lf 1130534359494672422) (lf 10256777044239291965446)) (node (lf 9224227824150015983770) (lf 1597552) (lf 1153035864956862502) (lf 9224227824150015983770)) (node (lf 17248821457) (lf 1134993975838375966) (lf 17248821457) (lf 17248821457)) (node (lf 136905775554793) (lf 8265006136212335362102) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88859811120685952419553314) (lf 1144003926154002462) (lf 1130538761970434152) (lf 88859811120685952419553314)) (node (lf 8412670172895966150788) (lf 86871082516496) (lf 1153055660864077932) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 139649252048936) (lf 16577847527) (lf 16577847527)) (node (lf 3285391) (lf 1008911877164236864) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 9298167937122211463254) (lf 11074117765)) (node (lf 11745452175) (lf 864790088797028387) (lf 1044912086343680012) (lf 11745452175)) (node (lf 62127843385361) (lf 9298077826646756917264) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826438324271) (lf 9150548925446248644652) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 25840603750407) (lf 3195245) (lf 1130531059349127182) (lf 25840603750407)) (node (lf 65424633258023) (lf 105564055928896) (lf 1062958370958917654) (lf 65424633258023)) (node (lf 1558312547588390986) (lf 9371756724247253647390) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 9298262528114529304756) (lf 1135002771931398190) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1302673) (lf 900799095143686160) (lf 138004682096696) (lf 1302673)) (node (lf 16980091061) (lf 1008922877850550356) (lf 140751447654456) (lf 16980091061)) (node (lf 1876163) (lf 6715398561528040243240) (lf 1876163) (lf 1876163)) (node (lf 2056427) (lf 12214730806) (lf 2056427) (lf 2056427))) (node (node (lf 8486322021408760414342) (lf 13087604776) (lf 140753998143606) (lf 8486322021408760414342)) (node (lf 57729796874311) (lf 9297915697060171284496) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642281) (lf 7379481350381815316524) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195149) (lf 9371864833728054919240) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 85221680726024) (lf 13355835527)) (node (lf 12953444497) (lf 107214464221236) (lf 747675607227482126) (lf 12953444497)) (node (lf 14295916691) (lf 9298275985030361579536) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488510992464) (lf 7379517380278345973806) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 44531361882121) (lf 3228021) (lf 138005084798996) (lf 44531361882121)) (node (lf 66524279136309) (lf 1117002671837872200) (lf 936838887815708708) (lf 66524279136309)) (node (lf 15101305045) (lf 9371810767442782191646) (lf 15101305045) (lf 15101305045)) (node (lf 113039213249465437307715638) (lf 7527172400960118521908) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1368227) (lf 107212048302096) (lf 1130537660042870852) (lf 1368227)) (node (lf 175926223011896) (lf 1135024766928781398) (lf 1153035866970128452) (lf 175926223011896)) (node (lf 7047258149) (lf 8264961092519480180776) (lf 7047258149) (lf 7047258149)) (node (lf 1720444884832075870) (lf 9372062982216054931510) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 10920940896786378424328) (lf 819749701120606252) (lf 936838887815544840) (lf 10920940896786378424328)) (node (lf 128107132035271) (lf 7084333429808762830864) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 9150395803058917769260) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293463) (lf 1144024264971518024) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548871) (lf 3211559) (lf 9372062994310682837068) (lf 548871)) (node (lf 33538124849165) (lf 1116999921515298860) (lf 1044942872669356040) (lf 33538124849165)) (node (lf 12249124497688531386380) (lf 7084369458605781860368) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129722662989) (lf 864785693971841068) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13624270987) (lf 3424599) (lf 138004682096648) (lf 13624270987)) (node (lf 16308953267) (lf 954870335600754742) (lf 127550328602644) (lf 16308953267)) (node (lf 12618104422856248672326) (lf 7527046288075924013086) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528306159669) (lf 900815590502498350) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5704687637) (lf 3506557) (lf 140748495478820) (lf 5704687637)) (node (lf 1548443) (lf 14227767331) (lf 936839987327336486) (lf 1548443)) (node (lf 1843297) (lf 954849989938020382) (lf 1843297) (lf 1843297)) (node (lf 9372058511608756486326) (lf 1008905280094470196) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8412526040113757855906) (lf 918841536971112478) (lf 1130533262801600592) (lf 8412526040113757855906)) (node (lf 97926090784102505085681668) (lf 1135043456478969976) (lf 9076861048134287851600) (lf 97926090784102505085681668)) (node (lf 7047274567) (lf 7822338313941447966760) (lf 7047274567) (lf 7047274567)) (node (lf 1157564759124410592) (lf 138551351017536) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 17046683760) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 963865983540641827) (lf 140753058463752) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 9371810759746200797200) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930598604) (lf 9371864818334892130348) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 918813498284261508) (lf 3228003) (lf 1062934733606715404) (lf 918813498284261508)) (node (lf 103366241173668) (lf 12885426211) (lf 1071947978161569814) (lf 103366241173668)) (node (lf 15101239497) (lf 8264925058224903012382) (lf 15101239497) (lf 15101239497)) (node (lf 139104933028053) (lf 8265096203806836424750) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 4093812749) (lf 774708755769425936) (lf 140754334040102) (lf 4093812749)) (node (lf 532541) (lf 16912769148) (lf 1153052357631524902) (lf 532541)) (node (lf 843877) (lf 9372080983420424912926) (lf 843877) (lf 843877)) (node (lf 16712130793) (lf 9371810780636921724982) (lf 16712130793) (lf 16712130793))) (node (node (lf 100617059377319) (lf 878296496611885096) (lf 1130534364192292972) (lf 100617059377319)) (node (lf 12027736542807803314182) (lf 9297870661063897497616) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781927) (lf 9371900844932887904296) (lf 16577781927) (lf 16577781927)) (node (lf 3416479) (lf 1116998268758130752) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 3350935) (lf 1117015860944175200) (lf 1105927)) (node (lf 16040452263) (lf 918841538447507508) (lf 9002947933666353479692) (lf 16040452263)) (node (lf 114912724066449) (lf 123154966773776) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773485231) (lf 9298167914032467279916) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 96217938911371) (lf 3211631) (lf 140754333843470) (lf 96217938911371)) (node (lf 11437512781245968695334) (lf 1116998268757762112) (lf 140750776483862) (lf 11437512781245968695334)) (node (lf 2056413) (lf 100066161770526) (lf 2056413) (lf 2056413)) (node (lf 66528440377431) (lf 7379517383576880857140) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 15100797073) (lf 9663963152) (lf 17180876856) (lf 15100797073)) (node (lf 12953575599) (lf 1135023665269669972) (lf 140753326932024) (lf 12953575599)) (node (lf 1892547) (lf 8264925063722461151272) (lf 1892547) (lf 1892547)) (node (lf 1711436586065756220) (lf 8265096208204882935862) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 22542605918217) (lf 92369916395560) (lf 140747017928712) (lf 22542605918217)) (node (lf 44535120437257) (lf 6715389541134645952528) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820840) (lf 7895990184446622285868) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293455) (lf 13422690376) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40133315338247) (lf 3227975) (lf 90170355646472) (lf 40133315338247)) (node (lf 12953395345) (lf 1135014320561684532) (lf 936826793187803150) (lf 12953395345)) (node (lf 8929188018558074372242) (lf 6715371534432717832222) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1657386792662138960) (lf 7896026214343152943150) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9731956877) (lf 3252619) (lf 137999849668630) (lf 9731956877)) (node (lf 35737953542185) (lf 13690830915) (lf 1107975676205924388) (lf 35737953542185)) (node (lf 16980353237) (lf 900806794409476126) (lf 16980353237) (lf 16980353237)) (node (lf 140204444672215) (lf 900818889037381684) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 29140078370853) (lf 1134996725959720976) (lf 140754334285892) (lf 29140078370853)) (node (lf 1581245) (lf 123152819290147) (lf 1153052359644790852) (lf 1581245)) (node (lf 7852564549) (lf 9371765736944066543656) (lf 7852564549) (lf 7852564549)) (node (lf 140204310388959) (lf 7822320312737077985344) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15637749925) (lf 878307491996762156) (lf 91263223513096) (lf 15637749925)) (node (lf 15638012101) (lf 7822203192758487072784) (lf 15638012101) (lf 15638012101)) (node (lf 7449976939) (lf 7379517379178834346028) (lf 7449976939) (lf 7449976939)) (node (lf 3440925) (lf 13691125836) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 136353669906516) (lf 1138821)) (node (lf 11068532857727317475340) (lf 1144008874291871788) (lf 936857579513495560) (lf 11068532857727317475340)) (node (lf 130305886871749) (lf 7822239221555506102288) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 7527172396562072010796) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3020005387) (lf 3473755) (lf 17180876808) (lf 3020005387)) (node (lf 31339638579221) (lf 100066497790006) (lf 936857579513495572) (lf 31339638579221)) (node (lf 14967038151) (lf 8264916051025648255006) (lf 14967038151) (lf 14967038151)) (node (lf 68727597867061) (lf 7896125293534955274286) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 30238650327047) (lf 3408255) (lf 137999849816102) (lf 30238650327047)) (node (lf 1564827) (lf 14362001475) (lf 140748628885542) (lf 1564827)) (node (lf 193520556818512) (lf 9150548917749667250206) (lf 193520556818512) (lf 193520556818512)) (node (lf 66528440295481) (lf 1144013269855240244) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1368103) (lf 954852741804097566) (lf 140751448268880) (lf 1368103)) (node (lf 117111747322053) (lf 1144052854756982908) (lf 1153055658985029712) (lf 117111747322053)) (node (lf 7449927719) (lf 9150503887250951602216) (lf 7449927719) (lf 7449927719)) (node (lf 1157564758855778496) (lf 954868681635692608) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 2483101701) (lf 3424565) (lf 1008922872280514644) (lf 2483101701)) (node (lf 61026049810471) (lf 107214061568046) (lf 8559928838321111941132) (lf 61026049810471)) (node (lf 53331750395977) (lf 900799097828081680) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 11543642156) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828891648401540) (lf 3178857) (lf 140747891376140) (lf 918828891648401540)) (node (lf 1098981675319574692) (lf 954868679756480547) (lf 108856349229078) (lf 1098981675319574692)) (node (lf 2040021) (lf 9371729702649489375262) (lf 2040021) (lf 2040021)) (node (lf 136905641074869) (lf 8265105211006091182126) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1302559) (lf 878297594512916496) (lf 108859906113592) (lf 1302559)) (node (lf 8389107765) (lf 17046683715) (lf 140750642249784) (lf 8389107765)) (node (lf 843843) (lf 7527046293573482151976) (lf 843843) (lf 843843)) (node (lf 17249018089) (lf 9150485880549023481910) (lf 17249018089) (lf 17249018089))) (node (node (lf 127005875314855) (lf 819747502097350696) (lf 1130538762238869612) (lf 127005875314855)) (node (lf 963880284776317062) (lf 6715371526736136437776) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66528037642343) (lf 9150593959243499175976) (lf 66528037642343) (lf 66528037642343)) (node (lf 3547567) (lf 9372062987713613070400) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 9372063005305799114848) (lf 4764803079)) (node (lf 131403384971407) (lf 963869287243235380) (lf 1153051256375050252) (lf 131403384971407)) (node (lf 114912656949392) (lf 139647641436176) (lf 114912656949392) (lf 114912656949392)) (node (lf 131407344877742) (lf 9298276000423524368428) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783705509597364358) (lf 3408241) (lf 138001863180308) (lf 783705509597364358)) (node (lf 104465887019174) (lf 1144019869408149568) (lf 140753058463766) (lf 104465887019174)) (node (lf 2056415) (lf 7379562407478526738462) (lf 2056415) (lf 2056415)) (node (lf 66528440148023) (lf 7379562419573154644020) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15101075601) (lf 954842291477176336) (lf 936856485035114564) (lf 15101075601)) (node (lf 12819292319) (lf 1008923977362178134) (lf 7674737355146901635140) (lf 12819292319)) (node (lf 1925283) (lf 7822230227550390878248) (lf 1925283) (lf 1925283)) (node (lf 9445872513900345131196) (lf 1008906379606097974) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 57727112241161) (lf 1144006672785104936) (lf 91262015422472) (lf 57727112241161)) (node (lf 12101424440460528091144) (lf 94567664025616) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 136904835915977) (lf 9371729710346070769708) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522833) (lf 8265096218100487585864) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9740061023700435124228) (lf 3457353) (lf 8254849032) (lf 9740061023700435124228)) (node (lf 105564794585232) (lf 1144021519816441908) (lf 1153030365788028942) (lf 105564794585232)) (node (lf 1531270608053633044) (lf 92369580261406) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986896947) (lf 9297978763947629002798) (lf 7986896947) (lf 7986896947))) (node (node (lf 1187981) (lf 3408249) (lf 138001997414422) (lf 1187981)) (node (lf 11511056563710617616424) (lf 963882483530252364) (lf 8560226089090658467876) (lf 11511056563710617616424)) (node (lf 6510338135) (lf 7896125284738862252062) (lf 6510338135) (lf 6510338135)) (node (lf 136905775308983) (lf 9150503893848021368884) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 88255274378863047984037892) (lf 1143993478645571600) (lf 1130531063107223622) (lf 88255274378863047984037892)) (node (lf 581699) (lf 1117015865977405536) (lf 8781587036667273412678) (lf 581699)) (node (lf 16443580645) (lf 8265006128515753967656) (lf 16443580645) (lf 16443580645)) (node (lf 9445881521099733975230) (lf 9371846814931498893376) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3154468875) (lf 11544059948) (lf 1062940778772611080) (lf 3154468875)) (node (lf 5167996939) (lf 9297942718657935556624) (lf 5167996939) (lf 5167996939)) (node (lf 16040960235) (lf 7896026213243641315372) (lf 16040960235) (lf 16040960235)) (node (lf 3359007) (lf 954875278705459276) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 138552827412566) (lf 1138823)) (node (lf 11611234445) (lf 819750793317302307) (lf 140750776483848) (lf 11611234445)) (node (lf 114912724033677) (lf 9371765723749927010320) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016382146554406048989228) (lf 9298059827641410191404) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5167521805) (lf 3408225) (lf 85221546852364) (lf 5167521805)) (node (lf 64325255864357) (lf 1135014320695902262) (lf 891802890870751254) (lf 64325255864357)) (node (lf 14430150857) (lf 9371720695450234617886) (lf 14430150857) (lf 14430150857)) (node (lf 68727329169461) (lf 9371864819434403758126) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10256632915856606773254) (lf 98966985793588) (lf 1044926383417786406) (lf 10256632915856606773254)) (node (lf 2056371) (lf 15033172035) (lf 8707800042780114944038) (lf 2056371)) (node (lf 15101305041) (lf 9150593953745941037086) (lf 15101305041) (lf 15101305041)) (node (lf 1693419988264583224) (lf 7527136373262611120182) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 30239724199943) (lf 1116982328389730334) (lf 1130533264412213352) (lf 30239724199943)) (node (lf 8412670172896167502018) (lf 6420178585559972954128) (lf 1153055660595642472) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 117659019165736) (lf 16040927463) (lf 16040927463)) (node (lf 3195139) (lf 8265105220901695832128) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3211577) (lf 1117009263874408532) (lf 4630618117)) (node (lf 1360147563759878182) (lf 1144009971319988270) (lf 140746883760140) (lf 1360147563759878182)) (node (lf 53331750395921) (lf 112159850332176) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856929839) (lf 8265096202707324796972) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 17043571204103) (lf 3309929) (lf 85221681070094) (lf 17043571204103)) (node (lf 31339772698647) (lf 1008911876090232867) (lf 936856480001851414) (lf 31339772698647)) (node (lf 1117015867253227720) (lf 98966650126366) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 9298276040563618513108) (lf 9150593962542034059310) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1288081172555022350) (lf 819744752043212816) (lf 127553751547960) (lf 1288081172555022350)) (node (lf 12953559221) (lf 963886881576763476) (lf 1062963868517138488) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 8264916056523206393896) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007723) (lf 8265060179407863906358) (lf 1007723) (lf 1007723))) (node (node (lf 127005875298439) (lf 918826688060915747) (lf 1130538762373087342) (lf 127005875298439)) (node (lf 1646665) (lf 92368640737296) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 1144006672785473576) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260681) (lf 8265060189303468556360) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617434119) (lf 3178821) (lf 9372081032898448162936) (lf 2617434119)) (node (lf 12953444525) (lf 1008905283517022260) (lf 891790796242731022) (lf 12953444525)) (node (lf 5839167571) (lf 9371900831738748370960) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946281) (lf 98967723868206) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187857) (lf 3539313) (lf 138004279394324) (lf 1187857)) (node (lf 135252682399910) (lf 13423370312) (lf 8560036937906308562980) (lf 135252682399910)) (node (lf 1728667) (lf 7896071241543333707806) (lf 1728667) (lf 1728667)) (node (lf 69826975031351) (lf 864790092018352180) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 319523) (lf 1008913528579162128) (lf 1062957274601717828) (lf 319523)) (node (lf 17114325151) (lf 1117010366271782998) (lf 8560226106682844512324) (lf 17114325151)) (node (lf 1876069) (lf 7527091329569755938856) (lf 1876069) (lf 1876069)) (node (lf 2089087) (lf 1116992771199991862) (lf 2089087) (lf 2089087))) (node (node (lf 57728185999369) (lf 810742494416699427) (lf 114354578178056) (lf 57728185999369)) (node (lf 114912455614661) (lf 9150359758868735950864) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108474212521) (lf 98967589650476) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326229) (lf 9150593976835685220424) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740205152083120300038) (lf 3391821) (lf 138001997414408) (lf 9740205152083120300038)) (node (lf 7717953587) (lf 878307492667850806) (lf 1153035863346249742) (lf 7717953587)) (node (lf 14832804037) (lf 9150341752166807830558) (lf 14832804037) (lf 14832804037)) (node (lf 16443662547) (lf 8265006131814288850990) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 3539321) (lf 138004682096662) (lf 1204243)) (node (lf 499763) (lf 1008918479804039244) (lf 9076734923155465437220) (lf 499763)) (node (lf 6376054815) (lf 116558836432926) (lf 6376054815) (lf 6376054815)) (node (lf 140204310323383) (lf 123157382692916) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 125905692598437) (lf 878296495940796446) (lf 1130537660177088582) (lf 125905692598437)) (node (lf 1630403) (lf 1144037459110920227) (lf 9076843028238220197958) (lf 1630403)) (node (lf 15906676933) (lf 7822320299542938452008) (lf 15906676933) (lf 15906676933)) (node (lf 141304359002337) (lf 918839884616663104) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 11611234443) (lf 954870334929666092) (lf 114354578456584) (lf 11611234443)) (node (lf 1053954476615417994) (lf 7379508356586416799760) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444023324234301610) (lf 9297978762848117375020) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490079) (lf 963882477960216652) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 548869) (lf 3309861) (lf 1117004865827897420) (lf 548869)) (node (lf 1417261) (lf 94568939651116) (lf 17180327944) (lf 1417261)) (node (lf 59928551661581) (lf 9150395787665754980368) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478797) (lf 7822284272944942678060) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5033287691) (lf 3424597) (lf 129752774836232) (lf 5033287691)) (node (lf 12148170899) (lf 13087719478) (lf 140748494503956) (lf 12148170899)) (node (lf 65426781003799) (lf 6715389548831227346974) (lf 65426781003799) (lf 65426781003799)) (node (lf 9224480056519836713138) (lf 109962840309806) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5704425491) (lf 3416479) (lf 90170355810340) (lf 5704425491)) (node (lf 1564861) (lf 1135019269370642508) (lf 1153052357497307172) (lf 1564861)) (node (lf 14967038111) (lf 138549069316126) (lf 14967038111) (lf 14967038111)) (node (lf 9372063017957968232630) (lf 9298113875234985246772) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 125906229502117) (lf 878301993499017246) (lf 1044949473161969744) (lf 125906229502117)) (node (lf 55531042086981) (lf 138549404860528) (lf 9076843033735778336848) (lf 55531042086981)) (node (lf 1892455) (lf 9298059825442386935848) (lf 1892455) (lf 1892455)) (node (lf 141304224751841) (lf 123158187999296) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1335435) (lf 3506477) (lf 139653010145376) (lf 1335435)) (node (lf 12684992653) (lf 13087653934) (lf 1107999865461932040) (lf 12684992653)) (node (lf 8707854109071898132676) (lf 864770300809052176) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590573) (lf 918828889500385324) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 81000834017446539126980612) (lf 3539297) (lf 1130517865075179532) (lf 81000834017446539126980612)) (node (lf 93091568025196665124454420) (lf 900827140743299136) (lf 936839987327189014) (lf 93091568025196665124454420)) (node (lf 16711868617) (lf 95668115193886) (lf 16711868617) (lf 16711868617)) (node (lf 139104664576213) (lf 136351119769646) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1302683) (lf 756694357259911184) (lf 1130537658029604902) (lf 1302683)) (node (lf 1548349) (lf 16644333688) (lf 1153049059096592422) (lf 1548349)) (node (lf 1843409) (lf 1144001175227334686) (lf 1843409) (lf 1843409)) (node (lf 16712130805) (lf 864791191529979958) (lf 16712130805) (lf 16712130805))) (node (node (lf 88859811084653856798556166) (lf 1144021518340046878) (lf 140753058881640) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 7822131135164449013776) (lf 1153056760375722092) (lf 1630279)) (node (lf 16040911047) (lf 8265096200508301541416) (lf 16040911047) (lf 16040911047)) (node (lf 3293443) (lf 9150593972437638709312) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3473723) (lf 9371954913417183887446) (lf 13221601413)) (node (lf 16040452267) (lf 864790095440904244) (lf 140746884055052) (lf 16040452267)) (node (lf 62128917192721) (lf 9371864802941729341456) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826438291503) (lf 9371909854331165917228) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961376916589078724614) (lf 3244397) (lf 1062934733740933134) (lf 9961376916589078724614)) (node (lf 65424633258007) (lf 105560633008192) (lf 1071965570347876374) (lf 65424633258007)) (node (lf 1827037) (lf 7084369466302363254814) (lf 1827037) (lf 1827037)) (node (lf 9298276040562678857908) (lf 1144009971320356910) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1581215) (lf 900827137522073616) (lf 138005084799032) (lf 1581215)) (node (lf 16980091053) (lf 116561319690324) (lf 140753058463800) (lf 16980091053)) (node (lf 1876131) (lf 7379481348182792060968) (lf 1876131) (lf 1876131)) (node (lf 2072701) (lf 136351656640566) (lf 2072701) (lf 2072701))) (node (node (lf 8486322024707295297670) (lf 954855490918711336) (lf 140754334695542) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 9371702673355143708688) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129453998121) (lf 7527055302971760164908) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162383) (lf 116561655005256) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 137998238859272) (lf 13356032135)) (node (lf 12953428137) (lf 1116991671687872547) (lf 7674593210272011567118) (lf 12953428137)) (node (lf 16309215443) (lf 9372062961325334003728) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792662171752) (lf 7527091332868290822190) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224988445433233416) (lf 3342709) (lf 138005219033108) (lf 1224988445433233416)) (node (lf 35737953558569) (lf 1135017070347386952) (lf 1044925280483213348) (lf 35737953558569)) (node (lf 15101305037) (lf 7527172388865490616350) (lf 15101305037) (lf 15101305037)) (node (lf 140204444672243) (lf 109963242962996) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1400995) (lf 1116971880478433296) (lf 1130538759554515012) (lf 1400995)) (node (lf 21475369020) (lf 1144031964036055126) (lf 9076843027138708570180) (lf 21475369020)) (node (lf 7852630117) (lf 819747498674798632) (lf 7852630117) (lf 7852630117)) (node (lf 141304358953199) (lf 9372080996614564446262) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11342766245) (lf 878301994438541356) (lf 1044925280483049480) (lf 11342766245)) (node (lf 15638012103) (lf 7379481334988652527632) (lf 15638012103) (lf 15638012103)) (node (lf 9150634525732254580904) (lf 9297969755648862617644) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3326231) (lf 9372081006510169096264) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3227943) (lf 117661971955796) (lf 548883)) (node (lf 59926403915789) (lf 1135001672419213347) (lf 1098986069003108360) (lf 59926403915789)) (node (lf 12249124497688531337228) (lf 7379517363785671557136) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129722662957) (lf 9150449846254446313516) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7453250302387237781643) (lf 3539287) (lf 138005084798984) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 963870386754863158) (lf 134148203675668) (lf 8929043885775664726162)) (node (lf 12617996332616565440534) (lf 94568603549726) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727329415253) (lf 9150485876150976970798) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10182981059645083369476) (lf 3539325) (lf 140748495216676) (lf 10182981059645083369476)) (node (lf 2056381) (lf 14227767363) (lf 1044926379994841126) (lf 2056381)) (node (lf 193520556818512) (lf 9371900839435329765406) (lf 193520556818512) (lf 193520556818512)) (node (lf 2039929) (lf 9150593965840568942644) (lf 2039929) (lf 2039929))) (node (node (lf 8412490009117514285188) (lf 10940039198) (lf 1130534362313244752) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 1135043458626453624) (lf 1153051260938453072) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 7896125290236420390952) (lf 7047274535) (lf 7047274535)) (node (lf 1157564759124410560) (lf 139650862661696) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1089541) (lf 3506479) (lf 138555109113976) (lf 1089541)) (node (lf 8707709974640019669132) (lf 1008901980485435427) (lf 1108015258624950280) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 7527172381168909221904) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930598572) (lf 116559775957036) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7527046280383705464964) (lf 3260771) (lf 1130533258238197772) (lf 7527046280383705464964)) (node (lf 1098981675319574692) (lf 12886237248) (lf 1098969576328445974) (lf 1098981675319574692)) (node (lf 16711950549) (lf 783713204097630238) (lf 16711950549) (lf 16711950549)) (node (lf 139104933028021) (lf 954858786031042606) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 19059081228) (lf 878296495001272336) (lf 107762541953080) (lf 19059081228)) (node (lf 8389140541) (lf 16912449603) (lf 1153056755678101542) (lf 8389140541)) (node (lf 942181) (lf 6715389554328785485864) (lf 942181) (lf 942181)) (node (lf 141303956283625) (lf 109963377180726) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 96218610196615) (lf 783718705078321192) (lf 1130537662727225452) (lf 96218610196615)) (node (lf 98531217821732469624815622) (lf 9371657637358869921808) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 8265105207707556298792) (lf 15503777959) (lf 15503777959)) (node (lf 3449251) (lf 1135012667536048192) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1135030259722092640) (lf 1006706695)) (node (lf 12819226767) (lf 13087703092) (lf 1153035863212032012) (lf 12819226767)) (node (lf 123709085556881) (lf 9664593936) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773452463) (lf 9371954890327439704108) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96217938911367) (lf 3285391) (lf 16844505108) (lf 96217938911367)) (node (lf 11437512781245968695318) (lf 1135012667535654947) (lf 1044949469739221014) (lf 11437512781245968695318)) (node (lf 1810587) (lf 8264961087021922041886) (lf 1810587) (lf 1810587)) (node (lf 66528440377399) (lf 7896026217641687826484) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1581201) (lf 10939924496) (lf 17181925432) (lf 1581201)) (node (lf 12953575583) (lf 1135023667417153620) (lf 140753461166136) (lf 12953575583)) (node (lf 1892515) (lf 9150368779262130241576) (lf 1892515) (lf 1892515)) (node (lf 1711436586065690684) (lf 8265105215404137693238) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 57727112241189) (lf 107213658914856) (lf 107756703088648) (lf 57727112241189)) (node (lf 57729259970569) (lf 7084324422609508073488) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 8264925065921484406828) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375377) (lf 136352864600136) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40134925950983) (lf 3260743) (lf 91269867290632) (lf 40134925950983)) (node (lf 105564794618024) (lf 1144013269854748707) (lf 1098956382189060110) (lf 105564794618024)) (node (lf 1744981) (lf 7084306415907579953182) (lf 1744981) (lf 1744981)) (node (lf 1657386792527921232) (lf 8264961095818015064110) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 9731956877) (lf 3277175) (lf 8254849046) (lf 9731956877)) (node (lf 66524816023605) (lf 13691805772) (lf 140748494667812) (lf 66524816023605)) (node (lf 16980353229) (lf 9298059819944828796958) (lf 16980353229) (lf 16980353229)) (node (lf 140204444672183) (lf 9150485879449511854132) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 55528357437477) (lf 1135014318145765392) (lf 936857584546742342) (lf 55528357437477)) (node (lf 2105537) (lf 123158389456992) (lf 1153055658179723332) (lf 2105537)) (node (lf 7852564517) (lf 7527136365566029725736) (lf 7852564517) (lf 7852564517)) (node (lf 140204310388927) (lf 8265042170506912530496) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 127554691580068) (lf 900827139401121836) (lf 891803990382395400) (lf 127554691580068)) (node (lf 15638077641) (lf 7895990169053459496976) (lf 15638077641) (lf 15638077641)) (node (lf 7315742795) (lf 7527091331768779194412) (lf 7315742795) (lf 7315742795)) (node (lf 3473693) (lf 136353133035596) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3457321) (lf 123159664394326) (lf 1204357)) (node (lf 11068532865973856059404) (lf 1144008871808360492) (lf 1044943972181000200) (lf 11068532865973856059404)) (node (lf 112713566560397) (lf 819734304535265296) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792429613) (lf 109962706092076) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5167489035) (lf 3539291) (lf 17181925384) (lf 5167489035)) (node (lf 64325255864371) (lf 107214598438966) (lf 140751447654420) (lf 64325255864371)) (node (lf 16577650887) (lf 774706004842872862) (lf 16577650887) (lf 16577650887)) (node (lf 66528306044981) (lf 8265060175009817395246) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 47830836371463) (lf 3441023) (lf 1130511269750145062) (lf 47830836371463)) (node (lf 2056383) (lf 14362894422) (lf 7674728331454972461094) (lf 2056383)) (node (lf 23623114832) (lf 9298122870339612098590) (lf 23623114832) (lf 23623114832)) (node (lf 66528306077753) (lf 9298276004821570879540) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 30239724216359) (lf 963877533244899358) (lf 140751448006736) (lf 30239724216359)) (node (lf 112713432342661) (lf 1144052856904466556) (lf 1153056758496673872) (lf 112713432342661)) (node (lf 7986798663) (lf 9298077839840896450600) (lf 7986798663) (lf 7986798663)) (node (lf 1157563659344150720) (lf 9150539929242110165056) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 9150593983432754987092) (lf 4630585349)) (node (lf 61026049810447) (lf 1135002774548742190) (lf 1152999579327774732) (lf 61026049810447)) (node (lf 62127843418185) (lf 9150485859658302554128) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135037413527748780) (lf 136350985551916) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1171471) (lf 3211625) (lf 140754333827084) (lf 1171471)) (node (lf 134153036538020) (lf 954868679756505152) (lf 114354578456598) (lf 134153036538020)) (node (lf 1843401) (lf 7084360459103108497438) (lf 1843401) (lf 1843401)) (node (lf 139104664461525) (lf 9150548926545760272430) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 157232243326990) (lf 810727101253836816) (lf 138001997414456) (lf 157232243326990)) (node (lf 499757) (lf 17047249022) (lf 936857579513495608) (lf 499757)) (node (lf 843811) (lf 94569274638376) (lf 843811) (lf 843811)) (node (lf 1024123) (lf 9298059833138968330294) (lf 1024123) (lf 1024123))) (node (node (lf 127004935774343) (lf 864783498371137576) (lf 140753327317100) (lf 127004935774343)) (node (lf 1035937878814244998) (lf 7084306408210998558736) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454243913) (lf 9298167911833444024360) (lf 62129454243913) (lf 62129454243913)) (node (lf 3383707) (lf 9372081002112122585152) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543626759) (lf 3506497) (lf 9372081019704308629600) (lf 1543626759)) (node (lf 131403384938639) (lf 963869282075697204) (lf 1153055654421626892) (lf 131403384938639)) (node (lf 123159329734800) (lf 954842293356625936) (lf 123159329734800) (lf 123159329734800)) (node (lf 139654017663150) (lf 9372062976718496792620) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 783713206245908618) (lf 3457393) (lf 138001997414420) (lf 783713206245908618)) (node (lf 1107989974220161190) (lf 1144019866924638272) (lf 1108015258624950294) (lf 1107989974220161190)) (node (lf 1826971) (lf 7527136360068471586846) (lf 1826971) (lf 1826971)) (node (lf 69826975260759) (lf 105565196386356) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 123158188507280) (lf 954852740864573456) (lf 1130517868833275972) (lf 123158188507280)) (node (lf 17114325175) (lf 117658683834454) (lf 8560181070686570725444) (lf 17114325175)) (node (lf 1990851) (lf 8264952085320225423400) (lf 1990851) (lf 1990851)) (node (lf 9445872513900345000124) (lf 9150593966940080570422) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 31338833158153) (lf 1144021519011135528) (lf 3758276616) (lf 31338833158153)) (node (lf 12101532526851584983048) (lf 7822194185559232315408) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 136904835915945) (lf 7084360466799689891884) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178773) (lf 954873079682203720) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205138888510980100) (lf 3244363) (lf 16844783624) (lf 9740205138888510980100)) (node (lf 105564660367504) (lf 864791188308672547) (lf 8560226076996030562318) (lf 105564660367504)) (node (lf 1531287650685304852) (lf 7822176178857304195102) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 7718199347) (lf 9371765740242601426990) (lf 7718199347) (lf 7718199347))) (node (node (lf 14026940557) (lf 3424633) (lf 138004279394326) (lf 14026940557)) (node (lf 11511308765289750364200) (lf 1008918473160097827) (lf 8707800041680603316260) (lf 11511308765289750364200)) (node (lf 8523620447) (lf 8265060166213724373022) (lf 8523620447) (lf 8523620447)) (node (lf 140204310421719) (lf 9371864822732938641460) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88255274414891845003001860) (lf 1144021517400522768) (lf 1062958374113345606) (lf 88255274414891845003001860)) (node (lf 614467) (lf 1135030259721961507) (lf 9002947965552190685254) (lf 614467)) (node (lf 15638241477) (lf 9371810772940340330536) (lf 15638241477) (lf 15638241477)) (node (lf 9445881521099197104318) (lf 112163071557696) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7181033515) (lf 11543273516) (lf 140748628738056) (lf 7181033515)) (node (lf 12175328511995280900106) (lf 9371729694952907980816) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906726091) (lf 8264961094718503436332) (lf 15906726091) (lf 15906726091)) (node (lf 3408159) (lf 9150539935839179931724) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 139652339056726) (lf 1204359)) (node (lf 15906218155) (lf 819750800632234030) (lf 1044949469739221000) (lf 15906218155)) (node (lf 130306960662733) (lf 7379562399781945344016) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127639757) (lf 9371846803936382615596) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42334217707533) (lf 3440993) (lf 137998104985612) (lf 42334217707533)) (node (lf 64325255864341) (lf 1144014371850010678) (lf 936838887815544854) (lf 64325255864341)) (node (lf 16711868629) (lf 6715398556030482104350) (lf 16711868629) (lf 16711868629)) (node (lf 112434676557187077582389300) (lf 116559910174766) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10256777031044682629126) (lf 116559171977283) (lf 1130531060959739942) (lf 10256777031044682629126)) (node (lf 1400987) (lf 15033983072) (lf 8781587019075087368230) (lf 1400987)) (node (lf 17248821469) (lf 9298167906335885885470) (lf 17248821469) (lf 17248821469)) (node (lf 1693419988264484920) (lf 105565330604086) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 56628540203047) (lf 1116999920575774750) (lf 1071984265065775208) (lf 56628540203047)) (node (lf 7822338331541218279556) (lf 6641539514444890226704) (lf 1153056760107286632) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 123156577386536) (lf 16577798375) (lf 16577798375)) (node (lf 3219847) (lf 963875880890449984) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3277113) (lf 1144030862041284692) (lf 2483200005)) (node (lf 1360147563759878158) (lf 1144021519413788718) (lf 7674584201973245181964) (lf 1360147563759878158)) (node (lf 62127843418129) (lf 7822338300747308433424) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574823) (lf 954857686519414828) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 25839664226311) (lf 3342697) (lf 1130511268139532302) (lf 25839664226311)) (node (lf 65424767508519) (lf 1008911880586788928) (lf 1044942872669356054) (lf 65424767508519)) (node (lf 778323) (lf 8264952079822667284510) (lf 778323) (lf 778323)) (node (lf 9298276040563618513076) (lf 9298167915131978907694) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12819095695) (lf 864770297587589136) (lf 138004279394360) (lf 12819095695)) (node (lf 12953559213) (lf 1008922871206674467) (lf 1071971067906097208) (lf 12953559213)) (node (lf 1892581) (lf 9150359772062875484200) (lf 1892581) (lf 1892581)) (node (lf 2072827) (lf 918834387058524214) (lf 2072827) (lf 2072827))) (node (node (lf 6715398561535624495238) (lf 918826693899681832) (lf 140754334629998) (lf 6715398561535624495238)) (node (lf 44535120453701) (lf 7822176171160722800656) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738633) (lf 9298275998224501112872) (lf 66527500738633) (lf 66527500738633)) (node (lf 3293449) (lf 918844282663174216) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764917767) (lf 3195205) (lf 129752774959212) (lf 4764917767)) (node (lf 11745468561) (lf 1008905279020490804) (lf 936826793187524622) (lf 11745468561)) (node (lf 7718215763) (lf 1116971880479064080) (lf 7718215763) (lf 7718215763)) (node (lf 62129856946257) (lf 7896017207143898185774) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9346855575561) (lf 3391859) (lf 129752774836244) (lf 9346855575561)) (node (lf 1107989974220161190) (lf 963880284506996808) (lf 8707610890496253411364) (lf 1107989974220161190)) (node (lf 2056395) (lf 864777997390446622) (lf 2056395) (lf 2056395)) (node (lf 65427854778423) (lf 9150449850652492824628) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 352291) (lf 79172353679376) (lf 1130533261996294212) (lf 352291)) (node (lf 1581121) (lf 1117010363385823299) (lf 8707800059272789360708) (lf 1581121)) (node (lf 7315726437) (lf 100066832859176) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544902529118) (lf 1135007169977909302) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10920724715757726105608) (lf 810742501865848876) (lf 127550328324104) (lf 10920724715757726105608)) (node (lf 13490512069) (lf 9297933711458680799248) (lf 13490512069) (lf 13490512069)) (node (lf 136904835670185) (lf 7822230229749414133804) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162391) (lf 9371954905720602493000) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9740205152083120300036) (lf 3457357) (lf 114359611817992) (lf 9740205152083120300036)) (node (lf 3691405331) (lf 900819985864613942) (lf 1153049057485979662) (lf 3691405331)) (node (lf 16443482325) (lf 9297915704756752678942) (lf 16443482325) (lf 16443482325)) (node (lf 16443662515) (lf 9150449847353957941294) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 3187075) (lf 138005084798998) (lf 1543675923)) (node (lf 499755) (lf 112161125695564) (lf 1153035864822644772) (lf 499755)) (node (lf 8523603999) (lf 117658348077086) (lf 8523603999) (lf 8523603999)) (node (lf 140204310192311) (lf 12080513076) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99517145063557) (lf 783715955963707422) (lf 1130538759688732742) (lf 99517145063557)) (node (lf 1663171) (lf 1144037461594194016) (lf 1153049061244076102) (lf 1663171)) (node (lf 15906676901) (lf 7896107275837910876200) (lf 15906676901) (lf 15906676901)) (node (lf 141304359002305) (lf 9150503900445091135552) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15772000427) (lf 1008900880973791267) (lf 127550328602632) (lf 15772000427)) (node (lf 1679437) (lf 7527082309176361648144) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 9371765739143089799212) (lf 1941613) (lf 1941613)) (node (lf 3522847) (lf 1008918474234003532) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p37776 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15e40f485e481b315940ba400b80a2014c02a804f009a036492e92a504964aac961861b258e195c95a800b0e2a1e92005c05101b201540268053254a013c92e824b25564b0c0b2861b258e16a40e186570016162c3d2d2cb0ece4b3230dc05101b2015407292c100da03743d292b50c3620fe29384588c371c3c0288055009a014c952804f24ba092c95592c30e2e4b24966852707d20dbc3cb92bb0e8e1d4496284070bda197430d47a580a2036402a804d00a64a94027925d04964aac961858901ba002c0e392cc849f0d5c3b941c786de09d2005c05101b201540268053254a013c92e824b25564b0c0e3806b00da0374005800103ce4a7495a85650ba222dc45d879f0f4a200c41f817505f2081c09fc35f04e50366072805100a601341be80d9254e16bc1dd84a90f6d0366029945300a20134027925901ba516412780d9027e4a82127d45900a6514c028804f24b2093c950c70f00a60144026942b25524a84a2d87170e2a4abc95884970b565122a2cc05328a60144026804f24b20374a2e80d9027e5162a2ec05328a601440279259049e5166a2c945b809a0df416e85ab092e0eeaa2cc04d038e01b41be83e3076a12ac79a54558caa17d41175453809a51362d783e30f6d50be1f285e8a817125c1dc52ad8a1a055a955c1650b4607ac0e1452f8dc614bc2e852a389d610b292dc28505ad43ae1978366907b512c41e4865840e09ca3bcc7410ef119261af81568897233c41f41c785720394035806d00a2014c02a804f009a002c000844b0c924b0492e92bb254a092c0b281c7037e14fc2a485870b5a168c0f392cb25864a7495a85650e2a174445b879f100605d4103820f28a64b12324c2b900a2014c027804d0c924a9ca26942e8c930df415c80dd00a2014c027804d10ca4a8c875925921da0f741da85230f6e14fc2d385ab255a4ac4a0592ab0c92036406a8141002a0234a2a464980a60144026942b255201ac03682310c921c54950486580a2013c02685af285e219492d545786f6058c024802ca8ab0e8c23084e2a8a7106c31845238a46106422954518afa108c1ce540b88361152465c9010fb122a619e815690cb0f743db479b8b0a01241d046498b220034005855f0cba17b42e888b50f3622a4465853d0db21922404c89910c9112e22582b901ca01440298055009a2024960942f254d202622582b900d601b4028805300aa0134a0592a502ca071c0df85ad0b52168c0f392cb258e4b0c94e88092569502e15c844b00d601b406e805100a6013c026837d285e4964a1580d7255205241f192a1076a1edc22984970b0e0ffc95887152815512e480880290131c5440454498cf61c22a15c3e50b421eda404c5890ac6002c000942b0ba2027c45f81750f571eac404408f8256023a124c24904860c92225c44b01ca0144029804f2899112e22580dd28921152225c0e500a2014c027844b28965132a27c37d0769513692f824b254d512e0a480dd08b25126028805300aa013ca2483e32549512612583e324b9112e04d844a8f6f0df41db444b81ca02443db84e7070601ac03680dd00a2013c026844b08520fec069925e8897112c70b825b1af51ede3db944781ba055aa1fc37d287d1ede0a3806b01ca026c027805102a61edaa1cc2a90b0619fc362543389f238ca3fad4390fe91ede12e943304c234f409b84f90f6e1fd23a4c7370e9151162fa8650a887092c0f7525b8496496aa20c741038e16a42d68778a87f16bc1db543d82ca071aa1dc6930f5a24143a654399226226aa1bc37d077550d6a0b8514a86709741308c6aa8630df42d783baa85f05942d781c6a85b051c64a542b8b12502a3edc7db021d503e2b1940ea853218ca0ec8cf0fb5186e00680010ad20e3ca0e861a918f23b446354278cf61af2a12d04f0c563922a11c73f0eb15086480885ea83f16bc0e2541d918e23b4430541b9136222e489888aa8334fb444e4823920e208a3dbc7b711361452a0bd3cb113922363d7888ca82b13bc21754138bfe19baa08c83511f21fb2a07c5690cdd503644e87eb8f5a1fac09847738e821dcaa05c00d0002158c1c785d12813217c48088b6a80f049c09580d291a7234c3355405906a23e448454038b3e17822f5c53f0e0917a62f4853f0bd5500629f85410ca14ffe3d9890c9223169438248d7920a184c3d688d50cdd234e488891311a51ec63d888d6a7c70cdc9f153fda77a240a9f9c33327e54fee16f831904b14fe60b3816906494fde39f83470c561d6a9fac5c50cd91d3639b874ca7e71cdc34a874ca7e31ec43e980e8a7df21449f6c9070fd54fae9ee836290331e6c40c81f89067241c41953e986fe0e0427153e78152061411753e58c26085a9f1c6130e9d4f8614293df83f60d0c19253dda79621429edc17b04e94f6613d82cea7af16041d153d59002196647f880a8caf195c2a4865881af035c00e80d8a7a7213c1b1485992360d8c3dac7b510b14f463cd88a90a7920b646c882c9053244c41453cf82fe07ba9e6c66b0e9e23549e5c90712094f261b393c782764f1642793c392261fd29e0c13b277f24643fec8a50ff94ef64898910a7770d9c9dcc9111226213a9dbc4f91a094ed619687f186ce026c42b81330f671ecc3f853b3813604cc07493b18fd6241c3e853af865a04c29d6c4f902714eae2fe831f09c5) (ReplayFast.packedGroup 6 0x4b6c02992f700f61efc3388899057251b2a91d5232a4f4bcca05c37d0b3e0f9ca05552380aa548ca92d4e700f5548e02a87c12a432134439951fa9ea53fe97c87cb8b2652121c7d2f5071e5424a7f950129fe07242ae85a30bce4b941f387caaa0b1b9c2ad54ffaa0653fa169c1eb0bc50b4616882d3064924163a886bf120a0a441af82f4a9ff4bcc2969504a9fb1f04426887329fd0e3e97a94fd071d54761f085e4aa37213447848ab920222ac29e49058ea2241435e55198ae607242f141c582ca0712474c8ff11d1545e3dd8076aa0f16841f085770bcd51e6a3c8076a9fb540ca7e5501a5b6074497254fd8f964b92a45c08901de03523e5d2f300aa0dd40e481d125b605942d181c329ea092c11892f924c6164c1d6886910da23fc47687b90f9603240018076871f4bd4a81838e80ff0574029807d8b32522a000c07d000201faa7bc3e10bc1217e1b9803707210e3e1c7885f25b553662fa8654a8db204ca85485fa5ca4bcc2cd805529f64a7a1c7d2f52a124b9497a85a302ca53f41c782b929ed0e3e979805529ce01e43df889910821f0442688730f76240442f838f06ea5404a73857305ee0a44a3692fb053e4a12a36c67b2a0d0e3e97992e500aa539c03c87c1109a21cc1c7948725b50e3e02a94e700f21eec480885f0b46539c38783750ae651b49788391071e11bc1ff951725fa1c4c97d92ff0ea2536431655178b46539c1ba85730e1e51b4978839108de4bfca8a92fb08e24a12a8ac67b0ea21af2a7ed2f52a0653f2a79c59929e64bf2a89c15d0352068c2ca823125f21d9c32b5511a7da1fdaa87c2030649543697883e1076d51e6a3c885eaa0716841be83e7076d53f697b92f325ea0154a7380790f7e226440995030572542c96d85a329fa1c3c3e0884d10e60dd494f94c525fa54142c992f925fe1d9c32b81ad2802178aa83c6c308de1204a83550b82ba166c0d45503a9fa1c3c02a94e700f21f04426887306ea4a7ca6292fd2a0619c496d55098e6a4bfaa83c39125e153f6a7e92fd00aa539c03c87c1109a21cc1ba94fea9fb53f496d805529ce01e43df889910821cb4a8182b925ca0be41af95050b264be497f85290ece1e52a82d4e728e9540e2d1816529ed53f602a94e700f21f04426887306ea53f4a80d2fd29ff531494f54fd8b36057402a872d00fa1efc33888990572204c0d454fb82ba0af40d494fb101519c62cf859b02ba0dd43dd87c10f7e24044268899115621cc40983af034e121411886710e1153ee47f87b900f953e643894e3034d19c62a886710caa14f42f692f8a9ef07ac0e254f5849a4aaaa79c72925fd53c614882f6a9df077497254cba9962052a76c2bd0e2e0a7c41d94b8a9d7004c011858109020e8aa74c7b900f5539e0199284a9cb089c10e8324a9c7226440954e18abe1742a6fc5d129bb5214a6dd463116953662a886bca9af0a7c08754d58e0a19342ad54d38b16077437182f70ce2534614886c2a87f019ca1f54cf8cf616042ad486fa98a21bc09153d786f64f5a002c0510246001403d54cd859252e2a65c84d117e1732a64c3bd07be17442b192f0a98f00d4018923e90df52c443754c58b2e122c1d754c3a942015445e807b05bb22643df42db85b60c4416e54c18aea1ccc2f3544982b65122a5cc15d2971174e0ae82bf03a606a4a3b85d2a97f203ca5ec8ed0f9552ee0ae81d1034e51f403d54b98b1e01740d454b786fa0ecaa5ac15d01fe0af40d494b382462044a58c8cf0fc552be03283b6856f05fc159c2b706120acaa56c73909ee1d8ca55d3bf0271507e033941ea953125c1d954a787d615dc2f054a5899a131c1ab877492171bbc12746c782c601140c546c189f24b2a31bc6c70a861b02319c6370a8218ca04fc737013e4b1430c82171216209646c8824a9471a5434c8f98a94316342e8549f90d2521aa4ec5850325526e04480aaa93319ec35f524b813e492aa4bc35305a95256223843f1fd505d642688be8077056c01d820f02e9524e04480ae8e1719ec36147078e0e152c3855467860a519c48141fd81aa07f4044822e9237246c425c30510b6212a41cc8f91071524604480aca91f118c34348e39202238aa46c08901a551d602a9474a9170afc0d454898042156aa43c59b290b0dd41d6548386ea01841d75481850a0c92a3fc1650b52156aa3ec6590f7151ee03c8803900651e648087baa8ef196445a547586ea0eb403c947390d223fc3dc5471888e2ef2a37c4731212221e47c88868d03156c3a1868109c551b61f685e0a8d716742f154698022200447f8798a8cf244c4214905895a1e5a3d6c9050f5a23de44e85128f5f1ebc47b546586e60e3a91dc03b008648eaa31c8ff10d1518626784e10851517e0ad81748e971cdc3a5545d8b3a1782a29c74328a5516e1e78bb8a8b30dcc2b183cb071d514e33e84e2a8930a6c2b2803f02ed20ee17b880b11fe20eaa15c6bb0ead4f362838142a59b14241ae8776816302c400a80b4a5974aec28952c98e82141437f8774a58f1adc353855aa58b0ce430c874ea587145495dc367256b228c4528856a56318449e6488d86a21dda248c491111a1fe23acc4ef0eb14abe39f87570eb219ec2bd855aa5531eec3cfc0110f3e1e72950c7410dce1dd42688686a53b14543b2925da77a226a92cc35b0ef11e962bb839c8c37)) (q (ReplayFast.packedGroup 6 0x4a141e792f1253e51b41bd85b30772161c2d585af25fa0b6c96d81ef0582202ca5a94b3090e122425c84b51aca358428892f988e64bde44e8885920e2212482c37b016a1c5c38a92fb25fa53ac24b85ab077114be01b807a87774fbc1b043ada3ca02d41d683bb090a125c97e929f25ca1c5416094e70b1614ba45fc15d0472069a1c8c37307210eee1dd94c723c90eee97283bb2a4a47921ddd1e5298e0eea3dfc15d03510eee3df889910261f0442688bf075a0df405a929f120a498c96d80670b5e0eec1dc92fd0b165322931c15d0b1e498a1ddc3bb075924163df88991082204c3e0884d117e0df405a870f0e2e1c5497d92fd25fe16ac33d94fd2a2a0ae497c94b90b124b6c03383b907be4bc42b185cf0cba4bdc2bd89049b630d14192486982ba1f2c11c94f8875b4bcc972886925b60eb494f4d7f8b4a53621d6d1e500aa02d42c68375293e20544268873075921a68f28055016a16341ba8869253e53c497280b529fe4bf438a848b1b6212ec6bf54ffa5ca479402a94ff109a1f04a9254ff8b5a02d42c68873117e53fc3e592f92a2a5384a6c92f6aa2b02d4387871725f64bfc33d87670e0553c68f28055016a16341ba94f110d3121443483aeaa27037c03c54f1a3ca0154a789524a9ff0934a7f54fd816a1c3c38b87090cf64beaa78d1e525ca4a7c05a85b303de01541ba87c10f7e213444c8873117e2104a6292fd0b5a53f4a50855d0ac2158c97d92f10e4e19ec24087090d860ae4a7854fd816a16cc0f791e500aa0dd494f87c1109a21cca6292fd0b5a4b94387871725f64bfc33d87030ece53f497c55098af65452a7ed1e500aa1f0442688730f9553ce07880d68a5f22fc478852ea9cf21343e087e70009535e019807a877716ac1be83baa9674b941be80b5253e51b41dc85ab0b5e4bf416d8715058235a2a36c0b500ce53ac96d94ed25f50eee03383baa863019ca1852f5a81252820bac7c102ea173a94ec1750f8148fea3e80749087205429e884d11650e8e1be83a2876f0174a5a40b5a5ea542405a43a3877a0eda05ac84325b64b948f2805325ea48fc2ba92fb016a4bf44059284816b02d497a83a30b420df41de94a8a47f0e8c97a85a1016a0ef42f048c583a2014c2cc871328d9210e97a83a30b420df405a83bd00ce0eda41dc4f72539202e14f87130f8d1f6648088c487470e8ca8492f48f8f074415f883b00f91e7647f87c687670b2424594b32a150e8e8f292f310864b6c94f92f5016a0f0c978857706f64b940e894e700c205741ba83bd293e2034405890111fe1e743ec87b9076601d41d18047250a48fc07f94fc91cf2054350884d11cd210e97a85a3016a0ef40f585e70aee4bc41e191e48fc7244c42183048fbb1f8c46787bc8fb70b0424083b325f61f743398713109a23c437143b388de120494292fb01fe535a05ad2f5016a1f6c03392db23ca4a7c026802325ca544ca7982bd03a205742d081a91016204447f88cf0f721f8c03d8005006e121497883e10765544e96d92e503a24a7c15e951b0b324bf4a7b92f1006e01ec3df88991026544c97f54f78b4253daa8dc1d1057a05742d081a9101623fc3dc807b006e53dc97847db816a1f6c97a5519848e0c92a80c5490bc5530633d87028fbf1f7c3e54ee9853e11c4087486f8aa219523edd1e525e64a7c77492e5009a539c1f684bb095212cc97894c129ce4b941ba804d0b464a1407f87db25fa122c160886e8fb74a1497295192a02218c97d88cf053e11c43ed5519a50a540497d856d08e20e42a80c5750cf61b0c35e8709050a0d141564ee9a53e4794979950125ca0134a738ee929834b6c0e8807b28fa527a774d2e50b46530497d928505660a7c2f4872d09564bf42458ee8aa03072494f91e525ca0134a73807b0f7e2264409949f03d64b6aa4fc2bd2a1502d605a91e4a83f0594a0f546d80fa19cc371951b1029234637a82da90db0dec1d147df819252f443645338a8219521c7c8ff0fbd02d697a838f25ca542446880b50a660744a4f4533a53e02d4468946d00a201ec3df8899102614cca4fd2db0b42157416945338a6614b4931c2bd0351234646892f3016a1574a73873325f64b942b3856d25ee4bc41f69501247e498c96d81d1293d54061bd80472a452346a8c950125e6546402a88d0aa334bcca8c92e4a93f015403d87c10f72213447f88732a3e527c96d5519a9ce015405a85330a5a01eca8c87c12a424b6aa8cc05500f61efc44c88132a3206a205ad509016901f60ae807c90d321a447f87b900aa5492a8cc2bd253d540e2f6861ca9fb024c00840b5816a540405a806b039223441f385e891a353d497c85a302ca07240e1823125e65464a8f859311a24bdaa63c051253d51b62d0837d28d9498e06f867124c502d605a950325e519c612592aa816b037433894fd005e00dca6392f1084a08ac05a55298a9a153c016467180aa19c497e92f72a524b6ca95929ea9fb19c402a94fd00f554ae1ba82c9298a542ca71d4e310e153f602a837529fa4bf2a94c67125fa165c02a92ab29ea08c4a8f92f911a321c42f6889911a2192c3ae92ff06de14a43ca552780aa01ea338d5270b3e19c42b982d325b6014ca9494e700a601eaa94c7c1109a21cca435523884a0e82a86c05100f519c63389526a9ef15dca7b546d806e5432338d4e72a46) (q (ReplayFast.packedGroup 6 0x5586ab0922eaadb48bca83942f26d60f349c65567a45e00c4ab393812ada4a0402780df00ee1eec3dc87c50f3a55cc91780df0102013cabb9303039a4ca403392ab04620322abbc5a1245e00c40e48579031e081c05383ff2aea4dac201938d07ca1792abac3e1074155b691795752ada4e62abac065039248bc0ea9329049655be2d781c2aacf48bcab392812ade55ce9cc957183ba4d2aab7d22f2adb19c4ab5d3292ad307449a555678062559606f9472aabf48bcaaf9563a60655860eb934aaa8748bc1de83c70786550aa39c04f28e5557e9a581c9245e07749cc955d8446551aa39c7cb28e601daaadc7992ab31f0c0535557871e20021d6c3ad29095556a3294090b9d554e020829b02ed554602e82bd0f7d553e2c18190aa9b1cd49d3554b850a0d4c16c55498a7e1edaaa3c579031d55162b1936a85f70a6c9f0883d05f5550e9c6936b0aee2302aa0c5a30af207140e18191253e063aa9fc5850321246e48d8760aa7b16140c7553b8446063aa9cc36f274d54de1db92d6900b50744025535883a116aa99c25101a954c6128948a89970ef41ef83e326d64e34330948e8863163c0ea81a6885710ac2658430a5eb158c97a945ca87b095c2d4943ca5e7095c97954a9a9525172a97c35505b111ae2358683020553762c694dcaa5b518ca42552b81fe0472a92c36f02ad548e351855aaa43226c289551f8a26211c44e551b850a0ab245dc6e3112622eaa8ac28d0ad5542e101855aa9bf16342b194deaa1316742b985e2a9ff1004a2c54c3a8b2530c22454fd86ae0c92a7dc4e90ea553e62af86630b9553c62d39436a9df017493154ed82261e7aa73c4e7084d538e2b087170ba1517601e945ca9ab0c2416a54d38ada0e42a62d4c50191533e39a85e8a8ef0af4a3b54c98b3e1c94a6054c7980231441778c22a98b52f43d054c391062182a5fc0810f3d174e38a85d2a97714240a143fb87f6023aa5cc11d296200429fdc35327f552d62019464a96714b4a4254af8e66120aa54d409291d527ea478563008222dca108390a93b1634a42548f8ac6173aa43c5a7077151de9fb94e328d951762019458a7674ecc9fb54418bb61cb4399942b8d0e156a9f2d40128b94f8e9e58894a7b30324a5f81a6a76721cc40a81a6a7570934979c5a903854b16a0e8010a56316bc1dc49138b420ee2483c0c30f3d24062d294d48ba7163c2e948ff80a652ea47cc3c9298523c60e894fa91df1cdc95848ed866e4eca46fc58f11e121a62c988688f8f014c3e343b380c20eca04fc339013d23660b29440919f1d149d548c586724f92460c37b25e522ce15f88c49017014c40542d38ae60b4a458c37b299d22be030952a915b0dd4a6248a580c2527a06cc15b01b1228e39b92c491331cfca15417982b605e20b9c15b02e505de0ad8176871b0dcc1c6439386e60e4a44bc2e127b106ae0ae81aa834705740d143af86ea0eba0d3c15d034d06960ae81a48ec31ce43b047638e721d8a3afc7390ebd225639b93e287570dd41d543b186ea0ec23a7c7370e9d1d9639c876490b71c8ca8447ff90b61ffa3f9c85b0fe51f5642d87d491032294451484d914a22023d1c84d0f451ea642687a88f8321343e04831913220c23d3c8990f4d21c644c88708fcb22643f247cd91321f3243fc8d910fd21d646c8874902f236440b47d391b21f4a41ac8f9106919e64838678908f241c423481d920e207243ec90710f917ce48985f29093244c4244837922620da141c8cf0505224e46788ee908b23b4422481b91da206a441c8ed11051f1648087c48f3323fc3cc467991be19e22f9c8c10be514f6459853c912322c429e487b915e14f243cc8ad0a79131644b84c490ef2254262484991221312423c89309890fde43d83f6908b21dc1fb483190f20fda182c8490609207e4238304903b2114182428390620a0a0fcc81d03f1206e40d81f88f47207c0fc40118f4600423d0c7a100211e663cc80108f4f1e9c00847a98f5200423e5c05b0f9551b6030950aa8a30df4a57544982c652722b5c743291d00ee2b5803aa7ef0184a43523b807e48ea9e6c12727991d6639f8758a7c30764a24488d8e82223297fc37b28a11e961bd87a48c37168c30d41038252040a343c7430d0d08160b382048ee31d043b847758e821dd23bbc7410eed070e0b281c2838305940e043fd86fe0ff20c9c163032506460b18190831b058c0c6418f82c6063a0dfc165037d0e7e1bd839e874b0dec1d245fd8e8a17f23abc73f0ead1d5639f87548ea71cfc3a943b986fa0ee2147c169051d11b61c0846c8317058c0c54143824e050a3adc73f0eb54bf619d874c87430dec1d0439d86f60e72338c0630ce14b261ab92c8a59b1d04966479b86f61e6a97dc4ef27ed4bce20e83a0a5e300b42a681c28fcf1e5435687928353163c0ae87e703514b9632e85ca876b0df424283b4a5b7169c3db529f86a64f8240ac84d1029498e0e99262a50b51dc2e751e58b4a17d42ad490583a653b2478c1d30e2a01f43f3d4770ba10eb6a6d85ce816b02d48f294ef23ca531c1d647db8b5652a2244c0670f6d0eb697291e5250a00cc1d683bd016a0f3c97883c925e6241494f80ff0912121424b92fd0b160b043ed81230fce1f94426889911e22104371867325f6160497f873129a512261d683bd016a47941e492f325ca) (ReplayFast.packedGroup 6 0x4e6422c847d07d2551223ec411245e03b49298031092510669178051082203b492980312742000c9cc92ab0aca05d49c6841927024e9c23e87bb0f725084a3187cb250203cc292849388ae11641ff83e928ca4daa23ed2ab082248bc076925300a200c403d417580621624072866102ea01e220cc3e30832107606e883e88330f8c9178051082203b49298031255601e43dc8659092a4e9c292841101da494c95593a1245e1edc22c85af01e64ca4aaf92808823000c9cc92d708224c0c2b2847c882348bc96b805101da494c1de800327320f449c683c927020f3c9b5841d00624aac8da91b10f36104420c849300ea513c3dc8659092911f60769253077a000c9cc922f07a24e341e49381079e4dac20e80312556014403a922f00064e641e7936b07924e041e8938d077a03b49298031255646d48d887bb0f72512c32c8177092a148c23e849308221edc29f8549074200541fe447d883211f41ce858125320a849d1449580064e649d0922f00ce019424a4523a45e000c9cc83c927020ef4a274495a65255ec9404493892a124c271441da45e46d48d880dd01be4a040328527289e148c22984950926104427140ed80064e64955922f01da0ef41e883c9079e4e349c0936b008e1074460879b073e15742c0930308de4e8c01a929925ae0a8407f880502ed03b691780ed009e4a040299329009a03f6125948a81db000c9cc80ed26061594aa092ab245e01ec3dd944b02ee4d2c14d929881db5504955922f01da4a04027807b01da55c494040ed808a058caa0952d27020df40019399255648bc0448065005a03f4076948d026a55f403d87b90cb20e3cabc8485023e4b5aabed22f00a24b5aabcc065245e0354a1b82310b5e55e2ab8d22f009e0114001939927421ee416e8659117a55c4994957b847210c2460c3dd118154b69d0800327321624955922f2a5a0374a9b9474aa5b54b4023804526d64c0c94c92ab245e0154abd82dd29ad55ee00193990ac64aac4039553269555e62189328aa5b48bc02a93a1255654b494087cb10e61f04aa0807aaae34e8400193990b124aac11181e7031e15742c1934b0ba21c5c9d15541a45e54de0199298aa5b48bca9680352606088ca4d43ad8b1219841d6552d80064e64917805527421624955807b2a5a1ee2a67d22f24a600c403a48c1808e2302a5ed4b526d548fe0f4954092270a74a6743eb8aea1cbc2f04003a5564e8491795710006494c01883eb03d64d2c9948595297a244c94080df047248fc0d34913877a55e49c0806512261214a9b9298aaf30ef491783c7271a03cc41f54bda74252f41f5556d8ae25192aafc5950062037caaf54cf8ade05da1f5c3eb299d559e07d883e87d70fac981956d077a48bc0019253006255c495593a101ca01e43dd9421296a55e49b554b58ae252d21f5d22f0006494c955956707d6161c2d093812ad64e341f794ce87d715e42f283eb2adb0fbc9c643eb87d64dacab38579245e000c92980312ae24aac072840300f21eeca1085e328ca15b49d3872f27450faeab385790006494c95593a1245e55b41f5938d0bca55e61f093812ae7164cab543eb87d61792ab6d5670006494c955922f0b0e16842d19381265255ac9c683eb2ad955ae01880e528e9559e1de94ceaabb0fe42fe542f850a0b625ddc40301e22eea30dc0f304e1000e917956b000600bc01a955d2605000e001956b01f255c495593a1245e186c9948595285e1ee403d83bd2a0e4e042d094510bca4a042bc82392606559c0d3542fa74216549a592ab2aed186e9a580032ad655c495593a1245e168c33892812ae601ec3dc87bd28c6112c3e5938107ca50bca0f861b0bca1c3c15c93030aea0bdc14e93a2aae7168c1de95070bd2186c2f293810e1e4c0c2ae8575283e4e8c15c829d02ee20f641e82f6aae348bc029804f265219c49404805900a043aab5d3a103d64ca42ca922f00a607b4981934b000603e495595732acf48bc01a881305ba550e03d83bd107d541e91795430786011c9b54003a5564e84917938d000607b40f5930326964ca401a85952a0e0ef41e6936b008e15dc436929908de4b5c07f829b2aa2043ca0e8810aa0f4e8400194bd83d64ca42ca922f00a607b4981803526964aacabc486590ca05ca407c23111fd000e9c6922f00064ca4338928101c6203c91786712502013c2d192ab274252f49b5803700f21ee4a3187cb27020f9ca6754bd808e15dc1f6886d096a179a407d22f077a0f341e3936b2702011c2bb886d2a0e019cab34003a5564e8491780530b2a55ac94080e30472069c4078813297a0b74064800300e955ae9d08595245e014c9a592ab2ad655b4ab8938107c24dac01b957980f61ee4abbc6592ae7554496b5571a55651dc96b53b384624ecaab6c19526964b5c16d82bd1ab555ae91783bd079a0f1c9b59381008e15dc436956d00ca559e24f8912aac715dc9b555618b2a014c071955f847201e4a3e81a6a99f533c9d352aba45e557cab093992ace4aac92980452ac5559e0098017002a55acab3936aaad748bca2b9562aacf0ef40e4922f07864e042d085e5269615e40eb9302a55755849cc802f002648bcab5922f0ce24aac9408231009e020406f80770f721e740645561aae248baaafd3a1245e557c92995672ae6558498183bd245e4d2c0e8861b2651)))) (q (q (ReplayFast.packedGroup 6 0x21bc917807b0f76512c4898537274504b60769541000604b41f291b5270255f41d1859d10de48bca8383c3078e4dac9c694a70e664d2c9d18913100e0b7420e94ce81db000c09683e5236a4e041d1859d245e03b41e183c726d64e34aa694a681db0e8c07693032696000c09683e5236a4e040f493292a8255f4437847d0f72196426543e587460fb41f249078b36069a2efc6c30d7a0a146d844cb914a4b5a1f2c3a301da177c2ee83bd00061674437812d245e4dac01b825103da4d2c98185710caa15441f287bb2842512c1c8891302ee11bca6893a287cb55f423e43a381da48bc1f293030746014c48343a387ca4c0c26593812732000c2d3812d00ca0e8c9179299006611f43dc865901da079c9a592632651132e91795370995241e0f393288a47018ca1e44cba45e4e641e4847d0f72518ca4e447d90de01ec91743e5a73221bc09680b7000618e491791b3006a0f949c08055079211f4031932900f608362b280350f761ee4a25865901b205dc218833103e6083223ed39907ca4e042659253245e21bc1e480352696002c3dd944b08f9132e096953100050f96096800300ca52cc00185a7025a01941d1922f006a21bc1f2880705ba002a1f2c4cb2731002e005807a841b163c0298431274e1efa076c86f025a02dc0018639245e46cc460932900a6241c98180350a46513403280ed00f21eec3dc944b0cb2534ca45925307ca4e642c7856501b210c43df8177041a08249d3c27b274d52f6416881e87cb000c096944d29a60194a4592530a4648bc460932900a621bc4839303006a03b403c87bb284246d41f283e1297a4e32a69c00304a204b2076c003025a0944001812d289a037403285a7286e035c32b850706ba03b43ba54b3aa62494aa26c523245e241c9818035000604b4460932900a621bca749381000604b446093290b3621bcabb934aa74f20749d0c82b047d4bce28087748a4704b4001922f077a46d49c083c90a464e628dac06525b5148e001859d0a45241e001922f120e46d41de92db27020f249cc859d0af217928dac907000646d49c085a725b64aae2549436a50311c4a694907825a01949c0922f120e4e641e491b5800604b4460932925ae21bca3b934a920f000c09688c1265201949c092d7002621bc2bc819105224d2c45282bd1022112c17b870f28d521be09680030392230443793289183018c979486faad248ba3e2c2bd05e912262a5886e825b1224994922f2502013c94c80332696074409680dd00ea125496b452d808a063a24ac7b9071e19643dd815d2aa20af407f85350346241ca95412daa724a64917934b09124ca40e880332502013c460852d025a4e3407180750f761ee4a258659034e08c41398207092a21949814495a45e4a64019848926524d2c0e89281009e038c03a87b928c61eec3e282070446494c04080a707fe100c9b5879b077a4fdc1ef9380825b2304298852d253248bc9a5848926520744019815d2502013c8d9849500f623fc3dd87b9046208cca25865904ea09cc3df820705762194981822302f6494c04080df0f3e04b408287e317f646c6427836690cb0a6c0b94495a53223042ae922f2696122499481d100664a0400183bd092a4e642ce93a10bca1eec3dc81ed2896196498192ab053608c44324495877a15742b185650ac24dac98184952745230694c922f2696122499481d100664a0402791b1271a46d49cc93a700ea01ec06f83cf24a64dac29388c0a74f122499491b5273248bc9a59281009e1ee432c9263a4c64b5a8dad1b1271a4a64917934b09124ca40e8803325024e843dd87b9289619648da823125554e86917804f2a854aae2449329245e0744940804f255546c68d89399245e4a64019848926524d2c0e89281009e038c03a87b90cb21eeca2591b504624aae0d182bd25ad46d613a827303da081ca2f9302a36348bc94c803309124ca49a581d12502013c071807505ba22f43dc86590f76512c2c793e107a210c43df93030ba208c413a827305ca0ba40bd8bfa91830fa4a9a44938b0a124a402c67f051d14de1f593a6874b161402483a4891314dc244461b8bf6081229bc003049a16a42998003049a16a40e481c3002607040e4922f000646d48d8934b03ae4c0c0c781910442086c142832506ae195a1d5d4850756031c29b94ec8913000c12685a9250212249cc94f503d6004c03381c12702148c30d87bb0f721ef4a25946308962014a35870f0cae0d5c9a582b9245e013c16c82f9050a0d7c0c8826f2606081c01a94b328bd201629980028a4748bc1de83c32ac61792244c0030b524a0491785230c360ef41e484892701186e917804f038e494c30d9303006a01ea30dd22f03ce088c022818f0b0a14bc9b54523800609342d4922f2502013c3dc94630a464c0c0f381c300ce4e041e4949c8a471eeca2584cba69611f69f09298883315442a086c28007000c96b44118496186a0e3c031009e544a076c0f1038d002e00580008007104491780ed24a600c4955805100f61064981922f00a2104407692532742000c9cc858925561eec16e9421117a11f49c6956b02ea51749c0855d0ac24dac9d180490996120443644958902124e024886c88fb1ee4a318659245e014420880ed24a64aac9d0847d25021f2caaf938126521254a26447d8f76508407985270006) (q (ReplayFast.packedGroup 6 0x4ecc06b412d81e242b4023837b086603bc10681c7221604a4095812700ca0344016952904a2092c12d91ab224204b48cd81cf0cc22732106c4e1099e04ac05880ab008e109a0e3c0f1215a0114095822301ea02aa078c1c7218e03c410680db224103c60789087086613842678091085a0ef41e6879b22b90836843947d01e2421c07281c7218e10cc27084cf012210b4094812b041a466c18f945703da2eec8ae431f80a6065403288f0841b421c072803100a601e43dd942101e210cc27084cf012210b4a2e915d0f3605d625983a481e3421c01880e5038e417c88580f123360f440ed8565063e44840298175041a01e218fc1c7218e036e12580da81e3442c1f0915d07420c7c048830d045e03c21d0c57706f6421c21984e1099e024421684d7063613741de83c7290e0e843d29177119e004c00c85a128161204a1540f1a10e03940e390c7086613842678091085a0fb407895e287c3421c01880e5038e431c1e694b510ce19c43e0912100a6073403c41c7a10e4f64018804f01c2020421984e1099e02442169141038e46ac84c87cb1a6e362c0ee919b07c245741b98403079a2ba4af090de87c31e6c1de83e128e645da6c5c43309c2133c048842d025204ac6c5840322ba1e6ca2b83bd00ce55cc8bb4d3781220c7c186822f2216075c6c580a51a6d42660f381eb221642648cd41c7a2824f6401880e101020244a4383ab0392079c0f581c72216466c3dd944b27c2437a1d5c24d009e42948bb90f906ea01dc3dd87b928c61e741d547cb90d61f2402780c9046242948bb83c70f954f6689093d928fb07448a053d9a242013c070808101224f648d59487038e51f4afa548788661384267842d077a0f1c1e883cd22ee466c8ae85772aea1e940099487093e53daafac081009e448487c815d0062071c3dd95f50f7e14d43cf80ff21bd57d615e9140a7b308e42ca93d8abe712dc25294b6a8f30f34a3c9464abe313fc09d55ef8abe07542e740db8256049c03180daaadf073c05a50c186761d3a852c0672add42661e8856503b605d2832d0652132037c070907ea133418407190a4a0cb419484c80e5218157b60938156a7a74f0c9e955eb878e55ca478d12121f245dc8a0918b0b360f1c47852c5a58a043aaf4c5730bc945461e283cb22a1579e3bd8756abcb0efc8ac55e3985e02945e85517aa2e5786a10879f020e0e32aefc4290c610f96186831b0b4607a42f183e50d5e0ac29ead3d5034d57762ce8650abb71cd48495079a0f20f3c1e89154a0f341fc1e59078abb31eec03a400b8062002aaebc5f528fd57562fa8776aba715f41f4841b074157460eb807aaa5304a40959528ab9f08e474955cd8ae60fbc2f055cb80aa039403b55c997a2027470a55c780a201d2ae2c5750e661782ae1c407079e5192ae0d079009241b2ad0c4f92b4156fe24b82d8913313b41a28898ab7b029409955bb86ca20e641c88528bf31d142fc84e2ab730dec1bf8426ab6f1aa435c855aab6b13dcaa695b3a4ba144aad8c54b0a7e1b0aad7d59f2b5b506428955abab3e56a6a0c8514ab4f04ec3fa8516ab4b145c07495a38faa229aad0c13b04331fd4289421584320bfc10a559f866e026c099559d869e0d743ca559b88b210aa90fd35d243e0f0c9b85599879a0f2c9165597a6ca484c1e89368ab2b160c0c9559386b6564637685050ee93cd60d682da9ddf1bfc16c4ecd9e6a3bbc1748ecc9e6b0bbc1708f34ab1f14043c0958d86b61ddaac5d3cb122d56269dc8762aaef13a4abb55878b5a070204fc1f3013d56160b682f10b8a4b9aac1c3412845560603181beaa6f54dc484557f8c8655f627f8764aaf315fc0c755778f16508a417c82f047d55c62bf818caad71bbc3ba482f8ffa20baab4c1970475103620684c10a1d558e364871eaabf190c3b05553831a160c2bf875aaa9b13dc401554583e6085a8edc69d23b5550e3c395418d5e1d5aa9cc6c905bd54de4438476aa6b06e4a4b55318f4e2242a96c4fb27314a6634492fc91ab0cd434e874c91a7234c33584c125322352a95c50f110223ea477c64311dd54760b585ff045d501627483470a021df41ab94230eea1ddc3109404aa27230416d550782f60ab2a7ac6430ec953b614282b0a9d3134c21654d38afa21b2a68d3eb0e99533e36482daa96713fc40154a786c652769ee874ea91713a43ab45378a6e1022a26c5c50e3d476e19a91db0e9904f627e81190daa04f416787f990721fe2a1ec5a9038121be369876310de1c6aa02c5a5255d4f069de876485170a2c9d3c46502054e8e3f9888891fb1ed447e53998da21d8a9c6c5c50cdd4e062ff874ea6d71ec4336534b8d120ac2994c19705994c0e36985c50e354b5e32188d2a54b220428748d391a61d9294cc87d0819207e13d8197103e20b411e5263a7821d8a929c5ab296d48be3d1853ca3df1b4c36e9048a3b7501415251d5922a4f2c9f951b38d261d326d8c4c10819245e34992fc90df1ebc48b447b88f6138a41ec6dd0ec5200e36987628817200c20548078f5e2422401c87f0fdd14de426890c8997160c0c6447d8d920b6220ec0a5192d0f962bc818c87470e8c1f2806100be47521f2c3a323de01748ed43a380a2014c02a92a4825b15dca8e40ed92260a7441e4001aaa6200c0004003a69604b4076954100060f94abe83a30b3a) (ReplayFast.packedGroup 6 0x272ca3993dd22155806143802cabff2c7cafd55fd8aea0acaafcc2512bf2055aafdc34327be4fe4144855aabf30d6ca5d42c384760b0c09b55f7867218643a7890d0f6656f2afac6890569540637e9500aa174fe4a858324abdf0114aa355e5a7de0da27cec4a11f3957861448324abb7030409d55c1a15a3fcaabdcebd01823472abcc5430a7e1c22abbd40b056955d619293f903fe156aab9d53d1d4555be8568d90aadb4b340ab553d81823402a9dd56f263954ce3e9881701d60794048816b045d35fe86f8d7f259954be181823caa53437c10692ccaa2f16940ff8654aa2714241ae8778aa0b193c2ad55018df2156aa7bc1ff2ab9442637791090dde3cd2a6fc4fd0275530e1b2885127da42b2a5ac64d2ab952a648794a78f6a0d9aa44c3550649521e0ff85fca8f3415c25d9478a8fb0114a9d547b823213f409c5479a0aa51e434984b3207551e67d5916fa2de4bf28acc28522b151ce308874ea8af2144a24d3ed2b3d50ae44a93ff2b3d502e18c822ea80f08bc0fd8274a7b305ac10a53d58dd21bcc2ad53b39052213a9a5c2852a5d20ee39c883aa0f31cc483c43ad878a0eb297ac58f2bdd4b9619794a68f8b07443e247df80b61f7a962c3c525e94ac61e594a8a10f0f04a6f506f8b12421a69bc56120dd0eae69b83aa81e301540784eef86ae3bba931c0332b8d219627f92628e7b00fc43240f381e654ca39dc0532af517ce39e85f28cf31cec33c428382c20a0a0fcc15f03f11e8e0af87a29033057c40c481b82be206a422c37710890fde1bb83f690630ddc4185285866e56f2940c4ff0ec5431e1a290c6a3cb0cec09940fd80c603f21f2c0f907c9241e021956c80c3018448351b780824a023edc37d0fb50b4e2d182d2915b017c456422d8afe08b28d5c0492a79467e1a09576a337019c958518b809251228c3c351111a47943ba5177887614528b9c36527de56f2295c52b08b545be48787b521d545769e5934b25f945660d69496907b13ec41e515589b2120a8a8c50106ae1dd28a0c32b06c144f627f93c3277a04e41608762a27313dc289512f85124f7a890c7972599447627a85128923124409c5113a77a1d8416287e2a2170b9c1b451098a120d743bc95130845441e04080392589441628990f9a4ba1d8a86fc50906ba1dd286dc35505a9431e3578754a1870cbc8d94db1813a03a43e787d1278621f46d8813aa17b18ac3ac50ad813a04ca854c6eb2a09108e1ae94ba845b01141168192882b105421184e2a13315ecaeb508b806a159447c443180a610c2843c55f25c9420e2fa907f8b4e194283cc75120e714943c6485b89ae0c543bb885b0ef141be2c587110ba14196095812701ba034483243ad80c20eb2836d285034d418615e81a89a931ab43ab4d37a2a245bc1e0915490d301844344ae9825204ac4d789b1005923c60119488919f158ca3247cb8dfe126220dc3dd083518cea1a874e8837106c3cd43e1808a0f8226ec049038d013e02780008823018c26e43e58456108405840db9a9241cc4679082809f0724270830d099e0c6c20887cb0afe071c11280450092063421482b10c660f9406d804e8c670e84399950087cb23c4841906f03a641ca027c4e10822133c3e581c9038e01240228429005e004c0b593ab07ca18cc027913903ba461a027c04f2186077485e404fa0ca13842678429009e34dc854915921b602042018373079a2ba4a8b4d37a0ca077484e912f0806158ca3c4633a0ca00bc83f95c120c2422c20190830cc241e4a6143e5844a15fc1f286328f9707246c587cb20e6233c84185730b46576c2f147cb8392362c3e58d370ae6168c2f1873522951f2e0e48d8b03ae1f2c2b985a30bc61cd48864d8b9b1641b483781cb20e51256095849481eb03d4214505f8dfe0b7a5ddc5a9049a5362208c0fb0822049c293815706de424a338c4bb08b110460e486710afe071c1128045002606340e48271046209dc186831b0562417c478841127562eec1b7914a9777077485490c3233e149c06f8081009e11641de83e30fbe45ca478c8f11775417e1f787330bd119c60e48d4907de19c46c5cd8b03ae07448824d8ba22607348834d498f9634de89e81db220d1f2e0ee87ca977744f40ea911291e307740e8911c919f07640ee906c8f97420c0eb910887570eac8c346718b4657a226ec12b024e092c0684495845602aa1f0c57f045a063a1d5d5e522e50e862b98630863f0c3426786330c6215ec3ab420d8b4a19520e3c2252af10006000918b024e03ec293815706de46da096c0f7015503c61e1948480034504000837b01e242b402383a1041a4484843831f025a431c02780e3038e442c01a90f921be125403a43a1a282421c8bb83c7025a431c07181c7221600d409381d728ea16342c9859b233646ac89081eb049a31d46a480c307550836094812b02ca019c0164001838e442c8ae8571041a037484383cd063e437c0009140863f071c1d0910a841b10cc8ae812d218e071c88580f1215a0834103908701c60f34027831f0743075c8a0431f8ae2010ca3d945e825b071c88580f1215a10cc095812701de0834103831f00ca04b4068915d0462094412580430ae246ac8908595210e073402993d528bd0c7e07890ad01de071c8859407210e018c89081cd22ee166c03080f1215a03bc84383c7024e))) (q (ReplayFast.packedGroup 6 0xcb482295ed2cfa0d9c1a1884f064a4f0c41481f12cf50e969f492ae82e758bc065968302e60e9457b961b2cba393cb35c32d28ad597657b835b068a511c96690df0c9e09449e6870905121aa41585457a8ae0d82b0dc0dd20ae52ee1ad81571b2352ec9664af7ac5e1e5c1b4885127da586c1a2879501ba09dc57b8d910ea20ac2b0dd3ed2ced36461b4885127da4f641a2835b01ba57b49fc8af70ea2187c31282b3050e0a2418c95ed02fe079c0ab835b0a124fa42ad960f0c9e096257bd3d9068a0d6c06e95ed15ee0c94122842302ad2bde1a2875b2bda0c6415494b502ae0d141ad93f90a124fa4adb864f0362544c2cf81ee874b05cc1d2825b2a2d0e961a180cb2d0605cc1d28d91217a2bdc06e95ed06b64f7c14481572cd64b32897c32d29863ffa6c8c0cb2d0605cc06e905706b6055caf6912f2cd90e96196879506b604a43cb81fb0686032c06e825b2a2e0da442893ed215a57b49ef93f92cba0e9435d84ed2c7a0acc0e3875a874b0da442893ed065a07ec1a183a52c3659321d2c32d06d221449f690ad10aa205c0fd80dd2cde364457e95c10b8a04cc09880912d0e0e940ab568786865a2a935c751045d0e960b5818505520e940f2960f01be49bc238926aacdf07ec1a1961ba5f618acb0d565d8686081c7ff942525f6586e154966e82e705cc06e8272a8ab567c72453d989de59da5bdc75b056617fc9ec4b779d5a065c7a648d986ba142446c417381960d0c0b990571eb641543ca90bd05d22bde19694c3200905ce06e81572d0a05ec0e4832d2d0e0d0c06592cd21be14241ae961b0b4a2ddc85e817315ee2bec800964d087e02743f787d301d202dc9e6965c95f70ba4a3c962695ef3d54174904c82e70cb41b0884f10a24fb485696252c4e2bdc57d813302e64c525bbc35d259a437c2d285092c360cb47ac8b7716f6414c75f82e906c6213c428931527da04cc0b9c19d25de45341a1820705220244049809902e620043cc827f0fc607c4a2a568d83ee18f411f568b845e1d441595687865a0d9c42893ed0f2e5a140bd96872d130cb4b14c36710a24fb4b145687868618acb43966facde08bab43c31905595a1606e8274ad071d0439f9056ad0306b486d566981ba59a2b3fd3b51c9d59f682b8ebf1c9a3bbc0f9904506ce213c9e188292cf758e468f90db0846065405b823aacf3055c09390db06aa0c9416c85ad03fe23c40e15173865a45cab3bc32d215a567c7125675865a42b2b39cb1f2b6d59c66db81971d7d59be0488132acb318e43649512ac9b42b48005645ac2a3252b1fd42b20a15856a158d1a88fb11f49405605a1b6055a9c0c287274d032e065964c9fbf08445b7c16b05651f360b4960081970d0c197836710a2585cb2c825b16de1d743a387932cb203740ab832f06ce21441a1915d065e367c1b3885127964a64b1e8855102e4fb40fd8343040e08c40b482872c8a47943a785f10122024c2ff822f03f205ac3e68b1f026a08c4b07961524e2037c065805903bd2dbeb2c8b6f20a203743a382910ede3f7c222879303f60d0cb028f5b04b636e42e3807327015816af6929f08b246629c0c32f22160b9c42888552a664f2c9c055ff8e9e4ffc8f254bb84a252ea5b7d6590e820374b34832f06ce214406e8b6f02ad53a626394e896df4f2c94c87472cb20d6c3a0812727be0a24b36825b01ba0a443b796050566088c1128b6f0c9e1934aff4b6f8e820d0c1ad812727f21d1cb1f837b2b362dbab36c50906b61e5cac6966ba1be193c12893cd0e1159a6af6929eac33586475d565981ba59641395657a796595ab33c74503fe0c92b32c343030e1acc15742c3a78620a416187e2acc713fcaed5113a22608f2b30c6890565597e4168240ac47588c75d565d8e120a24156565ba8f204c23f5c7eb10a15966875885127960374b2bd2992c254ece12093b321d558160c39604a7e34fc43fd5655ac72405ab29d59f19295946acf8dceac9f567c6fb564d865e592e1b3885127da567c7195649823213f4b23c361278a04e26d7cc792c7236bab22c851109e1cdcb21d15d04f21f8a11ac303046a0b32094c129050e4f7ab20c33b2c6604c2b1fc12706ba1d049ef82870a124b34a8987970e4658f40a1960f819e583ab1ec185056558ee99292d3057a4d12b1cc0c129bd58de03180d4ac6b1dbc7c35633a7fe4bf2b18c8250fdd58be811962d85d23d0ab15c0b70845545eb1595171b6958ae17982e71ead58a68568feaac4f42b479e5625a15a3a5ab0fc6bd056155b606a8422aa2f0ba46b25479a7de0d9a8d8d3c32361281642883688edf0cbc77e94792ada12ec3cb876f2c3e0d9c3bb885106220c1c8ae476f940a1dbc1398343065e0d9c428915d0b4a0a2425487088edf28143b7874104e60a14af683432a2e0c92b11c0c11a35236646c8063084558860bd82b2ac3f4b34279957327923402b0ec53f0a65586e2918142ac3350ac6e75617850a4572b0acf4305ce367ab09d3db05655846826942b1c95069632c81a4ac1f0334016560d819e06bc12c556daada51e2502c7971409582e1448686940b437c0ab4a01940228142ad560985121a9495043e9885e0fa4216560786860d6c3a095fb21520c6c0b182aea95352a43a7556dabf255b43cb956d2c06055ab02c6b30565580e395951296df0cbc5b78a9315fa) (q (ReplayFast.packedGroup 6 0x333c67b809d0b8a0a14a7242ff81b60d0c85e923506d658bc06096cf05fe2dfc7ad8b8120a24014142843f013a36c407485ff0f9e1d54ac193c3099e58e4b3390472b6e1c0416c42ff8182598c3fb87fb27da1f4c41693b1277e0a1406d8343217a226439f8fff013a42b407382ff04760ab415881d1030e086c11186a9213a177ab17c0db068642f439f8e6f1d763a5cb678285013a3af42e294e5ad2253942d1962ea9cb49448d394e4ac37168c2f1523586de48d406d96cf1a4232b468d864318f20ae468e82eb269e50f4b5a523586de5abc15c96c9038256040df85a3003a004c06d8343217a0374b0d96cf015a3b04828900520aa027406085c524695b26b0d8ec101b60ae4b6796b4ac37036c1a190bd2d920304b3181970fee1fecb2f93ed105a3ffcb0d90acad9313fc06d8343217a3aec74b809d2d9e5b242e282eb10de491c344822b0ea95b3e35790c72d9b089415956cb813a10fc9f856c9a09a3af40cb965ead8f027409756c5867642b2b61c90f0e995b0619d813081b7032c06d8f86ad5b206c3d0486590ca31e206dc36b01b552ae27f94ab2af9036e0658f8704ba036ab53c3c1242957fe19d95fead4b58cc8f256a3921e1d2ab3cd3bd107958be2f183432d4d246e2cf877885770aec48d48659b6a36e4369886496ef58bc8fb40dbad465a845bb81652d4a0a146cf96ad06de0b642d681c30046018c142834301b659e42f196a7830e15d4157567981b60a141a196a70e4a599c15782232af75b0486540db850a0d0c06d96672d4e5afcb3c83252c4655ec10d85c5245a4d1c0eb9300ad4f0a14b5340db81b6088cb3c96c1a126037c85a56bfa29e46a40ee9096ad7316b403181c2ad4b5a8c5bb96a1038250f4ac395810b465ab4b5296b92d6f55ccb3c56a5ad5e0dbc3b95679a39a49fc0ee927096f72dec9234b77ad222dda85dc19726292ddeb5b90bb2d5a5a8c81296b91e860d0cb5296791d763af417585c5262a4d1c2f496bd0aea4d44259869316ed5af62f1946b0b3e1dcab4dc2eb2d3559e60cb80dd262a0bacabd9678ad4b5ad475d8ec11d7a32b436984ff05d61714b529353268e0a24b5dc59f0e095ad6b5a931505d6413468e93bf20a95ae61b796a0ad63170c33653b1ad6239ba997c46d09c542eeb5696a106de5adc75180dd265e42ec66780c12cf14cbe0cb8f42a56747949d880e68ffb13fc95c8139057e1ff448c9280a1774acc98a82c1265e47dc0ee872d264d42e685d90b906495adeb518d9ead6b065cb5856b389fa20f408c94aaad633d5466793bf1eb55abe6a68db318f24efc6dc56ad828e5a8248dc2bf0466246ab55d4d903f95aa698a91f703ae4b82b53d66527a95a963b1915d12295a8e13396a181963e1ab4fc2850dde0b5ab4ec6390eed597e06096630c86597c3fd569b81ae4992b4cc34b05a95a4614282d4ad1350f4ac38772acf3035c93440cb86be032a9dfc6432cc64efcabe55fb86b657eab38c6ef21bd59a627d94f4ac9710143a7562fa3d6073c916556face23d62a8bc32f0e994c0e37f8778905f190c4174173906e4ef494096910599032e065832d2c95032e06581730d5e4becb44512f8d5e3cf61a294ec82e7032c39f81732cd2032c1a28173050a0ab40bd82b10d721aa439f80dd2cf105ce79e825b1e7a032c1a2873f02e61d7406e95172bda0da4428885327da1ebc3ca90bd02ae0d649ef962f05661a248979303065a589a981c32d2c9a4c0cab7562f868a06140e382a90ea93cf606581730eba5a143ca8345217a2becb17969895f73d5c79e832d215a2bec1dd5699ad2a0ba4196836727de5932aafc6d32abd58be1a2817b055a09e40488d7f0c5658bc04e8f3cac5f5a64174962ead330da442893ed2d320cb4b12569986d221449f6884f065a20dc9de87392c9a1f8c36982350ec15a5e80094c3865a530ab4ac36910a24fb4b49c32d02655a46656819718f158be04e9000ac0f1fa4acf4d7f8686502c1564b7b81be481a0b9c1731afe032cb1786af2c0e393c5bd885127b30cac1b34b7b81360d149f6882327b22deab17c1731afe032cb179607868a1abc3bd90c70eae131c27795d50d5e0d143bd8757098e56341ad87750c9a193c8638627163e581aafdc64f0c9a57eab47c6af2d170d1415856878ef61bbca528756ad070d5cb3fc6ef05b135fe0b980cb1afe59fcb17c32d0d5e4becb1790049aff032c0b980dd0ef6431c6bf8156abab0acc158857f06225754318567d8d66060415945338b4a14ca065c0cb204959ee25a9038acef1dcc2828708acdf10fc7fd566d88ba0464248561b85fe08ea822d57324e12bde9e180c10bf70b0c261813a82e7032cb4180dd02e60a142fd8353204a0d14822966915ee393c828832d0136567caf687ef064a20940f882170bfe18543ac900495ef0a141a280dd15ed41160b98285019617ec81283452d0603743ca8af782ae094e1a9812721b60c9412984228bf705cc065968315ee586cb3f80dd208a0a141a2815706ae049c96690df064a17ec106561b81965a0c0b98af7208a0d1485e961b200a5976196962fa8f242b2b0dd04501ba055c1a2828521b64b34211950711814f2627e93c8a08b03743ca815706ae0a141a280dd024e436c1928423011658da821cebd1a3a58e48214af782e60a14065968301ba415c75f83571dde) (ReplayFast.packedGroup 6 0x1dd458f89008fab032cb5a834501ce1dfc39f87d10eae036cb5a873f068a032c1a680e70efe09843e895830bfe14b444c81470d5e1aa435c96bd0faa0c94123888d0ee613cc28286c9055a05ac43288dd999e31e468e8d1b20020bac2e2924490cb5ad444c80db10ca237404d821491bb032c06d8821104e4f0c3d9969d2c9d21966fb8e3d2cda390a3eac5ff09ae013c42d87751392272c48047d1869a131c26795191119039e065826101cd177e014801b0155039e06d80cb2d6a0d141a680e70fa20a142ef82b10d521ae43a888650c3e237404d87d491bb032c1a696b5068a036c14282b10ea21cfc3e890b5084921be27f813890cb389431890b52a1d1f5650081bb2d211f46142852c8bbf5ad407380cb06de0d14142834d0e7e560c267842584925a42073c36f01cd0f961a286bb09da1d6a169cdf71a7a0bac72540e7a04e5ad41a2814716de039c21284ef0eae1a243ac874701b621bc04d96b5028e2dbc1a280e7084a1d64169924701960f941f0934525de038c93896cb10c90b4e06d96b50e8e051c5b7834501ce109427787570d121d6443785df0fa207740e8925105a6490a3e8cd6518f244f4b0345df96de5ad40a3834501ce10943ac862507c2367c0ee81d103ae5aa4b0d9300884b036c06e80b11c4a10946dc85df248d109606d80dd0162389492380db1c4a037405884250fa202dcb6c80e88fa3037422b924f01c648da073d02716de051cb5a83450e8e036ca1984ef0eb21d5c344886f0136039a3e7c25929365232073c0e7239110963e787d127da594c89e964e81cf036c0a396b516de039c05b9433068a1d642ff862501960d341f284250a5a0c64a1282590c72420ca8483f12da603ac3e887d527da23743359454a84b507cb0d83f12da648a2073c0e70f9e1f449e193ed2be2594a437d425192a37dc69e8e4b09fe1714175886ea867036c06e80b11c4a491c06d8b6f01ba02c471294332b3e1fbc3e980eb2db3408ca4a8f4305d636caa19cdf71a7a392c175924696df036cb5a8789068a1abc3ab84ef1c4a431c2ff943316de5b5e10a88270f66567ab6ac4eb22aa10bab69d021088a3f2ab4ed58d0a0a5a72b68d42b1b655b3e0e991f6ad9707341259314ad935af4afec5792bf95ad681280db2ad55a76a3d9016aad755ac719563fac7e393a2a8c5510a921c22b4dc57b0c5d5946ac687730a0a58662d68708ac2b14143bc47f98ff20b2aaf3c2ad118a063aaf0c57f0c5d543e3a2950eaad750ac8105531a77a55f2a44c2852d01514e27f9281058e04e2a16c7432bc149de69e92771b6d21964328d64a2270d1435795e69c4b026c04e8e248c37022c30d50ef8bfe1d521d2c4ef0eb2187c1d250058cf617ac35e42c5816e08ec16282c921de20727efc2b1118a514c35e4af995f22bf4016452d918a14b4156447da77a11f2469c3572ad523161568583056120be1429488904b030441796628197036c06e827301960d144628ea311a61dfc7ef8337013607ccb2882b104f21f8c39c90512b3e1fbc41295450bfe18543ad84ef20093f7e4698ea301b63924065877f1c9e4efca1648d381b63a8c0658345118a1d543ab85ff098e13bc10b8e491c4a234caea8e4e91a702744694af7a77a4a0210bc337013607ccacf9631042d0b0e41491128197032c161419f833e0674a9847618d921d82161c8c501b60b0c7d48e7d1c160ce4acf809b03e61fbc4128fde8587036cb0c833d118a051c8f09433066e07cc158969b050a2bdc7ac82c32c295866b0c8ebead37026cb28c33710423f7a462c8c52d41526e009949aac8b13ac213555f8b8619ba462c147118a50cc751955f1a021dfc1a881f3018258bcb0356338bfe1d62b17d3c3105204ec11f84f32d39557ea198ea303e61abc06d955f050a0d2cb178d212ca6346c3f48643277a20a411e8761032a54e2b17c0c103e60cdc04d962f20a2567c47687e90fde20a4412823f0cbe085ab17d6630fee4fb49df9454aabf58bc68e8d212ca6346c66787e9277a557ab17c1f3066e581c9e18af72cc63d6aa19c0db1c6523160a388c4a46b1ecc48c48c58d12036c91a9433118a4092a72c2851ddd2316344927685870ce439b80c103e6026cacf87e90fde0b0c41288c51ea950ce06d8e4d01b63254060868928654aa6954807aa8674bf448193c3286604ea93bd6332b3d48d675f8dcf1d76594419d861323e71fccb5151e1ac8a347a84ec09b2565410e8f691e103b247ca800c09b192936c69e1966296ff14249f4491b8b3a246a248c6d508ba13f424848d3887e190c46948b98cae16c2416c8c711710e9639f90df259a14242d283a481b75a8413380da8ff715342a9865081b7097406d45dfa0aa0bac7ad42ff813a491a06dc1471b3e036c17f877f0e020d0c1a890bd01ba5b3cb5e85df1a3633dc3fd8d1c8bbf0bfc1a880db0efe0d0c85e87010bbe5b3cb5e882d01ba03047a192c920422dfc2e280d708ae525493b4b7fa0025b2c821482d81ba3aec75e8e970ff7171421f80d72ae6115c93b45df81b60bfc3bf83511a020ae4b4480db0e0203742ef96bd0ff603040cb882d2d364132416c19720460bac2e2930e8ff70d0c85e80dd1d763af474b82eb0b8a10fc22b933a8e030d0c35c86270ea9177eb6780da85ff0dbc6cf923506d6036c1a190bd0e7e5b3c17f8d1d1a36))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c14f8d0b25fa240c9de96690942344242dc7e90fe64ef4487966911aa34442508d0a8ffb04c43d1829f25fa240c9e18297ac72598c82384a120750a560988105052a0a7c97e890327864ef43f1813b2afa02f431d96ac810b3b0427f8a31145e0cec39b91e52d4a1fa43f986910d360a5c9e193bd121e1f8c09d92812afa1d3c2f880851036164443c419b8cbe1d3a0b9cd9f204a032c46487fd02e63b447928b6f06d105ce0b9832724de232406587fd0692280413d8737040e08c442d879723b6066a42dc0cb0692088419392ef251204c415092fd121e1ed442d528984f6476c19393ed0fe62144487836127e63e4c25a8fa6a4ef56ec44b46b195862afc7bd8f9321520e6435896d4833749dcb62813123ca0414084809320ca0d84427885110aa1f8c9e5881702be4bf40cd874ea4ef4fb4428836120c949be464968496df21449f693cb0f464fcc5b752659cfa3af4922c361246f4f749f94daf8be25ab26b2c13125de353615092fc91930db40b9cd9f02e640923d1c333021a04c20b9c0cb1aca1ff46d781731da23c9419a836910a24fb49e5964f2c4e479446a92fd0e9e07ec0488f4d0d1217fc6a641739aca03740ab8daf02e609dc3cb87a30f251d2e19a874b2a3a0a8a3d1c12706b207ec3a0832504f21d74103873701961ff4118833b246e476c9228361109e214442a87e327da4f2c40b815f2d8a04c48f292fd0e9e0414084809303371a4434d85f110361e8c464861d033612d45a1419b90f21e842dc819b00d6078a922c12706b207ec3a0832504f241948edc10d23b548de06580dd1db63c34b1a83611dd6215403984450b8e1ec4a099532a3ab12d43cb51c9ad8a4ffca394dafad0a35961b7817283834754a594173819607046ab8d651b6e05cc6d78d7505c247226d7c25d2da234f20b9c0dd02e609d26a6d6d5045e0e6c1cc819082e7051c91b81c11a9a36dc0658d5702e60dacb578daf1b6a1a549a84daf8196355c19a8daea46f07046a68db70196355c19a8d6505ca36d40a3836b2d5e36beac88daf0fee4fb4098810d096a369a0e0d025019607043fe91c982e647228f9c251084547260658efd26a21a7434a90b99eaa408a832c4b51f253d5625a90109e9f12d481a41c183824092712d2470d8e4bba0e0c1c104ba55aa6c8c09b2dad07060e0968498f30a849444af783b64d1a46ec0492a7d0706812817303820dac0a380cb1da239bc66793b111ba2bdc34e869516df3d3425a8f5695ef39bc66780c129e649ba46ec0cb1da20cd41788f572b223d3cb1c88658fee13869f693cb02620a7c97e41c1828e21947518197262a0704ac084e090cb032c46e41738d1205cc93b81730d122bdc6fb8f59013621943098f5495ef032c0b984cb0d122bdc171956b1c9a05b49774af781963c447868de10136184c4324a0181963bf246ec2e31df905ce34480cb01ba05cc0ab88dd1402355c6ba8db71aca0cd417094d09403032c3fe835903f6049c8a783250cfe201400b801f2572553c9778af7262a28047a14af786b2507c12581c50b5a4ce49e693530916405a500c2c9039e4d4c9a38725139315d435f48ef86b2364246ec1732d09216e1b08f86903f0cbca6847fd8ffa3b441768f248ffb0b8c1738eda82e709740a3817285ff504415241bf804a007cab6417386d605cc6cf81f10d1206fcb448ea31e8653cc0cb82ff05c654f493242ff832e032c65f80c124d106fe065885b0e6e4ec40df819705fe32fc6908d1b066a190c40f42ff8e6e03043fe823b066a09eca5e41bf8e6e398419a827b28ce4bf20b9c36b05fe27241178d9f0af617fc065804f02e61d04192867f0d7e12d436241738196037442d93b111ba06fc0b9819711de03043fe82e3222a499419280d1004a20123fec0cb1e264efc78641738d1239847608cad05c609ec97e931512061ff4164817291bb4ec4065801f100a0c9450088dd032e5604b544a019cc20b8c8a749c98d12032c04889c91aae2bdc6db49c985fe3a8c81289c92d12024434480cb14023b4457bc33523ca1fccb614a01832e5aa24e4c0910d125a9442d48dda762032c00f880513920704270c5a32d6d0bfe06580dd0446553c0248225002a005c00981bf01a2201417f88dd0e820c9426784e1085d2376b5780cb276223744e4c19711de030485c48ef997e0b8c98a48dd9cc20b8c8a7957b06490bfe0df80dd05fe1d04192845720c90bfeb57885b01964ec417f81972172588c060833b19ee348421f88ee85ff398474b82e305fd219619d91f323c9216e75f956f20ae347cb2f904e8fab009c00c80ac8fa3134c21447cf95ee213a212c32b042504f6326950481cf16a432840cb81965a8206dd4952041032e065834d2d6a0d1439f80e70efe226413080db050a1f44ac187570d7210942ff84d7009e216c3ba89c913961934a8040dbad6a0d14073877f028e036c3ea816904f20c641448865027a1d5c26384ef2ba904f6065834d2d6a1dfc432826101b6037435786b92d7a1f3c46e80cb2d6a1dfc43286af0d72280409e864f2ce504f606596b50efe0d3444696510a0a096405b8f4301b604f4065969d05a751243fb413d9bee392c169813d1c8528061a685530a921934b3b91868f9f1abc05885df0c3e56dc32796510f9d219606596b50efe0d341a290c70eaa560c35c84c7111a) (ReplayFast.packedGroup 6 0x1f8c11e828104fe067a06cc1210c7e50cc065833301b23afc7d48367109e214441493ed0f4642b481c900323aa13ac284835d024e1d0496690df0c72108c05b823f03e20c9423185f9041903663b08121286618fc19988d90e6e4ffc06c8797043a4794098809101260264082906506ce213c42893cb09c21d3c97e85ff0d361a4414c87e302be07c42f8822f03da12ec25a90511d5a2d0c2498fd5033e4c2c98783cf23d908769f688510c35036639b8333024250cc3b082070196437c364821d2512499435891e5026202440498099020a1be413d80d906ce213c42888370fc620cc9e582cd02be07c40fb874b27e61a6c3488b73033d036613d8333157a2b047d3869527e6240c4848837106a1ebc16682cf05461c6c02e946901b11be67ab92370df11ac619993ed0fe62144487836327e63e9a10ed0df0e6e0ccc06581bf03e2087c0ff821d0d624fb43d988510df209ec18246b1a7fe1cdc19990ad02621ac41b3884f10a21f8c9e593b08df343ac79241bfa1be1b9c1ae8741024e037419281bf051d18fe090835d0ec250cc3ae80cb01ba1be47888e611db63c3439b833b0ede0d9c775884f10a22154222882927da4f2c3d892450e9e02442ff92b90f2e1bbca8986390c7e1f8c0f8822f03ce0b6a95cd2cd2ce218e4b588f0e8df304843b094330a661e5c377951301ba108c16d81b3036a079cb5545338572048409a9433259a437cb3886f9084602dc29990249edf0e5422c45338c720ccc06593ff25721a549f9890d0f6604c4299935105de0a6c7d28f93261212cc0f68f6f0b864e72299c5330d7d4ae61998ebd16e62dc47d390eb2766213c428882927da525411f91e502624ae40fa8099020a0174a5c54338ec2099c6cf441789d6138c20b8482a567065431c8240a3930cec8e446858d0a11a41475289a5123b6c9598ed0a51350cc9599288a8673e9c1728f24a48b479478850578a9e15543284b6f8cfe2dba828cf5911aa3d32090c1211b3d400619493029eab0cb41b34f0b866650ca090c1210ec203741338156824b18040cf41219eaa051c3ca8f0a8013049400481209e17051c3b08f0b068e42f406590011db659747795001868e42f419996291f0d3c2e7aa81471e153e7619693f327ba4c0a785c0cb1e163c4c82a8fab20a2415c19692449e173e74065832d06ce213c42893bd279640047888f0f2a5a245c78584a11e0540067ce832d06ce21449e59000a92b0bbc2709052a003408c9f990249f3b032c76d8fa71f524fcc9ff89031f264ef4a968f9c8d5b1ab497d4f55a002032c196836710a23bf49f687a31ea952369f687a2a8cf41949ffc7a327fe2352a2ac36710a24fb4a19c7a32b8120b6416861ca84b13844284d4989da352231fc30304f218faa08d411204d0bfe08682fea8233a8c3219020a7630a6497e53a18b861c7a3b0c7611c654c0e1778364a5670b841748f0ea5130bbc7ab4cbfa7864ef4af8957d016e32fa937c2ef2cd51fc646490a88ec31d843f848c989de23223f8c3370fe23e1a91ad2350ebd48be1779022a0a33eac1779054a08b13f48234cbf8c720962379c6f310411d863b082611b3d28c62ff95828ec338cc82280dd0ec2055a464c6250d561d4a412c3572605208627787590eae187c31295228ec3026c19b88c9068241140658761197e3c3473080c103e62094789877f06a258bc51888212a89333e0da82da8ec31d84751468d8d1a1a5c29e482b8b42156a3b0d04511921d843bf9573289241443fb86391a022234279813a8ec3409c0f99045289220ac3fb8915066e598c68d8643047a0654acf87390fd21f8c13c827b199e0d2c3b082d6a08b411471951e186120b62745c4bb1d1542763568752a0a307cca2493a0a08b4ed4800c1471f0d3b0617782e11d7a39bc727c77b2ce1389600980d49b230d549e64d21aa8a58c4ade4b6f89da1b0a518c5ff0c2a1d647794a03835a4fea464d56b204921961ab86ef0f061dd23fec0dd0c91186e1b3906489c30cec270446584a209ca231c46508c60a3a12ac32504aa186a31fc2d7032a08f214bc10502121ea214ac84b2d4505ce6cf8085828e0dbc812808502e60d2c065825d052e0a545b7816d1a410a567248de10c7e219414a8e4a8c7f1bbc485824d05b50a5e0b991e104620a5c0658e33013638940b68b6e852f18fc14b81d71462393c3fe93c32be118fe31f959f0fe6243c5b7942b11aa4fcc81a84b52c2118fe05c80bd06761cdc0658e491bc2280c4ff8e4f0ffa232431f847d0c7604c413c810502125ab43f14d219b22184c8104a31ab3e36443f48613278657c48284297852e4f0c3fe48c98ffa54c4b1f48659bc20bc472547fd8676032c3f489032b3e04c497e829f1bc10a5e14b95f1213a393a14bd001256502160a3902502e628040428ea306de0a5ca799044852f4b2419a8d0110ca595214ac6950b8a4d449a385752d7902161b780851d46408414a8d210c86195c9a74295818253cc938408582e60d2c50080dd04e2081c042833511920a5c3fe4085866a1cdc5178a31195a3aec760808509fe026404982950c7f0cd439b87e90fe64ef423e890f2afa09e43a7874d0c7e18ec3f1860b0d2248ba8edc19505b52dbe0658de128563c3242dc2f120450a5e3f487f32786243c46a82971a42216c68d48c98676348468d885b0262)) (q (ReplayFast.packedGroup 6 0x4f0c41b87e3026e08cc16546bf83720b6a340c5830d7d19a60fa86810ab5186e2bf81928bf32dec9384295a68a0a6c94b4221aa9e06442bf875482e7005471240db802a004c06940d98af25af2042c5f901b2072414a808501ba036c11082250c3603640e480cb06a205ccac18755098e13b42c1870b0ee9036e06e866901b6055a379c2ed05e23e9a358d30f039a47fa340c8f100520342334c0d90392021406e814711de09d22fcc08501ba03640e485f90c3752ec13a45f9828e0a5419f808506a203640e480cb0e8205cc2fc863f01b6089410d81912b061d5400b84cf0d460a3c19240db852a03640e4817304ba051c11480dd0c3655cca79845701b602d40eb91ca8c3753cc30d463f8c4e1aac3aa461b81ba55cc22b80db24d917e6114808504ba0374377890b294a560cab994f308ae036c5dd822524da02d40e592668b6f583c10643a5824e1d049fc83a48a670d441a096bd0aea15cc3aa446385e24b9a193c683051d0c0e0cb82eb2a5e4ca2153c6b5056102160429026845701cc0f2408581963bf414a822b0452021406e84570b6d021604280d905da3e1a115c22b06520d9c428902527964ffc9f990b884573e1c042c29504ba0a540a383270452021411582a71d4610fc06c8643277e347419990ad0b8a4dac3f742a78a6633da115c295067e051c19380850452352418180d908c608ac0eb81d103ba0a9a2dbc0db268914ce9df8e96864f0c9c0b94085852a02141148fff066642b43f493c304ba14cc75d4085864e0212299d663028e346a042c0851b650a9e06c8d49060601cc1998f0b08c61fa43f787ed10521ec441a82a71d150c0e78585b70fd21fbc9e187d301d610fc74b966319ed0a9e321823d04820c0c07182a70a6619a2115cd49217a036411585b7247108ae111822b25061d540ed8733251916de785809d0fd23a5c6d88cf688c73c2c08687e91d5a36c468542959402118c19380dd04ee0c9c71980d9019605b40b983410b6a216c977429384f211f2104c33104120a74149829488c70c9c06e82771c660c9c06c80cb02da05cc1a08d490b6a118c97782e31e9a0434943446381b205b406583410b6a0374138809b08c516d626595710ea9118e1a0834b0e7e443492093f90162177c23145338d1243ba231c3410de620840dd82da87670d046a4432783920362167c2e11e850a962d5868084ff07cc198881c84530d1c85e40d981b2367a113c27b06c220e41664125868e1a8c3ab40d98ec2096c6cf943301ba03640ab41219a9a04c206cc0cb1dfa048406c9433024a1d841a38797044e2364193822104520d9c42893ed27960a943d1827f2cf60484a89832702624bf408282a125b24bb42118761068e4a6c1d982c925c6414425991b484ff1ca40f742298f2e519c7d44227860e0c24b3f412581b20c1c09085090eee18e43b08347064e50cc3ae80cb01ba08840928edb1e223c343b783671dd6215422287b10cda4ae42d988d903dd049606c876104420d1c19394330a660494113836710a24fb49e582a5215a359480142279f523e948e48f7a824b50cc06e853301b21d8411482270242142418387750d921ddc1a3832704fe118c1b3884f10a220dc9f693cb0f460b3c092903905fe0fe4106412581964a2437c91e502624bf49f9874f04f60b340498099020a1a6c348904d16e62dc409245338ec203641a3853288c714243ba8777041a15041fc82ff09761164215886d002a004cab6442d85c249da17fc4eb085e3dbc21642cf9d7e4fcc75e42a585c213847ac421f8afe18b210ec33304390366a1980dd01b2055a10ec2ff0f4507d6013802101a106fe32085b50cd903660658efd024203643b0943301960ccc13f81bf03ea08749448afb2d2e0d84428885327da1ebc8568f0b054a0d74284842309da1d04093871d0d121d6c10f8621064a118c271808d07f90a9636a84a11ff50876199877b1a9251520fac761024250cc06c827f037e0ccc06590bd25f61dec34483672512213c428885310524fb441987af0f46087475690351e9a09ec1528105021207d2162d557023d07d621180b72d1a0d745a18b3f206e1a2409387410e3a1b2436782c52a2607c40fa8639064a090433f819f0aba1b0a10ec27f0ec2048406c81bf0196049c284874109de4fa497d88d906ba4fe406e8423004a0c94b33821b258e246c0f741bf866603740df8a331d820da442893ed0f46589410e8eac837f393c199835d0e82049c9fc80dd0b6e51e4856964d1e162bf417784ed06c2213c42988290f5e06fc167875b0c42189ca8042cf8d120b3a0dfc423016e06fa2dbc423016e393c1998509024e1d0497d84ef0d124fa41b3821d109e2144429882927da1ebc3d1903705de0b3c0df4025900a007e012801f01a90b3e364871c84ff50cc7c3421d88464bec31590bd06ba1d0409393f90d6e087416d81b303ce07f210ec76729ee54020dfd51325660b6a06cd43301ba055ca1981210eba032c06e863f01b23c4452d8a5f1cc23b6c7688f0d06761dbc1b38eeb10a2215422293ed27961ec492281310e9e4bf404980990c1618040df87970e56544c31c866d0b6e12d478181070d1e067c44893b3017e1e9a0dfc33b01963b6c7688e6106ce21449e5874f0c02182c42a87b1109e20a4222873714be296c96686390cda170c78781bf03e2) (q (ReplayFast.packedGroup 6 0xe8c3a1874110e200148429071212241ec15e87050ac61c3c0d4400590e2001417b48718e861d0487b910121ea43cca97870d0e0a121438783af29b65282002c2bd000a2294a779174800b1d0c3a08811102652c416e800500f6121401b870d22cd0bde3a18741223e446489491170e0a158c01b870f11f100ce1d181ed063a0c5c16a81c90e82161c17b911f20e2446489483c900661ee416e9463117a0ebca718485224e1c9c3834033879201ec01990d085ef0e8c0f681c905ee16948d29091220245fc1e494ef10260b74378c07b0066439a17bc587074607b418e831705aa07243a085b105ee0af483590f721ea0f24378870729ba3cda378d0f5079214fc2c387430e7e121437883af10d621c4a1088bd29c643fc35e848108de43cc2b1885e85ef161c0f681c90f7e204c43882f7090a3d1487a83b721ad3d160e483af05f20f2487b83b721b90be60e4906b076e41a217bc1c90b0e1efc32c88b51022112c29f81ed0e8a1cfc3a087070e1e54dc17c823104b618bc17b8f45210a42348448f398abe19742e642f78b0e072417b908529c2422217bc53f0b0e23fc79c82f685f31d0438381c90b0e1efc32c88b510260b74408844b296207b417c8f369e8b07241e482f72a460a448c54f39852200bc0c94f37a0d643dc1e494e322061c8c87f42f98e821c1c25d87410e0e1c3c39f955f1e8a42348d083c9000a0be479b93111e713d163a087071e8a557479c4f458c863d12aafc7410e0e3994aaec72b23520f2484b5557a30a550e8b683c3212d54fe848917f0786459a867d07122320f0c88b48afa22a43c489b88af22913d4e3a187410b3e1cb43824ecfa1ce24148e048e7aa5e239c876911921a2449c160848b053e3b3a473c715057e3d4c87f90cf21ea158414f867311ce51b27a9c71529de20444498f53091645f448290d69ea70afc39f83b71ea63b3c371869121c954f68a78715238d54de3959184aa671cac8d455318e8a1d0c0b1837b0b0a156aa97c58d0b1e4462a91d17522b60f0c842551d8ac615848b25519821a30caa88c43b0c2218caa84d50918c2186462055098c2a184c62254a18ac60f04a5055058b1e1742836c58f20d953f6321883aa97b111ca5dc0c1294952e627c92c2a96b0ce43098632a9671d04afd54a589f2569aa4ec4f90c652dee1a98b7aa9370d142749542a92b215ca41c8810a2515be1748360807f00fc2b78178a7bf0d0c9ef96670ca951a615c946ca8cf5aa40e881cb23d526d64da89b705c226caa2ac2232bdd51062cd9482a867010c0bc53eb865e596a988c4fb2b1243aa974c4eb085d4b7e8cd82d4a40313e428a925d250147d68fa8c35086a31028fac443087a3efa8f4d2df23d248040e591f4a5bf4ba40eb81d125bd4ba697481cd262142f627b90bca69b11042238c2ea65702d49ca829d26894c169a6930503964caa973c45d021a4b9a9eec3410ea94f4e1a1817b2aed4f06287941725f94ece2e282eb0e414ec619791391e22227445393cb0f6a545c3898364a6d70cbc309949d27b11fc635790f88cd719ac3d888a08e971dec3a590df0c3e1fc2997c85b10ad0ece3c483b2a61f0d6c3b9530b85de4192984c5a1296d1dbe19482ef0edd4bc630f955ca5db189435b875aa5cf235434e9536a5c70ccc09852dd8f6a0da295cc3592c19422e0ed908aa0870cb4821463f868e18fa959c20329694a6e01a80b4a51b175ca205287913a4472941c3390e9949de19b8132a4cf13dc27c8c80a4cb0c1c16c5043866e410a922c16525e140d62bb9034a48313dc27c84f51a3148e61ef84bca46f120415851ed818256828f3c4f709f22eba882c4f9220911fe23f8b9c803b007400980aa8feb1fd428a51e38b5e156a5b8cb71073d475619692c2a3970cdc09850f9868a1d6a877d2a5123142f687c8514a17313dc89c93c11135427627b8762a10f13dc96150658a2e414695a8368a0870cec708482f824e20ba81ac04710d9400e04896929fff15fc31a4bef80aa421a234c46917dd3fee3ee811e9fbf296c1b44fd58f360e742c082b29f4f15d42bc82ae9ef715dc4364f6f8da61b747d04f579f0202746164b7180922dc2792c3452b6e1d6a788c4f722093c367818fde9e1713bc2134f03850e0c74144932e9dd70cb41b24ec182c605940f74e9797364a145d14e8b82fe012a712c2851bf70d5c16a4bef850e040a23fcbe328f62fba068c0150026034223dc47f08f536c61a195749a9b22142394d219efe4a147074c6da7da4a1255ec57b0d7915f62be839c94b7296c55e8c7d05d231b268ec3070559342e08c8cf68feb1fd409c4cf789f2086409c4b7baa021de25b9c0a517451ac63a0828529f9073e3588b7b16e6073c0ed904296f71ac40ee81d320852dce8f181d525b11ac65b986b10396075c8214b73a5ce4b740e891e696e30d0c023957696874fe4b008324967f4f741b44afb8a9614fc35e4ac1a1860cbc9f54abd85e60b9c6694a5fa7a604ea52dcc6f19c20bac6634a33990e0ba464c4a3185e637ea500c443087a3a12484c2b10cf623be462961e90b7220428b485989ea123241cc5570a9a1c2241ac7a32a2251ea402c4372abd1fbe94293ef27b11dbe42c952c8ec3155c2a286c2874b0d741d2474b89da4272385c0a50c2a348237cc1f30479013e2678a31009d087634c821c826f) (ReplayFast.packedGroup 6 0x1ad46dd45399ada41eca9885a7211a13541be8163099a1d1426f83230b0a0a9484883bd092611bc3cd83ff000a237414891ab040e0f748428f330a7214ec43890810cc2120484787110d422394463861d1e3521c67998d6d20f654c42d3908d09aa0df40b184cd0e8a137c1918585054a42444599071077a161c00283dd210a1d0476788c30fb221c432c88b71d9a00343df85cd0da62752799c1631ada41ec2c288b320e254c42d3908d09aa0df4266874509be0c8c152909107ba42140ae83bd092611bca988587000a23741488481211e1c4433986a111c24f442f68f1b89ba4222767d5310b4e42343cd83ff000a46ac10383dd210a106c84488712a0535b63e383cf02c635b445990710e861d141be855b0b4e423426a84cd09be0c8c1529091000a0c5c18e906b05be0b244388d671d9b074c83b4d6d8f8e0f3c1de8d618b0615fc29f856306e60c5c18e94512a920134033906b20e2422484790670b1e1bc484685ed0472205484882d5006520560ae8673059214f440a81aa8f8f0f743e3908487bb058c2bc83dc8f8f0ef41dad13f000a1d0c18b873f0e820c7487b8911223e0b540e882bd1ada00cc8d28599076a1f1c38787130da2468c6b1858309421af23e3c1d10e7e00146b58d690f8e12d41488d612a9e1a748d140338e861d040194911a83e56fc8cd48e780a214ba45cc03729fd22ce3a2874306fa478a002c1e7000922be3a1874110bf16b4381483f8b56125c381482b8ac60f3c42f46818abe15848d79191083645f22e9d4092a09112e7668f1b1daa0b947b843dd8e8a1d0c1be882a81df011411180ef29250eb63a284df06461354266916722a60df415242f58e2a532c03f417daa621c340be911922f2014c2af865d22f616948bf88df077a124c24090d7101645f20bed5310b0a0dec3a284df064613542668163054a169c0be91bd0cba000a0bed5310b4e05f48d691250abe014c46f83bd09261204871880b237505f61c1865d0cc224148c683dd09261204870880b235d012639f87410e1e41ca005c7410ff500160e48317063a0b540f6800520ee445489f80530b1e002c8a482f5009244cc1d685630e861d04a4785d10e1e1c34488817d22850eb645e82dd0a5d012683b81ed227e0bd4029874509be0c8c26a84cd02c60dec2c282a5226e5374a9885a5228a13540b1837b099a1d1426f83230b0a0a9489b804920ee07b489f82f50b1e07243a1873f075a451c225817b044a1a048a1870f29c10eb62c78561075a173c89d865d2ba6450a225d18b061e1cfc18e87270902242217ac3cf079244cc89b85ab2a61002e0029077222a014c87881ed227e0724187831d299a204c16e800b05ea0ef41e7913323160be691b849285eb535c869400b83da001489f9115039243c4a668659116a2034a10858f20ee08941119143213e002c89982f5077a0f24249913709021bc48a391450e223ce217ac55f222a43c4a668659116a1b242c788af0b9e1bc40bec65d2289002e018855f2b8500262039464800b07b40e487450e86058c00286c905f2174c88f90f700a60afc2cc807f1022204ca5882dd0016456c01b807b077a548c1be82f505220ed4225817d0012156a225d5950326468c29f88b3090a52da1dac01321ba0ed41db42f580fe204422582bf0e7e1d043e382f50e1e0d7c3c791a8801707240f6911f00fe204c16e881129620afc36487430e7e1614a98800923160a443e3870f0e26468c24086bc801307b488f805303921d04111825b04d242ac018800b00ea0ef406f90c51172035c0328135289e121400445d3800a0be418e831705aa1c542e9870d107e43b489182c10abe19744738f5d077a0f3c88b84b5092520fe38687150b160be40e4805300fe204c32c82dd116a3ce43e38291107e14bc8af483f8e1a07248c5822304d242bc00583bd07a220fc8c64905a236445c88c841b2245174e00282f9063a0c5c16a81c90ba5239e38a88e711f3014c46f48e7a1da0b047ae84bb1e65174e38a858b0e1a174c89190ed224a157c47c85d1116a518c45688e691f30f24473c6f12231174e38687150b16014c03e8659116a174c87e90fb29c20f2437890f48e1b1d1439f870c8ba7014c03e8659116a204c16e87150b161f1c14885d311be01ec00594e10aba00bc0c98225044642ba2e9c7150f8e0a44029807d10260b7429783bd0792174c378916109261204871890523751bc63a2874120fd174e36484d509b612648a9849308de120447342f983da4214838906b0b1e1c5437885d310e242342d3907d09160be22e9c1c9299a196445a805d0e2a163c2e985cd077a158c2b0907b211e120424948718e8a1cfc32e90890e1b0894af046f18392533432c88b50b1e1d143a1874102c654c483d85632942173483e837d0ab615fc844865d0ca24232002c1ed063a0c5c16a81c90e861d0400286f100664242378c7430e821bc489480338b5600ca378c05305ee16ac8d2910129de204c16e852f22ce1bc41de849309023b3a297c3cf0a5d0bde029837d0e8a1d0c3a081632a62156c2ae858305ee1c34019910123821c5c830470d8e861d0438642f78e861d0417b870d8066469217bc7430e820f3c8b38033892e1c32002c1ed063a0c5c16a81c90e861d040199531000a54fc86795230e1a54bc24282f903530f241e79152800b)))) (q (q (ReplayFast.packedGroup 6 0x137400282d70802198c6c942d78b1a03c42b4805f0082012426e837502fa00143a287430e7e1d040b1947d05ae429c32e84070012463c6cb89c1137a366442e94210c02156c45b93d10b4a5284365919285af15a42c685cf116e5084a7f8009214d03c602484dd0e8a1cfc078821f231903c602f804909ba1e3c3ec85bd01e2201c16b919c900f1d1439f821e81e300142018d8d08e203c48d145bd809213743c787d900be00142de84031b1a11c438691ae8b7b017c024878f0fb216cc1d3817d000a16f423883f11af91f663a1873f0b061af438787310e6646a496291b9000a0f8485b478f8092137426684db0906160c3c7479b9b321b446c7478f8e8a1cfc3a0862d23721cc41b7878e8b9b1634331948e8b7b00148d783e1216514e63a2873f0c59106e6cb89c11b1a156c34985d51b290ebe39f8d7d1b0e1a4c6c287352331002601e800885af15e40028191a8fa42ba078d147000a27043a28743062e0c740b185790ab6168c2cf82d7224e470415f8d5c80bf017c02490d9075e13740be8005099a136c2418583032203c486e43af800a100420190e107c2426a0c8c7330e8235e46ca8d99093a363ca6486d121cd03c63a2873f0b1a03c484d92b10cc618b487040f1800a51f202fc04909ba436402f87430e7e03c435e873121d103c602490d9074e05f400287450e860c3c39f831d02c6439415885cd0322006c022855b20d20fc484d95eb0b3a438a02fc005061e133439f831d09b615fc2c188c521c2439424184011b1a365c34e8d528093017c29c817d00920ebc84b914f0b1a538c45a946301e10ebe024841b2d7d03c6078916c8093017c02485250b7a1c3c3959167075e2fbc84845bd8e7e1d043c643afa2920774848405f8092106c8d295330092106c8d2915b0a721d0c18b8741063a16f429f857f0e061c148ce848521ee0b54842805f0b7e468202fc03700be15b40be8593075e21ac43994210f82519403b83ff080e037485585d1844602c22dec0490836469429c913f22b61a2400287450e860c3c266831d09b6058c158848321ba064414f8471003635542ad90850b5a074488f45398092106c29c913f234646942de85d1223e074484245d18e7e160c3a187d88b7b14e420d91a30e7e160c02491a50e4e16f48ce800522b6137c266947d215610bc2038d951b2e1c6440392fc8b7b1d0483c91a88a731d0429c85630abe16f229cc539116e22d445e942128c60b742e89165211e03c62c680f08ba301240be883f0ba2435483d805529ad17462c1817d0e861cfc2e886bd08de0e44415804120d117463988727238d14e62c6817d0e861cfc3cd8583107e174438785390d7a11bc8b690e900820e4443387c1212e0154297483f8b061634024817d0e861cfc41691492266434c39380410d7a11bc1c8885d28c620fc45790f1090a017c1d7483fa22a075483b482d83ba074c83885830e861cfc84887d98e4e1af425088ae8f3705f48a3879b03ba423a3cdc5d10e1e14e48e145cd9b0e35f434e8d508093173402445bf8e8a1d0407345978ac6157c2df40498092106c8d491bf22da1c348dc8741280205f4002859728fa42dc20388cf0fb221722cbc005005e00f40c78223216d01263cd85cd0092197438691b88093106c3cd85cd000a165c02496bf1b75165e387879b0b9a165c0be916d0ac6172c45a87d9a8c622b488147c7a2860774844479b883646a42e6c7410e7e1732350c7310a71012636480492a791a0618e82b08c3b1c348ce45cd8a4a16161b787928a731cfc3a0907288370fbc20d407f83a201fa20dc0fb0a72149c22d42f99fa6190c7e641a98baa156a0bec3bd03520be43cd817d0b0a106caa145858b0a0f1c1e191568b0b42041df907a82fb0ef417c879b02fa06a483e9153079a45c42b0d1850837149420d4539800a137c266870d28aa10ba17cc1a902fa0ef417c849309ba149caab841b8e7e1d0420d44dd800a137c266842907c2109a20dc7350f190be60d483bd000a17a40d48005099a136c17c88dd295d0be6187831d054d06a60d4817d077a0014187831d2a460be446e41a982fa0ef400281a911ba124c20d81a9835241f41e0907a82fb14e43e38d6d077a0f442b084dd02fa07740ea8585287e445a2c2c1630b0a22cc88a44dd875a124c00288dd08370c3c18e9236875b1c3c3a18741075a20fc8b343ad8e2a44ca0bec37d074e00143a284df064613542668163075a46ac2c288dd2a621e6c249820711660a9414885870b4e0ffc237868102fa46f424091bb0ce61a844708659299a43f20bed5310b0e058c2c288b3074e001420d85cd1e7213740be914288371e6c1ff80052356081c45b88b50fb2196420d85ed0cba187220dc005083613748c6441b89aa0df40b184cd0e8a137c1918585054a106c00194cd21f51a0648291250bda19744168f38875b00141d6916510e2445ca0f806723360ae496d8485092e45848b385890d0219cc45d48718b1e014c37891610d0222d432c87bf057200cc87982c922cd1a0679c85bf8e1a457a1d6c37d074e00143a284df0646135418b84cd063a058c2c188b3054a0eb416b9133222e0afc6b4873122d915866b683a7077a1d042af856122ae16f6a8e915f20f245b22b0c49309021a0229ccd6d07ba0ef4002908520f6237424985390b8215842de85bf211e) (q (ReplayFast.packedGroup 6 0x519442e86590af200143a2874302c6551c00d855b0b3e168c8bf911900fe44da024c0490016039a024c00b20fa002421984dd0092201c84441d3801210cc16b41a9900e457a078c80723390126024837d001205f400287450e86058c842908d20f6169c2ad8583211e03c40d494f9116e50848db9068835342142c7907101f3019c9d540f18e2e41da024c00902fa001432f908520f61624024906325625174430888301e2419c766907104964292078c65f01e10126004907b080218e421984dd02fa0014190831728fa03bc29f858320ce423c7dc8049286e019c83882592b9d012624b84a721221c447f7400980160024024908501cf0f7483e40498012012400580e722ea002c2b040e7801201241ee83e307690026005800901ce454c378916081cf0024073800b20fa1d143a0907f2119039e0048049001603e48bd803701ce157c005817d0e8a1d042df91192a5e014c89b88df22fe1694407865283230754029906c81f3002402480e70abe1bc41f185b302fa001418b831d228a077407c891105aa43f48928d5b05820bda07cc5af0b56449447c91bc801301240d4858901ce19740be80050322074ca1083e3001207746c1400981ce157c0be9133006e002446780f9213d074e2c4865d0abe05f445b85cf25ea077488a83e3287d0646073855f02fa41dc0c888b70b9e172c38b8715105a423a0c8d07b01ce157c0be800528420024831819128f906a6073800b22a641f401b85890cba157c0be913703ba523c45b94210012233c85180f987fe03e42e8419187c63582073c00b01ce1c348bc40e787ba18743a2874120fe05f40028317063a1c342cb915f235a0dcc07383e3032246bc0d48003092e4b7c01941a98e8236244dc85891a6e19cc45a93d10c76360a0c8c70d0d4246e2073c70d0f8d017e47390fa8093137402488072319012602f9157001645c41ee91890ac605f40739191009206448c781a920dd064689d800b22e20f748c480e72322012402f91570ac605f43a287410b4e06443298223049a429c88d85d3001106a645b94210012087a073c00b22e20f748c4837d22ae1d1426f87430646135426681630b0622cc152855b0b0e169c8c7865d2326446c2b1913b03a60bd4840405fa2ae002c8b883dd2312158c26e817d000a1cfc0b180e7214e0e448c684070012508445b805f2322160c0d488b31b2e34d488d861325ea420202fd1570ac60024a1088b7080e0dcc024913b20de463c2d383a70322017a1d3c73f0322365a1c8c7450e7e3ffa073c00b22e20f748c48005008a063c2c19191009214fc1f0918d22ae158c1b984dd02fa1cfc0d4805f1b0e12ec6df405f8e861d048cc805f2326125c395870280bf34dc339858b116a017c69a89a90c0e4f4202fc6090c3226f49e840498e2e44ea005c0490016039c02f81a92311087e11190a6835344ec0c8c1dd2101017e02484dd0af214e42bc80e700be012426e817d000a1d143a18163231a06448c785930bda06a42ad859f0b46464c88d821f28aa429a10fc15d0ad20dd43a0840700122174a3193d1288219cc36686d723221ccc80641a981ce01248c6805f0af21374002947d214e101c57741918e8a16743a0865081cf1d143a081912bba064402f821f0802002c02484dd0e8a1d0440380e7233a448c0ea908883230644024805f09ba06a48d08579100e46b42b4817d000a51f4858803d0012219c3e095cb211906a602f81910092137440391ad08020e9c0be85b30cc60fc47df41918092137402f83a7032205f40d48807233a19841f88fcc85af1374403421f809213741d3817d07e23ee20c8c7450e86058c2bc821f0ab62bbc2008403000a1d1439f862d0321087e2bc817d000a1d143a1873f0b4618b40d4912327ee21aca10947d215e00f4201838d1f7251942ea846f0ada1af48d741a98802197c7f6405f809213743a2873f00be456c2bc81a90c5a457a0d4c05f22b601248ab87450e8206a432f95dd22c106a602f915b0af201248ab84dd000a0b5c7f640f1880a0384224405f801644cc0ee907a8017012402f84dd0e8a1cfc005821f22bd002e024805f22ae13740be80050e7e002c6c38d790c32101469982232141002e0058049074e0fc2005c05f009213740be80050e8a1d0c39f81630af235ec00591670b3e156c4e889c10c22273a005c5790092017c8ab80050e8a1d0c0b180f10352197c8b0859d0016156a078c0050092017c2bc915709ba03c416bc40528fa42820d4c9cf035236ea078c70f0e7e1d043cd84a30f1a45b202fc04909ba0dd40be80050e8a1d0c39f874102c6017c02080f10ad20b5c2bc8391080235e46cb89c1137a3664a32855b10ba161c2ea859d0b3e36546c9865f0c0246f436593d087230b5c2bc80f10ad2017c020804909ba05f40028163075e106c237839110ce1f04a93908088371d0c39f87330d790ebe3a28743099a1cfc26d848323220ebc238841b1b5618446d442d781e2017c020804909ba05f400284cd0e7e136c16b8583090616f42c685cd232211c46d58d8d0c22527a2e6d4ff281217322ded189234610042388d8c85af03c42b4805f0082012426e837502fa00143a287430e7e1d040b182d7231210046cb89c1137a3664a328d930c02156c42e865f0b0e19648d093d128fe169488f91a50db251b216bc0f10092) (ReplayFast.packedGroup 6 0x4fb49e581a9074e5b048f292fd218200e4048856d0bfe10ac07c8af110ce1eac01d80b5075e29340bd83ad13e50ebe34a83ae87c30dec1c883e126ca0df49aa80f3077a15342a2920b07920f749ae43e181e60df41bd840307c24d5c1e8920887c30df41bd840307c24d6a201c0f306f60f1c90980f3078a0f1c1bd920d07c303cc1de854d0a8a0f7639a85e084470e440798223077a15342a2837d06f60f749059229242a0f041f043dd877a15342a2837d08060efc1e5921d07ba485a201c3bd0a9a15141be837b242648241e283dd2419088e1c880f3077a15342a2837d06f6100c111889d0a2e0f341e383d126b60f749ab422381e60cec1bd93ed2796088c8f290c1012217fc21589c100e6252c0a2814f131a1b045554403872203cc19d837b139601cc4ae814f15860d9c42893ed2796479486085ff044602442158afc844703cc1de854d0a8a0df41bd8223074e4d949aa83c907c3487c1eec7350bcd0ed61a19506875f12d458143ada5fa1a243a385530a8a0dec103862f250a225458096d5168d0e560af816110390e4607d80f3077a11620bec9692b5e2832079c0f3163e05f4191c5270a521464290919523324fa2079c17d15ba0c8c1ca839101e60dec44e93ed279606a48f292fd2182024434485ff2daa2c421cac0f3072a22741d3d3ed2796479420390c0872b05f41918adc872305f428b80f315ba22740d483a685af027420540f381e612ec56e41d3a7da05d644e851681e705f40ba837b01e64d943a3836f0f2d03ce0be81d315ba0e44079844d15de0b5c592439182fa074c56e91e527da2274191c51509ea12a458b40f381e6254a16bc33b2a2251cc30884c10a6d03ce048817d02ea074c0798323013a0b5a191c17d0e8e154c2a285ff218218b43c6890d083e1d04440851509e613e49f4812713250b5e0be81d305ae0c8c2758b2b0a2e0cec44e93cb23662c42191c17d02ea074c16b8add0e8e12cc27842d786fe0dec2178b0305ae0bd642d890c85af0cec1bd838125fa46cc344848315e103ce07d837b02fa074c56e83ef0a2e484c9b4889d27da4f2c8f292fd218203cc38b933481e7008c1bd802912d2037c9398b8501e619749b641d382fa2c7c0bac37b02ea14a49b2417d95ba074c25b833b05ae12ec191843302fa2dd4a1d82f48647088c16b82f5096612dc5a242f585ae12a43a385450aae11bc35e82f5096e2dd217ac8f5113a0dec349936f22ca458c294832285af0b5c111889d09520bda16bc2d7113a23d41ca82f7094e0bd216bc43306f64fb49e591e5218202442ff842b074e0cec8d984bb1605074e56e81d308660e4416b817d072a22749e590c106f64fb48f280910bfe10ac1d3c4b315e10e5617b849d16210b5e21984ad05ae2bc20becb4515fa13ac0be439183a62b740d4889d11ea12ec17ac46f0e8e15142ab86bd165612dc219833b06f646cc48687b323ca024417a817d28c2133425483238d264ffc219837d0046006c1bd82f714c22d541f885b30e321b2436886d505662e04549923f06ae496a17bc2a50a250bd60158023003600a457c911d09522bd216bc4e702f90a9627a8b1684470cec9f693cb2c96479210fcaef08762c920e9c403080257fa0d4d3ed27965b0423892fc83231d0428093e882eb149428e817482fb0dfc1bd95b9085217fc04895fe82eb0dec8b4916d0a364fa207cc471072503c629f85490c6103be02880352ba1039e04080df0fbd039635d94ec81c7026c5d9405f80be31ec2e18c7c80f310d42208fec80bf171c2e48d228093140422c400b801636d482685c71fb9002e0058db30b863602005c5c50b923f6a004c43d200d001602484bb00120124005800511ba137c191830f09aa133439f805f072a3c3202fc00902ea0126187800909261204002868111b9002e00484a90942124a004c00b0012019c2d792ab287d002602f800b07ba0124004817d01ce456c88f80370ad21004029946510ce1f04071807903a244fa071c00b07ba0124004843309ba038c07290c501de42aa073c05f0092002421984dd02fa00143a287410cc6157c07391170b1e075402992f5032222d411886590f7e03c420290a128fa03bc29f90bf0e76196c8b040f18572002c004843309ba05f400287411af2366401983ad22ce365436e84a71b1d039e004805f0cc601240be88b9284222dc97a80e703ba4452073c05f0012198c200843309ba00146c9405f80160f741be8049001210cc26e817d0e8a1d0c0b1805f03a6457c8ce8037080642bc07391ad0b4e156c2c191af01e2448c0ea805301de432407180790f7650848db90e081e3074c00580e7235a001407c40e783a6457c004800b01ce448c0338005283e16bc852805f080642bc0228223031650dc24b954a81cf074c004805f22be100c857800b07ba46740248037086613740be81d52ac203bc864405f801210cc26e81a900160f74004843309ba03c402480370012516443387c103a6039c02f804881cf0124004843309ba077440391428017002421984dd0016039c403917881cf002c8a980e722ea0024219804907e213740be8005080235e40ee913681cf01240059153006e00240be80050af2074c8bc85690802519443088c701ce081c10f917b28d61cd48c2421f8cbe540a073c00b22a600240e991790802012401b817d0ad2))) (q (ReplayFast.packedGroup 6 0x2c7c1d68ac913da185455543ad87561b644cd861512f90eae36c898c839f006c1bf837b005204b6217812d084d03d619181cf0aa61514318837f06f60eac58f852701ea1eaa1d5c7fb0646073c2b485530a8a18c40aa850d02ae0c7e1bf837b01f603d20aac14f02a9073e2a985450f3618c20aac40b02aa0c8c3fd86390aa615141d681cf233e0eac31841cf8c721fec191840b06a2154c2a6854500362c7c28c847b09461dd4263887f110619543d595cd177609840c781cf063d128e3fd840b0c720c8c0aa83ad163e14641a087410aa6153400d876d09464fa43ab831b0ec221c4af344a38ff60c8c0aa840b0c720eb423d8b1f0aa615342a284ef0c6221c419186390a8a008c00d818f275647a418f447b8ff6102c31c832302aa0eb42ff83410eb22c7c2ef837b0a2e22749f6847b13e6115c28d447bab3e4a144a543ad8bbe15142ab841f163e146435e84f10a2e16fc44e93ed075a154c2a2862f274a1a4c3358b88883f1d0428085210aa61514317837f06f64fa421781750001102e3fd877f08f61fec19181550f0a1dfc3c185450aae1af42a9862f163e1d9c31c814f0a2e22749f6840b075b0eb407985d08817000c28b85bf11421ec433287150e224d220aac7fb06461d042a9854506fe0dec20581550f0a1dfc317841f0296128c9f4800102ea03ec21344a389d62c7c0798a13160e268427c880e88f703cc5c4441f8646154c2a2862f163e18e42ef88b302ea19ac5924175883e2e245098615160d055620583230ff61d0431c85530a9a05d423d84ed2b06013c2ff8155163e21c418fc66b139d05563fd874108f613b4ac18553063e05541d5c5270f5505d620583230ff6154c2a6854506fa0dec31788ad0bbe22cc0ba8b1f09ca12bc25684a30322178429383aa91670dfc1bd92e8915b0c8c2a985450c5e22b427284eb02ea2c7a456c8ad02aa2c7a456c32306fe0dec07d964510fd102e19187fb0aa6151426384d70ed2140458f84b3081618bc0a7888386fe0dec2ef842f10fd102e2a9854506fe0dec0a795830bbe102caef487f8aa61514318958302e921c6130865490cb07441db43238646154c2a6825f0ca92186048941486470c8c3fd85530a9a195412e95f890b713a40c8483f8efe08a2335c66b0a2d20b6acc959689070d14aa0447b86fe0dec1c0847b0905203ead49284900f055c22b84ef0ad11c2e19b870a8feb03cc5cb47d989ee13e44d347cb8a0614423d5c5530a8a0dfc1bd85df085210ac3cdc4ef0c5d140e2818965087a2c0222ac45512c9140e21d85028f1f0cbc965473b85c20ca4b24468186fe0dec2198427043d1876592844712a51826ad487a28a3303cc340861d028a12ec25a84ab0a1a0dec3c78609167a2b7c5b28af508821dec1c285188c1312ec30e81450d02053c39d861d028a264c27a8681095612d425d861d028a03cc0a7878f0882144444d93c328f61e6c3048a8c8f371104288889d27da14343cd91d514f91e6e1ab86ef0a4a0b64184879b2d0e1ccc22886068f371e8c536478f96b62d1c571899b160213d421a8511113622749e193ed28f61e8c54b852514c91cee571898b15b22a9c386c43b0db30cb4a5c46818c3a051425d8681164a110456e4681896a12ac2d38511113a4fb43408b3d0f462964079853716c91a860798a388d03169c288889b278622749f6899328f61a04304c511113a4fb425a8b110f461822340c4b5151a1e8c52180f30a6e2a7232dd603259919468fa843b2699187625d850d08b218742b48423016e194427a865b028e1a0410f84ef0b2d1a06288889d27da181c4a38aa7065a03cc47690ad15ce27bc3168ad88c0f0df41bd8607243e0f04331c3c92415196e39a872d21bd19462558b168c5b1dec114461d89562c5c30e85a7096a1d044c98b251566254c58884470a22226c44e93c327da51ecb1c87a32b3e2a1c5138a4f13f2219426b929e8c3b12ac58b899319ee1b0408c8329150e18262928a4e8c0f0df41bd9355074e4dc22f3c87f1141175695a83648ba725bc2e8d59f1425173e636889c8b9b14141be83810f95172e17483688ad3049c2b445bf81e62e3a2deca4d250a27822d7c5051071169e27c89928b2f03cc598459381e626822c7c0c11325162e4eb89b112f624a49df89ce8ad31d045bf45618f464e8c23b4255851e09522afc8fd0e4114e619e94ec8a6f13bc8894525850a5a0a241c4ed090514763ca80848a374d94203924e88030a14b4c417581e62c1c2a9854500360dec01480b30c6a284c0529285249249549f6840102e91466228936483a7074c9424503888e252a278c0f3169d137e44e93cb11a91376176836889830d5cb4f44a7887a1452251cad915c6154c2a2837f07022b9c3168611000246e4271440389d21cfc1bf8381024e100a22ac99b018228d2224c9a7018228fa20fc41f16021864504441f8c22184c4f9441b81e62b42205c45508b2139c0c844038a06138a1f0c5952aa10f763d18a74875f02744f943ad92ca25bc309892e872313e43fa41a989ce56e2056c4e7015903ce07981a90447088c1be837f07020c8c29485190a420efc8c0918509c5088e1bd85290a3214848b6916927d106a607983bd0a9a15141be83e103520f341df83cb243a0f7490b41a987c2088c1c881a9163d0e9e1e796a6835307241bd8517113a) (q (ReplayFast.packedGroup 6 0x5ec9ec8a1888930a1423e442780362aca20fc44720c903d607a8512883713dc3c7412d80361fd40968a1908171e5411444038c3a145a1eed05122710ebe223851687432c7c00d8001259a15a428c84ed0f2d0dc637a8f3483870cbc36041ab888243bca7a40af8a021dc200dc14f12a6051c057825d144e054c58f861d02a62c7c00d85190356266c3ec84552b4d06ae0a98b1f0fb2111c0d594fd134d06ae0a98b1f018204ec9e1889b088e145200dc01b165505561a5942e80b713dca7a401b815e097400d86c90e1e054c58f80010aa615342a280230aae05542f181c3028e19a41b781750b160ebc3ec800106fa0dc41bd84470b8a14549cd936926fe49fc99393471142165402d844902ba08e417587b103561b2c31d940f1085055613380ae8057111ca7e401b815e00ac011801b005205541d0826724890556057825d0e1e154c2a685450aae051c334815504ce0dbc2f183af0b1e0df493f927524d249c42e185c528ee49821d7c0af02a62c7c4cd845501e613e409d8b89278608a444d87ca82ab02bc0a98b1f0d4228d44c08447240228fc3bf883f08ae05521d0c25d015d0dfe27b84a6861b2e5caa68a9c83b71dfc44641918f12431a07bcb77039a076c99340af8322053c2ef814701ee02bc2198153163e0dfc1bd830d125e24944b4892901e613e44b789650b8a145444e88a127da1ec4942866f129617fca0a4323a8922272186cb25028e03dc057843302a62c7c186897b07ba0e82186c1470322054c58f80af08660c3419183af0b8a2caa1eec4f92b510ebe0a98b1f015e10cc0a78191028e0ebc2a6854501ee178c2ef877f24a2026c4fc430d81ee054c58f84f7015e10cc28a889d27da0e8445087b1029e06440a383af0a9a15142f185df06fe0decacf8a0d0b8a4e341b792510bfe505418643a1ab3e26b20c8c14701ee053c057843302a62c7c28c8953164a06444d692672b5506460a98b1f015e10cc0a7814712a614640c883239432269c27c95aa8323054c58f80af0866053c0a3819112a6177c00d854501ee063c27b8515113a4fb4191959f12f90c8e0a98b1f086613dc28a88a10f62226c9e1878912a60dfc1bd95f1016e12ec22d85f9282a17fc337819383ba07648f5419182a602bc219814f163e146458f87f509ee0e8207bc14f015e054c338814f04c202bc2198153163e03dc0a3832281ef0f741a080290aa6098410280af086603dc0a98b1f0002151400d83510efe1ddc0ba8191098e135c2798b2505a21ac4a1181930bfe07bc2d9866f254a236a1eec14f015e10cc0a98b1f028e0eba191c323126a25dca7e8964878350d49f943af8b2613e41d0c0f32b52174a191c32314321124476432389ee145444d889d277a4fb4acf8a0929ea276a18fd3bd100506a627c95ae832300041a887770b5e05d61a88772815f053c3d580ae81eb13dc59b40b387864dea057c153163e064407a81910a9a15140ba85e506f602cc0d4935f06fa4dcc0c8922104da0f0c05741a982ea154c1d041758aa6151431880b303220df41bd937326be4e141e080af06fa4dcc1bd935f078215140158023003600a4132826d248a063ca9d89ba815f2b644f7801b005202bc9258946816706440598607035102ce2ff81910a9a15140ba85e50bc207b43c480b3016906a64f78ad90c2a2b8a0c8c37d06f606441f840b380360dec014938f0166146c0d4924e8323154c2a286310322054c58f80010a9a008c00d8029029e02bc1b7831f27ba560c39984c70bc6223413080d5249e48a419180df24f90c7e2a985450c620c7a1d5c4f72b5d0c8e4a58977125e259449a84f70c2a4b5a18fc175271d0c361d7892e82ab00a401180d502aa49f210fd229039a4c920c8c153043e2c7a07bc1910e7e054c2a9854501ee18d422b817508a20fbc136919d0f8e271207bc37f032213341bd830d085e03dc1bf837b099a0c342ef842e861b1cfc2a985450c5d064639f84cd06f60dfc0c884270bfe1d040a98b1f166e2cc44fc84f70672073e3d6874e8353083c4f9419182a62c7c2a9873f0a8a18d4266868102ea46320aac993144e03044a9412d961602744bb40f595de10d456e40ad87ba2d4a000c37f06f61fec0008433015a2c7c096859709de3c2c2b484290c5602442d380f4825b02b458f821f000103d6289889d27da04cc19b89f8815b000421987fb015a006c1bf837b09ce06a40c88429063e1252056c00102a22c94577843f12a5000600080f506461fec00d837f06f600a4056812d083e02ac059844f29cd04b6274885b061a508a056c0ad01ea05541918b1f025a27b436c897c825b145c45387b5113a03cc20193ed00360dfc1bd8029039e0eac277812c839f0dfc1bd81cf066e2184099440388364f6450943ad875a100c9cf8713268d100e388871726a50eb69a893a90e2a4e72056c15506461fec0568b1f0a2e22749f68569081613bc07985d1028a25ba056c7fb0ad20c8c00d8029029a100c056841e800303d40aa83230ff61dac3b387690002147c58f85190f2e13b427783ad0817145c44e93ed039e102cacf9285028a252a205c9f3065a42b40a2892e875b2c7c28c8517113a229c9f687b5039e0eac50689fd065a4ebc2b7810d13ce50bc2de43ab8a2e22749f692850755073e4f69285155500063a0856927d200040e781750efa) (ReplayFast.packedGroup 6 0x1bc654d861315291b8e3718b8d14d61a645a646e38dc629443498a688dc71a5434e8b488d43298c5c18695170d1a061a7834127f1034e06e816502ce0084013905701a609641a98a828ccb0b841b44635a7964fb419a86348cbb0cd4875885127da4f2c31ac4e11ac918760b281692d31181e303861d252a0f34948461d87860f1c9494607a3a2473c1df91d28bf30b8c1768a788bbf453c9fc45d38a9e05942ac816905aa0b6c1ab87028ba3260c0608a1a8b9b1e54a1145bf89f213fc81345bd813626aa127c455049d16de61885b38886110462745af888e38d22d3d50917a62f6c3088bde8b2f111c6814593a362576a101c20325e1163e2ba94268b1b15143ba458b8df61bdc0e2458989f2576a2c2c32f295111de22e851125ee11da2b4c32d0acb1fac77544098bce1022274c50109d21dd42a287768ac304342b045638b3e1a0c0e2455b922619cc40088e90dc5155e042895a8a5f1d5c26384cf0eea4fe422840538ac6014c0ea852f253a54122a9c2b323565b522a6c347024a18fca118621038915162d294230bea0aba295c6ef22a11486215918b0169147e481890d27861ecc09d851bad82441c8f245198cf61c8c38445038ac6162432e84072aa913ce38486b10e050006000874a89e300045bd44e7800236c2272c0011e49136e00087cc89ab00042db44cd80022d0a256c001104104f6000813c89470004b074495800252ca23dc0012a151156000950088a30004854444f8002575a213c00121310c8600093d4863b00048c34317800256da187c00128090be6000890085bb000496342af80024aba0e2c0010ab500b6000802c8373014407f8ffb037100ce019873f0e8207120e7c4f7039d07162948584837b09843c941b9806a54320dbcfe71de24ffc7ec40ef99de32e49ff8cea80fb407c75086432031019e17c8e868067425c03e80ef00ce46a40db8033000a422c88841b7800a444403391a900fa03bc84b81b7287e422c8c241b780ce471c8d4914f000a444484b912d00fe2034a2593e121d1019e03e80671ea6471a033c00100fa019c8a780052222425c0eb80350e8a0c7426d81b70e66470c48988010cb201fc89681650b464a340e241b7a29e11ec03e80ef000a0c3c18e8455055e3b4c160910281df453c38780ef08a2471c3898455238503be387914f000a1d0c187873f0e820c748d487172a7a470c382853f089d01f624a807d230a466c18b831d2b7d01f6000849502ca1d143a1807d2352168c2ad81eb036d01f68a780052222425c0eb80350792159488180ef0f76512c213817680cf0c5c18e807d05aa01f48a780052222425c0eb80350e8a1d0c26a831700c606cc03381bd037243340a1918511e206dc8d483c90b1a351c63880c128e906de8a780052222425c0eb830f063a15d42bb8fa72386550c14e8d5080fb453c0029111212e075c3a2874309aa136c03e8067230a440c16e91c709320b042458d631e6206dcaa183c911e215dc8d442dd80ce461484b800522221d0c3a085ad0e0a1cb4387908b235101f603e91c705ba00ce019918485bb44b48a780052222425c0eb859b05ba204c19042dda25a166c03e91c7229e0014888909703ae00d440482dd2386244c40086590643554488142dd8e7e1d04393900529d61144237916d105646a203ed14f000a444484b81d7006a44b4026807d101a512c48991c310260b7415f8321062e440c07784a3230a019486686f1237e096411c8e68894753acaa14495862e0c7416a4455800a1d0c187873f063a115223dc00522221d0c39f8291053a470c39989c888ab0ab44e444518e861d04b5d444f855a5262213c00522220a6c8744403865a0e86a3c8132870343ac9e2966286fb111c961437b86a25852079c31906160ab2056c0810fbd006e16d87670e561e52000c0ad0002109c00d8b1f01e6265c186c4f5004502b600d8b1f09f202b217bc857054b220488e40f380362c7c079851916560bdc21382e905490bde07985cd150d0a96152801b163e13e428988a70f6a0da421342a5895203cc2e6801b163e14640008427133e262c4cd898708820ba4832422385e60da207ac2290e624bea079c427065a006c58f80010fb24b2a00dc4b704462b72000c001003612c458f401b80361cfc093800109da4fa427980ad884e008e19692ca8037006c00084b50b7d006e21380f3065a000428683a101ea226c45393bd0f6a006c5cb830d213a4c0c1aa86c9285e29b200dc00109422c5c39f8127000213b49f484f30a1a0e8407a889b277a1c3c9cc8145003500060a281490002008c0568b1f084e05f689c88a7025b1ed47aa40ad963e2dac0798b970036100c44e88a727da1ed4056401b963e006c014d4192239008e0008149163e05141be83810956141c24c86c901ea226c44e93bd27da427400dc977084e0cb4099959f025900060a48b1f028a109c00d80010a9a151496685690a321e5c2778503004612a42e685e10a56145c30388a715022b943da85ca8047052458f85190002108c0a2801b259a1e5c0118029100e035417b82a502f90bde1be837b07e212f20bec149163e146417b889f0f5e22749f680012a2620e4364801b259a1e5c2b484ef028a109c2a685450b66178ca44825b02fa16f4177871e815b109c056832d068a1abc15882b3050a2a8c1b282e713ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x187449e42098e6e24b400c8163004e44348a580ab216a1bd4104893891a30c7c2ac85470aaa153c334827306de0dac1b681f5118f432c86693f8863f0c7c0a38aae9187051c4a0431f863e253a2efc36f06d60db42ef48bd888e52d2280c35b0a0116f64d585bd0c2649523a1c165130a25e43a1897e91774ef4a67928081a7034c4a747618e7e0dbc3b048b98f120d0425648b789de1d6a3b8d43d2b0e1dc245ac5c700e60f6a459c18509b522b607f80570f31220e02b8081298921fe2d4825729b121c6374828d05b1218607f82c10245216e27a8d9c8ddb1414376877b06b61dd2113c329044d210e27b939881f3010407c483f83ba239a1d3c3cb074d17e62fc89b48ac705a42b148398696496a072c34501c915c627792ec854315c4a19403f854200fa295c7810a5520ae31194f6841f00148884209841e082215dc2390575067e0ae819e844f0b84113412186660482410c35b2ca1094e3a08252902715f45b8431b86363c0a216c3290859203e28292590406162a403c50510070d041a8858d8efe16340ed47fb8ef635223fac51724ba54b23efc4471b411f361a887832b2117562ea851289d31df427447ab82ce05a43a0835106491e2e1ad83248e87190c0cb932c8e5f0cb427c86d906ce03849e34705865a421a381c32d0d030434b2d41f5944a03044c740d381a6037439f8019004207d41a3868127f2049caf6836f0f16099c12e8229009e2ba438289bf12f20274381468186d61f340fa834702ce058c3d583590d021d0c397822f0bfe18ac3fa87fb10061f7cb2e8a229007597458447fbacba2bfa3facad514422b143efc4f725ad1f56196965a8e5f1eac1ac87cd03ea0d1c06980dd0faa13bc315872f1d8209d23ecc32906f91f360fa834701ba1cfc3e68351107e1dfc13393f90faa013c85a809d137d1f360fa83470e5a1eaa0fac0dd0032009c05581f48e5f1d643ad872f0f291f2e27b95aa8f8f567c503468181a62c6a0fac1f5063e2aba0fac73f06820dac1b793f9009e07d413089c283eb0dac1b7873f06824fe406e868103ea55ea3d5c0d3288d1e6e9f6889d22ed1e2e06980dd06de155a3b4c33321591d861b5804f27f117e62fc8a4705ce2902069c15301a62aba280c5010eed034e18f80d304525974575431fa76a27d2069c78b155e2c843be81490972263c5938b33277e13fc7aa8a25109e0c7c0694681824e1cfc3404745944225045628989277e2b523a1c44716411c1621e844715fd1c0e2c486f181824fc2371c159148d1b160b2833f06de0dac896912b27f1174e27a878e8a3f1a6c348853c83331d1c14884b5033105660cc814d14ba0564196836710ae220424f911d14a905660a68a5d033229a40ac8a410b96214442b93cb11024474250874282b308cc0a68a5d033211bc5358a6902b217c43824159923a0cb40ac96412a2e240c48793c30f6a15bc5208233130613e409d93ad00ae03fc28f4199829a0cb40cc86e30ba629745358a692a2e243448793b111021ed4538911d0a2615bc52a84f914821d144c145d383321b8c2a385590d8a174c17786f105de0cb4a688b4c8de3043494741998a8e1564362832d02ca1a840cc8b4d14d61e8c9f68851113a44745b0836505c2234454d419983320cb41b38857110244742558a548be30cb4360423382ca05a486d4199a7fe05940cc84e105c2227454488d1223a2ce20ccd3ff0332271c19686f106c24ffc48f8737065a05940ac8169109e21449f693cb275e4794a8b90c10212041434d8691053208cc0a290db12ae2a24acf809313f61f8c2f8825b033e28aa0ccc2ed0de215a417693ff123e1cdc196816502b205a40b18109020a1c0c975829906d2213c42893ed279647948608233028a436c4ab8a892b3e024c3f185f1033108ce9e1891f02b2265427c876902761f8c02e82330102082c6d7470385da0a8440f46f182ca058c96c8c79262506660cb81992d591a860a68b7914ba4ffc5a045d3971a29a49ff8b48829b12940a645d1acc245ba0a6c4b9165a1c0c2e885d3029a4dac5058ac1096227ea0a6c5d30ba20cb45ab8a072cd625840a6899909fa591ca6892e502321a843b086f08ba71744196816702c65344b4a92e5012217fc117834309621b8a2e8c5d117064dac505876b14d20b842e98a988ba30ba417982ef0f361744103835f02a209ca2e8c79b02ca1f1c3d5832d04d21dac52a8939029217449e489828f8f26cc3b589aa8f371e6c3e3825b0ed626ca3e3c1650f57277c71289e48f371e6c9b593b512c11e6e131936b13991e168f995128ee72cfc44a476d88ba15823b5c3430de91c0e25c854f0ab21c0c3b5816505b51dae196816902c61dac5ca8b67153e2e443b685cb29a2213c42886890d2a4f0c9f68a7128f6269415a8343142a567c0a689728ed71dcc775884f277a1daca968b128ee71dcc5c68b5d15321b74988477385d22a6c54786d126211db654f82e917211dae5ae883d15311da627c96468ec305940b481631a3a5a423a5d41722391bc637889e48e5b049c3964491823212423a2c35502ca05a482f474394aa2d8434a951685871ce40f9864305851c7638e88fd06d11cb63a0835d27f11c4619c8613088218ca382c99d0d2a260a37ac16902c60ab230cc6191422281c30889f08c3318645c386151609186630c861315fd) (ReplayFast.packedGroup 6 0x1ed41ba83791136222c42c88a110ea03943a293030d92184416d84b3154a1d2c2208ac68e970dcc1ba8aa523360f4c38a91348e8b0c0430892cb14911d0e3a1861109f21ca42f295af0e5a285cad080c104ba28f23a1c6110e521794396814f12e91cb627683730efe194c240916a8e5318441bc83770e7213dca8f46f590a23d52378c4ed02ca1d4a371c42705b50196a1b806508451b1659d8a5708eb1e8c08687ed110e11d2350c68929d91a661bc85548cd34fec16f828d851a04f232ec16d03c115ae27687570ea60c24312861f0412093c2b5813c8ca70d043bf87568c670cb4b24461d88ce582a10ec27b05ca087230cc797010916f69ec85bd109d0c3e3b3830e88130dcc1bb843b081245da23ac37306f211d2308c0e116391186282846106ba544c0a18499093a46d22fcc2e905de2a440728a568bcb0de41bb84f92a3d177e24b91828ba30d749e645bd917606b413b458d96a2162e27a837306f2144c1ea8561113a1c4c6a6456186f20ddc28985d511360c04424455b8e964fca2acc37306f20ddc8b5951e8a9f1a2497d454789da0c7a1eac37906ea2164a0d911c81c3054c0708ab085af246c2f040e1896e2b6c0708149132103860a8895105ae0384597852904524ed44fb40e187aa151458780e10a9d0b5e16b8aec898b1aec97d43d589722ca2070c32f0e6e0dcc1bc837506ee13f407088771092211c43a87e90fee0f548f280df027510e63c3822885af151c25b8ae1098a10e416b4547896e155c2a38151128915365b48a5722262d7a2a3c4370aae15642a384fd094a15322a3c529065a0de41bb85470a4e465a2acc557029205444914557887e0b5a2aac6990ac10b5e1b9837705ae59d2262c15112c503861bc8377098a1ffc3f9813b01c204ca2a7c49b162915360a889588a8f529c262454586e60de4349946f2185123e1bc83750232123c44787ff28f513c61a286af2d0d13a675280c11a05139e1ad830906160b7c3b3825889cb083c0a144d582d657d20e8d347245a074499344ad813a1bc4aed437f86fe128ea0c876888ab0cec319408984ae0224b1b44518656421a190c351068213bc190444d8f0605d220dc6110b090db622395aa8693167c39485e08033006445c43218032163218fc01910050c7600c8806862f0064407424f8032093a18ac0190b150c3e00c854485f300642a642dd803213a2000c01900010aee00c84f0855f006427242338032135210fc019095904f600c813c841f00642514209803211520fac01908a1073600c83208397006418e41c580320c5a0ccc019061d05a600c82f882cf0064458416580320b720b1c019055d034e00c81c4805b006401640278e26156a00cc0190aaa153c2a3816502c6059c132826d04d619545908199039605a401080270c5e179406986190cbe113410f80b4839700640b3826d138506661b7816682d3059c1a0876082cf2abc00c814502ce0cb458d86c1131d059e0a8801882b30c5426b8776829b565c4169389079e48a207bd467262a4bbc0e6920681a705940b19304804f05940b1932d260e0734918402181ee2ddc97081d52601006600c80d316590066010816502ce05640b4814d039600644a0897312420dac12e8cbf125a240c44a401982b22abc0fa815902d2072c0cc80d3004215542a381650032058c013836f04ba18bc05585bd260a184c4fa41cb829a05a40ac802102ca059c4b08ac5171626641b5825d197e1fa43e3414d82b2230c0a68147158905360fa816902b2111c0cc814700420d6409380d303ea05a40ac850d02ca1e4c56a89b709ee145444e81cb27f2083c0a6912c839709dc0b480d303ea14343c98163068618d437141998042096c13089eb15aa13dc45e416982b205a4396836d155d05a60ac802102d225041b7836d0f560974104416982b205a40fa80210332096c13089eb131213e445e419982b205a40fa850d02ae008406985550a8e059400c8163004e0dbc1b687ab04ba177c886912b0c5e02ac0e585bc82d300840b28163158a0db413087ab1b1627320acc1f506be1434069816302ae05a40ac872d0ba20d220acc35f0f26058c0cc85d102b106660b1865c82d3034c0fa850d06be055c010816304b605a43c982330ed61b8c2fc8635140905a6010825b03ea14341af815706b257b4069854f0a8e05942ac81690e82139c86d835f0dc614340b185f906d221440cc863483eb034c0fa836f05762afc4ad80cb0f2e12d435042bb8a5207d62ab80d3063d05360e69096804305341b7802102a6155a010c2bb029a099c1b785550a9e008432981f50d8a177c20d8a3b13a6065c54f441b88360afc15e94ad028e1d0c4cc45df86de452c2ef441b927a287c0158a94829b034c010814d0f26155c30e841b12da28dc5ca802b170d106e20d8b328c3b008456a8ac5128200ac510414d81a600840a681490e8900860698021063f05340a98aae833306643cb402180420aec0b2816306de0db413387ab0aae1cb46c58927063e26ba0fac61d03e90c7e4e694bd12f107d60fa816502d258120fac14902ca05a46fd85550a9e15642a3866901a605343a2836f06d60db446381f5129d00860ab8021004e55b215dc0d30aaa153c2a381650ab20c7c334827306de0dac1b688c711a225b449689330e6e0ce410487ab0bbe4fe44b9912d0576)) (q (ReplayFast.packedGroup 6 0x8ac80c45cf89721512115d01b1f3a0cbc8b7858506ce1a2434985ff10a221549f6881723ca024477d900f09660d0c9e98fc9045e173c6ce816b05e608aa2f2c66d2cb21c6a2e7cfc90b8e3672298c5451f0a12e4625832f06ce21449e593ed2d2602442e785e5279643042ff92fd0d1214c23f6c4e106d115162a290168fcf4ed471845458a8a312c197836710ae22041d79018859b067c16645458a8a3e14625825d0bc91f76418872c8f571b1439646718f5614522b7ce450da637d22b0c4f919fd155e22195aa8a8b3e140a385570a8a405a2acc5c505e21c822a2d019189615142b08cfe8a8b312c19f8cff0ab2111c27c94bd0a2a22749e596170a89156619d844709f21564a5e84090a2a28b4736889d07224fb49e594a5022a04449f9851a8aaf051c62586710aae15bc3ee807d0a9a20ea3eeceb5277e41023e3c81b0e5d19c66258783010a035c2a686990ce249f23d6c1dd2d9d1a6634c8cfe8f5722749f696c48f53027404d8e228adf15bc6884557a08e155c68c47a7888e59ba3d0d3bd203e55f467f479f820600b2003c00711591e6600388828a3f001c28f451b800e146a3b5c00710291d8600392a88d1b001c3464297800e0a5a0cfc007033d1d2e00387a08023001c0084745800e1ea23a1c0070f311cbe00388788e5b001c4484729800e22aa29ec0070a791c5e003887a8dc3001c9e846c5800e1e9a34fc0070f3d1a660608ea085af15cc16b4611913a229c27092dc8bf30bd448b45e5a03250ac71844f3a85a13ca2efd6670286007c14745cfa0364fcc77d458d888e10f47fe458b866a5442201c72f080515be6558d13005634622b0c4f9297a22f46e64559a09252f475b45579d7252f482545458a8a3ada2a6c447203115169f98e5e8a770d1c16e4531a7a609d2247d3bb29e911d611487e725f511863d693f288131eb48d943d7a91a22721eac0570733030c1bcd3ed2796001c19d96c1026651cc07f80392ab50a4e14987e286ef1ce49e193bd28a61f8a032c28522ba01921b9c5cf22ed0c06a4a93d8825b0c1c23e40e1800e1a5402b93f32c82243407f81090f66048c8f294bf0fc1019648a9281001f1b240aa400d8b560192003c301165204b4308837906ee001c006951e800f04b41eb8007001e18440708b2f15620cec2a28b0f06e62a142b782e910a2215c972881f2d2a4f2c44085ff0d12024428b84332c962bb4b6a92a307320fe418a8460825b04b42048b2307aa038423a83d7000e18444a885d10aae111c05b8aed11da4bec4fb43d587aa102223ac145000d10260078ab0825b003c55883d5001e2ac430884f5025a2c3c2508b1486e70f5c00386ff08c22c3a096c68906e60de4239812d11110f5e3948b3486031ca41808b3487ab0cb49658610860312ac007861108ea123c36483d706020f5455d43d78c220f545484301865a0c041b082e10c22123c36483d501c20f5c38787290c222d8c52b877b0a9a431c27785ff16b2102457943d78602003c308833b07ae13d41b38aba891f001c308837906ee437c3bd8b2f0e6e0384a8f447581c2001c7278b2f07af1cdc308837906ee547a070c0e10c210dd63f4889b12064794b2585148603215c44080070c22051459183af12a1038627a8b14801f051c003c991000e18442f2800d8e6e2cba003c48f0942184400383010bc9001e30884f90a26229c3da8cf70a76123c2ac858b0ef614c40038ab70ade4c0c54594e514a5001e30884f9091e144c44e88850bca0dcc1bc847508e61a240038561149244c415984a90925001e30884f90a262274442837906e611cc3448475000e0bcc1758a491e7a29ea003c61109f2144c44e888506f20dcc2398717026a03840ab80dd114221d42478375000e2b1c2548aa508820f4a003c61109f2144c44e888506f20dcc23987170d1211d445387b5114221d42478485001e003400383750ade048ca5887bd2b8e0f5c2548a7f1e7a292a298c5310c21162e3088513114e1ed444e88850e520dcc1bc8ad716a211d42398a730d120d14a768aa10b9612ac5c945598e521dfc59a453b891e121430884f906ea179428985590bbe0c048c1889d238a568467b83df27da124c0998131221e0034003914d212a21840eb80df0fba571a29ac34704520e742be85810ea9123e24786110bca0c0427c858b0e5212d45c9872d0a634b2c566448f8c22179418084f90a2622749f68131110a226c445858b0e8e1ca429d83790a6a0dd42c6848f10b21b2437088eb1196238c29887a316a22d2c545877b0ab2460c16d83df287d14c629d8373001e001c1bc8531021e1a7c239458d8e5218441ba8b690d8a2d7c3bd9113218e15648c183df25fd162e30884f906e60de42fc85e50a260c0444e88a7110a1ed43a1858d0b161b1455d8b3b0ade11cc3a28a908b1718442f2830109f2144c44e88a70f6a221444d888b06f20dd424788590d92162c55b8a8b26060d5ca178a528b1718441b983790b161a642398a7b14921d163448f3c8b1b18443948ad70b1a2da23a1c61109f21c3c2fc85e50e8a144c44d888b0e520de41ba877f16d2123c42c86c90e851d1630880e106ea156491c91828e871ca45a88aa10d32055453945f98c2213e43a18745157617e42b047458e86184427c848f0bca0c043a292cb14f51d163a1861109f21794180911d114e) (q (ReplayFast.packedGroup 6 0x2a4117862b0c5212ac3d2459b8b36143403a84a10d86188c36484ab09523c443ca8c5d18ce318c61d8229088217e463446238a1a01b40ab84ab09521e549a582290b6e11649699345272e314416088831839166e286815700da539446c85d100ea12843618485095605cc25483b70b6e11643df86f70df6188c3de92d3264a4a5c914934526f6166c43247bf8a0e437c24c879709b218ac47147bd8f2e1d9c415867e80eb128403a47a58d7a58f23c2cc0f086a30421cec39d0b02204a03ac50d02ae01b423485070d86115c03a84e51156061425485171faa227402593ed200501d6255850d02ae04d4361806d090a12a43288fd50f0a48a49a2929725a64d94028803701fe047ca5887bd107e01d49c481c90bd11e160ab87970f2a17440b994910f091e2e15496128f0b1e143a896128f0b4f6c6bf46078ece181a119c5d121be4b3400f8173046512fe25f85128e0b33f468390c31a091b0e19692bb0a2e12a4473469da5f61ae435484968d0b0d640fd812706861d042e8878b0252033c066820f116602a411782510c56448233fc4ef055d18de349916e8c0f20ac18a4535ab5a1e8a291c7a309f256b224bc13d062d01b6254806c87d714143bd88d280db01b461184ab00da30044438c0110a24fb43d184a118910e7e240959a864f336c3d18cb680db1434036815682cf3e6c3d18ee281130244ad2407189c22272036c4a10a1a116447384ab00da145c44e93ed0a4618dc03887950a6a4d94914814d07864deca1f84970b42571440540718a1a116447384ab00da148c038822925920c9a038c50d11ce12ac0368459076e174428b889d27da18dc29183470a0e059c1938825003602240384167a5f656c420c83eb074e059c9eb878502e50c9e28688e7095601b422c850706ba0edc2e88517113a4fb431b8523068e049c3d2839f03f60c9c3c5439f91ce143422c8173073e0e9c303891b0bc215e405a829b1dad18de7b687a31da9148e3cb86370d3a4e52036c50d08b2239c2558135090a01b429187950a6a4b4c9b29345252e48a407f804100a2047c3f094b111961ef4774883f272a4e24ad895c48a4712ac036850d08b2239c1db85230a6a4b249bd922926ca0f0c38245238a1a116447384ab00da17441db83470a0e049c29192fb2b620fac342878b0f7e19fc38288bb0d851a1620c95b111ce145c45387b50a1a11640b9865527ae20941d381b68a47143422c88e7095601b42e883b7068e141c093852303f61e2c3df8705064f1a1424c86f70df60c9c4018017073e52441d3822f0af217823d2d33723fa0f241e1933b0f4a4cc2382c44b0e091efe412825700351c16945841f1fae043477645238a1a116447384ab00da17441db8517114e1ed444e93ed113620a405b835d068e141c1038173073e524403888d9036e0e8c1d386070bd2246c2f085730af207242ae80b5045e48ec0f8836928be0a6c40088e511b61964174823f047616543df43b7892e22220dbc44b06d101c64128eef00360c6443f88c103ce08ba036c8e70a1a116409a84850f2e18dc9ca92d3076e06dc28b889b113a4ef49f69345252e48a4463829f01fe01c4036832f11be047c09986930fc2024c533869e836f1c140db43b788b21e5c96984850ba24b2496688c30a464dec992859b268a4a5c91483b70895239e2d984471f992396b2e8ef491c74bec9eb8f0a91c3306c2e58c6491bf3c2478393b11e09236eb3a8e5a91a31e8c62c48c7a72a4d1494b829f1e2e3c64389909c876f01cc1db48c3a59a46d42e848bda7fe319245dc581074d22e63d18bfa90174e549a29325272e4a5c405922891631aac06948ad90061d6a455cc4f087630f2448c3292585223e27c8ba48f171d040fd878a9113544c8da84228013111c004469d91123b7c7d9869d1f2d2226a518ee10d263b62443d00118a1220eada8c0d2762306a311c6290c46034a3d6c7ad03a121ee35792fa90f323bc4848467093121de223843d1fd9198e39882b0874f487c1d3866326a921862218fd2906310f47f844e586b21392416c5172b4603aa40dd22924fa037c9274815888610f47dc468788ce1a1a3f3cf8b2a9a3c7a3cfc4db0f3d1a6621e8f7686f750f4ac3837a8b1b01f412e87a70a1a1e8462585310452163422b86988f4f051c03e47a186de01f234ccc4b0d32035c93e44138826115a2c6c7a70b1a41022a6c54d202d0ebe177945680fb3e1440d83af0a62312c40a882d0fce08a497d8787065a407c1b3884f10a2406c67f93c3277a1e849f695f1250218e403e80b70d921b4c1018f4127f606ec0e281651df61e8c807482d98963e1440d8531075e1df411487e69037206c7f4481f868e352240dcf852cba312a40ac149075d07d631f81f48a230e1428885e78bce103a375c1f5261d0ebe1d79016852b0a5405a46cf8ef64b3486f88c9100d19e63bd863f259a201c86f43afa0323e14625832d06ce215c44083ae88bf041c3a2853d0d16117c3678678824b1dec31f82f9024a04f4375930e8247048c407d4b10021201e373813c9007189c31080d28fff13dc24747cf8652123a2ddc5bb0c1a19ba38dc7cf0b951a0e7d18f6f1e45173e82591ef1ea115be2b78e4685a30b4434196188a8b0ccc09944a78b124f0c44d84f9094d14c680e822b8a8a054c62585310b9e3e149da8e3103f6) (ReplayFast.packedGroup 6 0x4042319d023202e18cc7a146038596180c01fc32d1d46408c58c901709fa0d9c427885110aa214c9e193ed102e1ec43d7813b02725a4c9d780c30146001c400803f05e609a46cf403f840e09a46cf85c5080a1c8411c803f03c10b2e3f78e32853f0bbc52f417986761cdc13d81050d220a7c34d881d059607dc0cf4035806a05e23ddcebd1d5a398417795e50f45180e162863929ca1284196836710a221549f687b12d264ebc4788269080a355c3d18da6880b171420241798222045434f87430f76200403b81790c1a20122f9c115109a498a1f9c3f30c7a180c0fb85f28c670ba431948fd88ba155247cc2f31aad23c6787810d206d058637d810e82bf057c0b087e291df23bc3f78e7c91df1c2c3f78fa491d7495c91e8471249106160c2802c91d30a0c008436385e60d8a16ec34505b9199ea96866687771e8c17683ba8da7203c08f466790de57c494080ff018a1b4c09144058cce10149fa471b8da61c6a313c3470c4e15d43ad455f8b8a157a28dc0ff0a35239e3c0959291cb0b9cb4a48e380ea2fa23f4c4471745066e27b87e927da1fcc9de889d121e55f40cd851490971ce4788884b0dae1b6c38b46799822026c6f7434f9c56567c6224025a59a437c2d2850906820d3c09396710a0607d433c94d92cce4f74012814291bf4a1470048db841a19542d4883891b351ec6f548cb9c2254447064621a50a2f5a281c3430e821dec35790c70c7e188428148838402220a0e6c28506aa049c1a1966703991c5e1418716918f4a145e748c3a50a3732460c69f0f9122ee36e8f10839b59940e6942e916b3dbc3688f28916713d480f48ab8f12120a444cc412b3e389a070d3f312064f0c43780e12be10c8e1918516910f13dc7c7488386a65202426c7430f710dd619d8374904f10ec681440d8876103441395448df3065c37c440d91022134206475f89ee43bc3af487f887610f45f84879886a10f45e84877888e0bd617a889490cb0ce4204480990121cb2420c4f71a1120fe21a843b1fc920c69428bda905710f41104825a50a2f520eac1d518a91dae22288b48e4b0104774447789ea11da17dc05d05f5163e47385b68b1b21dc45541f58ef607d22b6c0670b1914be392858e81f315b407c45038ef614ba00dc52900350bee2cc876a807b00f428141d983b20bea409cfc50882402a3f3cfc10882401a3f2c32f0ba9023e047802c8f8b20c462a47bf865a17523decf77086a3daa3d6d2851c091eae1a281c50ead1e967c4843b1eed0e269428e12870f0e241c387aa8f1739d42928e628ee3028c07f87988df7507400846f789f2336234ed32f06cd0cfe6208c470c862fa212bcc4f17d6190c62a421b8c863e22036d0430265014e1e7805280cf019c12e806c81b3141441286ff04ad022619d840880db12840368067028e03645f591e7011212ac19f82290a26226c44e93bd2796313c11994f525fa319c3498c5c81b30224033835104361f3403680d917791a1628292c90ee1188e2e287188c0f190c85c437b888253f219fc8ab17d63154a7e8c4e846731845d6957f18d108963d18b9e8443318c21d8c4680db019c12e84a900d90366964837b03a2036407b406d80ce239c28684590956086c2f480892712051ca79927d09d208cc2e285c700da3a3a10dc26700cd062639f8267067e089410d82212b061d541928189030a2dba117c06d1d4d088639f8225043608bc11045f5832648b2117c22f0ea917ae05e80b90d89150eada8d6684af095c16d439d92120552162c5051049002621e8447201200243498ff48543150c2f542338466170c6bd42339a9e52ec63e41d59a12030475541d183a21eb490381d5262908be154832482e74304692408986de019a03ac447087a3a62036c0c11a09019e2508075184614340ab808902e608a403a83b700ce12ac036850d0d0a188c1db84f70a2a226c9de8359279a092cb4887e682e701d41db8067011201b41488207090a143422b8157026a11a4361818525a602d494b80ff09520e74914936500a20b14150406780ea308c03a83b70956022403382290a2e226c9de850d02ae141c09a806d06860a4424284a908b24b4c9149345252e014407f811f0fca21043e29325287e21e414287e711b2188a033c50d00ea02240ab84ab00da1a6422b919902e6181c32b8701272612a4033839d0167053491493650bc216840594173824e0d0c96690df0ba20d7411986fb02e652449ef81ff0bea1e2c11746239f363ed42fc8fb68c0f181c7c742d7887653f2044c07501120b5c036850d184e12ac3ca8c290f2e1a74610843b0a2e227c3d781570a0a53942e88c0d04b609445db92590b8a0bacab140898112188a361c50709c9188e286879500da1e4c357873f05ae4ab4283835902521256b1e84e4811312ac16b850d0f2e01b434e80750d321d041ad8129068614340ab95ed0ba2125405b820f030a096c04494068c0f1a6427b8f770a2a22749f696c51f190e5e1cb804a876f111c7c442d78a1a055c03684ab0f2a1e5c2e882d709424bec35c81730c0e12a41db84590f7d0b5e25584a90a1a01b43ca815729ca23642e8959d0a0e05cca48827502f607bc16b8d7e8b370d0c9f344958a0a18843138495062a4962054c803218d01d603683430a1a055caf6850708d201d4250859b03f60d64272942d030a)))) (q (q (ReplayFast.packedGroup 6 0x38ca101c3450fe217320f8c2852d160d1410141df905208f40ca8e2482df4acc2b586f10d6e193c12741378a12187c31282cb0576437c09e87512a29006e0ef801b0b7e07c49ec885127da213c9de93c302de04dc118832d01ba04ec09c828d0e721d8c1ca86c90942552c8088f43022204c41088132851b006c9ec884f278604ec09c885127da05bc09b8231065a03745be84a1207604c409980ff0423042c3cc41f1842205be09b801b03e205bc9ec884f27864ef414687630d92552c80b96b31e850a36823947b1eb60d4c142954b2d225a2c0dd86af298107c627f904482df04dc00d835f007e3bf40f893d9202e21443b793ed204612d40b741f19dfa0a341a9835f27b2214442a885327da205c3d787a32076098c6dc82ed096a1e5418981f0851b411c789873b1eb507c627790551b721c840b6868903c21d5c0ca94d4826f006c1518ea28037006c1af803f026e07c4140c2810c3e189424b83150d521872140c4ef21f24acc33f86b90c9e0c5a0f8c32d05021bb41af928903e20d82140c4ef058a1bfc326864f04220a140e282af0d0e189424b4211a7b207c642893ed094205ba091c107024505be77e87a3202104de00d835f007e13bc1968211026e1dec8898efd2b220b3c18383610ff62144a469010826f04dc9ec884f1e8607c47514137a04658b49ec885110a61ebc42a8817109e3d0c75184a120224fb40988107021620a49e1827f163203143a2828d0272130c09b8281058e367c2e286f9032e18f432081e102de14f2163c0dd039210148eb428d83e64fb40988107021620a458c828d1b3e171437c81970e3e18f432081e1058e05bc22f428d81ba0724202907509521f8c7e582c72741084600d83eb29ca4f644278829058a18e437f84a10f7607cc8ed823c8037006c2b493d883e307cc188401b86be00fc196801b1e7a1aec1a2951b02d60a1446284f106ae13bca17830f059608241fc92f103e24f644288823097a084404883e88407552c35c820280370d7c01f801b043e0a3413182d586be0eea146c01b065a0d8442793c305aa214c3d78855102e21449f6828d1dfa02dc1af803f0aca0c2c1318309043e0d5c6da87a302da40dc18981e1032a139c16f82590ad61bf432681648acb02dc184835f007e0d5c27785650b8a05b439081e10d12065427382df05961d4a2b2c2631b3d0a361968361109e4f0c16a80b7051a3bf216ad4df202d0a36196836110a61ebc42a881710a24fb41af803f00360b54146901685ab098c10f83571b6a1e8c0b690370ae20c4c0f081950cd2080e277830f04060822146c26306ae23f416a8d9f0b8a05b439081e10d12065445b93fb05be189414643138966002a16ac4ef0dfa0c3c16582030eb61a240b287210b8a369a00dc35f007e006c1ab84ef05aa48bc77e401b86ae0d7c01f84ef00360b5637791e10625006e77e832d06c2213c9e1801b027203ee27e901680370cb41b0884f2786405c81194df065a0d8400d885127da1e8c808830910a61ebc42a88170fd60424082827f16320d5c16a82d90966065407d8d9f0016197207dc05701ba072420280fb0ece481a00dc35f065a0d8442888530f5e213c9e19017204613f4a6f8139022615940848b1904fe09bc02b803f09de03740e48405003509fe0618ea28037481c07d830f00364814a18848b23f503ee83a920301f647f43308ea30e420a6413f421f86b61dec46485c1043e0c242fd813d0406034a2fdc77b0d464a822e0c5490c9e1baa167c2cf1df915a642793c3202e51ec7a143bb8bf623e4787431386ae1dec377968710e2242c37194228597187c3128208854716fc195848f204d09f6312867e843b0c3c3ba41df828a34020b8c471276500fe01f8fea80ef0a5c29e868d04fa0a8a01fcf8702e2051401f8d1f0836346a01fc171007e097c10e82ca807f00fc27f814502e20374301826903be2db403b41df865a123c18941719f0e00fc31f8171028a340411880dd04be1fbc69e89ff0ad20bcc17682e71c9637848978df682e3051406e877116da346c03bcebb00ee36ca04bc32d077501de19684ff0e720d9ca3c884f10a22154b4993af27864ef440b8097014621bc09d957d250203fc02b80070c8e191411b82390d8a00443dc881d06ee19d4396828302e20bb40f081df0b8201da3b8c14501ba340427f832d06ce123c4278851145e4f0c9f6886f02765a4c3b893ae8c7f098c31f456989fe0cb477596952c8e15a442780a301fe4f0c379c799027518fe0a2803f04d2180a319c32d091d180e301863311de3922319c32d091e13fc3858c948c0723bc6e741258ef604922fdc6f305de36d2227c3d300aa101634f95d886234f0c2fd403f9f0e00fc18890208627106c75f431188364092165ce492bee413a10ed02503eb4dac719403f9f0e409c81081451a020b2c01f877b043a04961ad8125098e56343ba864d03e9087610e84ab0ef6207c80b8f43202220d477e82b58a060c44b47421d8ef618fc1a388d30dde242c26384892846113c16d403f8596097c10e82cb007e408c3198ea31e860ba41348d9f0d0a42ea01fd2c9007d0876165825f0596180c3198505068e3a8c8118f430b960ba442a88532d2a205c3d887af0122087477e82691b3e17140cb84050e3e078431c86c902d61de4188831324d60ad210ec21d0942) (q (ReplayFast.packedGroup 6 0x13e41c88bc917d2093c5f3439189f228041c88515113a4fb4acf85cd02323702044ccb3190632d40c883b30a9a13dc2ff8ca9194a029404484bb194501d62cf800f0116053c03a820704ce14942fd8ca7081624c45f8811517c5102e292856d0c06102c28846038ada13d4292840b1ce23514223911d2782227445093ed10ea5b04238876b09763992205c119081517ee2cf800f029e01d42b682b501163b143c58cb317ea111c224c119072101d62cf800f011601d2115cbf507662fb203ac14f0f9a0cf403a822b09ea112488e889b113a4f0cb0b8602889311246414075829e01d43e6861c80eb1f346598c8319562e742a684f500ea56aa288c4b51cd5045627c851319ee568444e811527da0de404091e486ef13e40e78513113622741bb93ed04164792127c0a5011310d4288400f849e003c04580891962053c19e851b1ba615b427c8513113622749e1915d28f60a147394089849e053c045800f049e329c04485fb0ada447444d93c328f6228443a889d27964fb419e833b22ba04cc86092fd04ce0a1404885ff0d1235147388be32392399c25996d51cca18961c1876a8bf715b488e889b278651ec44e833d2796245c8ae82851cd50226045800f049e329c19e808909f2144c44d889d2786457414284a10c05146e19e833909f21cdc289889d27da4f2c8ae81330e9e09e4105881c811313e428d80891b95146e27c833908123a7a224d5af17390b7e2e286d505d61c7a127c08b194e39e40e1800e831356b4010c0570a3604c2007c08b0b3e329c75485fb0042053c0c48eb71d925acc788800f1ce5062601085fb09f2144c44d93c3277a06242b6952d03aa04ea0c4c4f90a26226c9e182df0892180a010c5fb09f2053c289889b2786187419e877f06a2031c133856d03121c04b5e947b00420a14b3388db049d0086b4480211a89187627c851311364f0c0a782710c06185e19e8e2503ce546a301c4f908fe56bc6e6947b1b8117ee2fd8ea70942053c27c8513113a4fb444d93c3090a019c16f95b51e2257c443786c900ae05547358a1d024637022fdc4a109f2144c45087b1113a4fb4282832103b6053c31c806704e207242fd8dd11792371c4ec8dcb088e0274b6394a50cda20b4083810b017a02e43b085c31ba517eead7928517d1177e01c81608b9b230c74a45af91364472091c33724ee025409880390245169604592ac8b3f022c65384f9004639e2205c40b072113c6278889c88930d2c224456f973a111c65742df85be2fda045c08b05aa051c73c454d89de22aa279c4f52b5e378a045c08b05aa0ede0a38ed6876b049c2ef95288597111c77f41ff8a1a13cc27a854c836730042218ee681170514045417b801a53c4a89408b828e06cc16a859f0b4a01f4165870f0686022c0ff8c230e1e14343cb962b076e447444d95a5012202741a18f1f1eee08d43158d7102f6502c1da42cb9f16169403e82cb1f1a595c94342358daa08d20d9c1470add022e093828526961ac486d842301165ae40d980d48adf0b542cf85a500fa13d42b78c228b4b019c0a385d1016e308c7c48e05088e23b2279d5af0b5d08362238517113a4f2c43b8d3f122e34e20ffc35d024e4b3486f820d0b4a07fc279459f828a167a2dfc8b50d05167e16a85bf028e167a2e0c6d5183908f627a95af0479167e2cf8c22846b20dc41482eb060608d4ab4459f9f1e167c033856d1e221b249a588b48b7f051c16a85bf1f1d01ce03984bb1ee916fe16a85bf00fa17040e688bb1e3d17062cf8c22854b0a9448c45bf9846019c2cfc4f70adf56bc702456b8d765b341f245698da21b7460c4553a7964fb419d91e50e9e02442ff85528acb10f4ad5455fa7da0c547028df109e30cf4b0b44e7888e0c8a080c73903e60cdc88e90b91e22073c44d889d114e191436e86170fc64fb41ca884b020204c216ac14505a9125e368875e89073b1c41e8e70847b1c3c2b786d51bfd080e277862b040500fe11e823f02ba00fa1cfc4b3073d117ead496748817111c75243f986ce0bdc2b642d585aa04fa1f5c4f718a90f563688f1087770c3403e4317894201f218ad59f1c710c4eacf8e56862300a4acf430fa76a3772185c44723a90c1e72c959f18d10b7ead78dd485ab0c342b642cb86ba140a151c4ef0905020e0a780831f0d087613d819728f604643fc41a1a1d6213c42893c302760f5409c40839dfa020c00d902481070514041826906520d9c42884e105964082041c21d05be0ca41b3885127964fb44278829040e1cdc1ff80dd072a408486092fd23ca5b04300860b0d2200e408282990fc6020c05387c30e861b8440c81a10c8209040628d00843b0ca400d83670546214416a93cb060e1dcc10e4307a7e64132151c32906ce21449e588d51e9e0a8c165c7731c650a8ea128366843b39347058f9d1c95031e26784d7043a056201fc0591182031a00dc01b007e03d416f403f829e0a8c3ae801b081600fa151c2cb05450b7e0a7803e859f001caac42cb859e006c16582290ef6409a167c2cf20450b1e16294e509420b1a167c2cb00364bec34482692042367c11182f30abd0b2e1af803e858f56c420c865485771ed49ec42a3829e3e1a146c2851f4e178cb0d859f1071006e0a7801a84230baca26401b80363e1a0b7c16f0ad6187c31286a7027a093a00dd0210036) (ReplayFast.packedGroup 6 0x187c06981b1068a1cfc1ac812708b217640f782a9064a0f8c12385b0808f4d149699397058208f2017c1470a1a1e5409a84850a0e11a4272802f0e02072415b817f0d7212a422c858f268a4a5c9699229016a03fc028815b0372047c05987e1008e512c34f924f012a1cf2380c14704ed1be604e86788b4f306c2d395ab1bf908f67a386d1047a3072043c51311364f0c44e90b91e2257c443783950bda164436b84870e5e547c04388448de316449e592fd0ce64f2c39b833b21824bf41ca87e30ace17b438b46ed975e567c64e46eb888e110461c461d86761872371c4410a291b768e58dea8ac313d42b046bb86b604f4123942c8d67394c6fc95b51ca1150e6de85431b7515066938cd12b6a348a13ec53f0a8209f22b7c24d10410abe63d856f18d5071e5e185c31781063e0e3818f0a7e0aba358c4f711651a1e9c0820e8d0718bc17f463f8d6618fa33fc77b218d18fe31f813d2599039e90392712672039c9234675a73e4dfc24592d481cf039c9a74669a8e21f7c5e0463f8d661a94391863e8c970d640a1864b09a60f8c1ef8428862b227445393ed27961ed43a4831511c230aa330c1d12a8e03da32fd3970cbb4b4c245937a8c9706bc03445d98bb217740694647a7da1902158c89d27da226c9de959f23ca37f441e8e58838b0d64093950f038a0ac2321c44310c20eac70b4641a3ca49dc5ef463f827a544a056c81b015917ee0d893ce87f7092c0e843138626319a056d37b24fa493c0569392860708041fd42fda05a111c62a42eb8b8a13d436a82eb0e3e23cc47a88fb105220dc9e5888106064ca4287865f05fa1d3a182c2790609169e7af8447183514463bf88988a0b337c3038ce4890711046814217811601d401a809f042e053c8f68c4a842f0cf4689814f189614c43d0856d19261c2c10b963319e9095e27c825686432f8412bd5ad2509027e03a8257013e129c27c8321006910761ff85a727da4f2c94290c117bd0c860a78067064256b44184321a2ee22749f68824813f00d412b80750116053c033841d0642120c04f8c972392326a04fc09f0e16349220ec41d09072e6c3858ba8883b107464b802b1939107621e95ab0e16120a190c0670efe0ffc058850d104e115c927809d083a2e6c447837284af00d40a785fb00ea095c0338c3d09f2576ca5e87f727da222212bc0350bf6022c03a825700ea141419087cd0942144431f9013297a312231fc33b09f20864204858918a1144628895a08c3b066c0984257a3da56840ea8257217117ee01a8075011617ea30ac8d71129180e6928d2d06f633ba2fdc14f0bf5167e2cf8d088bf717ec03385cc8bf733cc03385fb1a4e2ebc2738c9c8bf7141419080670bdf17bc2f9cd25175a139c64d45ef9a062e9443b8c8e8b9b13dc3038ba92b5e325a2d2cd25175a00ac696459f8c86340a2b7c89518fd062619d84f92b42062467b451b979e219461245118182314a278c4f92b42144c67b889d1f1a2ab49f6904300410ec67c58f8d1f0621947024035806a022c1d88cfe890713dc693440d8a2a45dc3f440a5887633ca01ac4ab006900fe19b8615014a103201ac03f006a0ec62f88f8482c313e467b95a10a26015c061889d2796058201ac03f0b4a00d42f883b087b34dac0d043b19f1201d427c80dd19ee56842898057018622749e58f8d155a058644a8378806b00fc2f8803482232c340b040359f1201d401f85a5022200d403a412f8146042c09741e391be3da201ac4f90a2622843d88817113a4fb4ad080c30c0e33dc06e8f771f162ab47c783730f5a53941348f1f1ae20bac2e2819703c200d40f1411189f2144c45087b11f1604447c183e5093a17fc7b581718b86110433741118c0e3e3c27c8513113e1ebc45087b110ea22749f695a1018633dc02b94e51e3e120c0858111088212a47b54111955a04443a2887301ba12a40df8f6b0762170c1ec83d302e217ca241c131066e381497d82690d124ecc6b8403f811633fc045803f19b2340c1968d071a0a0d9c31b885719fa220424e840b0a2d00fe04580750b4a120c01f8d0289ab0cb43ff403f807e0cb4679836708764cba01fc03f0a1a4bec10182690d120b1c52d836910a61ebc6828c752766333201fc03f1a05130e3f78cf8807f03742508345084a5394278803f10ae4edca4144259082008a01fc4f1109e2144429885710524fb441187af1102145c67e8c8f199a144c19687d52d2607cc17484c30072041c04a87e3007e09e432f8661084a135439044f1a7b228cc1b444838116336223fcd030817110467443918b2e2e92127c32b0d81022639488cd0c9501d672e8065801e022c2cf8075029e102c1c8824f01120cf4033856d08fe0194b59851088ff0cec27b873708ba4474ad995a121723c440e7951f1136227427885910dae17bc04393c327da0e5423f84832d8a182c3ee440b8722093c044814f09ee0cf42b6856f0a2a226c44e93bd107a585c64f4391849e022465a8ec7029e13e42b68bf7088e145444d84f1278651ec73b424f8112093c1c8814f0ada5acc78886c902aa39a21c8c4f7196632bc2a684ab194a45dc655912f113659e464f424f996a3b2c2a684ab1d3a053c75c912f1056112473b40899b92022428d8ca6845721fc471408981123aa40a781910a9a12ac89785ff0976093c1c8822a849f))) (q (ReplayFast.packedGroup 6 0x2b203dc287051211b41a2873f09de1d6418d841508260fc2034c34d068a1dfc0ac96c903a10106002802d0082499c289889b113a4ef49f68069023e56bc6a1954d1a5d01a60348d3e808314340168157069a00241a280050efe0564b648669008212a4140845b1faa0534b1d8d5a80830024286802d02ae023c25e885b0302010403d408f8efe0d340ba87750c9e193426387aa80830ef4004877f0cd20d34b648345018e00140ac86c92af2154435d81db098e194c0b195830d12161c2d580f107460ffc1548041070610841f8407b989656bc69d40418a2e226c445802d0462117423b82a910b2010404780db031e039c42e88670cb21f040d3807b23ed039e48388cf2601023e073808f11fe490c93495652659023e91891f710d24732004c0050a1a05fc3c68009094214c425984a10b1e023a004c50d005a05fc3c68005035e002425485e9008b11642c79389245207749a24009805a00140bf81af0a1a1e342988707097a4904289889b113a4f0c9f693cb036257f42f183ef07da586c2a48afb0cc203dc317880b008a10ac00486471d2e1074a3d86788013002421e92fd069d06c63838531035e14343c681d1283e19d49208513113a4f2c9f6889b277a4f0c38385310a1a1e340e283ad0b8a1a243598541250651ec7a441afa4ce150c289889d279606bc10695af1a8106be5d88895178905fe07e834d0a1a00b4454800503625b240ac81d102fe19a40d781b9894214c20acc24d048615bc0ac942c83631434016952482ff13d4289889b113a4f0c9e5817e835f368c6cd85f9178608346dd417f855e51ec6b58d67112a34ba002c02d0a1a0a1400283452a3614b48d5817e83032efcad78d3882ff0a141a2873f1e7a1aa4462835302ae552ca4b828d0b5a11ec26784d708220c7c1b794c12af6424c8b491a7009e12a4a2d4005805a143414283531152552ca4b94ed2a362314484867b0b5a0014250847b02ae530426b813d06de2232095c4f91081040e095888281fb14340168156808f30a428d8c2a805b05140168047084503e6352863e808f00b402382510cb503ce5dc95af1a65011e0168423008e0a141259496808f14340a3802d008e02ac284835908461c0407c80f3056e19ec384891b0bf503ce05595790846083c23580f281f312840d8817f056e14bca2140f3827a4482055c79721bd011e0168741028e049c1a2804701f202ac15682b301e60a2435c813d2a260b442a882770ac607ba055c02d08461d04055870081f30a1412940ab868a033c0668359024e05fc12284cc80d3567c5e14047850202c407c8276805b00b40a38285005f5a0413b402d8156011c38082b703621ac40a3807d005a143425d84b50a26114c7ea889b113a4ef49f68069005e4e549b2929708e208541f1402f805e14340de4047828e1c0415b81b100fa00b4017850d0f22011a055c02d005e051c07e84ab00fa1ac435a86890a1a12ec39887330a26114c7ea889b113a05349de8069015503f601781470a1a1e44380802d016203e4023807c81f3128425481b11faa3a2a034c7c5102a20f43c2402d80d21c0415b802d07fe00bc28684bb096a59f443681bd0b1e11649ca9345252e4b4c9b280ff01f250a439240aba7964fb497e83071c3a11447b94069828e00b438084ab00fa00bc07e84ab0a1a12ec3998033015601a40d781ee81571ad41ac8127055650e4192950f0402091405584592d3653a40a140fd895601f400980698a1a12ec3988727289e163c22c865e805b1c0401781470a1a03f415b81b100fa1ac40dc938109660acc3438181005a040c2c78514805b02ac01684e5035e01a426994b70a921a0a0dcc7070a1a1e4403e86b10a26226c9de889d27da07141d682b3097a0fbc0f481b910860bf20d8c4690d85040e181809104b103f608184eb270200bc38080fd0d62051c03e850d090206c4259851704b2024474584e509a611642144103805e1c0407e86b1028e01f4286827d012212f41518313019a033c10784db0206132426c867d157a0fa2189c35902860c0c26884c70c961e7a151c17f072d09f62898259913a4fb4158864081fb0d6428393cd08d21284361900515f605fc25494510932132426c84670d7a15ec2c095fd085e03f40f741c5862620f47a341b188661a2425984810c86144c44e831527da17fc21580910c81023e383850d096611640dc9397283e1972017c345005e0a14a4b81bb038900be0178701036202c435782b72d1e0a1c27284c70fe203c4a22808e842b13d428a889b113a4ef49f683df107a0e24b3a8ff8811f1abc15b968f2cfa0c6414386312572083c2fb808e836300bc0d884bb0b1d06c601784b5068a00bc35788b70c3e09f427782a30e020adc28684bb08b2534c28b889d104617fc15b83590e6a198c159831905120a1c0b580d3041e13940d884d304b210a431c9083012219ac1d382151c310f8e3108c3e87130e247c043218642311a1efcf3b2cea3c82154d11d08ba4be2123c8c7184108f66988d2f0b9634fa08fcbc72a9a2ed2017c1470a1a1e54017807d0e02047c023c7070a1a163422b8046823f0d1427787570d5209f43ac861f01a606c4383873f06b2049c286811f0372163c2ec93cf03de0aa41928201048e091405585b102860f7c3e841b98e0e4e5c9929345057e08f208fc6a904fa) (q (ReplayFast.packedGroup 6 0x48c0ba8deb1bfe37e44f18df31bea053c0c8854d1e2242e443795f102262f3437c85ff1bde1b5c36d863b022e111c05c8387081d05d69e1947b1c8e382489e814f0f1215340588c4b0f52491a091c4ab01fb13e401180fc823f172ca3d8e4481fb047c7028045808a01ec09180fd005a04f421240fd8246011403d912f005a05d46638cd10a9a03f46654175827a00b425592412b5e144c0ba889b0a9a4ef4672883d19b905d60ba80fd19be053c5d4417599ae053c5d14123824600b40228425024600b4022807b02c63334a7281f1098605d488e85171a2610ec67a4175913a229c9f687b5250a45641118c7282c700b40ac93b70045056617487bf22e615841408cf282470114085c02d023e336207ec43b03a503de20184f927b21f54427885127864fb49d6813b24ee015c07f80a1012a043c064879d0fad011612780fd09f201ec02280f702163e540a7854d18ae15947fa410b89f20dcc1b6810b029e3e0a085cc250a9a30fa07bc4f9046256bc289889b113a4f0c9f692772396028407b814f1f362ad443780ff01e103de62e800518b256d48ac8c14808b03f403d8045066e13e4ad78513113a4fb493b91cb250a0284083912f09f2144c44d93c3113a08c407b814f02161ce41ca80f0821713e4289889b278605d479640f781ee1534616893f01e103de623894901e1011627c8513113a4fb48e5810724ee028444d93c32b5e03f4118804501ee053c7da8acb01e103de633896701e1011627c8513113603f403d80f7029e042c0918045050a0d4c23e8f8e824713e4289889b278656bca3d817e8217053c1188485021613e4289889d27da0cdcad08cf700ae048c0b18ad2821713e4289889d27da472c08392770142226c9de95af2a9a568467b8ad30f3103de27c851311364ef4ad7800501ee312c248952d22b2307207bc4f90a2622749f6927701424a148e5889b278656bc118810b22b203da085c4f90a2622749f691cb020e49dc050889b277a56bcaa695a119ee25c43cc40fd849e01ec09e84f9021656bc07e413d86b604f207ec0fd029e13e4289889d27da4a147bc828103e23e446858f2081fb03f4612410b89f256bc1ad807b021604f63bd86af222619fcb0484c70eee04f42bf82b2821713e4289889d27da226c9e1807b0216053c0ac81af1a423e840f8947b1e5106be44e93ed250a053c0d78f7d1f3e07c42488f26835f22749f69285113e1ebc0a7835b068a05fc24881af03e23c7a0d7cf1d29da50bc8ac86890d92188c6b7419b8a1a12f20bfc89b278613e409c813b113a4fb48e5810724ee02841188ab90f31056644e93ed2396041c93b80a1250a226c9e1810b029e13e4118828115521bcc09c410b89f256b41ad928502161dec3579113043e19fcb0482b3098e30842bf81ca82170014130824718520a040f88c4b0922303203dc15900f6023e0168c8e80f717c40d7833b00f613e40ac808f046206c40a78e131c1a27a4703819b0c3a0864099810b02fd06c6047815917a905fe08380f0822b2364704407b8be206bc19d84f902b2023c289889d27961d3434481b1029e01ec70689e9022a05fa0d8cbdb12562f3c08a8539179906be0ac808f17be053c70890430d81064e25d849282b300b40ac8193011e2e940a78cd926d6340a0c9c159005a341a0c0c4f90a26227444d8cf72b420e543f1805711d105d6a3d84ab1f45058e39c839482b3056427c8513114e1ed444e93ed11364f0c047823124ee472c050817518b625ac08393d9185603c463480fd09f200b40b1878304c2312ca3d85a7050a1304a9a93ab121505d6127814f1f19056604784f90a2622749e58339112a1b040ac8c57029e3e520acc33909f2144c44e93ed27961d3c36091cb24ee082c44a889b27860a448d9810702b2053c7d681751f623c4485c83770de105d60a784ab1f3e51ec2928f2682b31cdc613833d2c85047e0a780fc811f05d408f84f90a26227444d80dd08060564047853103020a140c9835308fa384a0c9c285067a0d340c7d61708fa39620c0c4f90a26226c9e1947b113a4f2c1588dff1bf237f404e8739088e115497e833b0ace021a047c0dd0956023a0acc11f02ea03740ac808e82ff14946f5415989f2144c44d93c301ba100c0ac853128f6157c44e41758352047a0b1c50d0f9a055a0acc7cd1c09047e06e802d0bdd023e04780fd84c20012063c4f90a26227439b833b08120e540c4408f81fa13e4289889d114e4f2c3da811f27b2023c063411f89f2144c44e93cb080601ec06340fd805a03f437b8c8f2b3e1fcc487870481fb144c44e93ed279603f408f95af1931047ead78917193503f6acf8c9081ef08c460a893b1822041c1408c1d01e321bc3cc95f081cf4f2c94c8552818f56bc70840ad8bd607e2047d5af00f7381c48b8e0e80d30d7c07e404f813a026c64640459e5a16fc882404189de03c2004c0090bea481a004c00915ee4bba004c1d703264c02002c009005a1434002952511310016286802d02ae00240028231008201a402285e92bfa0fbc1f383bd0952586ca35836f01ee1984af7924101b602b417e81ff0a26312c44d889d07aa4ef49f681c4808b143401681570082013c1b78044809f12a41de8005001214340168157008201a41a2873f0462142c1b7804f03a20fec124941f049a01ec05884570b1a) (ReplayFast.packedGroup 6 0x2c425d857d11d500f60108291000a022c032802b192d008601e8021008a0a44002802d042e13d467b85130232229c29287b527b23c7a01ec291004200b40a7800500ca085c8f6852500d10086022803d052200140328217008e01ec15c84f50a26229c3da93d9113a4f2c9f6889b19ee044cad080c5018607cc821806d004202840738fb70e6e4bf4347818081cf33dc08995a10186044203dc047008a00f41488005042e019427a8cf70a26046445387b527b23cb40808f2a808f00f4002804706960a1419e829100ca085c27a91ed0a26226c44e847d029e585c6344047808a00f4148800500ca085c8f68cf70232053c60d81011839011601680e70a4a039c022803d0522001410b84f50a2617c444e889b050a3844709812d2c2d011601e8291000a085c88e834b067a0a1444d818f113900f61488005042e00b401e804509ea33dc2898119114e1ed49ec912f1e3d01161488005042e019467b8119005a011429b912f1bf2181c6ff40458522001410b84f50a26226c9e18cf7023200f4016912f090a37bc6fc870d022900f60a7803d005a1534357834505220014032821729da13d4289889d27da33dc08c91ed250a304201ec02d05220014032821723da33dc08c912f179900b601e8291000a022c0238217223a229c3da93d919b2053c1488005011600b4023821701fa00f60238044805b01ec01e83e50bfe0a440238005042e13d404585131142229c3d887b5005a4f6467084b319be05c466a407b852200f40728047000a085c242808b00f603da023c291000a085c27a8513114e1ed444e93ed00ca33dc089889b2b420314061813d008e00f42378159026500868218021239649dc56785de82670a448218021026204cc50785de82b34f64278413d829e0a44002821709ea144c44e93cb00ca47b419e803d008e11bc09e94ed0d1205649418c5282b32f7c4958188827b33dc08c91ed183624ec0c44047852200f401680e5000a0194237821709ea1214ad0851319ee030c44d889d114e04649e193ed0f6a011c9ec86dd24ee02840d84047807a0394073402d829e00b201ec291000a085c045803d223a229c3da8047027a4f640ac8cd8827b0a44002821709ea022c0a78023191100f609e8291000a00f4023821709ea447445387b527b2053c1d84159829e011a088c7391e221b5c0c0403d868a0a440ac813d000a085c88e889d27da472ca8d816b1e7a1a24142804700ca33dc0a792770142229c3da93d9113e1ebc411889b277a044cad080c501860cdc0f981631f1e0d5c16c86c91f120444154821303be3e2c38c85c30b8a00f20b1c6072a5a3eb20acc13d052200140238217223a33dc45381190f6a4f640a78f1e827b0a440238005042e053c27a80231c09047e44584f508ba123421d812f07e61a7c3a2886b0b7606fc29e94850d16042e1c282a881cf0a44002821719ee04646f840478522001410b84f5011600b40238045066e56bc5d58ba708122eb2023c02d0522001410b84f500ca039c142810b023e447445387b527b2011c19e839c823f0b4cb1c410ba23a47b444e8bd717ba562c5ef40e7a3da447467b889d02324f2c60d8c15122e3062034ccf70232304a016c291000a022c2868157005a0a440028217090a10040aa80690b5a530479e40698c2e09c2016c291000a085c27a808b00ca00b402295af1749011614880050116323a016c4f5005a342cad78c12805b47b467b81191799001602284b5008a01a4002802d023e056413184a1021634a468a95f719f2039c943410b808a01a4250826302b2047c0858005005a058cafb813d0ac2039c47b413d99ea04f463941639a2e04f463f4159821601140348005005a326413184a118d604f4649411f805a01140728005023e334c08584a100f622641af850d02c61e5208fc02d000a042c02280e5094201ec44c806906be1434131879514b612cc0ac8cc919a21104832406980d2042e002810a81fb13d488e85f32b5e22749f18ba881ef039464c8c89190e1444ada8c9c800b011425a8045052206bc07e800501ca047c237823101ed04f617b8222823f13e4148846f0a260cb444d889d114e4f0c9f687b5275a047c7758e5505e6350208fc4f900425482002c0fd027a06bc002814f09f20c0427c85131136229c9e187b5047a047c5188eea81fb13e42898045000a053c0d7813d02fe0a14072835301fa22749e58f8d2506225434488a30aa63df207ec50d0f2e13e469880fd1c223824b64833b223a232c44e8e0322ba154c155800882ff00140a78045027a05fc27c8513113a4fb444d93c309f211bc1488337026604c40508095036304ec09c805701fe043c3eb874314ee046455c4021a7861cdc09d815f004106be131800482ff37ac6858e08800b011425a8004827b12840224005800a13e42894005805a1434324800522b205fc44d93c3113a04f427c8045035e51ec0dc41afa7964fb42d3959f112a305a0bfc00504c2381209ec045005a143409e81758766055a09ec04509f200b4286813d0c92011425088990f42226c9e1947b000a039428681750a223c7a0bac2610f2904f628a81238966163a047c32b26d60df462d407b8ac228cc3df4045808a01ec04740fd9c1e384c1ea8e0880f713e428988a70f6a3d5403d80fd225e04f427c8513113a21f444d93c3008a))))) (q (q (q (ReplayFast.packedGroup 6 0x3dac06285c3052e19b4337863d0c1e1a3429e86cd0e3101de27c85130c0e03c2034c0f10dc5003603480cd09f2144c44e93ed00aa0032034c0551f12015470280cd00aa00dc00284b300de128476b80691f0901be2208f6a80d313e4289889d27da472c25a927709660254050833707fe227c3d788a10f6221d440b883308de098c5568f6b1f1635c42e1816d271a0bc403483db0cda183c30293a100de164403b40f191364f0c437889d27da0cdc8e59277014203fc067d3c30e72057c07840cd80aa000466c408f89423372034c16d271a0bc4336940f03c2181438f859507261b344044057896a32c202ac03700aa11bc27c8513114e1ed444e93ed19ee56849ec802f00ae00144ee93af2d2600e407f810f01021bea02ac03700d20004047800100aa12cc205408f896633b2034c0010906015628b8055114e1ed40008005190a12d48008c9880ab015428b403780d2000466c84f9006d01a62f880690002323c02a851319fa04f42b084ab1a0901a62f88001000a32f202ac2bb114d00de289889d27da00dc025c7a31f0500de0028ed6805f0ca43604001828e0002006c7ad1eed0006006803700d2051407e8001084612d428484a100aa03342768741024e012c23c848109c60ff42a885f70eb60c24017404b80d2128425a80fd0846033c0bd8001028a1634058850d0966114c0028517113a229c9f687b5011e0a2c107804b023a060c13b411d80020514002817503c60da408e82ef1f8259d461b411d97fa567c6ec408faaf205d40db81e280ab1194a894001828e01a42508000806f05141394001800200360a280fd00d2143421184b50f2e11949664001824607fc0a28273046203f40b8800d00d2000409183ff0a121d040a2846f026a049c28684b308b2023c28b889d27da00dc09b86fd256610acb22816509b2105a01bc6c9000a55e40ba844b256e4a2c8fe9331266e4d1407f8055006e0e341a4885d10c64cec32c838f283a10c408e810f044e567c700412380d20514091812d000a0514034850d096612d422c8797298e4d12096c14500d2048c03480fd000205143d384f5000a05c428a88a70f6a05fc045812d184505fe27a8515114e1ed4006800109d614243a0850d09661164047817f026e1bf49598f0b02ca45520bfd57902ea05fc60f408f824e0e6c23c84150902139404788b682ff2ff43328c0e82eb02cc1a483a682e303f40a2951308ca108a07ec14700d2051407e831682d72f8421e8e2c82c700145f08e2d1bd20406251851481fb01a4080816301fa110c2598e1681fb051c27a8515114e1ed444d93bd02c6001407e816b066605c40ba876f1c0905d68438e0e82e30ccc1b38e1282d737a44218de482c70c44080c101028a2f52080c1470202058c07e816b028a31443b78c2282d705140348005096606ca0b1c101028e05142288c2282b3203c08e4101828a315207ec4b500d103de1658c0081b30b9436a93a0811f0c249d3406981b2040404780d900d205140ac80f701fa174405b8485011604d45eb895518b22fb417793d903e65a543ea884f014202540828829047e08ec31c9513058a1b2460a842d033a1b4a0acc4ab01ef051418687a6811f036408080d9028a001404784ab189238bcb358ef905de4052047c0d9028a00143d384f5011e03dc1888ddf1c820bbc20f8e3e81ef00146018c5901cf044488e408f81b201a40a2808f276a0c2c71f408f97ae315c3f7808f0d9e30fa06cc0e701b203dc09e814709563e2a06cc32d01b21a04045413d8f464fb444e8158825b4f648008bdc81b3039c0a280690ba212ac096813d0f464fb444e80d91c6e056625f855481b31e8c9f688510cca0cb41d780d91e8d04f6002830e826700146ee412d808a1e8c9f688510cca0da417780d91831045637f8f3482230bbc82840e7828a04443d384f5223a22749f687a301cd04460888145000a0d7c03e84f5223a22749f687a3065a0df42794111828a0014625911d113a4fb40888147117104460a28c4b223a229c3da889d27da00143d193d9179501ee17787be80d301ec0348101828e3e0a03dc06900f603f69da8e2e80f701a40a28c4880d301a403d84f70a6a03de00283b681cf051c0028bfb2b5e375a03dc1471f1d01a60348703011501b69f686f480d3051403d817d065a0d7c002806900da4fb4428889d223a01f40738e3b09ba0ebc6d283712061039e1f5851280f705f4002806927da214403686651e9501b60028f0080d31e8c605959f1bd1013e41e93b90cc901160028c00807b30246028895179500b6244825480430db45d74005805a0a44002803d0042085c27a808b0a26229c3da93d919b100b60a78291000a085c016804501160cf40348065007a07cc01084f50a26013c44e88810e6e0ce4182915c80d31e0c1a89609222619fc26382712cfa072a027d5af175901160108291000a085c27a808b00ca144c44e93ed0b9a1bb201ec291000a0084045803d029e32241868216807b0a44002808b0a1a055c0108291000a022c5cd802d0a1a0cf401e8c9d0f060d440228c9b05220014045802106761cdc016821709ea0194289889d27da4f2c97e915d2c2e4794b6090c10d12159c13c8c870132024c159881d03ee011c25a8c910d1e11c4083819f03264c62023c1e72d1101165cd86af02ea06442a68c91009e) (ReplayFast.packedGroup 6 0x63c00c804900a3002400683410ae2063c2d983bd0a1a116401084eb0ca61dfc24080b2809316cc71d87f51c6d00fe0e080e0807b53f40674019801212cc0c7803d003213e4618836d1f9900f600c818f09f200142ab803d0042314427c85570a2622749e593f3180100f600c84f90aae0cdc0c780050a1a008401f8c6112d6302463283730dd6170c6228515030622744508109020a191c43a87b10122025401e81c901a100f600c84f90aae063c010803f18ca00146048c61001217a45e2803d2b0900fe00c84f90aae0cdc0c78009001a00142768051007e151c329877f009216dc35b80ad016a4d1414d8182807f001400680090032063c01f805109f2155c19b80690306144c084889b113a4f0c9de93ed24ee025403b895f18c6199c1308bf080ef006427c818f00d2144c44e93ed24ee025404888a10f6221d4002800d001200fc02883370306041408481c90aae143422085c300ee0c844b880d181a20e0ca09959a81a3113c1ed406989f2155c62f8c6706f601a2028c4ed068213e42ab8c0506e611045ff80510ae2151c329877f09020124059403f801213b40068341003213e42ab818f000a17a4aa980d106de00fc2a380490b6e02d49c4816d038d00fe2f48019031e00fc1188270807f13e42ab8069007e144c0788bc680d313e42ab8c5f00d2319a068c5e91766301460385c9088201442a3877f00924e22056d18b016500fe0b685c908c500f6286918b2ae2062c363818d0996004c29f96d509420ee4328845b074d008625a80088033002425980011a0600640c78001004233bca158ba08043063c000844105ea17ca00cc00d001213b400c877f0ca61adc0c780010722151c02483b3090202cc6744019800200340c7803f007a110428b889d27da02b400c8261004102b627b86ec804300040c7803f007a00842e6836d173900f65d48d2708861f2a00cc001031e00fc00c80ad0882171c30a8d2d007a2eb201fc03f174100660c7800d0012000400283b3068213b42f4955300320344ac28b9924ce56ba068cd2b09ee0db45d540b18c0632ca056d26718fe1c446384031888213d4a9580d8801300c40048e2e80b74f0caf880ad0fc5014e21e95a8808b0dfc710404182d6058a01bd3fd00b500c601880090a4604ca018c12d00130024018800119fa13e41b69012806300240c78c48802b167c6534009802a00240008005006200dc09e9028806f139c00a403189ce06a46604015831e00542918044802b00240c78001000a0102004c4bb0002001400a8009006206a4077403180a6002600a8009031e00040028337006213e40588c0708123022018c037173d0056004818f002a001400080d100620cc4191813d0162111c69140d197422ff419b80b1821a060a00ac01500a7110c1914015801a00240c78001000a14340cd80530efe0c74277845b0ca202c49278b7309f2143c44e93ed0f460052029d1e70082144c44e93ed0f4601466058077180901065cf813d175500fe6788ced007b13dc1b640319dda2ff465c84f906d900665cf83ab198900565cf825717fd00260c78001002a0cc4004810d27fe060c2f9401787ae4472004c4ab001a1e241a080150e1e063c1af80010a1a0024018801903de00fc3518727002e1d6422d8651007a02d200bc427089a005a01fc50d0eae00fc2778650807f1d5c99584ef08b500f69c4929703b24d1200cc7890a1a175c399801908b619449954031801a1e241a082610e1e0004002850d2316079c0f680310eb2116c328922926ca4c940299388806300148c5850d0c3608b4068858f08b2053440d8c30801300343c48341002a063c002850d0b6a09c4004875908b6194414a4009801a0d043c484ab00121cccaf480410ead002600683410f12063c00285b5002a00042868009002e087c22d857d0ac205340794017a48214d200ac18f002a12ac002853109ea447444e93cb2b5e00f200ac00d0f12063c00080050a1a038c0e4826100ea005422d8651016200fc9699229249e4a5ca5d95a100a200c404080ff126e101200ac18f01c600343c4834109de00643ab8727199e00343c4834109de1d5c393818f01c600642eb85490a960dac13084ab0e1e00cc0008005002a07bc2d4844d0b1e064a00ad18b03ce565400a8017040a0a3c19291a7212645a4029912a8327490403a850f11364ef408794bb066e301460582c317f1038e255800d0f120d0400080050a1a16d4138819308b6194405880b524524d1492781d701c5064e277821f0eae4904399800917660db46ac418f829e00320c1c4f9281a144a01fccc1197600fc03a418189f211820bfc43b0bce45da0bdc4f70ba905d66928d0d198205c626f911c80df01bc7c441659f3604f47da4137a7fe3e3209ac0750f4639ea096c001191d048e2ad8c98823b12cc645410f9982331402d8074820313e4066c43d020101563cd8768801b0004286800d02ad00de09e88bc801b01547c4800d019a015401b8e04814320142e1840707a6122c1d4868d0e3100de27c83731eed00361ff800d019a015406e80a1006e3e22050c4f90a2622749f6800513d2375c6e1854525c600e4ad08cf701860b3a01bc0cd006e003402a800509663b5c25a80a101fb12847c240a19f1601bc27c8513113a4fb493b80952396227c3d788a10f6239e40df95a1155a)) (q (ReplayFast.packedGroup 6 0x341c25a8cbd27fe33f201bd1d5097611fa01ac007006a13d42b0800d197a1f54086849f19f900d61968d03014a4b0a003c00104be053c0038f8b0be2001c03b4031832e0b8c9864007829e001c03a803509f200c40008269006e0034685911d018e568467b802311362274450889f018a030c0898aad1f123e3478f8d7127da1ec43d7835701ca1714a178f830d92047c38c854f1eed00de27c80231dad00d60a78007028a33640a2830d001a32f2003c14f006a00dc09e8333003203740038f8305de00f4b4a87d5018a030c084810520262c343a1870d2ab100de09e8e9f000f12cc0034035800e051409e84b319f900c60a78001003203742868795006200d403a8037001a3b5c27c832d007e3c5453792c3034210ec78c82291ded00fe27c848f1dfd00de88e88a70f6a3d540474035806200dc7c78031006a00dc2868795000200fc11487a51076086c73c403789f201ea01ac0e7011d00c6018807500f200dc01a4079828a330465b84d5198900de0188145061a01e2018c0a10062051466f8ca119ca338c01b93f2806302847ce8030814314343ca80010452029c44387a50a2a226c9de80a10eca086c0a28ca0814f400442793bd014e051468440a789ee1d940a2801481430514672403f955a00fc7c6408f87aa3e3a03ccce5196e0f540064071828a336201ec4f9053d001e0a7803d000e17c47b5403d800e051467440078002097c0034031828a341a003c14f000e3e2c2f8800700ed003e27a911d00e21f92003c007052200d4028800f223a227445393cb0f6a00c401e80c70be23e3201ec001028a0d0c0598f5525fa337c344826929da31bc1758cc6806314340188d0b0be23c7c07284bc8063051488e88a70f6a3d5466c400781ba051400380310be202c403a8edd148a058477040318062145c2208cdf1a4a3e746604031913a4f2c0188cb727e6338a018c8a70f6a04448758cc2800f00c42f88ed7000e00c42f8813d1e3e3e0c68580fc8063001c0a2803d113a229c9f687b51eaa32dc66f8327198e00c4047403d8906145a003c03d0be23b5c06e800708823e22003c4f90a2622749f692e30a8a00e409e889f0f5e22843d888751136006473c8aad1f123e0cad08cf70942020406280071f0a0a5c3e180a707e6028201ec14519b20cb401e8cc108821a7201ec2ef065a00f4000807925f60b1c2b085d480f30bbc03c9064816313e4289889d279602c2059cce3065a0d8c1348c7e81634fcc7c6409f89ea0f0201ec00104be053c01e8fd3007a13dc0688e8f1ee218cc7f04077828a341201ec00104be053c03b803d1f6a416422080e2807b01dc01e80dd028a027c7418fb11f6e2b4c0b08ce4813f0cb405886c1013d02c61778f9d0f7e13e40584077807a01dc0a280b31cfe0dec7d640b389ee0cb406c80b3019e01d2059c0b3088240a2067c48f205101de27b8077028a01d40678607018e008c7d7407789ee144c45387b5113a4f2c80093f31f5e06ac740403d8a1a1e540008229007a01dc0708fb501c71b640a28d2a81c300042868795045200f403b83470a2e227445088a727da1ec43da8f551f623e0440285ff28461d54276868902ce3e6c0b2810b006900f6000850d0f2a08a406e80d1028a038401e807529fa3eb42f88d22807b13dc28a889d27da226c19980d90a8a4b8c01c8105007a52e47d640e1886a1f9a06ccd2319c2123c65840d189ee03740a28513113622749de93ed019e33dcad0952d001a034403a85f10c0e3b72068d3bd27861ce4199854525c6057c0408039020a199c3cc40cf89ee144c45387b511364ef406790011086085c08740cf99be181c650409f998a027c27a800c81670ccca5c40ad99c21fb4694409f99ca1e3c6964095890a22d203bc83f102501a61ff882a80cb10fc2564051890a027a007c291001d011627c80fa808301d47304019840e0062006c291042d002614880648003001400c8001001a063c0228051191e13e400480211796010448687b3104901069f984bb17b9008621e86708013006400080090042063c0228c8f09f2003402880050082145444e93ed27965b1497e8bcb0d2a12d45ee4051800a326c5ef81011bcd011600c80210002003400484b5000a38ac6ed8c8d030238a2020c87917a6110c70a400d801212cc010850d031e114c006800909da01043bf86530d6e0ecc00c858f090202cc70b404180a20064010818f09f201040028bd5008a3772028c0010032323a010c049031e008429884a10011008600484b3009200840048019000a376470e855b096a386a024c021001200640248e17093a38c2024c00d001200840008019223a226c9e1811d28f601243bf80512c7212cc6f6816f1b890146010818f001200642598bd080930064004800d00420ecc88e889b277a38dca9684b31c3d00860c78009009206e400c80511c6a001400c80691bba063c2d984f90a2a22749f692e3020a04242a288a10f6221d444d93c30666008471b85c300ee1ce490090b92be200f40af85910d9618ec06f85eb07b6503c39640778032002402484a11c8d01a60048049000200642508c92809300840c7800100320014024806900ee38e427a80050b6639441e08de280ef447444e93cb27da0ef4002850d0882116471c833b293a47942ff80910a4204846ee4069990a048c64d40498042) (q (ReplayFast.packedGroup 6 0xd6c09480350042001c2b682b500f6028488e825b113a229c9f687b500be3e2488585cb1b75017e60b8f272cea3cfa01ec7410062003c002835b025200d4010800700ce07ec1a1850d007a011e03d81270a1250b4023403d807a00c400780050042001c2b684f500be01ac050c1fb06b614243a081290c56166c272406b8b1a475202fc00f000a00f40188021000e15b488e80050042096c15a874106b604a401a8005000e15b444d88a727861ed402f947b1fbd017e45387b51abe088c7a3403d8e8200c4007800506b604a401a8021000e019c0fd83430a1a01ec0938509285a00f4023c04701f21252023c79701564b34abc8168807b003c018800506b61d04094803500420ad412d8005000e15b488e889f0f5e3c7c7c58005000e15b436a82111ae100d61a18103050a546ca9a8184801f00dc007802100920eea007c00f00423b5a018c037001e022c035402587e64fb408386c5023e1b34396400f80f600d4148800f000200840038031004a40ac25a8291007900960108007000215b427a800f008e05c401284b51891011e148800f0002008400380310ada13d425a8891088e1c0c62d4035804201ec0078035096a001c000856d02e23e0a01ac0210522003c0008007006212d401a403186ba1dec7278347024a437c3738046804b111c012400f806e00040189029001e0284053856c801f017c00740a180623142014c04900fa13d461480cd1efd003e018802101420294000800f006215b497d868900521db481e4029806215b401480a789ea1f62052c02100620294050402980522342052c021009201f4018911d113a4fb446887a32cea3fda050cf9700021e8c014856c806300dc018800101ce15b2018c03100bf003c02f850d000215b431592fb223a22749f680958a8a02441cf405f80be008434c8517113a4fb43b48f76811f1da478e405f8042308a018c03700e24474088803100e20084148911d113a4fb40168447027a3e52018c071001e008414885170002227c3d7848500f6017c97d8689083256c401892fb0c5613bc1a383a500421954a8985190412108c313858303fa018c0f7827480bf00841488517113a4fb402f802c80f700dc035c0212559017e09e87691ef101260338000806304f47ca855904b635ca016c8b9184900963088514801f00b40128021000e0004033800f00f900b60108007004a0004033807d0ab63e2a012c001205e009401080070042019c073807c804b3e34010c00104ba00dc016802500ea022c010877f06a2143402480010a06035c07b845700d649f4063808f173d00b6010877f0a1a009404580750092000413385330ada13d42c6845700d64e2428a889b278602943bf9229268a077463a4025852200843bf834106a2017c0189671029600940164031806e01c4024850d0042017c3bf835107661f34148800104ce02842c6845700d65a24018807b0129017e0a3803700be01c62b6800080bf012403884f500421dfc28680d70b1a115c93e85150002226c44e826727864fb429987a32712029c052805f016208bc5d540b18b8a31dc2598c70814f035c93e80a7045e2fca053c5c30b8a351c2598d4a814b162462885c5177901c6010877f00d7143406b858d08ae49f42748c4e809300843bf82290091011e28483b48043051c00080a5008e00dc0338531014e01d40b8800909ea0084058878304ce01c4223851508aa227445086010c164fb49e584e10c6a205c8f296c125fa048446e8099012604143489335096a0e4c6a58a2910ba1b843a185b900d60792038c0b1096a01c2058c03700ce14c427a802100ea05c42ad83350a1a32c474d8ec31d62111c28a949d113a22842ff93ed10ea479425980911d1e566c1c1876b04ce353a053c07502e2156c01b8bf3096a2fb2023c001014a029c01b80d700ce14c427a8351016252f422384550a2a17fc44e93ed2796479497e80910d1202cc060878304ce031c1598539008e31d4666819724d2037c8fb40c7a97a32f2060d4bd197a14e49e98d05297a31d41758ccc816752f42ad81711a0a12d467e40b1806e019c29884f5014e035c1a884e923da165c28a889b113a4fb49e591e502e64bf404885ff0d1202c466082b30a724f4c6688c7b032e08d46918783008e49a2058c2910ab605d425a8d22814f00dc0538ba5006e25340b040a7806e313a052cea9006e40ac62994bd1a0d023e0608c0080ef168c16d40658b82319a016d2cd0a12049c3a08143003e00b2018c065194e33340188c7480cb13d40478e9f00ca3cec03b8d8c8143242c46986ef098e0be42d482da812b13d45d395a90449023e27a860880f7312c5f58c1300ee2ef203cc30924c901de171821c80df02547da86d51e5900fe9e193bd052604ec11b957c806f053c00340359f3204dc77040078002097c00384bb007e01dc01b803509f2001c00080dd00f23e34037833b0e6e226c44e93ed026a057c0b08f8880f313e43168f8f00f201be037851480f3226c44e93bd27da55f410d813480ef001c25d8037006a13e400087bd0a2a226c9e1803f1eee3dac7c183850c123b5c1a1800d28f60aa43508f1e80e301d49ff8eae807b404c9ff8efe806f17c401ac00104be00d40a28cd9000e01c401b80010c5a00f2038c12b004500d6038800104be051401a403f896a001a01ec4f5001a) (ReplayFast.packedGroup 6 0x3c27b8023001e0054006801706fe00ac88e889d27da151404888a70f6a4f2c004828b09ee1ce419983530a1a00640e7855b25fa17fc01486890d365b54043839b015a083c0a184d305fd00660068f8c802f00ac88e84b5002e1dbc3088c64802f30ac2ad8c28801f005425a800d0056447445387b5113a001c0078fb50fda4172007c0070056156c819400d808e00540068017000200ac00c911d06fe226c44e93bd27da20f40178f3f001e023a00cc02b09ee144c44d88a7277a1ed441e80191819005e004800d002a000412e802b223a22749f6854525c6041401c889b000e143400b8093004212d43ca4021800200bc00481fb068e0d4c15c84ed0a1a1d5ca1186a7100606ec65f858d08ae4b4c992805d02ba056200bc4f70046308a006c009002a000412e80010056447444e93ed09ea001c017800d00421da48058447261612d48064015802a005c27b8513113a4fb43d1833300120004023802d02f61844176825b1b5500b600b84f70a2622749f6804a802b005400480070a1a0004018822901ea1e5200bc071005a00240008017007a096c176803e805b00ac004800709ea144c44e93ed0062059a00ac01509ee144c45387b5003200ac00a802d008f0024018c25d000100b627b8513113a4fb4016801700610056003802b002a13d4289889d27da1da47f8403f800e005c6d6403d800e40fc20f8c5c8057000401b856c801f13dc3ec4009801e00f40158009011600fc00080090116006442b888101ba44742b6403f81ba00042b6801707aa3e0c25a8f8a807b00f416a8008807b00dc611403186fe3de2017c0070a1a11d2006c007006e0034616402b8012022c000803700560ca41fc402b8012051c012c0071f1d0056003801718b9003e0a38008801b001c01b8f571f02014c2a24009806e00346818071005e0024012800f088e003400a802b00ea32cc04f8056802b000422380070d5a00ac6588015092d00be27a8009004a003c223800d000e00bc6628005098a34b422a85150bfe227445093ed279621d48f292fd01221a249e984b32daa32043128cf0805f001c0068009001e111c0178d2d013e12d4695402f804a0024007844709ea011a004c071001e003401780090056001c684402f801e00340178031005601d46598171195100c6006800f004a00bc00092fb0d1200ac03a876d195100be27a8447000e343c3048cc4804b00bc0128070805f001c0249241001e00340188cfb196a00bc01e856b000100c6015803100e900be0038cc500aa33ea012c00700924904007800d081a226c44e93bd27da00bc004802b19f6009401ed1c90b4900960068007001e0124920840d11364ef444e93ed005e00240158d0f19f6268c00288a10f621f4c223965d013a5b1c28280e9017e02ec0128d2b0d5e5b340c84025a7da04bc2dd81bf004900be003810f005e53d4018c37f194900be003876919f500661948366801f01c4006800723ce2ea45ce8031175d003600c8009001a003c2c493c30b5d003e017801900120034007800718c65acc60b8285000a44741ea889b114e317c9de847d0f6a21ec1a5823321d6309a007c00d000e318cb598c17050a257c0048005068631041ea803d054e315c88e845d113622744538f112172568467b847d110a1ed436b86db0c8a0314061811306960e1c007847321d61a2479e8c60805f006400494bd0012181c017846f001a0a440038971007e0624634403f800a001c07284c5183a0884224402f801a002427c802f00630a94a7a402f80120a44028800d000e25c462e8cf7023230740178031000a001c286887b25f6080c354840110be0552017c007001225c4017803182c231a2017c0070442311c006800919ee046460e81132b42030c062911d11421ec444e93ed113625c400286d9001e10040aa86c90b5a047c01e87890dd202a200cc0311d4a01c4017803f006200641ff84470e7201d427c8515217a529441d889b113a02f405c863b278621bc243884907ee017e9f6833325c60e5414b403f80e200c4003802f1d8e00fc759805f1d96001c03a8ec7088e027c25a8ec880bf00640188007005e3b1c01f8eb3088e01d427c80478a1a145444e93ed000218ac04a92fa807f01d422384f90c1100c68f6802f97d600843038c4e8043001c62a4019803200840178e9306fe01d2017c07509f2001c74e80551d8d008602485892786226c2538021277e44747fe4021894e001ca5e900a803313e4010801900ea2fc42c58be8803313e401080310092312c0038019005e310419f894929ea52ac48a95a1022e0e62017c0491896008401784f900625acc39b82d7180a305c19a834b007e0dd2018c007188e302c2c58c62805f070c00740218092312c27c800700422fdc4988bf117d208ac39c9177294a42f441d889b0dae1b6c31d93c310de045c08984872a3e0fd406487c90d3e1ca4306838b014605fa010c021006200f4017800f0766011c3038c050a46315a023c3b3000e302c2918c5c805f13e4003802f188e2ffc3e78c40805f13e402382d7005e3012023c00718160884448403d800e319c62f82d7188500c60038c6918c20b5c62240218092312c00383d503aa5682007c007185a309c61082d717c9001e01087410a1a00c41ad800f000a04a41a181fb000e019c01a8047007a1d04018800f000a)))) (q (q (ReplayFast.packedGroup 6 0x3a3201cc03300a602643be82292892386201ac4a500a500ce06c8c4f2cba3ee2008c011040e00e406c803301320d6c029835f006a30e416e821f17fa12947e784b100fa23f461940358022081c04080d90066014c04c801106b60b7410f8ee724de3f3a019cfb92cba30c2008ce1701be00cc008825b18e1004601a8fcf0066037c029809906b614ec677808719da03741af822310a2214c9e587af218633ac24d807d05be004201ac0df0132014c1ad853b0066021c6768cef2392339c01a834301ba0d7c47380490022061c314825b280e31c404888e4806b33bc0298cb901de3e7404a403380a602641ad853b010e037406f835f016601f40198f55109e4f0ca3d8f2f0a563f3c01a80111fa100d67f18f9d1dd900ce1968033025246c4019947b006a3cba059c0531eaa126c02988e71f9e21449e580b321863f1a059c35b0a763f4204cc0511fa5025e25c8fce810f0364618406d894a01f2028c0511f99016e25c805280a3037c06c8c3100a21ce41968367109e21449e193bd02be4fb467484ff277e01b409d81392afa02e431d80871f8e567c04b8e172d2604c4773809901fe02cca29805a810f0364029835f010e02562578fce80a335ec028809500a605246744095812a0cb4036825b01010256196806d09fe03640298f55109e21449e193bd27da04ec940957d016e30c4364863914063cbc38d8fcf0872567c70b406d89fe123c7434051812a0364060806d01824dac20d80511c2a0e0405f406d883630ba028c06d00a1030606c8c392cba3f0a04ac053012a030406c80df1742597467340df8292014a060cfcf01b213fc06f8f2f018218cc5f3965d1d09030612d80c081bf1c6c7e740c186a645640d680df0182213c9de8cbf25020c64a9c40df81b20d7c17785bd1bb103660a8805281830d94800832b1bb1021e9de952d010d02ce7978353006604a401a4051acea339cb3a814900a10256196949b0f0e1c3c3a38095103e0544a3c80c12cba4ebca8c80b281833b943d18fba812b0cb40a88095074102fe6bc825b1d0902ce61c8bfd293630da04ac0952b9102067e880399f9a4dac70b401182a20d7c1038ce900fa13f419787372792106c1b393eb0b0a45bc42788510c024f0c0af93ed0272479408b8113010200e400883790d8a1d2c00381f9108a2074423867705320a0a050c4b5014102ae199832d011d0296a6180ba813b008400d8024813741648f78f5c812b081c04d95e28107165445f404180821e8c0524047865a59d40988095021a02aa022c08f014e4ffc04e403d82a209a412f826b003600f425484ab0f2e002c2f480450d0a074402340458002195c9cd403d81060d0c134825f04d6081c032801b01ba05140238019008a02fc060832f007a0b9c1b380b32c2e2142022c01700ba008402281a0810f126c03e407b80f6006c04340d381a200bc132802481a30dbc042406f80f61a4c03740cf819a00ac00c82ef005903360078024819701ac179806e819312d405340c7896a028a000c0012821020e00080828037000400d40c580021472005c001001502160008084818700044ff40c1800232b205fc0011d7d02f60009052817700047f540b3800239ba058c0011da102b60008f58815700047f940a980023d32053c0011f2502960008eac8147000481c40a1800240ea04fc0011c8502760008fa8812b0004779408f80023b6a045c0011e25021e0008bd880f70004726407580023252039c0011c1501c60008e3c80df0004725406b800234f2034c0011ae9019e0008db680cb0004810405d80022c6202bc0011e8501560008faa80a700047e5405180023ef2024c7810092012e1ad92f28093201cac740478002367a01fc029003100f60008045065e1cdc775884f02be068475a800109fa0cbcb238eeb022e213c4288379278609fca6f4037800207d2018c0011c6500a60008151003640940a8802d005212d40008151202e00049739010805f00047514029800200a40a89022805300a40178151004100be7ce8151005b000477e402b8002408a014c00102a2006a012c0011899008e3518751290e034a010c001204900660008f86802f0004680401580021862007c001019500360009010801315a4032400789fa164a002d0270003001c0be8007005622ec0008005001209740fd803700ce00341ac800f1e3d001e00380150ba600aa00ac001000a002412e8024800f00ac27a8037000e00541968017002a0cb4000802b09ea00dc002800904ba001c286820300320df4805806908bd00660008007000a002412e850d04060054196802b09ea00dc11092c2802f31a41be905a802b00040028009006e00ac27a825d000e14347db8c2d1f62080c2238f570a2a228444f87d30f5e005435796211aee01cc075401580020014004825d000e3ec401b81fb00ce00341ac800f1e5a00ac7da806f0422096c6bb400f86860734417934b115e5a42006c001006e0014004825d25590006004800104ba003c27b8023001a3b5a007c0071e02003601b8015001a003c004800104ba00ac88e889b277a005c41e889d0032156c27083dd096a3ca200cc02b223a226c9de8017107a229c3da8f2b200212d47b140178002005c015911d114e1ed400c855b096a001c7b286651f6900660038fb70cca3d9a00bc25d0011003e0238015096a) (q (ReplayFast.packedGroup 6 0x51c066800b018a21c43c980ab00320014024807905b61afc79a81bb09a6131c13b93ab004622b2000c145028e009400580c5095605140128147019a002c062835510e201243c980ab0f420074000801f08da050400882db0d920014053808f00aa1e8c27d923480231cfc066802500c6035400884ef00320d9c9f78046803b051402487a1028e033400580ab0032001412582da800b1b2400284fb27761d8a00dc4ab0f2d000e0f580390af200dc02580b50aee15cc2ba85dd0a7e072400d933d26be4e2c98e80431226200432c801d28a2488493c807f00b20114001401d806e012c2b9801b0aee177401e401b8072012c01b85790aee15d42ee8027280258743b38231003a016c02081c9003601c440082bf0b32069200ec0272c3a08c4a00875d00721d9c2bc8037009602d42bb85750bba14fc2ae81c926121edc0148485009a008412d806700c22034408944b112600ec0bb801d26824adc9a185990ce60b243724067a61a4c8495393230e260b0407640618346069c2cc9343057a4b42013c579006e012c05a85770aea177429f855d03920184a2893090f6e00a4242802100ce009c02c926d24f60f8492f4027a61a4c8498f92a70fb64c8c2c882c1004d016602c9223267e01fc3ed939080cf2034a25945f040e05dc01d801d26824c3499f926d256e17b411c82fb0fb64d0a00ec29d003a4932030c579006e15dc2ba85dd03920184406944b0035018601b85770bba0724020805b00c24dd42ca95512581018645291dd010e4af201cc021006e012c2bb85dd009200e4a1f805d80e64d9201cc04b006e17742ed81c90071010602091f0803702d4014801b1226016e9989337010e47f201cc579016a15dc2ba855d26ca4c94995804302ee200432c805b00720174b0e823100c21f6c9bd405d8a024b349c980d700b249f202dc6590aea4e542b9938f0af202d40ad853f0aba4f949c985950bda0164370927d0ce651449cb937b28d20a82025c5dd2acd01163b39400807b00f49af4041a62e021c98d403da6e6021c9104039815e012cb0e4037806e14fc01e8577006e01942ee8038807b57cc03240398a5200ba01bc4330aee15cc0208037007210ac01e8091008a01acaff40398bba00e405d804582a200de2ee8039016630f42ee80b3008210cc2bb8573085600dc611832f012251e48f240378bba02cc01b40418bba02cc04e85dd016605442b9857518a614a4a7d403fa6ca48a40039388806700fc019809f013247fa01fd33123fa001c99d4033a3f202049994031a59e027c95f402182a20082017c02f01060254909402fa43a027c9ad401b80364ddc912808726c100a605a929b0086482a00dc01b26b20254907401b813e01ba00bc0670b9d002e005801580420092005c01b01ba033c00580a50031002e00c801b0042009406680cf00ca0da4428885527da1ec400a8029002e0b1408a86390cda12a40054017804201f400d80190042009406680cf06d221449f68015005208c442987af10aa1ec4032875d00560174016801700da014c019866d0b221b3439085ed0d2e022200bc01b0042033c00c836910a24fb40668016805300a40324015803600840678019004a0da442893ed00ca033400a80298166005e01687a300610056010801b004a005401492fb00b601f43448065019e033400c802f06d2214c3d788550f6221449f6884f278658e4015802d002e17943d1806d006312cc0064029803600840678019004a59ac018401b8052006c25a8525008900a601f80cd00521bbc0ab84232a260b6c05b8639032a0cb41b3884f10a220a49f68241096a010201fc4ab0a4a00fa014c4ab00ea14940144075a212055a029c06d0e3d006e00d8053004901ce914808726f501c69b19379010e489a037d21901064892033c09b00ce1b447b04069896a02c49ff80a88027004c43640678daa026a01bc153004900ce05980688043006c01080650066053c00c4033806e0514033801b007a03749b580c300ea0f648b784fd006601ba01bc03d006e034c00c406b8c2600c2033c01b0042019c136801900ce019401e826d26d60374039803700f501a6036866e80cf0034038803d0146034c259801b00ca019c3cb85e900164d1c00c82f301964dac05e406780d6019c9b58068814708c40a7805080e3053c00d803d0192019425a80a326d601c2003c3cf000d02ce2228006813f0f3400340998796001a04bc3c9000d02561e38006811b0f1400340878786001a041c3bf000d02061e8800680db170c00340238d56008a02cc0590105016e25582c680a71dec042405184de00f413a4049810a009201cc437000d00d600d80cc806712ac04f40098012312a008c12709c602340a140078022001c7b5401182a6014a003c05302a201447e980530292016c7e7835f19d2001c03e8033002218dc7e3401180223f42019c49b00a5001e008832d006a00cc27e800712860f6461c401180a6025c029877d00220d1ca45868903323cbc1af82e90e3a1b540364011802204fa01ac0111d0d00ce01a803300b63f3c008805300723a4425886371d1100e606c8c3100a603641af807d00660cb402d8fcf01be12c40038cef0c6e33aa019c0990066016c7e780d900a60d7c3be8229006a01f40248c351c3200e43fb88512c72450467682ef06ba0b7477f40498022) (ReplayFast.packedGroup 4 0x2014d5f30001009e2588000804b12940004023896e000200fc153000100760a48000803712e400040198032006c91380992455006e003809f270d00669b3921101024d8a00ac08d012e489a007c529000100362938000800717a400185e0800300540688019001e00b4042835f001a03743cb800f02ae000400d80690159006e042835f001a006c06e8797065a1e8403282e106c221449f687a3018e0cb4170836110a24f2c9f6884f106e09ec39b92fd218250acb6091e502be2074348869b0c0204240828093003a046c02f86c50a3e07e436f82cc803b042434d869104f60cb439b881d112e05e436f87c6801b019406e803506be021400e877b019e0da442987af10a24fb43fe8001005a015c01587a3001a12843d086d50966014a00ec03506be02ac042879506ce21449f6801d01161e8c050401d806a0d7c05587fd00020d9c42893ed010a1e5406e802d00ae1e8c027807d093e0032008c5e90006002c03b85e0801717a40019402800b00bc02e40018002051c0054001828e051401280c5096a05140128147001603141aa887100921e4c0008143098e134c0028657003a0b6403c82db063200440da8050802300443ad85fd116100760a38145004a002c024872b018900464018272800b0d540008143028a01246c887a1004a))) (q (ReplayFast.packedGroup 3 0x1c019801100121c54017936880230b040098032801330640598f5c800b000400f8025004201f4006800f004600da000c00d0042003c00e80230036009c0128011000600040048017016600147bd903501b6206a000c00b005a0002001c5a1000500a6011802500524c24929801880634e0c9cb8095246500be04f80992459005600a9387245602549be402b801e00ba003c02b0062001c04092bc805f00e40178035012a48b201cd38926f6025c91440378cea005432e8035811a00ba014c025004e004e014944f0a7e004a00ac015243602049bc402fa6fe020490e402d8b3a000a015d1dd23b202648ef4001815e) (q (ReplayFast.packedGroup 1 0x8c00d8027004a0004002800300610016006801900260052000c0250046009c0028013004a009c011800f004200340008005007e466c16d801b0026) (ReplayFast.packedGroup 0 0x1a000436480290046003400d8001001600aa000c00d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37776 : (runProg 6 (evenMask 217) (s37776,get4 s37776 0) p37776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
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
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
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
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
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
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h39 h46 h64 h76 h80 h88 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37776 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,Z5808,(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),Z4350,(R (R Z6834 u68 68) u92 92),(R u93 Z1082 93)⟩,⟨Z1936,(R (R Z4830 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2736,Z5454,Z2736,Z2736⟩⟩,⟨⟨(R u1 Z195 1),Z3677,(R Z6000 u68 68),(R u1 Z195 1)⟩,⟨(R u29 Z1267 29),Z4476,Z7165,(R u29 Z1267 29)⟩,⟨(R u108 Z2176 108),Z5207,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2933 113),Z5540,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3868,(R Z6288 u75 75),(R u1 Z414 1)⟩,⟨(R u29 Z1472 29),(R Z4608 u120 120),(R Z7556 u64 64),(R u29 Z1472 29)⟩,⟨(R u109 Z2411 109),(R (R Z5287 u39 39) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3045,(R (R Z5631 u39 39) u103 103),Z3045,Z3045⟩⟩,⟨⟨Z924,Z4200,(R Z6598 u64 64),Z924⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4708,Z7789,(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),Z5377,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3296,Z5724,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3527,(R (R (R Z5828 u39 39) u103 103) u120 120),(R u65 Z26 65)⟩,⟨(R u88 Z1132 88),Z4378,(R Z6858 u68 68),(R u88 Z1132 88)⟩,⟨Z1966,Z4850,Z1966,Z1966⟩,⟨Z2769,(R (R Z5473 u39 39) u103 103),Z2769,Z2769⟩⟩,⟨⟨(R u14 Z264 14),Z3761,Z6064,(R u14 Z264 14)⟩,⟨Z1327,Z4511,(R (R Z7321 u75 75) u92 92),Z1327⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5224,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2970,(R (R Z5560 u39 39) u103 103),Z2970,Z2970⟩⟩,⟨⟨(R Z535 u12 12),Z3982,Z6430,(R Z535 u12 12)⟩,⟨(R u93 Z1497 93),(R (R (R Z4634 u39 39) u103 103) u120 120),Z7609,(R u93 Z1497 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5306,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R (R Z3078 u44 44) u64 64),Z5656,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z955,Z4248,Z6660,Z955⟩,⟨Z1761,Z4774,Z7844,Z1761⟩,⟨(R u113 Z2604 113),(R (R (R Z5393 u39 39) u103 103) u120 120),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3321,Z5740,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3586,(R Z5853 u120 120),(R u1 Z44 1)⟩,⟨(R (R Z1173 u24 24) u31 31),Z4422,(R Z6958 u64 64),(R (R Z1173 u24 24) u31 31)⟩,⟨Z2047,(R Z4872 u120 120),Z2047,Z2047⟩,⟨Z2794,Z5491,Z2794,Z2794⟩⟩,⟨⟨Z308,Z3801,Z6138,Z308⟩,⟨Z1370,Z4535,(R Z7362 u75 75),Z1370⟩,⟨(R u45 Z2303 45),(R Z5243 u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2995,Z5580,Z2995,Z2995⟩⟩,⟨⟨(R u80 Z759 80),Z4006,(R Z6514 u92 92),(R u80 Z759 80)⟩,⟨(R u93 Z1530 93),Z4654,(R Z7709 u92 92),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),Z5325,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z5681 u39 39) u103 103),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z984,Z4280,Z6704,Z984⟩,⟨Z1821,(R Z4795 u120 120),Z1821,Z1821⟩,⟨Z2644,Z5419,Z2644,Z2644⟩,⟨Z3359,Z5758,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R Z5954 u68 68),(R u1 Z104 1)⟩,⟨(R u88 Z1232 88),Z4452,(R (R Z7067 u64 64) u75 75),(R u88 Z1232 88)⟩,⟨(R u109 Z2110 109),(R Z4899 u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2846,Z5516,Z2846,Z2846⟩⟩,⟨⟨Z357,Z3842,(R Z6216 u74 74),Z357⟩,⟨Z1414,(R Z4575 u120 120),(R Z7500 u64 64),Z1414⟩,⟨(R u109 Z2326 109),Z5265,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3021,Z5606,Z3021,Z3021⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4034 u120 120),Z6556,(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z4686,Z7745,(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u49 Z2524 49),Z5356,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z5704 u120 120),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R Z1011 u24 24),Z4320,(R Z6793 u68 68),(R Z1011 u24 24)⟩,⟨Z1847,Z4812,Z1847,Z1847⟩,⟨(R Z2675 u120 120),Z5438,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3424,(R Z5783 u120 120),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3496,(R Z5812 u120 120),(R u1 Z9 1)⟩,⟨Z1101,(R Z4356 u120 120),(R Z6839 u68 68),Z1101⟩,⟨(R Z1945 u46 46),Z4836,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2743,Z5458,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z221 65),Z3715,(R Z6012 u68 68),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z4486,(R (R Z7216 u74 74) u92 92),(R u93 Z1287 93)⟩,⟨Z2208,Z5211,Z2208,Z2208⟩,⟨Z2946,Z5544,Z2946,Z2946⟩⟩,⟨⟨(R u14 Z476 14),Z3876,Z6378,(R u14 Z476 14)⟩,⟨(R u93 Z1485 93),Z4618,(R Z7565 u64 64),(R u93 Z1485 93)⟩,⟨(R u109 Z2424 109),(R (R Z5291 u39 39) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3049,Z5637,Z3049,Z3049⟩⟩,⟨⟨Z928,Z4210,Z6608,Z928⟩,⟨Z1730,(R Z4716 u120 120),(R Z7807 u64 64),Z1730⟩,⟨(R u49 Z2576 49),Z5381,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3303,(R (R (R Z5728 u39 39) u103 103) u120 120),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,(R (R (R Z5832 u39 39) u103 103) u120 120),(R u65 Z30 65)⟩,⟨(R u88 Z1136 88),Z4393,(R (R Z6862 u64 64) u68 68),(R u88 Z1136 88)⟩,⟨Z1972,Z4856,Z1972,Z1972⟩,⟨Z2779,Z5478,Z2779,Z2779⟩⟩,⟨⟨Z292,Z3765,Z6078,Z292⟩,⟨Z1342,Z4517,(R Z7326 u75 75),Z1342⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5228,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2979,(R (R Z5564 u39 39) u103 103),Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3988,Z6444,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),(R (R Z4639 u39 39) u103 103),Z7625,(R u29 Z1501 29)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5310,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3083,Z5660,Z3083,Z3083⟩⟩,⟨⟨Z960,Z4253,(R Z6672 u64 64),Z960⟩,⟨Z1773,(R Z4780 u120 120),(R Z7852 u64 64),Z1773⟩,⟨(R u113 Z2614 113),(R Z5399 u120 120),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3327,Z5745,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R Z5857 u120 120),(R u65 Z71 65)⟩,⟨(R u88 Z1179 88),Z4427,(R Z7000 u64 64),(R u88 Z1179 88)⟩,⟨(R Z2053 u39 39),(R (R Z4876 u39 39) u103 103),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2809,(R Z5499 u120 120),Z2809,Z2809⟩⟩,⟨⟨(R Z323 u39 39),Z3817,Z6152,(R Z323 u39 39)⟩,⟨Z1380,(R Z4540 u120 120),(R Z7367 u75 75),Z1380⟩,⟨(R u109 Z2314 109),Z5248,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,Z5585,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4013,(R Z6528 u92 92),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1552 u78 78),Z4662,(R Z7724 u92 92),(R Z1552 u78 78)⟩,⟨(R u113 Z2511 113),(R (R Z5332 u39 39) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z5685 u39 39) u103 103),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z989,Z4294,(R (R Z6730 u64 64) u68 68),Z989⟩,⟨Z1828,Z4799,Z1828,Z1828⟩,⟨Z2648,(R (R Z5423 u39 39) u103 103),Z2648,Z2648⟩,⟨Z3384,(R (R Z5762 u39 39) u103 103),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3642,(R (R Z5964 u68 68) u74 74),(R (R Z139 u68 68) u75 75)⟩,⟨(R u88 Z1239 88),Z4458,(R Z7106 u64 64),(R u88 Z1239 88)⟩,⟨(R u109 Z2122 109),Z4903,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2863 u24 24),(R (R Z5524 u39 39) u103 103),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3850,(R (R Z6232 u64 64) u74 74),(R (R Z377 u16 16) u24 24)⟩,⟨Z1420,(R (R Z4589 u39 39) u103 103),(R Z7517 u92 92),Z1420⟩,⟨(R u109 Z2358 109),(R (R Z5269 u39 39) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3029,Z5611,Z3029,Z3029⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4040,(R Z6566 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z4691,(R Z7758 u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2528 49),Z5360,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3245,Z5708,Z3245,Z3245⟩⟩,⟨⟨Z1019,Z4325,(R Z6801 u68 68),Z1019⟩,⟨(R u108 Z1855 108),Z4817,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2679 u120 120),Z5442,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3451,(R (R Z5790 u39 39) u103 103),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,(R (R Z5818 u39 39) u103 103),(R u1 Z18 1)⟩,⟨(R Z1116 u24 24),Z4362,(R Z6846 u68 68),(R Z1116 u24 24)⟩,⟨Z1951,Z4840,Z1951,Z1951⟩,⟨Z2748,Z5462,Z2748,Z2748⟩⟩,⟨⟨Z247,Z3733,(R Z6024 u68 68),Z247⟩,⟨Z1307,Z4491,(R Z7248 u74 74),Z1307⟩,⟨(R Z2212 u44 44),Z5215,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2953,Z5549,Z2953,Z2953⟩⟩,⟨⟨Z524,Z3880,(R Z6400 u64 64),Z524⟩,⟨(R u93 Z1489 93),(R (R Z4624 u39 39) u103 103),(R Z7583 u92 92),(R u93 Z1489 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z5298,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3054,Z5645,Z3054,Z3054⟩⟩,⟨⟨Z933,(R (R Z4223 u39 39) u103 103),Z6620,Z933⟩,⟨Z1736,Z4726,Z7813,Z1736⟩,⟨(R u49 Z2586 49),Z5385,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3313,Z5732,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3559,(R (R Z5836 u39 39) u103 103),(R u1 Z36 1)⟩,⟨Z1148,Z4403,(R (R Z6880 u64 64) u68 68),Z1148⟩,⟨Z1976,(R (R Z4860 u39 39) u103 103),Z1976,Z1976⟩,⟨(R Z2783 u120 120),(R (R Z5482 u39 39) u103 103),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z297 u78 78),Z3773,Z6088,(R Z297 u78 78)⟩,⟨(R (R Z1356 u74 74) u92 92),(R (R Z4523 u39 39) u103 103),(R Z7330 u75 75),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5232,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z2986,Z5569,Z2986,Z2986⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z3993,(R Z6495 u92 92),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1505 29),(R (R Z4644 u39 39) u103 103),(R Z7689 u92 92),(R u29 Z1505 29)⟩,⟨(R u49 Z2493 49),Z5316,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u108 Z3090 108),Z5666,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z969,Z4260,Z6682,Z969⟩,⟨(R Z1791 u39 39),Z4784,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2626,Z5405,Z2626,Z2626⟩,⟨Z3335,(R Z5749 u120 120),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R Z5865 u120 120),(R u1 Z90 1)⟩,⟨(R u88 Z1184 88),Z4442,(R Z7026 u64 64),(R u88 Z1184 88)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z4880 u39 39) u103 103),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z5503 u120 120),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z347,Z3824,(R Z6184 u74 74),Z347⟩,⟨Z1401,Z4548,(R Z7375 u75 75),Z1401⟩,⟨(R u109 Z2318 109),(R Z5254 u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3005,Z5593,Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4019 u39 39) u103 103),Z6534,(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1583 93),Z4671,(R (R Z7731 u64 64) u92 92),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),Z5342,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3195,(R Z5694 u120 120),Z3195,Z3195⟩⟩,⟨⟨Z997,Z4308,(R (R Z6755 u68 68) u74 74),Z997⟩,⟨Z1837,Z4803,Z1837,Z1837⟩,⟨Z2652,(R Z5427 u120 120),Z2652,Z2652⟩,⟨Z3393,(R (R Z5766 u39 39) u103 103),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z154,Z3649,(R Z5980 u68 68),Z154⟩,⟨(R (R u88 Z1250 88) u120 120),Z4466,(R (R Z7127 u64 64) u92 92),(R (R u88 Z1250 88) u120 120)⟩,⟨Z2156,Z5198,Z2156,Z2156⟩,⟨Z2893,(R Z5528 u120 120),Z2893,Z2893⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z3857,(R (R Z6252 u75 75) u92 92),(R u88 (R u80 Z387 80) 88)⟩,⟨Z1428,Z4596,Z7523,Z1428⟩,⟨(R Z2381 u78 78),Z5276,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3033,Z5616,Z3033,Z3033⟩⟩,⟨⟨Z898,Z4045,Z6572,Z898⟩,⟨Z1659,Z4697,Z7770,Z1659⟩,⟨(R u49 Z2532 49),(R (R Z5365 u39 39) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3258,Z5714,Z3258,Z3258⟩⟩,⟨⟨Z1042,Z4334,(R Z6810 u68 68),Z1042⟩,⟨(R Z1867 u68 68),(R Z4822 u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u49 Z2688 49),(R (R Z5446 u39 39) u103 103),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3456,(R (R Z5795 u39 39) u103 103),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R (R (R Z5824 u39 39) u103 103) u120 120),(R u65 Z22 65)⟩,⟨(R Z1121 u24 24),Z4368,(R Z6853 u68 68),(R Z1121 u24 24)⟩,⟨Z1961,Z4846,Z1961,Z1961⟩,⟨Z2754,(R Z5469 u120 120),Z2754,Z2754⟩⟩,⟨⟨(R u14 Z258 14),Z3756,Z6030,(R u14 Z258 14)⟩,⟨Z1317,Z4502,(R Z7285 u74 74),Z1317⟩,⟨(R Z2241 u75 75),Z5219,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2962,(R Z5555 u120 120),Z2962,Z2962⟩⟩,⟨⟨Z531,Z3885,Z6416,Z531⟩,⟨(R u93 Z1493 93),(R (R Z4629 u39 39) u103 103),(R Z7596 u64 64),(R u93 Z1493 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5302,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R (R Z3073 u44 44) u64 64),Z5652,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z944,(R Z4238 u120 120),(R Z6628 u64 64),Z944⟩,⟨Z1755,Z4768,Z7835,Z1755⟩,⟨(R u49 Z2590 49),Z5389,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3317,Z5736,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,Z5845,(R u1 Z40 1)⟩,⟨Z1167,Z4416,(R (R Z6906 u74 74) u92 92),Z1167⟩,⟨Z2043,Z4866,Z2043,Z2043⟩,⟨Z2787,(R (R Z5486 u39 39) u103 103),Z2787,Z2787⟩⟩,⟨⟨Z302,Z3795,Z6118,Z302⟩,⟨Z1360,Z4529,(R (R (R Z7352 u64 64) u75 75) u92 92),Z1360⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5237,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z2990,Z5576,Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z3998,(R Z6502 u92 92),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u29 Z1509 29),Z4650,(R (R Z7704 u64 64) u92 92),(R u29 Z1509 29)⟩,⟨(R u49 Z2500 49),Z5320,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z5671,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z979,Z4273,(R Z6688 u64 64),Z979⟩,⟨Z1815,Z4789,Z1815,Z1815⟩,⟨Z2635,Z5411,Z2635,Z2635⟩,⟨Z3351,(R (R Z5753 u39 39) u103 103),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R Z5870 u120 120),(R u1 Z100 1)⟩,⟨Z1200,Z4448,(R Z7055 u75 75),Z1200⟩,⟨(R (R Z2081 u103 103) u120 120),Z4886,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R (R Z2838 u103 103) u120 120),Z5508,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z351 u103 103),Z3830,(R Z6204 u74 74),(R Z351 u103 103)⟩,⟨(R (R Z1409 u75 75) u92 92),Z4556,(R Z7490 u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2322 109),(R (R Z5260 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3012,Z5601,Z3012,Z3012⟩⟩,⟨⟨Z830,Z4027,Z6546,Z830⟩,⟨(R u93 Z1593 93),(R Z4679 u120 120),Z7738,(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),(R Z5348 u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3208,Z5700,Z3208,Z3208⟩⟩,⟨⟨Z1004,Z4313,(R (R Z6769 u68 68) u75 75),Z1004⟩,⟨(R Z1843 u44 44),Z4808,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2664,Z5433,Z2664,Z2664⟩,⟨Z3413,Z5773,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z164,Z3668,(R Z5990 u68 68),Z164⟩,⟨Z1254,Z4470,Z7147,Z1254⟩,⟨(R u108 Z2164 108),Z5203,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2916,(R (R Z5534 u39 39) u103 103),Z2916,Z2916⟩⟩,⟨⟨(R u88 Z395 88),Z3861,(R Z6274 u75 75),(R u88 Z395 88)⟩,⟨(R Z1438 u12 12),Z4602,Z7542,(R Z1438 u12 12)⟩,⟨(R u45 Z2386 45),Z5282,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3038,(R (R Z5625 u39 39) u103 103),Z3038,Z3038⟩⟩,⟨⟨Z908,Z4190,Z6584,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4702,Z7774,(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z5373,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3263,Z5718,Z3263,Z3263⟩⟩,⟨⟨Z1065,(R (R Z4340 u39 39) u103 103),(R (R Z6829 u68 68) u92 92),Z1065⟩,⟨(R u109 Z1905 109),Z4826,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),(R Z5450 u120 120),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3463,Z5801,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,Z5809,(R u1 Z4 1)⟩,⟨(R u93 Z1083 93),Z4351,(R (R Z6835 u68 68) u92 92),(R u93 Z1083 93)⟩,⟨Z1937,Z4831,Z1937,Z1937⟩,⟨Z2737,Z5455,Z2737,Z2737⟩⟩,⟨⟨(R u1 Z200 1),Z3691,(R Z6006 u68 68),(R u1 Z200 1)⟩,⟨Z1278,(R (R Z4482 u39 39) u103 103),(R (R Z7204 u74 74) u92 92),Z1278⟩,⟨(R Z2187 u74 74),Z5208,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u113 Z2934 113),Z5541,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z3873,(R (R Z6292 u64 64) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u29 Z1477 29),Z4612,Z7559,(R u29 Z1477 29)⟩,⟨(R u109 Z2412 109),(R (R (R Z5288 u39 39) u103 103) u120 120),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3046,Z5633,Z3046,Z3046⟩⟩,⟨⟨Z925,Z4202,(R Z6599 u64 64),Z925⟩,⟨Z1712,(R Z4710 u120 120),(R Z7796 u64 64),Z1712⟩,⟨(R u113 Z2557 113),(R Z5378 u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3297,(R (R Z5725 u39 39) u103 103),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3528,(R (R Z5829 u39 39) u103 103),(R u65 Z27 65)⟩,⟨(R u88 Z1133 88),Z4386,(R Z6859 u68 68),(R u88 Z1133 88)⟩,⟨Z1967,(R (R Z4851 u39 39) u103 103),Z1967,Z1967⟩,⟨Z2770,Z5475,Z2770,Z2770⟩⟩,⟨⟨(R u14 Z265 14),Z3762,Z6068,(R u14 Z265 14)⟩,⟨Z1329,Z4512,(R Z7322 u75 75),Z1329⟩,⟨(R u108 Z2273 108),Z5225,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2973,(R (R Z5561 u39 39) u103 103),Z2973,Z2973⟩⟩,⟨⟨(R Z536 u12 12),Z3983,Z6432,(R Z536 u12 12)⟩,⟨(R u93 Z1498 93),(R (R (R Z4635 u39 39) u103 103) u120 120),Z7610,(R u93 Z1498 93)⟩,⟨(R u80 Z2476 80),(R Z5307 u120 120),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3079,Z5657,Z3079,Z3079⟩⟩,⟨⟨Z957,Z4249,Z6664,Z957⟩,⟨Z1762,Z4775,Z7846,Z1762⟩,⟨(R u113 Z2605 113),(R (R Z5395 u39 39) u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3323,Z5742,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,Z5854,(R u1 Z45 1)⟩,⟨(R u88 Z1175 88),Z4424,(R Z6970 u64 64),(R u88 Z1175 88)⟩,⟨Z2048,Z4873,Z2048,Z2048⟩,⟨Z2796,Z5494,Z2796,Z2796⟩⟩,⟨⟨Z314,Z3810,Z6146,Z314⟩,⟨Z1374,Z4536,(R Z7364 u75 75),Z1374⟩,⟨(R u45 Z2304 45),Z5245,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2996,(R Z5581 u120 120),Z2996,Z2996⟩⟩,⟨⟨(R Z776 u75 75),Z4009,(R Z6516 u92 92),(R Z776 u75 75)⟩,⟨(R u93 Z1531 93),Z4655,(R Z7710 u92 92),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),Z5326,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z5682 u39 39) u103 103),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z985,(R (R Z4282 u39 39) u103 103),(R Z6708 u64 64),Z985⟩,⟨Z1822,Z4796,Z1822,Z1822⟩,⟨Z2645,Z5420,Z2645,Z2645⟩,⟨Z3372,Z5759,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R Z5956 u68 68),(R u65 Z126 65)⟩,⟨(R u88 Z1233 88),(R Z4454 u120 120),Z7087,(R u88 Z1233 88)⟩,⟨(R u109 Z2115 109),(R Z4900 u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2852,Z5519,Z2852,Z2852⟩⟩,⟨⟨Z360,Z3843,(R Z6220 u74 74),Z360⟩,⟨Z1415,(R Z4576 u120 120),(R Z7513 u92 92),Z1415⟩,⟨(R u109 Z2328 109),Z5266,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3023,Z5607,Z3023,Z3023⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4035 u120 120),Z6558,(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z4687,Z7746,(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2525 49),Z5357,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z3234 u31 31) u64 64),Z5705,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R Z1014 u24 24),Z4321,(R (R Z6795 u68 68) u92 92),(R Z1014 u24 24)⟩,⟨(R u108 Z1849 108),Z4814,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2676 u120 120),(R Z5439 u120 120),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3427,(R Z5784 u120 120),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3498,(R Z5813 u120 120),(R u1 Z10 1)⟩,⟨Z1105,Z4358,(R Z6840 u68 68),Z1105⟩,⟨(R Z1946 u46 46),Z4837,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2745,Z5459,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z232 65),Z3716,(R Z6014 u68 68),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),Z4487,(R (R Z7240 u74 74) u92 92),(R u93 Z1292 93)⟩,⟨Z2209,Z5212,Z2209,Z2209⟩,⟨Z2949,Z5546,Z2949,Z2949⟩⟩,⟨⟨(R u14 Z477 14),Z3877,Z6382,(R u14 Z477 14)⟩,⟨(R u93 Z1486 93),Z4620,(R Z7578 u92 92),(R u93 Z1486 93)⟩,⟨(R Z2433 u103 103),Z5293,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3050,Z5638,Z3050,Z3050⟩⟩,⟨⟨Z930,Z4216,Z6610,Z930⟩,⟨Z1731,(R Z4718 u120 120),Z7809,Z1731⟩,⟨(R u49 Z2577 49),(R (R Z5382 u39 39) u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3306,(R (R Z5729 u39 39) u103 103),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3538,(R (R (R Z5833 u39 39) u103 103) u120 120),(R u65 Z32 65)⟩,⟨(R u88 Z1137 88),Z4394,(R Z6872 u68 68),(R u88 Z1137 88)⟩,⟨Z1973,Z4857,Z1973,Z1973⟩,⟨Z2780,Z5479,Z2780,Z2780⟩⟩,⟨⟨(R Z294 u78 78),Z3767,Z6080,(R Z294 u78 78)⟩,⟨Z1351,Z4520,(R Z7327 u75 75),Z1351⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5229,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2983,(R (R Z5565 u39 39) u103 103),Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3989,(R Z6446 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),(R (R Z4640 u39 39) u103 103),(R Z7626 u64 64),(R u29 Z1502 29)⟩,⟨(R u80 Z2481 80),Z5311,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u108 Z3084 108),Z5661,(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z962,Z4254,Z6674,Z962⟩,⟨(R Z1787 u39 39),Z4781,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2615 113),Z5401,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3328,Z5746,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3596,(R Z5859 u120 120),(R (R Z87 u68 68) u74 74)⟩,⟨(R u88 Z1180 88),Z4431,Z7011,(R u88 Z1180 88)⟩,⟨Z2067,(R (R Z4877 u39 39) u103 103),Z2067,Z2067⟩,⟨(R Z2813 u39 39),Z5500,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z326 u39 39),Z3818,(R Z6166 u64 64),(R Z326 u39 39)⟩,⟨(R Z1381 u31 31),Z4541,(R Z7368 u75 75),(R Z1381 u31 31)⟩,⟨(R u109 Z2315 109),Z5249,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3000,Z5586,Z3000,Z3000⟩⟩,⟨⟨(R u80 Z811 80),Z4016,(R (R Z6530 u64 64) u92 92),(R u80 Z811 80)⟩,⟨(R u93 Z1580 93),Z4663,(R Z7725 u92 92),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z5333,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3180 u64 64),(R (R Z5686 u39 39) u103 103),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z991,Z4296,(R Z6740 u68 68),Z991⟩,⟨Z1830,Z4800,Z1830,Z1830⟩,⟨Z2649,Z5424,Z2649,Z2649⟩,⟨Z3385,(R (R Z5763 u39 39) u103 103),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z147,Z3644,(R (R Z5968 u68 68) u75 75),Z147⟩,⟨(R u88 Z1241 88),Z4462,(R Z7118 u92 92),(R u88 Z1241 88)⟩,⟨(R u109 Z2128 109),Z5193,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2864 u24 24) u64 64),Z5525,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3852,(R Z6242 u75 75),(R (R Z379 u16 16) u24 24)⟩,⟨Z1422,(R (R Z4590 u39 39) u103 103),(R Z7519 u92 92),Z1422⟩,⟨(R u109 Z2360 109),Z5270,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3030,Z5612,Z3030,Z3030⟩⟩,⟨⟨Z883,Z4041,(R Z6567 u64 64),Z883⟩,⟨(R u88 (R u80 Z1640 80) 88),Z4692,Z7761,(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u49 Z2529 49),Z5361,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3246,(R (R Z5709 u39 39) u103 103),Z3246,Z3246⟩⟩,⟨⟨(R u88 Z1022 88),Z4326,(R (R Z6805 u64 64) u68 68),(R u88 Z1022 88)⟩,⟨Z1856,(R (R Z4818 u39 39) u103 103),Z1856,Z1856⟩,⟨(R Z2680 u120 120),Z5443,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3452,(R (R Z5791 u39 39) u103 103),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R (R (R Z5819 u39 39) u103 103) u120 120),(R u65 Z19 65)⟩,⟨(R Z1117 u24 24),Z4364,(R (R Z6847 u64 64) u68 68),(R Z1117 u24 24)⟩,⟨Z1953,(R (R Z4841 u39 39) u103 103),Z1953,Z1953⟩,⟨Z2749,Z5463,Z2749,Z2749⟩⟩,⟨⟨(R u14 Z249 14),Z3735,(R (R Z6026 u64 64) u68 68),(R u14 Z249 14)⟩,⟨Z1309,Z4496,(R Z7249 u74 74),Z1309⟩,⟨(R u108 Z2217 108),Z5216,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2958,(R (R Z5551 u39 39) u103 103),Z2958,Z2958⟩⟩,⟨⟨Z525,Z3881,(R Z6406 u92 92),Z525⟩,⟨(R u93 Z1490 93),(R (R Z4626 u39 39) u103 103),(R Z7585 u92 92),(R u93 Z1490 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R Z5299 u120 120),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3056,Z5646,Z3056,Z3056⟩⟩,⟨⟨Z934,(R (R Z4224 u39 39) u103 103),Z6624,Z934⟩,⟨Z1737,Z4727,(R Z7814 u64 64),Z1737⟩,⟨(R u49 Z2587 49),(R Z5386 u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R Z3314 u120 120),Z5733,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3564,(R (R Z5837 u39 39) u103 103),(R u1 Z37 1)⟩,⟨Z1160,Z4404,(R (R Z6883 u64 64) u68 68),Z1160⟩,⟨Z2030,Z4861,Z2030,Z2030⟩,⟨(R Z2784 u120 120),(R (R Z5483 u39 39) u103 103),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z298 u78 78),Z3774,Z6092,(R Z298 u78 78)⟩,⟨(R (R Z1357 u74 74) u92 92),(R (R Z4524 u39 39) u103 103),(R (R Z7331 u64 64) u75 75),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5233,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2987,Z5571,Z2987,Z2987⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z3994,(R Z6496 u92 92),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z4646 u39 39) u103 103),(R Z7691 u92 92),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2494 49),Z5317,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u108 Z3092 108),(R Z5668 u120 120),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z970,Z4262,Z6683,Z970⟩,⟨(R Z1812 u103 103),Z4786,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2628,(R Z5408 u120 120),Z2628,Z2628⟩,⟨Z3337,Z5750,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,Z5866,(R u1 Z91 1)⟩,⟨Z1186,Z4443,Z7029,Z1186⟩,⟨(R Z2078 u103 103),(R (R Z4881 u39 39) u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2835 u120 120),(R Z5505 u120 120),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z348 u103 103),Z3826,(R (R Z6192 u74 74) u92 92),(R Z348 u103 103)⟩,⟨Z1404,Z4549,(R (R Z7376 u64 64) u75 75),Z1404⟩,⟨(R u109 Z2319 109),Z5255,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3006,Z5595,Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4020 u39 39) u103 103),Z6536,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1590 93),Z4672,(R (R Z7732 u64 64) u92 92),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),Z5343,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3205,Z5696,Z3205,Z3205⟩⟩,⟨⟨Z998,Z4310,(R (R Z6756 u68 68) u74 74),Z998⟩,⟨(R Z1839 u44 44),Z4804,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2653,Z5428,Z2653,Z2653⟩,⟨Z3395,(R (R Z5767 u39 39) u103 103),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z160,Z3651,(R (R Z5986 u68 68) u92 92),Z160⟩,⟨(R (R u88 Z1251 88) u120 120),Z4467,(R Z7136 u64 64),(R (R u88 Z1251 88) u120 120)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5199,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u49 Z2895 49),Z5529,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u88 Z389 88),Z3858,(R Z6256 u75 75),(R u88 Z389 88)⟩,⟨Z1431,Z4599,Z7531,Z1431⟩,⟨Z2382,(R (R Z5277 u39 39) u103 103),Z2382,Z2382⟩,⟨Z3034,Z5620,Z3034,Z3034⟩⟩,⟨⟨Z904,Z4046,Z6578,Z904⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4699,Z7771,(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),Z5366,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3259,Z5715,Z3259,Z3259⟩⟩,⟨⟨(R u29 Z1044 29),Z4336,(R Z6812 u68 68),(R u29 Z1044 29)⟩,⟨(R u45 Z1879 45),Z4823,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2705,Z5447,Z2705,Z2705⟩,⟨Z3458,Z5797,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R (R Z5825 u39 39) u103 103),(R u65 Z23 65)⟩,⟨(R u88 Z1122 88),Z4370,(R Z6854 u68 68),(R u88 Z1122 88)⟩,⟨Z1962,Z4847,Z1962,Z1962⟩,⟨Z2755,Z5470,Z2755,Z2755⟩⟩,⟨⟨(R u14 Z261 14),Z3758,(R Z6036 u74 74),(R u14 Z261 14)⟩,⟨Z1321,Z4506,(R (R Z7309 u75 75) u92 92),Z1321⟩,⟨(R u108 Z2269 108),Z5220,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2964,Z5556,Z2964,Z2964⟩⟩,⟨⟨Z532,Z3886,Z6420,Z532⟩,⟨(R u93 Z1494 93),(R (R Z4630 u39 39) u103 103),Z7597,(R u93 Z1494 93)⟩,⟨(R u80 Z2470 80),(R Z5303 u120 120),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3074 u64 64),Z5653,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z945,(R Z4240 u120 120),Z6654,Z945⟩,⟨Z1756,Z4769,(R Z7839 u64 64),Z1756⟩,⟨(R u49 Z2591 49),(R (R Z5390 u39 39) u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3318,Z5737,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3581,Z5846,(R u1 Z41 1)⟩,⟨(R (R Z1169 u24 24) u31 31),Z4418,(R Z6907 u74 74),(R (R Z1169 u24 24) u31 31)⟩,⟨Z2044,Z4867,Z2044,Z2044⟩,⟨Z2789,(R (R Z5487 u39 39) u103 103),Z2789,Z2789⟩⟩,⟨⟨Z303,Z3797,Z6120,Z303⟩,⟨Z1362,Z4531,(R Z7353 u75 75),Z1362⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5238,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2991,(R Z5577 u120 120),Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z4001,(R Z6504 u92 92),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z4651,(R Z7706 u92 92),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2502 49),Z5321,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z5673,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z980,Z4276,Z6692,Z980⟩,⟨(R Z1817 u103 103),Z4790,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2639,(R Z5412 u120 120),Z2639,Z2639⟩,⟨Z3352,Z5754,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R Z5871 u120 120),(R u1 Z101 1)⟩,⟨(R u88 Z1228 88),Z4449,(R Z7058 u75 75),(R u88 Z1228 88)⟩,⟨(R Z2082 u120 120),Z4887,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z2839 u103 103),Z5512,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z352 u103 103),Z3831,(R Z6210 u74 74),(R Z352 u103 103)⟩,⟨(R (R Z1410 u75 75) u92 92),(R (R Z4559 u39 39) u103 103),Z7493,(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2323 109),Z5261,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3016,Z5603,Z3016,Z3016⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4030,Z6548,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),(R Z4680 u120 120),(R Z7740 u64 64),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),Z5353,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3209,Z5701,Z3209,Z3209⟩⟩,⟨⟨Z1005,Z4316,(R (R Z6770 u68 68) u75 75),Z1005⟩,⟨(R Z1844 u44 44),(R Z4809 u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2669,Z5434,Z2669,Z2669⟩,⟨Z3417,(R Z5779 u120 120),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3670,(R Z5992 u68 68),(R Z165 u12 12)⟩,⟨(R u29 Z1255 29),Z4471,Z7148,(R u29 Z1255 29)⟩,⟨(R u108 Z2165 108),(R Z5204 u120 120),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2921 113),Z5535,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z3863,(R Z6276 u75 75),(R u88 (R u80 Z399 80) 88)⟩,⟨(R Z1439 u12 12),Z4603,Z7543,(R Z1439 u12 12)⟩,⟨(R u45 Z2394 45),Z5284,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3042,(R (R Z5626 u39 39) u103 103),Z3042,Z3042⟩⟩,⟨⟨Z920,Z4192,Z6588,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4703,(R Z7775 u64 64),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z5374 u39 39) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3291,Z5720,Z3291,Z3291⟩⟩,⟨⟨(R u93 Z1070 93),Z4342,(R (R Z6830 u68 68) u92 92),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),Z4827,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z5451,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3464,Z5802,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,Z5810,(R u1 Z5 1)⟩,⟨Z1091,Z4352,(R (R Z6837 u68 68) u92 92),Z1091⟩,⟨Z1940,(R Z4834 u120 120),Z1940,Z1940⟩,⟨Z2738,(R (R Z5456 u39 39) u103 103),Z2738,Z2738⟩⟩,⟨⟨(R u1 Z206 1),Z3708,(R Z6008 u68 68),(R u1 Z206 1)⟩,⟨(R u93 Z1281 93),(R (R Z4483 u39 39) u103 103),(R Z7207 u74 74),(R u93 Z1281 93)⟩,⟨Z2189,Z5209,Z2189,Z2189⟩,⟨(R u113 Z2939 113),Z5542,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u14 Z465 14),Z3874,Z6350,(R u14 Z465 14)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u31 31),Z4614,(R Z7560 u64 64),(R (R u29 (R Z1483 u13 13) 29) u31 31)⟩,⟨(R u109 Z2420 109),(R (R Z5289 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3047,Z5635,Z3047,Z3047⟩⟩,⟨⟨Z926,Z4206,(R Z6600 u64 64),Z926⟩,⟨Z1723,(R Z4712 u120 120),Z7803,Z1723⟩,⟨(R u113 Z2558 113),Z5379,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3300,(R (R Z5726 u39 39) u103 103),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3531,(R (R Z5830 u39 39) u103 103),(R u65 Z28 65)⟩,⟨(R u88 Z1134 88),(R (R Z4390 u39 39) u103 103),(R Z6860 u68 68),(R u88 Z1134 88)⟩,⟨Z1969,Z4852,Z1969,Z1969⟩,⟨Z2777,Z5476,Z2777,Z2777⟩⟩,⟨⟨(R u14 Z267 14),Z3763,Z6070,(R u14 Z267 14)⟩,⟨Z1330,Z4515,(R Z7323 u75 75),Z1330⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5226,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2976,(R (R (R Z5562 u39 39) u103 103) u120 120),Z2976,Z2976⟩⟩,⟨⟨(R Z537 u12 12),Z3984,Z6436,(R Z537 u12 12)⟩,⟨(R u93 Z1499 93),(R (R (R Z4636 u39 39) u103 103) u120 120),(R Z7611 u64 64),(R u93 Z1499 93)⟩,⟨(R u108 Z2478 108),(R Z5308 u120 120),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3080,Z5658,Z3080,Z3080⟩⟩,⟨⟨Z958,Z4250,Z6668,Z958⟩,⟨Z1763,(R (R Z4776 u39 39) u103 103),(R Z7847 u64 64),Z1763⟩,⟨(R u113 Z2612 113),(R (R Z5396 u39 39) u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3324,(R Z5743 u120 120),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,Z5855,(R u65 Z67 65)⟩,⟨(R u88 Z1177 88),Z4425,(R Z6986 u92 92),(R u88 Z1177 88)⟩,⟨Z2049,Z4874,Z2049,Z2049⟩,⟨Z2802,Z5496,Z2802,Z2802⟩⟩,⟨⟨Z317,Z3811,Z6148,Z317⟩,⟨Z1375,(R Z4538 u120 120),(R Z7365 u75 75),Z1375⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z5246,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z2997,(R Z5582 u120 120),Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4011,(R Z6520 u92 92),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1533 93),Z4656,(R (R Z7711 u64 64) u92 92),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),Z5328,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z5683 u39 39) u103 103) u120 120),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z986,(R (R Z4284 u39 39) u103 103),(R Z6711 u64 64),Z986⟩,⟨Z1824,Z4797,Z1824,Z1824⟩,⟨Z2646,Z5421,Z2646,Z2646⟩,⟨Z3373,Z5760,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R Z5958 u68 68),(R u65 Z127 65)⟩,⟨(R u88 Z1235 88),(R Z4456 u120 120),(R Z7096 u92 92),(R u88 Z1235 88)⟩,⟨(R u109 Z2116 109),Z4901,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2861 u64 64),Z5522,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z366,Z3845,(R Z6224 u74 74),Z366⟩,⟨Z1417,Z4580,(R Z7514 u92 92),Z1417⟩,⟨(R u109 Z2356 109),Z5267,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3025,Z5608,Z3025,Z3025⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4036 u120 120),Z6560,(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z4688,(R Z7747 u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2526 49),Z5358,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3235 u31 31) u64 64),Z5706,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R Z1015 u24 24),Z4322,(R Z6798 u68 68),(R Z1015 u24 24)⟩,⟨Z1850,Z4815,Z1850,Z1850⟩,⟨(R Z2677 u120 120),Z5440,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3428,(R Z5785 u120 120),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3500,Z5815,(R u1 Z11 1)⟩,⟨Z1112,Z4360,(R Z6842 u68 68),Z1112⟩,⟨(R Z1948 u46 46),Z4838,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2746,(R Z5460 u120 120),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z233 65),Z3719,(R Z6016 u68 68),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),Z4488,(R (R Z7242 u74 74) u92 92),(R u93 Z1293 93)⟩,⟨(R Z2210 u44 44),Z5213,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2950,(R Z5547 u120 120),Z2950,Z2950⟩⟩,⟨⟨(R u14 Z478 14),Z3878,(R Z6398 u64 64),(R u14 Z478 14)⟩,⟨(R u93 Z1487 93),(R (R Z4621 u39 39) u103 103),(R Z7580 u92 92),(R u93 Z1487 93)⟩,⟨Z2435,(R Z5294 u120 120),Z2435,Z2435⟩,⟨Z3051,(R Z5643 u120 120),Z3051,Z3051⟩⟩,⟨⟨Z931,Z4220,Z6612,Z931⟩,⟨Z1734,Z4722,Z7810,Z1734⟩,⟨(R u49 Z2578 49),Z5383,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3311 u120 120),(R (R Z5730 u39 39) u103 103),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R (R (R Z5834 u39 39) u103 103) u120 120),(R u65 Z34 65)⟩,⟨Z1140,Z4397,(R (R Z6873 u64 64) u68 68),Z1140⟩,⟨Z1974,Z4858,Z1974,Z1974⟩,⟨(R Z2781 u120 120),Z5480,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z295 u78 78),Z3769,Z6082,(R Z295 u78 78)⟩,⟨(R (R Z1354 u74 74) u92 92),(R (R Z4521 u39 39) u103 103),(R Z7328 u75 75),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 Z2279 108),Z5230,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2984,Z5567,Z2984,Z2984⟩⟩,⟨⟨(R u14 Z688 14),Z3990,(R Z6448 u64 64),(R u14 Z688 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z4642 u39 39) u103 103),(R Z7629 u64 64),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2490 49),Z5312,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u108 Z3086 108),Z5662,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z967,Z4256,Z6676,Z967⟩,⟨(R Z1788 u39 39),Z4782,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2616 113),Z5402,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3331,(R Z5747 u120 120),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R Z5863 u120 120),Z88⟩,⟨(R u88 Z1181 88),Z4436,Z7013,(R u88 Z1181 88)⟩,⟨Z2069,(R (R Z4878 u39 39) u103 103),Z2069,Z2069⟩,⟨Z2828,Z5501,Z2828,Z2828⟩⟩,⟨⟨Z340,Z3820,(R Z6168 u64 64),Z340⟩,⟨(R Z1382 u31 31),Z4543,(R (R Z7369 u64 64) u75 75),(R Z1382 u31 31)⟩,⟨(R u109 Z2316 109),(R (R Z5250 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3002,Z5588,Z3002,Z3002⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4017 u39 39) u103 103),(R (R Z6531 u64 64) u92 92),(R u80 Z812 80)⟩,⟨(R u93 Z1581 93),Z4666,(R (R Z7726 u64 64) u92 92),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),Z5335,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3181 u46 46) u64 64),Z5688,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z992,(R Z4298 u120 120),(R (R Z6747 u64 64) u68 68),Z992⟩,⟨Z1831,Z4801,Z1831,Z1831⟩,⟨Z2650,Z5425,Z2650,Z2650⟩,⟨Z3388,(R (R (R Z5764 u39 39) u103 103) u120 120),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z148,Z3645,(R Z5974 u68 68),Z148⟩,⟨(R u88 Z1244 88),Z4464,(R Z7120 u92 92),(R u88 Z1244 88)⟩,⟨Z2133,Z5196,Z2133,Z2133⟩,⟨(R (R Z2865 u24 24) u64 64),Z5526,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z381 80),Z3854,(R Z6244 u75 75),(R u80 Z381 80)⟩,⟨Z1424,(R (R Z4591 u39 39) u103 103),(R Z7520 u92 92),Z1424⟩,⟨(R u109 Z2361 109),(R Z5273 u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3031,(R Z5613 u120 120),Z3031,Z3031⟩⟩,⟨⟨Z894,Z4042,(R Z6568 u64 64),Z894⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z4693 u120 120),(R Z7765 u64 64),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2530 49),Z5362,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3254,Z5710,Z3254,Z3254⟩⟩,⟨⟨(R u88 Z1028 88),Z4328,(R (R Z6807 u68 68) u92 92),(R u88 Z1028 88)⟩,⟨(R u108 Z1858 108),Z4819,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2682 49),Z5444,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3454,(R (R (R Z5792 u39 39) u103 103) u120 120),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R (R Z5820 u39 39) u103 103),(R u65 Z20 65)⟩,⟨(R Z1118 u24 24),Z4366,(R Z6848 u68 68),(R Z1118 u24 24)⟩,⟨Z1956,Z4842,Z1956,Z1956⟩,⟨Z2750,Z5464,Z2750,Z2750⟩⟩,⟨⟨(R u14 Z255 14),Z3738,(R (R Z6027 u64 64) u68 68),(R u14 Z255 14)⟩,⟨Z1310,(R Z4498 u120 120),(R Z7257 u74 74),Z1310⟩,⟨(R u108 Z2220 108),Z5217,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2959,Z5553,Z2959,Z2959⟩⟩,⟨⟨Z529,Z3882,(R Z6408 u92 92),Z529⟩,⟨(R u93 Z1491 93),(R (R Z4627 u39 39) u103 103),(R (R Z7587 u64 64) u92 92),(R u93 Z1491 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5300,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3061,(R Z5649 u120 120),Z3061,Z3061⟩⟩,⟨⟨Z936,Z4226,(R Z6626 u64 64),Z936⟩,⟨Z1749,Z4730,(R Z7816 u64 64),Z1749⟩,⟨(R u49 Z2588 49),Z5387,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3315 u120 120),(R Z5734 u120 120),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3566,(R Z5843 u120 120),(R u1 Z38 1)⟩,⟨Z1161,(R Z4408 u120 120),Z6895,Z1161⟩,⟨Z2041,(R Z4864 u120 120),Z2041,Z2041⟩,⟨Z2785,(R (R (R Z5484 u39 39) u103 103) u120 120),Z2785,Z2785⟩⟩,⟨⟨(R Z299 u78 78),Z3793,(R Z6098 u64 64),(R Z299 u78 78)⟩,⟨(R Z1358 u74 74),Z4525,(R (R Z7344 u75 75) u92 92),(R Z1358 u74 74)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5234,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2988,Z5572,Z2988,Z2988⟩⟩,⟨⟨Z724,Z3996,(R Z6499 u92 92),Z724⟩,⟨(R u29 Z1507 29),(R (R Z4647 u39 39) u103 103),(R (R Z7696 u64 64) u92 92),(R u29 Z1507 29)⟩,⟨(R u49 Z2497 49),Z5318,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u108 Z3095 108),Z5669,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z971,Z4266,Z6684,Z971⟩,⟨(R Z1813 u103 103),Z4787,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2633,Z5409,Z2633,Z2633⟩,⟨Z3339,Z5751,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,Z5867,(R u1 Z92 1)⟩,⟨Z1190,Z4446,(R Z7030 u64 64),Z1190⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z4882 u39 39) u103 103),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R (R Z2836 u103 103) u120 120),Z5506,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z349 u103 103),Z3827,(R Z6196 u74 74),(R Z349 u103 103)⟩,⟨(R (R Z1407 u75 75) u92 92),Z4550,(R (R Z7387 u64 64) u75 75),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2320 109),Z5258,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3009,Z5598,Z3009,Z3009⟩⟩,⟨⟨(R u80 Z823 80),Z4021,Z6538,(R u80 Z823 80)⟩,⟨(R u93 Z1591 93),Z4676,Z7733,(R u93 Z1591 93)⟩,⟨(R u113 Z2517 113),Z5345,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3206,(R Z5698 u120 120),Z3206,Z3206⟩⟩,⟨⟨Z999,Z4311,(R (R Z6766 u68 68) u75 75),Z999⟩,⟨(R Z1840 u44 44),(R (R Z4805 u39 39) u103 103),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2662,Z5430,Z2662,Z2662⟩,⟨Z3399,Z5769,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3656,(R (R Z5987 u68 68) u92 92),(R Z162 u12 12)⟩,⟨(R (R u88 Z1252 88) u120 120),Z4468,(R Z7144 u64 64),(R (R u88 Z1252 88) u120 120)⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z5200 u39 39) u103 103),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u49 Z2908 49),Z5530,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z3859,(R Z6260 u75 75),(R u88 (R u80 Z393 80) 88)⟩,⟨(R Z1434 u12 12),Z4600,Z7540,(R Z1434 u12 12)⟩,⟨(R u45 Z2383 45),Z5279,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3035,Z5622,Z3035,Z3035⟩⟩,⟨⟨Z906,Z4047,Z6580,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4700,Z7772,(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),Z5368,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3260,Z5716,Z3260,Z3260⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4338 u39 39) u103 103),(R Z6813 u68 68),(R u29 Z1056 29)⟩,⟨(R u45 Z1880 45),Z4824,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2708 113),Z5448,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3460,(R Z5798 u120 120),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,(R (R Z5826 u39 39) u103 103),(R u65 Z24 65)⟩,⟨(R u88 Z1124 88),Z4373,(R (R Z6855 u64 64) u68 68),(R u88 Z1124 88)⟩,⟨Z1963,Z4848,Z1963,Z1963⟩,⟨Z2757,Z5471,Z2757,Z2757⟩⟩,⟨⟨(R u14 Z262 14),Z3759,(R Z6058 u92 92),(R u14 Z262 14)⟩,⟨Z1322,Z4508,(R Z7311 u75 75),Z1322⟩,⟨(R u108 Z2270 108),Z5221,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2965,Z5558,Z2965,Z2965⟩⟩,⟨⟨(R Z533 u12 12),Z3923,Z6426,(R Z533 u12 12)⟩,⟨(R u93 Z1495 93),(R (R Z4631 u39 39) u103 103),Z7607,(R u93 Z1495 93)⟩,⟨(R u108 Z2472 108),Z5304,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R (R Z3075 u44 44) u64 64),Z5654,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z953,Z4242,Z6656,Z953⟩,⟨Z1759,Z4770,(R Z7841 u64 64),Z1759⟩,⟨(R u113 Z2602 113),(R (R Z5391 u39 39) u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3319,Z5738,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3582,(R Z5847 u120 120),(R u1 Z42 1)⟩,⟨(R (R Z1170 u24 24) u31 31),Z4419,(R (R Z6916 u64 64) u74 74),(R (R Z1170 u24 24) u31 31)⟩,⟨Z2045,(R (R Z4868 u39 39) u103 103),Z2045,Z2045⟩,⟨Z2791,Z5489,Z2791,Z2791⟩⟩,⟨⟨Z305,Z3799,(R Z6126 u92 92),Z305⟩,⟨Z1368,Z4533,(R Z7354 u75 75),Z1368⟩,⟨(R u108 Z2289 108),(R (R Z5239 u39 39) u103 103),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z2993,Z5578,Z2993,Z2993⟩⟩,⟨⟨(R (R Z750 u13 13) u31 31),Z4002,(R Z6510 u92 92),(R (R Z750 u13 13) u31 31)⟩,⟨(R u93 Z1527 93),Z4652,(R Z7707 u92 92),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),Z5322,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z5675,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z982,Z4277,Z6696,Z982⟩,⟨Z1818,(R (R Z4791 u39 39) u103 103),Z1818,Z1818⟩,⟨Z2640,(R Z5414 u120 120),Z2640,Z2640⟩,⟨Z3355,Z5756,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3632,Z5872,(R u1 Z102 1)⟩,⟨(R u88 Z1229 88),Z4450,(R Z7059 u75 75),(R u88 Z1229 88)⟩,⟨(R u45 Z2084 45),Z4888,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2841,(R (R Z5513 u39 39) u103 103),Z2841,Z2841⟩⟩,⟨⟨Z353,Z3832,(R Z6212 u74 74),Z353⟩,⟨(R (R Z1411 u75 75) u92 92),(R (R Z4560 u39 39) u103 103),Z7495,(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2324 109),Z5262,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3018,(R Z5604 u120 120),Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4032,Z6550,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1595 93),Z4682,Z7742,(R u93 Z1595 93)⟩,⟨Z2522,Z5354,Z2522,Z2522⟩,⟨Z3211,(R Z5702 u120 120),Z3211,Z3211⟩⟩,⟨⟨Z1009,Z4317,(R (R Z6771 u68 68) u75 75),Z1009⟩,⟨Z1845,Z4810,Z1845,Z1845⟩,⟨Z2670,(R (R Z5435 u39 39) u103 103),Z2670,Z2670⟩,⟨Z3420,Z5780,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3672,(R Z5996 u68 68),(R Z166 u12 12)⟩,⟨(R u29 Z1261 29),Z4472,(R Z7151 u64 64),(R u29 Z1261 29)⟩,⟨(R u108 Z2173 108),Z5205,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2927 113),Z5537,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z406,Z3864,(R Z6280 u75 75),Z406⟩,⟨(R u29 Z1469 29),Z4604,Z7544,(R u29 Z1469 29)⟩,⟨(R u45 Z2395 45),(R (R Z5285 u39 39) u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3043,(R (R Z5627 u39 39) u103 103),Z3043,Z3043⟩⟩,⟨⟨Z922,Z4196,Z6592,Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4705,Z7785,(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),Z5375,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3293,(R Z5721 u120 120),Z3293,Z3293⟩⟩,⟨⟨(R u93 Z1076 93),Z4344,(R (R Z6831 u68 68) u92 92),(R u93 Z1076 93)⟩,⟨(R Z1920 u103 103),Z4828,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2731,Z5452,Z2731,Z2731⟩,⟨Z3465,(R Z5803 u120 120),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3495,(R Z5811 u120 120),(R u1 Z7 1)⟩,⟨Z1095,(R Z4354 u120 120),(R (R (R Z6838 u64 64) u68 68) u92 92),Z1095⟩,⟨Z1943,Z4835,Z1943,Z1943⟩,⟨Z2742,Z5457,Z2742,Z2742⟩⟩,⟨⟨(R u1 Z207 1),Z3710,(R Z6010 u68 68),(R u1 Z207 1)⟩,⟨(R u93 Z1286 93),(R (R Z4484 u39 39) u103 103),(R (R Z7214 u64 64) u74 74),(R u93 Z1286 93)⟩,⟨Z2205,Z5210,Z2205,Z2205⟩,⟨Z2942,(R (R Z5543 u39 39) u103 103),Z2942,Z2942⟩⟩,⟨⟨(R u14 Z466 14),Z3875,(R Z6358 u92 92),(R u14 Z466 14)⟩,⟨(R u93 Z1484 93),Z4616,(R Z7563 u64 64),(R u93 Z1484 93)⟩,⟨(R u109 Z2421 109),(R (R Z5290 u39 39) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3048,Z5636,Z3048,Z3048⟩⟩,⟨⟨Z927,Z4208,Z6606,Z927⟩,⟨Z1729,(R Z4714 u120 120),Z7806,Z1729⟩,⟨Z2575,Z5380,Z2575,Z2575⟩,⟨Z3302,(R (R Z5727 u39 39) u103 103),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3533,(R (R Z5831 u39 39) u103 103),(R u65 Z29 65)⟩,⟨(R u88 Z1135 88),(R (R Z4392 u39 39) u103 103),(R Z6861 u68 68),(R u88 Z1135 88)⟩,⟨Z1971,(R Z4855 u120 120),Z1971,Z1971⟩,⟨Z2778,(R Z5477 u120 120),Z2778,Z2778⟩⟩,⟨⟨Z270,Z3764,Z6072,Z270⟩,⟨Z1332,Z4516,(R Z7324 u75 75),Z1332⟩,⟨(R u108 Z2276 108),(R (R Z5227 u39 39) u103 103),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2978,(R (R Z5563 u39 39) u103 103),Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3986,Z6440,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,(R (R Z4638 u39 39) u103 103),(R Z7622 u64 64),Z1500⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z5309 u120 120),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R u108 Z3081 108),(R Z5659 u120 120),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z959,Z4252,(R Z6670 u64 64),Z959⟩,⟨Z1765,Z4777,(R Z7848 u64 64),Z1765⟩,⟨(R u113 Z2613 113),Z5398,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3325,Z5744,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3594,Z5856,(R u65 Z68 65)⟩,⟨(R u88 Z1178 88),Z4426,(R (R Z6991 u64 64) u92 92),(R u88 Z1178 88)⟩,⟨Z2050,Z4875,Z2050,Z2050⟩,⟨Z2805,Z5498,Z2805,Z2805⟩⟩,⟨⟨(R Z322 u39 39),Z3813,Z6150,(R Z322 u39 39)⟩,⟨Z1376,(R Z4539 u120 120),(R Z7366 u75 75),Z1376⟩,⟨(R u109 Z2313 109),Z5247,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2998,(R Z5583 u120 120),Z2998,Z2998⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4012,(R Z6524 u92 92),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1535 93),(R Z4660 u120 120),(R (R Z7722 u64 64) u92 92),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),Z5330,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3158,(R (R Z5684 u39 39) u103 103),Z3158,Z3158⟩⟩,⟨⟨Z988,Z4286,(R Z6712 u64 64),Z988⟩,⟨Z1825,Z4798,Z1825,Z1825⟩,⟨Z2647,Z5422,Z2647,Z2647⟩,⟨Z3382,(R (R Z5761 u39 39) u103 103),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R Z5960 u68 68),(R u65 Z130 65)⟩,⟨(R u88 Z1238 88),Z4457,Z7099,(R u88 Z1238 88)⟩,⟨(R u109 Z2121 109),Z4902,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2862 u24 24) u64 64),Z5523,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3849,(R Z6228 u74 74),(R (R Z374 u16 16) u24 24)⟩,⟨Z1418,Z4584,(R Z7516 u92 92),Z1418⟩,⟨(R u109 Z2357 109),Z5268,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3026,(R (R Z5609 u39 39) u103 103),Z3026,Z3026⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4037,Z6564,(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z4690,Z7757,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2527 49),(R Z5359 u120 120),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3242,Z5707,Z3242,Z3242⟩⟩,⟨⟨(R u88 Z1016 88),Z4324,(R Z6800 u68 68),(R u88 Z1016 88)⟩,⟨(R u108 Z1852 108),Z4816,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2678,Z5441,Z2678,Z2678⟩,⟨Z3430,Z5788,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3501,(R (R Z5817 u39 39) u103 103),(R u1 Z16 1)⟩,⟨Z1114,Z4361,(R Z6845 u68 68),Z1114⟩,⟨(R Z1950 u46 46),Z4839,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2747,Z5461,Z2747,Z2747⟩⟩,⟨⟨Z244,Z3724,(R Z6020 u68 68),Z244⟩,⟨Z1304,Z4490,(R (R Z7245 u74 74) u92 92),Z1304⟩,⟨(R Z2211 u44 44),(R (R Z5214 u39 39) u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2952,Z5548,Z2952,Z2952⟩⟩,⟨⟨(R Z483 u12 12),Z3879,(R Z6399 u64 64),(R Z483 u12 12)⟩,⟨(R u93 Z1488 93),(R (R Z4623 u39 39) u103 103),(R Z7582 u92 92),(R u93 Z1488 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z5297,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3052,Z5644,Z3052,Z3052⟩⟩,⟨⟨Z932,(R (R Z4222 u39 39) u103 103),Z6616,Z932⟩,⟨Z1735,Z4724,(R Z7811 u64 64),Z1735⟩,⟨(R u49 Z2579 49),Z5384,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3312 u120 120),(R (R Z5731 u39 39) u103 103),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z3542,(R (R Z5835 u39 39) u103 103),Z35⟩,⟨Z1146,Z4401,(R Z6876 u68 68),Z1146⟩,⟨Z1975,Z4859,Z1975,Z1975⟩,⟨(R Z2782 u120 120),(R (R Z5481 u39 39) u103 103),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z296,Z3771,Z6084,Z296⟩,⟨(R Z1355 u92 92),(R (R Z4522 u39 39) u103 103),(R Z7329 u75 75),(R Z1355 u92 92)⟩,⟨(R u108 Z2280 108),(R Z5231 u120 120),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2985,(R Z5568 u120 120),Z2985,Z2985⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z3992,(R Z6494 u92 92),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1504 29),(R (R Z4643 u39 39) u103 103),(R Z7632 u64 64),(R u29 Z1504 29)⟩,⟨(R u49 Z2492 49),Z5315,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3089,(R (R Z5664 u39 39) u103 103),Z3089,Z3089⟩⟩,⟨⟨Z968,Z4258,Z6680,Z968⟩,⟨Z1789,Z4783,Z1789,Z1789⟩,⟨(R u113 Z2617 113),Z5403,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3333,(R Z5748 u120 120),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R Z5864 u120 120),(R u1 Z89 1)⟩,⟨(R u88 Z1182 88),(R (R Z4440 u39 39) u103 103),(R Z7015 u64 64),(R u88 Z1182 88)⟩,⟨Z2071,(R (R (R Z4879 u39 39) u103 103) u120 120),Z2071,Z2071⟩,⟨Z2831,Z5502,Z2831,Z2831⟩⟩,⟨⟨Z343,Z3823,(R (R Z6172 u74 74) u75 75),Z343⟩,⟨(R Z1383 u31 31),Z4545,(R Z7371 u75 75),(R Z1383 u31 31)⟩,⟨(R u109 Z2317 109),Z5253,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3003,Z5592,Z3003,Z3003⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4018 u39 39) u103 103),(R (R Z6532 u64 64) u92 92),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1582 93),Z4668,(R (R Z7729 u64 64) u92 92),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),Z5337,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3182 u46 46) u64 64),Z5693,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z993,(R Z4300 u120 120),(R (R Z6754 u68 68) u74 74),Z993⟩,⟨Z1834,Z4802,Z1834,Z1834⟩,⟨Z2651,Z5426,Z2651,Z2651⟩,⟨Z3392,(R (R Z5765 u39 39) u103 103),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z151,Z3647,(R Z5978 u68 68),Z151⟩,⟨(R (R u88 Z1249 88) u120 120),Z4465,(R Z7125 u92 92),(R (R u88 Z1249 88) u120 120)⟩,⟨Z2136,Z5197,Z2136,Z2136⟩,⟨(R (R Z2866 u24 24) u64 64),Z5527,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u88 Z382 88),Z3855,(R (R Z6251 u75 75) u92 92),(R u88 Z382 88)⟩,⟨Z1426,(R (R Z4592 u39 39) u103 103),(R (R Z7521 u64 64) u92 92),Z1426⟩,⟨(R u109 Z2363 109),Z5275,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3032,Z5614,Z3032,Z3032⟩⟩,⟨⟨Z896,Z4044,Z6570,Z896⟩,⟨(R u88 (R u80 Z1652 80) 88),(R Z4696 u120 120),(R Z7767 u64 64),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2531 49),Z5364,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3255,Z5712,Z3255,Z3255⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4332,(R Z6809 u68 68),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u108 Z1861 108),Z4820,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u49 Z2687 49),Z5445,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3455,(R (R Z5793 u39 39) u103 103),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3512,(R (R Z5823 u39 39) u103 103),(R u65 Z21 65)⟩,⟨(R Z1119 u24 24),Z4367,(R Z6850 u68 68),(R Z1119 u24 24)⟩,⟨Z1957,(R Z4845 u120 120),Z1957,Z1957⟩,⟨Z2752,(R (R Z5465 u39 39) u103 103),Z2752,Z2752⟩⟩,⟨⟨(R u14 Z256 14),Z3741,(R (R Z6028 u64 64) u68 68),(R u14 Z256 14)⟩,⟨Z1311,(R Z4500 u120 120),(R (R Z7271 u64 64) u74 74),Z1311⟩,⟨(R u108 Z2223 108),(R Z5218 u120 120),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2961,Z5554,Z2961,Z2961⟩⟩,⟨⟨Z530,Z3883,Z6412,Z530⟩,⟨(R u93 Z1492 93),(R (R Z4628 u39 39) u103 103),Z7589,(R u93 Z1492 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z5301,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3067,Z5650,Z3067,Z3067⟩⟩,⟨⟨Z941,Z4232,(R Z6627 u64 64),Z941⟩,⟨Z1751,Z4732,(R Z7817 u64 64),Z1751⟩,⟨(R u49 Z2589 49),Z5388,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R Z3316 u120 120),Z5735,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,Z5844,(R u1 Z39 1)⟩,⟨Z1164,Z4414,(R Z6900 u64 64),Z1164⟩,⟨Z2042,Z4865,Z2042,Z2042⟩,⟨(R Z2786 u120 120),(R (R Z5485 u39 39) u103 103),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z300,Z3794,(R Z6100 u64 64),Z300⟩,⟨(R (R Z1359 u74 74) u92 92),Z4527,(R (R Z7345 u75 75) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5236,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2989,Z5574,Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z3997,(R Z6500 u92 92),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z4648 u39 39) u103 103),(R Z7697 u92 92),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2498 49),(R (R Z5319 u39 39) u103 103),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z5670,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z972,Z4270,(R Z6686 u64 64),Z972⟩,⟨(R Z1814 u103 103),Z4788,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2634,Z5410,Z2634,Z2634⟩,⟨Z3341,Z5752,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3618,Z5868,(R u1 Z99 1)⟩,⟨Z1193,Z4447,(R Z7035 u64 64),Z1193⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z4885 u120 120),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R (R Z2837 u103 103) u120 120),Z5507,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z350 u103 103),Z3829,(R Z6200 u74 74),(R Z350 u103 103)⟩,⟨(R Z1408 u92 92),Z4551,(R Z7390 u75 75),(R Z1408 u92 92)⟩,⟨(R u109 Z2321 109),Z5259,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3011,(R (R Z5600 u39 39) u103 103),Z3011,Z3011⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4022,Z6540,(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1592 93),(R Z4678 u120 120),Z7735,(R u93 Z1592 93)⟩,⟨(R u113 Z2518 113),Z5347,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3207,Z5699,Z3207,Z3207⟩⟩,⟨⟨Z1003,Z4312,(R (R (R Z6768 u68 68) u75 75) u92 92),Z1003⟩,⟨(R Z1842 u44 44),Z4806,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2663,Z5432,Z2663,Z2663⟩,⟨Z3412,(R Z5770 u120 120),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3665,(R (R Z5988 u68 68) u92 92),(R Z163 u12 12)⟩,⟨(R (R u88 Z1253 88) u120 120),Z4469,Z7146,(R (R u88 Z1253 88) u120 120)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5201,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u49 Z2913 49),Z5531,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u80 Z394 80),Z3860,(R Z6272 u75 75),(R u80 Z394 80)⟩,⟨(R Z1437 u12 12),Z4601,Z7541,(R Z1437 u12 12)⟩,⟨(R u45 Z2385 45),Z5280,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3037,Z5624,Z3037,Z3037⟩⟩,⟨⟨Z907,Z4048,Z6582,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4701,Z7773,(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),Z5372,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3261,(R (R Z5717 u39 39) u103 103),Z3261,Z3261⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4339 u39 39) u103 103),(R (R Z6817 u64 64) u68 68),(R u29 Z1057 29)⟩,⟨(R Z1894 u39 39),Z4825,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2713 113),Z5449,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3462,Z5799,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,(R (R Z5827 u39 39) u103 103),(R u65 Z25 65)⟩,⟨(R u88 Z1125 88),Z4374,(R Z6857 u68 68),(R u88 Z1125 88)⟩,⟨Z1964,Z4849,Z1964,Z1964⟩,⟨Z2768,Z5472,Z2768,Z2768⟩⟩,⟨⟨Z263,Z3760,(R Z6060 u92 92),Z263⟩,⟨Z1323,Z4510,(R Z7312 u75 75),Z1323⟩,⟨(R u108 Z2271 108),Z5223,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2968,(R (R Z5559 u39 39) u103 103),Z2968,Z2968⟩⟩,⟨⟨(R Z534 u12 12),Z3947,Z6428,(R Z534 u12 12)⟩,⟨(R u93 Z1496 93),(R (R Z4632 u39 39) u103 103),Z7608,(R u93 Z1496 93)⟩,⟨(R u108 Z2473 108),Z5305,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z5655 u39 39) u103 103),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z954,Z4244,Z6658,Z954⟩,⟨Z1760,Z4771,(R Z7842 u64 64),Z1760⟩,⟨(R u113 Z2603 113),(R (R Z5392 u39 39) u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3320,(R Z5739 u120 120),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3585,(R Z5849 u120 120),(R u1 Z43 1)⟩,⟨(R (R Z1172 u24 24) u31 31),Z4420,Z6951,(R (R Z1172 u24 24) u31 31)⟩,⟨Z2046,Z4869,Z2046,Z2046⟩,⟨Z2792,(R Z5490 u120 120),Z2792,Z2792⟩⟩,⟨⟨Z306,Z3800,Z6132,Z306⟩,⟨Z1369,Z4534,(R Z7356 u75 75),Z1369⟩,⟨(R u45 Z2302 45),Z5242,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2994,Z5579,Z2994,Z2994⟩⟩,⟨⟨(R u80 Z758 80),Z4005,(R Z6512 u92 92),(R u80 Z758 80)⟩,⟨(R u93 Z1528 93),Z4653,(R Z7708 u92 92),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),Z5324,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z5676 u120 120),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z983,Z4278,(R Z6700 u64 64),Z983⟩,⟨Z1819,Z4792,Z1819,Z1819⟩,⟨Z2642,Z5415,Z2642,Z2642⟩,⟨Z3357,(R Z5757 u120 120),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3633,Z5935,(R u1 Z103 1)⟩,⟨(R u88 Z1230 88),Z4451,(R Z7060 u75 75),(R u88 Z1230 88)⟩,⟨(R u45 Z2089 45),(R Z4898 u120 120),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2843,Z5515,Z2843,Z2843⟩⟩,⟨⟨Z354,Z3835,(R Z6214 u74 74),Z354⟩,⟨(R Z1412 u75 75),Z4568,Z7496,(R Z1412 u75 75)⟩,⟨(R u109 Z2325 109),(R Z5264 u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3019,Z5605,Z3019,Z3019⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4033 u120 120),Z6552,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,Z4683,Z7743,Z1606⟩,⟨(R u49 Z2523 49),(R (R Z5355 u39 39) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3232 u64 64),(R Z5703 u120 120),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z1010 u24 24),Z4318,(R (R Z6773 u68 68) u75 75),(R Z1010 u24 24)⟩,⟨(R u108 Z1846 108),Z4811,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2674,Z5436,Z2674,Z2674⟩,⟨Z3422,Z5782,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3675,(R Z5998 u68 68),(R Z167 u12 12)⟩,⟨(R u29 Z1266 29),Z4475,(R Z7162 u64 64),(R u29 Z1266 29)⟩,⟨(R u108 Z2174 108),Z5206,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u113 Z2928 113),Z5539,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3866,(R Z6284 u75 75),(R u1 Z408 1)⟩,⟨(R u29 Z1470 29),(R Z4606 u120 120),(R Z7545 u64 64),(R u29 Z1470 29)⟩,⟨(R u45 Z2398 45),(R (R Z5286 u39 39) u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3044,(R (R (R Z5628 u39 39) u103 103) u120 120),Z3044,Z3044⟩⟩,⟨⟨Z923,Z4198,Z6596,Z923⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4706,(R Z7786 u64 64),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z5376,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3294,Z5722,Z3294,Z3294⟩⟩,⟨⟨(R u93 Z1077 93),Z4349,(R (R Z6833 u68 68) u92 92),(R u93 Z1077 93)⟩,⟨Z1924,Z4829,Z1924,Z1924⟩,⟨Z2734,Z5453,Z2734,Z2734⟩,⟨Z3467,(R Z5807 u120 120),Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37776 ok37776)
