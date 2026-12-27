import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s31217 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293511) (lf 8560036929110215540756) (lf 155653)) (node (lf 1035927981531652258) (lf 1135030262339436640) (lf 9076861042636729712710) (lf 1035927981531652258)) (node (lf 57729259987013) (lf 8264961095818015064110) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 1130517868967493702) (lf 15369543845) (lf 15369543845))) (node (node (lf 79791760533807327459983364) (lf 3391869) (lf 7969876227838769135638) (lf 79791760533807327459983364)) (node (lf 1071961176664260774) (lf 819740897712504856) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436448841) (lf 698140414741495816) (lf 5436448841) (lf 5436448841)) (node (lf 16040960233) (lf 7305577260705321746440) (lf 16040960233) (lf 16040960233))) (node (node (lf 3288473613) (lf 138549404860440) (lf 8707836070477622345764) (lf 3288473613)) (node (lf 100617327796375) (lf 116558702215196) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 972862741193359374) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577798329) (lf 9002893888271801679880) (lf 16577798329) (lf 16577798329))) (node (node (lf 5972893719) (lf 918841537910636588) (lf 114357799878704) (lf 5972893719)) (node (lf 16980123837) (lf 138550545711156) (lf 16980123837) (lf 16980123837)) (node (lf 16980353181) (lf 1130511269750145062) (lf 16980353181) (lf 16980353181)) (node (lf 3195149) (lf 891789700623810572) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3424597) (lf 9002893894868871446548) (lf 1597579)) (node (lf 7046832165) (lf 1134986279256260624) (lf 7046832165) (lf 7046832165)) (node (lf 57729796874249) (lf 7822338320538517733428) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 1062963871671484496) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143965709) (lf 89619861536784) (lf 8707836062781040951318) (lf 42333143965709)) (node (lf 12282405043) (lf 14362001432) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 972862740790706184) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 8707538817509052563464) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 85766739353628) (lf 1107976775717486630) (lf 10134659219)) (node (lf 35737953558553) (lf 7527082315773431414812) (lf 35737953558553) (lf 35737953558553)) (node (lf 48933972287513) (lf 972862741596012564) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056435) (lf 9076734907762302648328) (lf 2056435) (lf 2056435))) (node (node (lf 1286299) (lf 1144014371850010678) (lf 7674737348549831868472) (lf 1286299)) (node (lf 17114341567) (lf 139650862661696) (lf 17114341567) (lf 17114341567)) (node (lf 8657838169) (lf 101165472088112) (lf 8657838169) (lf 8657838169)) (node (lf 3490077) (lf 738668407435853838) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 9003056024455457079316) (lf 13221568645)) (node (lf 15772016811) (lf 9664266256) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947140) (lf 7822338327135587500096) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 1130538762238869612) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479126669) (lf 79169669586960) (lf 828752495148138532) (lf 112710479126669)) (node (lf 93091568025198314593222676) (lf 98960878764056) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307530389) (lf 1130484879725854732) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980549813) (lf 747672308155727880) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516339626131) (lf 12080144436) (lf 8781623047872106397734) (lf 99516339626131)) (node (lf 1007667) (lf 9298077833243826683932) (lf 1007667) (lf 1007667)) (node (lf 2056413) (lf 1130511268676403222) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 639588116121894924) (lf 2089087) (lf 2089087))) (node (node (lf 4362313745) (lf 1144021520621748288) (lf 7969930296323065118788) (lf 4362313745)) (node (lf 12953551032) (lf 123159664394326) (lf 12953551032) (lf 12953551032)) (node (lf 1925349) (lf 10402922544) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 1071934784022118414) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 747680010105831446) (lf 9597689991)) (node (lf 1062952877763674276) (lf 7084369458605781860368) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898132676) (lf 1144026463994478664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484269) (lf 5534662808028219293704) (lf 16980484269) (lf 16980484269))) (node (node (lf 96216999387271) (lf 98966985670680) (lf 7674728330355460833316) (lf 96216999387271)) (node (lf 1499191) (lf 117653516124184) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1071941932861472780) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 1044909887320358920) (lf 16577880247) (lf 16577880247))) (node (node (lf 84023517546404981246148614) (lf 14362001475) (lf 891820483057057840) (lf 84023517546404981246148614)) (node (lf 2056363) (lf 98967723868206) (lf 2056363) (lf 2056363)) (node (lf 6510321693) (lf 882795697320525860) (lf 6510321693) (lf 6510321693)) (node (lf 1729453183732547648) (lf 8707610877302113878028) (lf 1729453183732547648) (lf 1729453183732547648))) (node (node (lf 88255274414894044026257412) (lf 1135019264605519939) (lf 1062957272789778500) (lf 88255274414894044026257412)) (node (lf 1026937276964839618) (lf 7822284272944942678060) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7047258181) (lf 1130512371275055172) (lf 7047258181) (lf 7047258181)) (node (lf 3440955) (lf 8707538824106122330132) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 1098959680723877908) (lf 77978150488493595035746308)) (node (lf 3288653861) (lf 1144052854756982908) (lf 8707908152260916215888) (lf 3288653861)) (node (lf 44535120453641) (lf 7822338317239982850094) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274567) (lf 1044943975603830854) (lf 7047274567) (lf 7047274567))) (node (node (lf 9195012228) (lf 3506557) (lf 7674737329858134196246) (lf 9195012228)) (node (lf 8781505959233624260750) (lf 963856087935844376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436416017) (lf 1130494775062216712) (lf 5436416017) (lf 5436416017)) (node (lf 130857723298000) (lf 8707529810309797806088) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 82209907429028706310520840) (lf 139651063988248) (lf 9003056033251550101540) (lf 82209907429028706310520840)) (node (lf 135801968320663) (lf 139648446742556) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 1071941932995690510) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443449529) (lf 7969885227341442498568) (lf 16443449529) (lf 16443449529))) (node (node (lf 1677893641) (lf 918829992434565166) (lf 1062977062656868400) (lf 1677893641)) (node (lf 12684992669) (lf 112162400469046) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 1130517866820010022) (lf 8523620447) (lf 8523620447)) (node (lf 3162383) (lf 8560262104693537964044) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3359063) (lf 8781541973183208931348) (lf 1089541)) (node (lf 3825606665) (lf 6420169578360718196752) (lf 3825606665) (lf 3825606665)) (node (lf 99135754527527676485861384) (lf 9298167918430513791028) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 1044953871208480856) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000833945388945089052676) (lf 878287698908119056) (lf 9076843001849941131286) (lf 81000833945388945089052676)) (node (lf 16308953267) (lf 783720896249823256) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 1062934733338279944) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 6125057697579801018376) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161207443) (lf 954848888547205148) (lf 7674728331454972461094) (lf 14161207443)) (node (lf 3825639449) (lf 9371756723147742019612) (lf 3825639449) (lf 3825639449)) (node (lf 14564384981) (lf 1071941933398343700) (lf 14564384981) (lf 14564384981)) (node (lf 70926889492541) (lf 8781623031379431981064) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1946329101) (lf 918839882200670272) (lf 891813889879621688) (lf 1946329101)) (node (lf 1144019871287656622) (lf 15033172040) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 123709890961617) (lf 138001997414448) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309861) (lf 7674584203072756809742) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 6125057705276382412822) (lf 11074183301)) (node (lf 26941055082509) (lf 123154966773776) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 9371864829330008408128) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13429788191944845590572) (lf 5534653800828964536328) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 6346382602072256233604) (lf 954870333050617872) (lf 972867685371478052) (lf 6346382602072256233604)) (node (lf 103916265447573) (lf 1144013269854748696) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771141) (lf 137998104920076) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664461525) (lf 7674593206973476683784) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136348821) (lf 12885450816) (lf 9076843010646034153510) (lf 117110136348821)) (node (lf 1548467) (lf 9371909845535072895004) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 1130522263792844822) (lf 2056415) (lf 2056415)) (node (lf 115457138711704186097745982) (lf 8707502790911056789516) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 6509764625) (lf 116553870278723) (lf 9002947964452679057476) (lf 6509764625)) (node (lf 680003) (lf 139653010145376) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 891813891691561016) (lf 1925351) (lf 1925351)) (node (lf 3375413) (lf 7969885230639977381902) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134610055) (lf 3309941) (lf 1071939182068629526) (lf 10134610055)) (node (lf 1062952877763625100) (lf 9371810759746200797200) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854107422429315212) (lf 9298167931624653324364) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 7231763262812585050120) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95667176464518) (lf 105564055535640) (lf 7674737337554715590692) (lf 95667176464518)) (node (lf 30239992635415) (lf 1008922871206674456) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254295) (lf 1130485979371716622) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577781975) (lf 7305739390291907379208) (lf 16577781975) (lf 16577781975))) (node (node (lf 100065692762246) (lf 16912769148) (lf 1062957271447273520) (lf 100065692762246)) (node (lf 4362575925) (lf 112161863598126) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 1044925283906158628) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 936825693676109836) (lf 3219847) (lf 3219847))) (node (node (lf 810742502000967812) (lf 963886874261880899) (lf 8781587036667273412678) (lf 810742502000967812)) (node (lf 8412670172895966150788) (lf 918828887084433452) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 972885282054144068) (lf 7852564549) (lf 7852564549)) (node (lf 3408193) (lf 675621316556144660) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 7674674278363839266836) (lf 1335429)) (node (lf 3825606695) (lf 774698303697911824) (lf 8707908156658962727000) (lf 3825606695)) (node (lf 48933703852101) (lf 7084369478396991160372) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798663) (lf 1071965573368102982) (lf 7986798663) (lf 7986798663))) (node (node (lf 9597722763) (lf 3408255) (lf 8781541974282720559126) (lf 9597722763)) (node (lf 4362477615) (lf 11543085080) (lf 4362477615) (lf 4362477615)) (node (lf 15101206733) (lf 1130504670667014152) (lf 15101206733) (lf 15101206733)) (node (lf 15973810384) (lf 6124994647185017716744) (lf 15973810384) (lf 15973810384))) (node (node (lf 114908697043081) (lf 774708756574732316) (lf 1107975676877520932) (lf 114908697043081)) (node (lf 9076626847213796245654) (lf 774704902646890524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 738675560972320788) (lf 53332287348821) (lf 53332287348821)) (node (lf 135256306548920) (lf 9002902895471056437256) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 48929945329673) (lf 98966985834548) (lf 1108015258624950320) (lf 48929945329673)) (node (lf 4362592311) (lf 138550679928886) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 1130531060959739942) (lf 15101321431) (lf 15101321431)) (node (lf 3277077) (lf 9076861010750892507148) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3178841) (lf 7969930269934786052116) (lf 4630585349)) (node (lf 10920724719606016802824) (lf 702640711539064848) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 13758980235) (lf 1144014369366540342) (lf 13758980235) (lf 13758980235)) (node (lf 1908965) (lf 1130538760896692312) (lf 1908965) (lf 1908965))) (node (node (lf 95117487743115) (lf 774698305241579536) (lf 7305658340891777351716) (lf 95117487743115)) (node (lf 29140480991253) (lf 1008900880973791256) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610133) (lf 1098963530357309448) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980549875) (lf 7305649318299359805448) (lf 16980549875) (lf 16980549875))) (node (node (lf 46731190509587) (lf 1134992876326379548) (lf 9002893904764476096550) (lf 46731190509587)) (node (lf 12953526455) (lf 8265006121918684200988) (lf 12953526455) (lf 12953526455)) (node (lf 761939) (lf 747680004065943574) (lf 761939) (lf 761939)) (node (lf 114852675792889672121417788) (lf 8707908112678497615880) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 846763051944411276) (lf 963875879145463872) (lf 9076861034940148318264) (lf 846763051944411276)) (node (lf 8657575993) (lf 117661435084876) (lf 8657575993) (lf 8657575993)) (node (lf 123709958095056) (lf 127553751547952) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375401) (lf 9002749776382260445198) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1543577607) (lf 3309923) (lf 7969732112650693017622) (lf 1543577607)) (node (lf 90673421238059478307651620) (lf 774698305577123856) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 112713566560397) (lf 8265105220901695832128) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484331) (lf 7231754255613330292744) (lf 16980484331) (lf 16980484331))) (node (node (lf 7527046286980775231620) (lf 1143993478645571600) (lf 1098968476816900132) (lf 7527046286980775231620)) (node (lf 103915996881045) (lf 1008906378532012056) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330671253) (lf 891797947766325260) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 8781397851398063046664) (lf 2023543) (lf 2023543))) (node (node (lf 954862087049461892) (lf 1597512) (lf 882806686598234160) (lf 954862087049461892)) (node (lf 1564851) (lf 105564659515436) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 1071941933532561430) (lf 1728667) (lf 1728667)) (node (lf 1148555360443547838) (lf 6125057699778824273932) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 303139) (lf 138546787188803) (lf 8707836088069808390212) (lf 303139)) (node (lf 1728707) (lf 8264925065921484406828) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 1044936279022436408) (lf 1990891) (lf 1990891)) (node (lf 3506485) (lf 6051207677487115059220) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 7305739397988488773654) (lf 13355901063)) (node (lf 61026184060943) (lf 9298077826646756917264) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436399631) (lf 9371954912317672259668) (lf 5436399631) (lf 5436399631)) (node (lf 8523735087) (lf 8707502788712033533960) (lf 8523735087) (lf 8523735087))) (node (node (lf 26939175854093) (lf 112161125400600) (lf 7969930278730879074340) (lf 26939175854093)) (node (lf 93696104730989123407855638) (lf 1135030259721961496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 85221681004558) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805995245751) (lf 8707691939896383438856) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 117659959222406) (lf 17047249022) (lf 972886377069330480) (lf 117659959222406)) (node (lf 4094074909) (lf 138550143057966) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 1107975678689460260) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 8560117989505461846028) (lf 3350935) (lf 3350935))) (node (node (lf 8412526040113556504708) (lf 1008922877850550356) (lf 8560262136579375169606) (lf 8412526040113556504708)) (node (lf 127008023044231) (lf 9298077842039919706156) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443580645) (lf 1062957274601717828) (lf 16443580645) (lf 16443580645)) (node (lf 3195205) (lf 7674584206371291693076) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 7305793440084505690132) (lf 1335431)) (node (lf 7046897703) (lf 864770297587499024) (lf 9076861061328427384936) (lf 7046897703)) (node (lf 48933166948361) (lf 8265006135112823734324) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 1130538759688732742) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7969930271034297679894) (lf 7453250302387237781643)) (node (lf 3288702993) (lf 12885426200) (lf 3288702993) (lf 3288702993)) (node (lf 5839167571) (lf 1130512367248523272) (lf 5839167571) (lf 5839167571)) (node (lf 7986896979) (lf 7305586267904576503816) (lf 7986896979) (lf 7986896979))) (node (node (lf 114358941237384) (lf 810733699330375708) (lf 936839987327270950) (lf 114358941237384)) (node (lf 35737953558581) (lf 9297933718055750565916) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348761) (lf 882790749048438804) (lf 53332287348761) (lf 53332287348761)) (node (lf 1040507) (lf 8560226073697495678984) (lf 1040507) (lf 1040507))) (node (node (lf 5973155865) (lf 864791194952532022) (lf 7674728341350577111096) (lf 5973155865)) (node (lf 8523341879) (lf 116561118134336) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 1098969578946330662) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 675618012652552206) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 9076734914359372414996) (lf 4630814725)) (node (lf 11745468587) (lf 95667175669776) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 9371954895824997842998) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 1099005862830047336) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720901) (lf 864780748316999696) (lf 8707610890496253411364) (lf 86321394720901)) (node (lf 64324987297813) (lf 1008901980485435416) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 85221279006728) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576181) (lf 8707601867903835865096) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46732801187861) (lf 11543273516) (lf 8560226090190170095654) (lf 46732801187861)) (node (lf 516147) (lf 954848888547246108) (lf 516147) (lf 516147)) (node (lf 104576584825608356753915930) (lf 137998776008726) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1139548161054703804) (lf 8781713103371979554824) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8117414155484147122316) (lf 1135012667535679552) (lf 8707755023276515573828) (lf 8117414155484147122316)) (node (lf 106115624304824) (lf 117661971955796) (lf 106115624304824) (lf 106115624304824)) (node (lf 876645) (lf 138004682096688) (lf 876645) (lf 876645)) (node (lf 3440941) (lf 8560036925811680657422) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4764852231) (lf 3178861) (lf 7305658333195195957270) (lf 4764852231)) (node (lf 130303739125901) (lf 7822203192758487072784) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323533) (lf 9371954901322555981888) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484325) (lf 8707493781512778776584) (lf 16980484325) (lf 16980484325))) (node (node (lf 3154239499) (lf 1335320) (lf 7674674287159932289060) (lf 3154239499)) (node (lf 9002857885867424759956) (lf 1008911876090232856) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406036) (lf 1130522263121756172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13798732086116386390070) (lf 882780298319101960) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 47832447000599) (lf 14228414548) (lf 1044936275599491120) (lf 47832447000599)) (node (lf 1466539) (lf 117659287601196) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 90163174998043) (lf 1810525) (lf 1810525)) (node (lf 70927023841345) (lf 8560027917512914272268) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1400995) (lf 954875276826345539) (lf 8707908145663846449220) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 8264952087519248678956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 1130534360702631992) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 7305586274501646270484) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1677860873) (lf 3449251) (lf 8781478923887937257494) (lf 1677860873)) (node (lf 131403384971431) (lf 10469212184) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920488879407054918) (lf 1130480481410842632) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16040911023) (lf 6124985639985762959368) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957263) (lf 117658683621400) (lf 9002947946860493013028) (lf 5435957263)) (node (lf 105015777091751) (lf 100066027552796) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 882790748645785614) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896681) (lf 7674728314962298044424) (lf 16577896681) (lf 16577896681))) (node (node (lf 31337759301653) (lf 864785697394393132) (lf 1098987168514752560) (lf 31337759301653)) (node (lf 8389107741) (lf 112162266251316) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 137999849750566) (lf 16980353237) (lf 16980353237)) (node (lf 3178761) (lf 7969885229540465754124) (lf 3178761) (lf 3178761))) (node (node (lf 100617059360903) (lf 1008923970718318659) (lf 8707908146763358076998) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 9298167914032467279916) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 1130538759554515012) (lf 15906676933) (lf 15906676933)) (node (lf 3162439) (lf 738671711339446292) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3342663) (lf 9002758786880050085908) (lf 90119)) (node (lf 1035923583015338118) (lf 1144037461594194016) (lf 8560262142076933308496) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 9371765740242601426990) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 972886377069330459) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 79174032212100) (lf 3416479) (lf 8560172038198548529174) (lf 79174032212100)) (node (lf 1071952929991475342) (lf 864776894657298456) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223437) (lf 1130485978969063432) (lf 6510223437) (lf 6510223437)) (node (lf 16040960209) (lf 7674512142180183867400) (lf 16040960209) (lf 16040960209))) (node (node (lf 44533509398541) (lf 138546787147800) (lf 9076770951952484466724) (lf 44533509398541)) (node (lf 135801968418983) (lf 117658213859356) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571270) (lf 1044920335231418382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577667257) (lf 9076680864566774104072) (lf 16577667257) (lf 16577667257))) (node (node (lf 31337759301641) (lf 1008900885470511148) (lf 1044953867785797680) (lf 31337759301641)) (node (lf 12685058221) (lf 139650057355316) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 891803996086911014) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 8781587004781436207116) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3473749) (lf 9076680871163843870740) (lf 1335443)) (node (lf 3825508361) (lf 1143993478645219344) (lf 3825508361) (lf 3825508361)) (node (lf 57730333745161) (lf 7896161325630509187124) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 1071971070926241872) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217707533) (lf 107212047581200) (lf 9002983967960930648086) (lf 42334217707533)) (node (lf 12148170899) (lf 15033171992) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1130522262853320712) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 8781325793804024987656) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 107212853280796) (lf 91268055433254) (lf 12013707411)) (node (lf 3825655833) (lf 7896017197248293535772) (lf 3825655833) (lf 3825655833)) (node (lf 53332287234073) (lf 1044920335634071572) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056427) (lf 936823497874341896) (lf 2056427) (lf 2056427))) (node (node (lf 1269907) (lf 105564055601216) (lf 7969885253729721565240) (lf 1269907)) (node (lf 12819292335) (lf 13690830920) (lf 12819292335) (lf 12819292335)) (node (lf 8657838161) (lf 107762541953072) (lf 8657838161) (lf 8657838161)) (node (lf 3522845) (lf 6789140487533087719438) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 9076843000750429503508) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 112159850332176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344237589254090412032012) (lf 7896125303430559924288) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 1099009161364930670) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552868493) (lf 918813493921603600) (lf 882795691481890852) (lf 112711552868493)) (node (lf 101716973740197) (lf 963869282075574296) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470319301) (lf 738675560435449868) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443547861) (lf 6789149491433807593480) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108525670547) (lf 12215148598) (lf 972868787567788070) (lf 117108525670547)) (node (lf 352283) (lf 7896161312436369653788) (lf 352283) (lf 352283)) (node (lf 1810587) (lf 891797948437413910) (lf 1810587) (lf 1810587)) (node (lf 70927023792239) (lf 7231763265011608305676) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 6509797393) (lf 112155286896675) (lf 8560226106682844512324) (lf 6509797393)) (node (lf 565315) (lf 138552827412566) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 16845373488) (lf 1990885) (lf 1990885)) (node (lf 3457327) (lf 78073915899918) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 828744798566744086) (lf 10134560903)) (node (lf 1062944631225090188) (lf 7527091316375616405520) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117504253868195217548) (lf 1008923970718318664) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 6051171642093026263048) (lf 15906480301) (lf 15906480301))) (node (node (lf 783705509597364358) (lf 98960543219736) (lf 7969876235535350530084) (lf 783705509597364358)) (node (lf 31339772698647) (lf 954875276826345496) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587207) (lf 1098963530625744908) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114783975) (lf 1098953083654111240) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256777044238889312262) (lf 15033720928) (lf 936856480001851440) (lf 10256777044238889312262)) (node (lf 2056347) (lf 100067235512366) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 891802896575283236) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 828739301008605196) (lf 3162371) (lf 3162371))) (node (node (lf 99517413499013) (lf 1135019269370642508) (lf 7969930297422576746566) (lf 99517413499013)) (node (lf 954875284410613892) (lf 7896071249239915102252) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7852630117) (lf 936856485035114564) (lf 7852630117) (lf 7852630117)) (node (lf 3473723) (lf 8781325800401094754324) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 81372450783252) (lf 1106053)) (node (lf 3825524773) (lf 1144052856904466556) (lf 9076843033735778336848) (lf 3825524773)) (node (lf 57730333745223) (lf 8265096203806836424750) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 1130531063107223622) (lf 7047274535) (lf 7047274535))) (node (node (lf 9664798854) (lf 3539325) (lf 7969885235038023893014) (lf 9664798854)) (node (lf 3288719405) (lf 1008892084880637976) (lf 3288719405) (lf 3288719405)) (node (lf 53331750395977) (lf 85221278351368) (lf 53331750395977) (lf 53331750395977)) (node (lf 15973843176) (lf 8781316786604770230280) (lf 15973843176) (lf 15973843176))) (node (node (lf 79724190736521) (lf 10940022812) (lf 9076843009546522525732) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 6641602571436743295004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 1130534357884059662) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 15638143161) (lf 8560181037701221892104) (lf 15638143161) (lf 15638143161))) (node (node (lf 3825410069) (lf 918841538044854318) (lf 1071984262045827120) (lf 3825410069)) (node (lf 16980091053) (lf 116560447045686) (lf 16980091053) (lf 16980091053)) (node (lf 778327) (lf 972868789379727398) (lf 778327) (lf 778327)) (node (lf 3244303) (lf 8707908114877520871436) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3408215) (lf 9002902902068126203924) (lf 872488965)) (node (lf 7046897713) (lf 6641530507245635469328) (lf 7046897713) (lf 7046897713)) (node (lf 630859) (lf 9371954894725486215220) (lf 630859) (lf 630859)) (node (lf 1908841) (lf 1130531064315183192) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 10939924496) (lf 9076861016248450646038) (lf 81000834017446539126980612)) (node (lf 16308920467) (lf 864785690750451736) (lf 16308920467) (lf 16308920467)) (node (lf 64327135158341) (lf 1130533257969762312) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936101522781798484) (lf 738665108900970504) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7748434236364146507923) (lf 954870333855924252) (lf 7969876236634862157862) (lf 7748434236364146507923)) (node (lf 4362543129) (lf 7527091322972686172188) (lf 4362543129) (lf 4362543129)) (node (lf 15101272279) (lf 1098963531162615828) (lf 15101272279) (lf 15101272279)) (node (lf 114852675792889672658419804) (lf 9002983960264349253640) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663780156267462668) (lf 954868685058244672) (lf 8560226100085774745656) (lf 85837127663780156267462668)) (node (lf 1581121) (lf 16912449608) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764496) (lf 114359611818032) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326245) (lf 7969732108252646506510) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 738672805482364950) (lf 13221666949)) (node (lf 59926672416805) (lf 138548129792016) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114897932) (lf 7896161332227578953792) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429720636300764741676) (lf 6051162634893771505672) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7526974222789667537028) (lf 963877532305375248) (lf 1044925280483147812) (lf 7526974222789667537028)) (node (lf 101716973625493) (lf 864791188308672536) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307415701) (lf 828747552983023628) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461493) (lf 7969741112153366380552) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 810733704834072708) (lf 13087801408) (lf 1044926381605847078) (lf 810733704834072708)) (node (lf 1548459) (lf 95669054717996) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 1044920335768289302) (lf 1826971) (lf 1826971)) (node (lf 115457101795695841518534718) (lf 5534689831825006821388) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6510092313) (lf 117653516124227) (lf 9076734940747651481668) (lf 6510092313)) (node (lf 1614019) (lf 139654889193596) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 1130512370469748792) (lf 1990887) (lf 1990887)) (node (lf 3391797) (lf 8781623034677966864398) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208351879) (lf 3162487) (lf 1107967979624464406) (lf 11208351879)) (node (lf 26941189349391) (lf 918813493921644560) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898083468) (lf 9371954907919625748556) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 7305550239107557474312) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95667109314694) (lf 105557613084696) (lf 7969885242734605287460) (lf 95667109314694)) (node (lf 65424633159703) (lf 1008923970718318616) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 738675560569667598) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 7674674271766769500168) (lf 16577781943) (lf 16577781943))) (node (node (lf 117657878806662) (lf 16912449603) (lf 1071964470836232240) (lf 117657878806662)) (node (lf 4362575917) (lf 116559910174766) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 1130531060825522212) (lf 6241755165) (lf 6241755165)) (node (lf 3260675) (lf 972854491231944716) (lf 3260675) (lf 3260675))) (node (node (lf 1026919682631049378) (lf 963886881576763476) (lf 9002947965552190685254) (lf 1026919682631049378)) (node (lf 1630279) (lf 963864884029227052) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 1130522266879852612) (lf 7852564517) (lf 7852564517)) (node (lf 3473729) (lf 6125057704176870785044) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597573) (lf 3539277) (lf 7969822183543728963604) (lf 1597573)) (node (lf 3288653833) (lf 783705503086870544) (lf 9076843038133824847960) (lf 3288653833)) (node (lf 57729796874309) (lf 7527091336166825705524) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 1130534361642156102) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476770955) (lf 3441023) (lf 9002902903167637831702) (lf 11476770955)) (node (lf 3288719377) (lf 11677319192) (lf 3288719377) (lf 3288719377)) (node (lf 123709085556881) (lf 882790748243132424) (lf 123709085556881) (lf 123709085556881)) (node (lf 15839592656) (lf 675614714117668872) (lf 15839592656) (lf 15839592656))) (node (node (lf 79724123619464) (lf 878296495806578716) (lf 828753594659766310) (lf 79724123619464)) (node (lf 9076653869361651826838) (lf 7527046286976412385308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 747682760227078164) (lf 48934106603593) (lf 48934106603593)) (node (lf 135255501242552) (lf 9076689871766028861448) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 48932092846101) (lf 954862087988478004) (lf 130850474541104) (lf 48932092846101)) (node (lf 4362592303) (lf 139650191573046) (lf 4362592303) (lf 4362592303)) (node (lf 17114603743) (lf 1062940781927301158) (lf 17114603743) (lf 17114603743)) (node (lf 3162391) (lf 6051198666989325418510) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 8560226080294565445652) (lf 2483134469)) (node (lf 10920940896786848202760) (lf 7822122127965194256400) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 1053954476615417994) (lf 7896125297933001785398) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1925227) (lf 1062977065811017832) (lf 1925227) (lf 1925227))) (node (node (lf 112709673787531) (lf 878296495001272336) (lf 7674593222366639472676) (lf 112709673787531)) (node (lf 64324987412501) (lf 1135001672419213336) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 1130537656016338952) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 7674584199774221926408) (lf 16443662549) (lf 16443662549))) (node (node (lf 29139004497941) (lf 1135014318951071772) (lf 7969885243834116915238) (lf 29139004497941)) (node (lf 12953526453) (lf 9298023790048298139676) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 747682760361295894) (lf 761931) (lf 761931)) (node (lf 114852565098911132447113276) (lf 9003056017858387312648) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 990878240020267148) (lf 963877535526600768) (lf 7674737355146901635140) (lf 990878240020267148)) (node (lf 8657575985) (lf 123158993305676) (lf 8657575985) (lf 8657575985)) (node (lf 123709958062288) (lf 138004279394352) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457321) (lf 9076536752677232869390) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 9076536757075279380502) (lf 2617319431)) (node (lf 90673421238059478307651596) (lf 7527046280379342618640) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871693) (lf 9298122889031309770816) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726093) (lf 7305541231908302716936) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046286980976582788) (lf 1144021517400522768) (lf 1107975676205858852) (lf 7527046286980976582788)) (node (lf 134702322458773) (lf 918839882200645656) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 1130512367516958732) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975260759) (lf 9002758780282980319240) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7822230220957683957892) (lf 13691543628) (lf 891813885987192880) (lf 7822230220957683957892)) (node (lf 1564843) (lf 11543314476) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 1130534358420930582) (lf 2056395) (lf 2056395)) (node (lf 1148555359906676926) (lf 738667307924226060) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 319523) (lf 138551552344136) (lf 9002983993249698086980) (lf 319523)) (node (lf 1613893) (lf 7084360466799689891884) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1130531062167699512) (lf 1925315) (lf 1925315)) (node (lf 3522869) (lf 675621311187435540) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13356032135) (lf 3277175) (lf 7674674279463350894614) (lf 13356032135)) (node (lf 61026049777679) (lf 9371864802941729341456) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449747471) (lf 9371954913417183887446) (lf 7449747471) (lf 7449747471)) (node (lf 17114718443) (lf 9076437670186895654920) (lf 17114718443) (lf 17114718443))) (node (node (lf 1140973577) (lf 112155286855704) (lf 8560226089090658467876) (lf 1140973577)) (node (lf 93696104703966975552176150) (lf 94568469331996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748167) (lf 137998239137806) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310323383) (lf 8781478916191355863048) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 963870385950048390) (lf 783720904101576748) (lf 1044943972181000240) (lf 963870385950048390)) (node (lf 8389107765) (lf 139649654702126) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 90170356400164) (lf 16980386013) (lf 16980386013)) (node (lf 3482023) (lf 7305793435686459179020) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 1135023662652096579) (lf 8707836089169320017990) (lf 1368103)) (node (lf 126458200121538) (lf 9371864818334892130348) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638241477) (lf 1130533261996294212) (lf 15638241477) (lf 15638241477)) (node (lf 3227973) (lf 7969732111551181389844) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 7674728321559367811092) (lf 1597575)) (node (lf 7046750217) (lf 918813493921251344) (lf 9076870070726705397868) (lf 7046750217)) (node (lf 57729259970569) (lf 9371810779537410097204) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 138001997889606) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3178881) (lf 8560226081394077073430) (lf 1155085)) (node (lf 35737416605713) (lf 589848) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430150867) (lf 936833943771676680) (lf 14430150867) (lf 14430150867)) (node (lf 16577896691) (lf 7674521149379438624776) (lf 16577896691) (lf 16577896691))) (node (node (lf 114358941221000) (lf 864780749122306076) (lf 972868784883105830) (lf 114358941221000)) (node (lf 3825655861) (lf 9371720694350722990108) (lf 3825655861) (lf 3825655861)) (node (lf 48934106505241) (lf 891797948303196180) (lf 48934106505241) (lf 48934106505241)) (node (lf 1007723) (lf 8707800026287440527368) (lf 1007723) (lf 1007723))) (node (node (lf 48932092846089) (lf 954863182198366262) (lf 8560172056890246201400) (lf 48932092846089)) (node (lf 8523341871) (lf 117660629778496) (lf 8523341871) (lf 8523341871)) (node (lf 6510338129) (lf 1107976778201088038) (lf 6510338129) (lf 6510338129)) (node (lf 3391773) (lf 6789077437138304417806) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3440987) (lf 8560262109091584475156) (lf 9463472261)) (node (lf 11611234443) (lf 98965710602256) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 963875879145504832) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 1071986464089030764) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743109) (lf 864770297789153296) (lf 8781397866791225835556) (lf 95117487743109)) (node (lf 93089501971846011145191444) (lf 1135002771930857496) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974708232082422267924) (lf 137997837139976) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 134706483601589) (lf 9002749773083725561864) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 83418980840616371656237074) (lf 13087637548) (lf 9076734924254977064998) (lf 83418980840616371656237074)) (node (lf 516123) (lf 1008892084880998428) (lf 516123) (lf 516123)) (node (lf 1827037) (lf 828747553654112278) (lf 1827037) (lf 1827037)) (node (lf 1139548161054572732) (lf 9003074032256896827400) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1946361873) (lf 1135014321366990912) (lf 9002902928456405270596) (lf 1946361873)) (node (lf 106115624304824) (lf 123159530176596) (lf 106115624304824) (lf 106115624304824)) (node (lf 942181) (lf 134150821412912) (lf 942181) (lf 942181)) (node (lf 3457325) (lf 747675612059320334) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617434119) (lf 3195245) (lf 7674593214670058078230) (lf 2617434119)) (node (lf 103915460010125) (lf 7822230214356251344912) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 9372081002112122585152) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 9002641686692668473352) (lf 15906676941) (lf 15906676941))) (node (node (lf 3154239495) (lf 548888) (lf 7969822192339821985828) (lf 3154239495)) (node (lf 9002839869819446395028) (lf 1135012667535654936) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9002984002601856041108) (lf 1044920335097200652) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13798700558169410289718) (lf 891787497708060680) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10256632912558071889926) (lf 14227767363) (lf 1098979471933243440) (lf 10256632912558071889926)) (node (lf 1466523) (lf 123156845821996) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 90170355744804) (lf 6510321749) (lf 6510321749)) (node (lf 70927023611969) (lf 747674507178983436) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1466531) (lf 963882481382768716) (lf 9076843027138708570180) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 9297969755648862617644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 1107986673805738040) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506487) (lf 7674521155976508391444) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 9076626829067826954262) (lf 40133852274697)) (node (lf 131404458746023) (lf 774704900767711256) (lf 131404458746023) (lf 131404458746023)) (node (lf 12322848423588385046542) (lf 698136016694919176) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 17114718383) (lf 666607514862911496) (lf 17114718383) (lf 17114718383))) (node (node (lf 1140957193) (lf 117653516083224) (lf 9076734923155465437220) (lf 1140957193)) (node (lf 101717107859607) (lf 105563585773596) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 891797947900542990) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896665) (lf 7969876220142187741192) (lf 16577896665) (lf 16577896665))) (node (node (lf 48929945346069) (lf 107213927022636) (lf 108860241657904) (lf 48929945346069)) (node (lf 12953559221) (lf 116560312827956) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 828753601303609382) (lf 14832803997) (lf 14832803997)) (node (lf 3211529) (lf 8560181039900245147660) (lf 3211529) (lf 3211529))) (node (node (lf 127005875364007) (lf 1008923977362178134) (lf 9003056051943247773766) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 9371954890327439704108) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 107760730013723) (lf 15906676901) (lf 15906676901)) (node (lf 3211591) (lf 747678905225494548) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155655) (lf 3408201) (lf 9076545763175022510100) (lf 155655)) (node (lf 1035927981061849222) (lf 1144037459110920259) (lf 8707836094666878156880) (lf 1035927981061849222)) (node (lf 48933703852103) (lf 8265006131814288850990) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 972886381565771846) (lf 1892455) (lf 1892455))) (node (node (lf 79174032212100) (lf 3441021) (lf 8707745990788493377558) (lf 79174032212100)) (node (lf 1071961176664260750) (lf 85766739034136) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5436448785) (lf 738675560167014408) (lf 5436448785) (lf 5436448785)) (node (lf 16040927441) (lf 7969660047360073564168) (lf 16040927441) (lf 16040927441))) (node (node (lf 3288473609) (lf 138551552344088) (lf 972867688056160292) (lf 3288473609)) (node (lf 105015642742935) (lf 123155772080156) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 1130531059349127182) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443580633) (lf 882780302345797640) (lf 16443580633) (lf 16443580633))) (node (node (lf 48929945346057) (lf 1135014320024813612) (lf 1071975465952673840) (lf 48929945346057)) (node (lf 12685058205) (lf 105565330604086) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 1130512369261789222) (lf 6510338135) (lf 6510338135)) (node (lf 3260685) (lf 9076734909961325903884) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3490133) (lf 7674737328758622568468) (lf 1597587)) (node (lf 7046897701) (lf 85771570872336) (lf 7046897701) (lf 7046897701)) (node (lf 99135164195684672269221896) (lf 8265096207105371308084) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781959) (lf 1098992668690514000) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 734172510832263184) (lf 9076770944255903072278) (lf 42334217805837)) (node (lf 16308936883) (lf 16912449560) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 1044920334828765192) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 9076473698983914684424) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 918820090991370268) (lf 8560118003799113007142) (lf 14161191059)) (node (lf 4362543157) (lf 8264952078723155656732) (lf 4362543157) (lf 4362543157)) (node (lf 12691792317210438467608) (lf 1130531059751780372) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072701) (lf 8560262102494514708488) (lf 2072701) (lf 2072701))) (node (node (lf 1269899) (lf 105557948653632) (lf 8560181064089500958776) (lf 1269899)) (node (lf 17114325175) (lf 14227767368) (lf 17114325175) (lf 17114325175)) (node (lf 106390194929471084095537232) (lf 138001863180336) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3277089) (lf 7231862345302922264590) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074117765) (lf 3473761) (lf 9076861015148939018260) (lf 11074117765)) (node (lf 1417261) (lf 116557896908816) (lf 1417261) (lf 1417261)) (node (lf 100344827885064449117683724) (lf 8265060184905422045248) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 5239505895649074839560) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049477) (lf 918841536031588368) (lf 891802890870849572) (lf 95118293049477)) (node (lf 99517816152213) (lf 1008905279020367896) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 747682759690207244) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547829) (lf 7231871349203642138632) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339626117) (lf 12214362166) (lf 8707908129171172032550) (lf 99516339626117)) (node (lf 94905178124558540946620442) (lf 8265096193911231774748) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 1130512368188047382) (lf 1827027) (lf 1827027)) (node (lf 115457138711704186634747998) (lf 7305550241306580729868) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 6510092317) (lf 112163272884296) (lf 8707800059272789360708) (lf 6510092317)) (node (lf 581699) (lf 139652339056726) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 882806692436803640) (lf 1876163) (lf 1876163)) (node (lf 3506479) (lf 7305793436785970806798) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208302727) (lf 3178869) (lf 882787994900496406) (lf 11208302727)) (node (lf 1062952877763674252) (lf 864770298124697616) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707800064226900869260) (lf 1135030259721961544) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590605) (lf 6124958618387998687240) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 79174434898054) (lf 100066497314840) (lf 8560172045895129923620) (lf 79174434898054)) (node (lf 65424767508519) (lf 1135019264605519896) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 698139315632504846) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783959) (lf 74775381016584) (lf 17114783959) (lf 17114783959))) (node (node (lf 118209782145171) (lf 15033172035) (lf 972885277557686320) (lf 118209782145171)) (node (lf 9224227824150015983770) (lf 105564793733166) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 1130512369127571492) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 882782497342357516) (lf 3187075) (lf 3187075))) (node (node (lf 125906229502117) (lf 1144026466477916236) (lf 8560226107782356140102) (lf 125906229502117)) (node (lf 1026932878448541828) (lf 8265006130714777223212) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693637) (lf 1130517868833275972) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 9002686729286012026900) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3440973) (lf 7231952420594004721684) (lf 1138821)) (node (lf 2617548809) (lf 702640708586242064) (lf 1044949471350030416) (lf 2617548809)) (node (lf 48933166964745) (lf 8265105211006091182126) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986864231) (lf 1062958374113345606) (lf 7986864231) (lf 7986864231))) (node (node (lf 9664798852) (lf 3359103) (lf 8560181045397803286550) (lf 9664798852)) (node (lf 35737416622125) (lf 1134992876326060056) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388905489) (lf 137997836484616) (lf 44535388905489) (lf 44535388905489)) (node (lf 130857723298000) (lf 9002677715489687502856) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 114908697059469) (lf 10469531676) (lf 1044925282094219300) (lf 114908697059469)) (node (lf 9076653869361651925158) (lf 6715389547731715719196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 1130538755930636302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135256306680024) (lf 8707754990291166740488) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 5972893717) (lf 954870335063883822) (lf 1108013059601662000) (lf 5972893717)) (node (lf 16980091037) (lf 117659958689846) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 1130522264866586662) (lf 8523604055) (lf 8523604055)) (node (lf 3490065) (lf 9003056020057410568204) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3473751) (lf 9076689878363098628116) (lf 1409359877)) (node (lf 7046832137) (lf 6715317483540607893520) (lf 7046832137) (lf 7046832137)) (node (lf 7181279307) (lf 7527136373262611120182) (lf 7181279307) (lf 7181279307)) (node (lf 1621353597059760200) (lf 1062968269717995608) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 81000834017453136398098436) (lf 9664225296) (lf 747687701318516772) (lf 81000834017453136398098436)) (node (lf 8929043885775664726162) (lf 918828887084204056) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610181) (lf 1071941932593037320) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101522781798452) (lf 6789140484234552836104) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1220629) (lf 1008895937198424092) (lf 8560172046994641551398) (lf 1220629)) (node (lf 106115288719541) (lf 7822284264148849655836) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272277) (lf 738675561106538518) (lf 15101272277) (lf 15101272277)) (node (lf 114852675792889672658419772) (lf 9076770936559321677832) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914386137229) (lf 954868679756505152) (lf 9076770962947600744504) (lf 103914386137229)) (node (lf 4362543153) (lf 17046683720) (lf 4362543153) (lf 4362543153)) (node (lf 1013431976714764496) (lf 138002668585008) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260711) (lf 8560027918612425900046) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 7305649325995941199894) (lf 13221798021)) (node (lf 59926672416781) (lf 139647641436176) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082885) (lf 8265096213702441074752) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788191944845393964) (lf 6124949611188743929864) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 7527046280383705464964) (lf 1134986279256612880) (lf 1062939679261065252) (lf 7527046280383705464964)) (node (lf 134702591025317) (lf 100060390408216) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771093) (lf 882790748511567884) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664330421) (lf 8560036922513145774088) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954848892909928580) (lf 1335368) (lf 9076861025044543668262) (lf 954848892909928580)) (node (lf 1548443) (lf 98967589650476) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 1130531059885998102) (lf 1728715) (lf 1728715)) (node (lf 1148555360443678942) (lf 7969660049559096819724) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 6510092305) (lf 123156241842248) (lf 936856483223175236) (lf 6510092305)) (node (lf 1630403) (lf 7084333445201925619756) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 936849887965347896) (lf 1892547) (lf 1892547)) (node (lf 3424565) (lf 9076861011850404134926) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 3211639) (lf 82471962411030) (lf 13355835527)) (node (lf 26941189316623) (lf 1134986279256653840) (lf 26941189316623) (lf 26941189316623)) (node (lf 6376005703) (lf 8265105231896812109908) (lf 6376005703) (lf 6376005703)) (node (lf 1957999) (lf 7969633025762309292040) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 107215269134360) (lf 8560181053094384680996) (lf 1187857)) (node (lf 93694038668630720082395158) (lf 1135024762163740696) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151174) (lf 747682759824424974) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 7969822176946659196936) (lf 16577650871) (lf 16577650871))) (node (node (lf 117659959222418) (lf 16913031292) (lf 107760730013744) (lf 117659959222418)) (node (lf 8389140541) (lf 117659421818926) (lf 8389140541) (lf 8389140541)) (node (lf 8389369885) (lf 1062939682415673380) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 1044912086343614476) (lf 3293443) (lf 3293443))) (node (node (lf 1026915284114751620) (lf 1008922875703066708) (lf 9076734941847163109446) (lf 1026915284114751620)) (node (lf 5839069255) (lf 7822338316140471222316) (lf 5839069255) (lf 5839069255)) (node (lf 6778560549) (lf 1044942876092203076) (lf 6778560549) (lf 6778560549)) (node (lf 3522881) (lf 738671705970737172) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 8560117993903508357140) (lf 1138823)) (node (lf 7046832167) (lf 810727101253746704) (lf 1044953869396541528) (lf 7046832167)) (node (lf 44535120437257) (lf 7822284277342989189172) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 1098987171132375110) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3473791) (lf 9076689879462610255894) (lf 13624254603)) (node (lf 35737416622097) (lf 12080021528) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027432081) (lf 1130511267736879112) (lf 14027432081) (lf 14027432081)) (node (lf 1990771) (lf 6789077433839769534472) (lf 1990771) (lf 1990771))) (node (node (lf 936828446616682632) (lf 783715955829489692) (lf 882796790993518630) (lf 936828446616682632)) (node (lf 9076653868811560468630) (lf 7822194192156302082076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 85222083657748) (lf 48934106603545) (lf 48934106603545)) (node (lf 134155989614776) (lf 891787501600555016) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 3825410057) (lf 1008905283517022260) (lf 135248521117744) (lf 3825410057)) (node (lf 8523358271) (lf 12885491776) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 1071947981182058534) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 6051207674188580175886) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630618117) (lf 3342681) (lf 8781587009179482718228) (lf 4630618117)) (node (lf 1400875) (lf 9371648630159615164432) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 7896161326730020814902) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 1130533264412213352) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049483) (lf 783705504496336912) (lf 7969741127546529169444) (lf 95118293049483)) (node (lf 64325255864357) (lf 1144008871808172056) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 1107970729612066824) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662517) (lf 7969732104954111623176) (lf 16443662517) (lf 16443662517))) (node (node (lf 46731190542357) (lf 1144003926019784732) (lf 8560181054193896308774) (lf 46731190542357)) (node (lf 105565532897460) (lf 9371810766343270563868) (lf 105565532897460) (lf 105565532897460)) (node (lf 680011) (lf 82466593529878) (lf 680011) (lf 680011)) (node (lf 139104664527037) (lf 9076842994153359736840) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 990895282651873428) (lf 1008911880586788928) (lf 7969885260326791331908) (lf 990895282651873428)) (node (lf 96718788228421268288241712) (lf 138552156323916) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 123709823844560) (lf 129752774836272) (lf 123709823844560) (lf 123709823844560)) (node (lf 3375405) (lf 747675606690611214) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764803079) (lf 3309929) (lf 747680004737122326) (lf 4764803079)) (node (lf 90673421238057828838834188) (lf 9297933711458680799248) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323589) (lf 9371909865326282195008) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726061) (lf 7969624018563054534664) (lf 15906726061) (lf 15906726061))) (node (node (lf 1171471) (lf 89620666875928) (lf 90168543805476) (lf 1171471)) (node (lf 6936804533563976614036) (lf 954868679756480536) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406084) (lf 936833944040112140) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826975031351) (lf 747672313524437000) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 954862087519248516) (lf 13690830915) (lf 936849882931986480) (lf 954862087519248516)) (node (lf 1564827) (lf 112161729380396) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 747687708499165220) (lf 1663131) (lf 1663131)) (node (lf 9408965512754617893054) (lf 7231862344203410636812) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1351843) (lf 139646433034307) (lf 9076770969544670511172) (lf 1351843)) (node (lf 46734412161093) (lf 7527082324569524437036) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 1062950677531951160) (lf 1925283) (lf 1925283)) (node (lf 3359031) (lf 6789077440436839301140) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3309943) (lf 7969822184643240591382) (lf 7305658333200028598407)) (node (lf 91277957943850287122169894) (lf 9298113855443775946768) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7449698375) (lf 9372081014206750490710) (lf 7449698375) (lf 7449698375)) (node (lf 16040943791) (lf 5534689829625983565832) (lf 16040943791) (lf 16040943791))) (node (node (lf 26939175854089) (lf 116559171977240) (lf 8707800041680603316260) (lf 26939175854089)) (node (lf 93696104730989123407757334) (lf 95667980976156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 828747553117241358) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310192311) (lf 828737106817253384) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1677910037) (lf 878297596391964716) (lf 1062958370958917680) (lf 1677910037)) (node (lf 4094009373) (lf 105565196386356) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 91262686642203) (lf 15101304989) (lf 15101304989)) (node (lf 3514795) (lf 7969876222341210996748) (lf 3514795) (lf 3514795))) (node (node (lf 3691372583) (lf 1135023667417153620) (lf 9076770970644182138950) (lf 3691372583)) (node (lf 117661100425350) (lf 8265096202707324796972) (lf 117661100425350) (lf 117661100425350)) (node (lf 15638241445) (lf 1071964473856475204) (lf 15638241445) (lf 15638241445)) (node (lf 3293509) (lf 8560027921910960783380) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 7969876226739257507860) (lf 1204363)) (node (lf 3825606693) (lf 954842291477086224) (lf 1108015259296120940) (lf 3825606693)) (node (lf 57730333810761) (lf 918833285130944564) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 1044949473161969744) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957888523) (lf 3211649) (lf 9076734915458884042774) (lf 24740957888523)) (node (lf 4362477585) (lf 13690830872) (lf 4362477585) (lf 4362477585)) (node (lf 16309199059) (lf 1130517864806744072) (lf 16309199059) (lf 16309199059)) (node (lf 16443662547) (lf 7969669054559328321544) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 864776894858919964) (lf 1044926379994775590) (lf 1204243)) (node (lf 31339772813337) (lf 7084360458003596869660) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287332425) (lf 1130512368053829652) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072827) (lf 8781587002582412951560) (lf 2072827) (lf 2072827))) (node (node (lf 84628054252196339615170568) (lf 1008906383028650038) (lf 9076680890955053170744) (lf 84628054252196339615170568)) (node (lf 12953575607) (lf 123158187999296) (lf 12953575607) (lf 12953575607)) (node (lf 70925010280529) (lf 1130538757541249062) (lf 70925010280529) (lf 70925010280529)) (node (lf 3440925) (lf 8781325797102559870990) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3473755) (lf 9076770943156391444500) (lf 10000343173)) (node (lf 15772000427) (lf 100065222246416) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 1008911876090298432) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 1099008061853302892) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787525) (lf 878307490117713936) (lf 9002758795676143108132) (lf 112709673787525)) (node (lf 93091568025198314593337380) (lf 1144009971319816216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400518164) (lf 698136016963354636) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980549861) (lf 9076536749378697986056) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980840614172431630340) (lf 11678277678) (lf 8560262118987189125158) (lf 83418980840614172431630340)) (node (lf 417835) (lf 7822338307344378200092) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 1130504671606538262) (lf 1810643) (lf 1810643)) (node (lf 1139548160517701820) (lf 9076861008551869251592) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 4362313753) (lf 1144019869408149568) (lf 9076689904751377694788) (lf 4362313753)) (node (lf 12953567420) (lf 138552693194836) (lf 12953567420) (lf 12953567420)) (node (lf 106994141370981130044981282) (lf 135250333057072) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506477) (lf 891790796242944014) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4764917767) (lf 3309933) (lf 7969741119849947774998) (lf 4764917767)) (node (lf 130303739076749) (lf 9297969740255699828752) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 954875276826345544) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 9076428662987640897544) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961448974183116652550) (lf 1597464) (lf 8560118002699601379364) (lf 9961448974183116652550)) (node (lf 9002857884217955877012) (lf 1144019866924613656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 1130531059214909452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783987) (lf 936823494652854280) (lf 17114783987) (lf 17114783987))) (node (node (lf 10256777027746147745798) (lf 14228676692) (lf 1107986671322202160) (lf 10256777027746147745798)) (node (lf 2056371) (lf 138550008840236) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 137999715532836) (lf 6510321741) (lf 6510321741)) (node (lf 70926889394241) (lf 7231871351402665394188) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1351717) (lf 963882476215304259) (lf 1044942874280263748) (lf 1351717)) (node (lf 125908377247941) (lf 7527091331768779194412) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 101165472677944) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 7969669061156398088212) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4899086345) (lf 3219847) (lf 7305793441184017317910) (lf 4899086345)) (node (lf 131403384938639) (lf 783712100156669976) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879407054862) (lf 1130481580922486792) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 140203773452463) (lf 6789068426640514777096) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 26939175837705) (lf 117660831105048) (lf 936838891037130788) (lf 26939175837705)) (node (lf 135802102669479) (lf 10469572636) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 1130512367651176462) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577896633) (lf 8560172030501967134728) (lf 16577896633) (lf 16577896633))) (node (node (lf 1677910025) (lf 918828887084204067) (lf 972891874627551280) (lf 1677910025)) (node (lf 12953559213) (lf 117659824472116) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 1130504672680280102) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 8707754992490189996044) (lf 3326217) (lf 3326217))) (node (node (lf 127005875298439) (lf 1135024766928781398) (lf 9076843028238220197958) (lf 127005875298439)) (node (lf 44535120453701) (lf 8264952088618760306734) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 138001863671876) (lf 16443547845) (lf 16443547845)) (node (lf 3227975) (lf 6789149498030877360148) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155659) (lf 3457353) (lf 747678910594203668) (lf 155659)) (node (lf 8486322024707295297670) (lf 1144052852273938467) (lf 9076770976141740277840) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 1144009971320029230) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986815079) (lf 1130522267014070342) (lf 7986815079) (lf 7986815079))) (node (node (lf 79174032212100) (lf 3473789) (lf 882787998927192086) (lf 79174032212100)) (node (lf 1071961176664227982) (lf 918820090991050776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223433) (lf 747682759421771784) (lf 6510223433) (lf 6510223433)) (node (lf 15906709713) (lf 8559955857719852957704) (lf 15906709713) (lf 15906709713))) (node (node (lf 44533509398537) (lf 139648916504600) (lf 8707908128071660404772) (lf 44533509398537)) (node (lf 135802505322663) (lf 138548935098396) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 1062934733740933134) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443580601) (lf 7674737322161552801800) (lf 16443580601) (lf 16443580601))) (node (node (lf 48932092846103) (lf 95668450951214) (lf 118755846455344) (lf 48932092846103)) (node (lf 16980091061) (lf 12214403126) (lf 16980091061) (lf 16980091061)) (node (lf 794719) (lf 936839992360697894) (lf 794719) (lf 794719)) (node (lf 3293453) (lf 936825696897597452) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 8560181044298291658772) (lf 7158066364012550996100)) (node (lf 7046733833) (lf 6346382602065745772560) (lf 7046733833) (lf 7046733833)) (node (lf 99135754527523827993837576) (lf 8265105214304626065460) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577781927) (lf 1107999867945271376) (lf 16577781927) (lf 16577781927))) (node (node (lf 80999653353768227677749252) (lf 702640711203520528) (lf 972859991474765846) (lf 80999653353768227677749252)) (node (lf 12282388627) (lf 17046683672) (lf 12282388627) (lf 12282388627)) (node (lf 8929188018558074372242) (lf 1130531058946473992) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 675614719486377992) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 954852741669879836) (lf 7305793449980110340134) (lf 12013723795)) (node (lf 35737953542169) (lf 9297969746852769595420) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622509781) (lf 1062934734143586324) (lf 123709622509781) (lf 123709622509781)) (node (lf 70926889558125) (lf 8707836055084459556872) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1286173) (lf 918839888039215168) (lf 9076689898154307928120) (lf 1286173)) (node (lf 17114325167) (lf 14362001480) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179345) (lf 108862053597232) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227941) (lf 7305649321597894688782) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 1107966880784498708) (lf 13221601413)) (node (lf 26941055131685) (lf 117657408552976) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947084) (lf 9298077853035035983936) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 5460866824533992112136) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552966797) (lf 954852740864573456) (lf 936838887815643172) (lf 112711552966797)) (node (lf 103916265447589) (lf 1135006070465789976) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510599237781) (lf 85221546786828) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443416757) (lf 7305658325498614562824) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108525670533) (lf 12886237248) (lf 9003056034351061729318) (lf 117108525670533)) (node (lf 1564861) (lf 9298122869240100470812) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 936833944711200790) (lf 1827019) (lf 1827019)) (node (lf 115457138711704186634616894) (lf 8559928838321111941132) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 4362280977) (lf 116559171977288) (lf 8781587035567761784900) (lf 4362280977)) (node (lf 614467) (lf 138553498501216) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 1130511270958104632) (lf 1876131) (lf 1876131)) (node (lf 3522863) (lf 7969876223440722624526) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355786375) (lf 3195253) (lf 891795194289455126) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 7527136352371890192400) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 8265096220299510841420) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 639585917098639368) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95667176464522) (lf 100060054863896) (lf 9002893903664964468772) (lf 95667176464522)) (node (lf 65424767508503) (lf 963886874261880856) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 698140415144149006) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783927) (lf 7231952413996934955016) (lf 17114783927) (lf 17114783927))) (node (node (lf 118209782145159) (lf 15033983072) (lf 1044942872669356080) (lf 118209782145159)) (node (lf 1548349) (lf 11677532206) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 972867689868099620) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 891789696731316236) (lf 3195139) (lf 3195139))) (node (node (lf 125906229436549) (lf 1144026463994478659) (lf 8707800060372300988486) (lf 125906229436549)) (node (lf 1026937276495052932) (lf 9298023798844391161900) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693605) (lf 972885277557686299) (lf 7315693605) (lf 7315693605)) (node (lf 3375425) (lf 9076473705580984451092) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 7305739396888977145876) (lf 1204357)) (node (lf 7046750245) (lf 9663873040) (lf 9076861048134287851600) (lf 7046750245)) (node (lf 57729259986953) (lf 9371954891426951331886) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927751) (lf 1130533262130511942) (lf 7449927751) (lf 7449927751))) (node (node (lf 1006739467) (lf 3383707) (lf 8707754997987748134934) (lf 1006739467)) (node (lf 26941189365777) (lf 1144000075715018776) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750363153) (lf 828747552714588168) (lf 53331750363153) (lf 53331750363153)) (node (lf 15973843152) (lf 9076464691784659927048) (lf 15973843152) (lf 15973843152))) (node (node (lf 114908697059465) (lf 13087506460) (lf 9076861023945032040484) (lf 114908697059465)) (node (lf 9076653869361651925142) (lf 7084324429206577840156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 698140415546802196) (lf 1777753) (lf 1777753)) (node (lf 135256306679992) (lf 8781541966586139164680) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 31337759285257) (lf 864790095440904244) (lf 127551939608624) (lf 31337759285257)) (node (lf 1564735) (lf 123157516910646) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 1044926383417786406) (lf 1040479) (lf 1040479)) (node (lf 3522833) (lf 1044912087954685964) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 891794098670321684) (lf 2483101701)) (node (lf 7046897673) (lf 7084252365015470014480) (lf 7046897673) (lf 7046897673)) (node (lf 15772262603) (lf 8265006136212335362102) (lf 15772262603) (lf 15772262603)) (node (lf 1908967) (lf 1071975468972752984) (lf 1908967) (lf 1908967))) (node (node (lf 86321394720907) (lf 13087408144) (lf 6789149506826970382372) (lf 86321394720907)) (node (lf 1482805) (lf 963864884028997656) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 1130534357481406472) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724904574675183108148) (lf 7231862342004387381256) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 29138736029715) (lf 1134996726765027356) (lf 8707745999584586399782) (lf 29138736029715)) (node (lf 12416639157) (lf 7896071240443822080028) (lf 12416639157) (lf 12416639157)) (node (lf 123159866687700) (lf 1130493676490096662) (lf 123159866687700) (lf 123159866687700)) (node (lf 114852675792889672658288700) (lf 972852294893371400) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572181645) (lf 963875884313002048) (lf 972878683172438072) (lf 121506572181645)) (node (lf 70922862534705) (lf 116561923440716) (lf 70922862534705) (lf 70922862534705)) (node (lf 123709958095064) (lf 118757658394672) (lf 123709958095064) (lf 123709958095064)) (node (lf 3326247) (lf 8781388847497343172622) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3195235) (lf 7674584207470803320854) (lf 1105927)) (node (lf 59926403915789) (lf 7084324422609508073488) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 9371900858127027437632) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429788191944442740780) (lf 630578717843881992) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 7527046286980976582794) (lf 1135014318145765392) (lf 1071946878650023972) (lf 7527046286980976582794)) (node (lf 134702591025301) (lf 963870381587218456) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206597) (lf 1130511268005314572) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298262528114529304756) (lf 8707610875103090622472) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954862087519248530) (lf 589891) (lf 1071947979370119206) (lf 954862087519248530)) (node (lf 2056381) (lf 100067101294636) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 1062934734277804054) (lf 2056403) (lf 2056403)) (node (lf 1148555360443678910) (lf 6051207673089068548108) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1297071878934036496) (lf 138549404860488) (lf 8560262135479863541828) (lf 1297071878934036496)) (node (lf 1663171) (lf 7527055302971760164908) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 1130522266074546232) (lf 1892515) (lf 1892515)) (node (lf 3473717) (lf 1071934785230585870) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11208417415) (lf 3228023) (lf 7231952421693516349462) (lf 11208417415)) (node (lf 61026184060967) (lf 7822338300747308433424) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449747527) (lf 9298167936022699835476) (lf 7449747527) (lf 7449747527)) (node (lf 8523735147) (lf 8559928836122088685576) (lf 8523735147) (lf 8523735147))) (node (node (lf 1140973581) (lf 10939334680) (lf 9076689887159191650340) (lf 1140973581)) (node (lf 93696104730989123407855654) (lf 1144031961552699416) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103366625961301253300994070) (lf 1130494775464869902) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310421687) (lf 8560117987306438590472) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963870385950048390) (lf 17046683715) (lf 936857579513495600) (lf 963870385950048390)) (node (lf 4094074925) (lf 123156980039726) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 1071946881670430756) (lf 15101305045) (lf 15101305045)) (node (lf 3318163) (lf 7674674273965792755724) (lf 3318163) (lf 3318163))) (node (node (lf 1026919682161262724) (lf 1008922871206674499) (lf 936857582734803014) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 7896125292435443646508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 1130531062973005892) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 6789140490831622602772) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 8707691946493453205524) (lf 1204359)) (node (lf 3825524745) (lf 819734300642705424) (lf 9076861052532334362712) (lf 3825524745)) (node (lf 57730333745221) (lf 7896071253637961613364) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 1130537660177088582) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3506559) (lf 891795198181949462) (lf 11476787339)) (node (lf 4362477613) (lf 12214255640) (lf 4362477613) (lf 4362477613)) (node (lf 15101206673) (lf 891797947497889800) (lf 15101206673) (lf 15101206673)) (node (lf 7986913395) (lf 7231799291609604079624) (lf 7986913395) (lf 7986913395))) (node (node (lf 114358941237388) (lf 810737553593761820) (lf 891803990382477350) (lf 114358941237388)) (node (lf 1515577) (lf 7895981168451274506268) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 828747553519894548) (lf 53332287348809) (lf 53332287348809)) (node (lf 1024123) (lf 7969930263337716285448) (lf 1024123) (lf 1024123))) (node (node (lf 5972893705) (lf 1135006073083625524) (lf 7305793459875714990136) (lf 5972893705)) (node (lf 4228309039) (lf 112163071557696) (lf 4228309039) (lf 4228309039)) (node (lf 139653010940118) (lf 1130534359494672422) (lf 139653010940118) (lf 139653010940118)) (node (lf 3326231) (lf 6124994650483552600078) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 9002947938064399990804) (lf 4630683653)) (node (lf 3154485291) (lf 94567664025616) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921869) (lf 8265105215404137693238) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133265261412394) (lf 1071984265065775208) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112710479093899) (lf 810737552788455440) (lf 8560036937906308562980) (lf 112710479093899)) (node (lf 64325255864341) (lf 864786790262095896) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762089264516544363790356) (lf 1130538755527983112) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576213) (lf 8560027915313891016712) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46732801155093) (lf 11544059948) (lf 9076689888258703278118) (lf 46732801155093)) (node (lf 499739) (lf 918820090991411228) (lf 499739) (lf 499739)) (node (lf 679963) (lf 85222217875478) (lf 679963) (lf 679963)) (node (lf 1139548161054703836) (lf 1044909888931430408) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 990895282651873420) (lf 1135012670153392192) (lf 8560181070686570725444) (lf 990895282651873420)) (node (lf 106115624304824) (lf 139651667968076) (lf 106115624304824) (lf 106115624304824)) (node (lf 843877) (lf 130852286480432) (lf 843877) (lf 843877)) (node (lf 3391789) (lf 7969741115451901263886) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1543626759) (lf 3506539) (lf 6789149499130388987926) (lf 1543626759)) (node (lf 95119232770189) (lf 7084333429808762830864) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 9298167925027583557696) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 8559919828922833928200) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3154255887) (lf 85766403489816) (lf 7305739405685070168100) (lf 3154255887)) (node (lf 9002857885867424759972) (lf 963875879145439256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8117540287063797563540) (lf 972862741059141644) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13798732086116386390102) (lf 828737101985349640) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1237015) (lf 13691805772) (lf 972878680487821360) (lf 1237015)) (node (lf 2056383) (lf 116559775957036) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 1130494776941264932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70927023841377) (lf 7305649320498383061004) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1368227) (lf 139651063988296) (lf 972885280242204740) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 7822230229749414133804) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 1071957876786708536) (lf 1990851) (lf 1990851)) (node (lf 3408183) (lf 7231799298206673846292) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3342711) (lf 8560117995003019984918) (lf 1122313)) (node (lf 91277957943850287122169870) (lf 9372080975723843518480) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449665551) (lf 698134917183275016) (lf 7449665551) (lf 7449665551)) (node (lf 17114718439) (lf 6051198663690790535176) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473615) (lf 116553870237720) (lf 8781587017975575740452) (lf 3288473615)) (node (lf 101717107957927) (lf 98966515908636) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881991) (lf 1130504671069667342) (lf 122610110881991) (lf 122610110881991)) (node (lf 9372058511608756486326) (lf 7305793433487435923464) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 13745439023113) (lf 810742501865848876) (lf 1071965570347876400) (lf 13745439023113)) (node (lf 8389107757) (lf 12080185396) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 91269867372582) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 8560172032700990390284) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120685952352403462) (lf 1144030862041055299) (lf 972886379753832518) (lf 88859811120685952352403462)) (node (lf 126457193447558) (lf 8265105209906579554348) (lf 126457193447558) (lf 126457193447558)) (node (lf 16443613413) (lf 1098986071620747332) (lf 16443613413) (lf 16443613413)) (node (lf 3342661) (lf 9002749779680795328532) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 8560172037099036901396) (lf 1335435)) (node (lf 3288637449) (lf 1008885487810838544) (lf 3288637449) (lf 3288637449)) (node (lf 48933703852041) (lf 954862082686779444) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 1130531063778312272) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957921293) (lf 3244417) (lf 936831194455736342) (lf 24740957921293)) (node (lf 3691421747) (lf 14227767320) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 972852292208517128) (lf 14295916691) (lf 14295916691)) (node (lf 16443662515) (lf 8559964864919107715080) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 89620667236380) (lf 1098969576328527910) (lf 1543675923)) (node (lf 4362543159) (lf 810733699665920028) (lf 4362543159) (lf 4362543159)) (node (lf 53332287332377) (lf 936833944576983060) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089211) (lf 9002947931467330224136) (lf 2089211) (lf 2089211))) (node (node (lf 237595) (lf 1135007172595253302) (lf 882806690624864312) (lf 237595)) (node (lf 12953575599) (lf 138551351017536) (lf 12953575599) (lf 12953575599)) (node (lf 6510288977) (lf 91269868027942) (lf 6510288977) (lf 6510288977)) (node (lf 3473693) (lf 6125057700878335901710) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 972858891963138068) (lf 11074084997)) (node (lf 11745452171) (lf 105562780467216) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 1144019866924679232) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 1108015261108060268) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293082253) (lf 89619861930000) (lf 747687706687225892) (lf 95118293082253)) (node (lf 93091568025198314593337364) (lf 864790088797028376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530437) (lf 698139315498287116) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980549845) (lf 738665114269679624) (lf 16980549845) (lf 16980549845))) (node (node (lf 83418980840616371656237060) (lf 12080930868) (lf 8707836071577133973542) (lf 83418980840616371656237060)) (node (lf 417819) (lf 8265060165114212745244) (lf 417819) (lf 417819)) (node (lf 1810635) (lf 882790749182656534) (lf 1810635) (lf 1810635)) (node (lf 9335178535360133824700) (lf 1062924287440945160) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6509797401) (lf 1144019866924638272) (lf 891820486949388356) (lf 6509797401)) (node (lf 12953567416) (lf 139652204838996) (lf 12953567416) (lf 12953567416)) (node (lf 1892581) (lf 8590327835) (lf 1892581) (lf 1892581)) (node (lf 3522861) (lf 972855590743572494) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4765048839) (lf 3342701) (lf 8781397859094644441110) (lf 4765048839)) (node (lf 846771849111306380) (lf 9371756716550672252944) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629901) (lf 1008918473160097864) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484301) (lf 630578723212591112) (lf 16980484301) (lf 16980484301))) (node (node (lf 96216999387275) (lf 94568939094040) (lf 7305793448880598712356) (lf 96216999387275)) (node (lf 9002857885867424645268) (lf 116553870278680) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834291348) (lf 1062934733606715404) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880279) (lf 972852292208689160) (lf 16577880279) (lf 16577880279))) (node (node (lf 10256777044238889312274) (lf 14362632278) (lf 101163660148784) (lf 10256777044238889312274)) (node (lf 1400987) (lf 139649520484396) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 828752501791981604) (lf 8389402717) (lf 8389402717)) (node (lf 1729453183866765376) (lf 7305658327697637818380) (lf 1729453183866765376) (lf 1729453183866765376))) (node (node (lf 3557138469) (lf 1008918473160097859) (lf 9076861041537218084932) (lf 3557138469)) (node (lf 117111747289221) (lf 8264961094718503436332) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 891820488761327684) (lf 7852597349) (lf 7852597349)) (node (lf 3391803) (lf 8559964871516177481748) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4899151881) (lf 3375485) (lf 7674728322658879438870) (lf 4899151881)) (node (lf 855780147877691534) (lf 810733698323546136) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1712209) (lf 698139315229851656) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983726) (lf 7231790284410349322248) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44531361882121) (lf 123156241842200) (lf 8560262117887677497380) (lf 44531361882121)) (node (lf 135802102669463) (lf 112160655638556) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 936833944174329870) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577798361) (lf 8707745983091911983112) (lf 16577798361) (lf 16577798361))) (node (node (lf 3825410071) (lf 918828892922937388) (lf 1044949469739221040) (lf 3825410071)) (node (lf 12953559197) (lf 123157382692916) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 882796796832153638) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 9002902897670079692812) (lf 3178765) (lf 3178765))) (node (node (lf 819750800901554310) (lf 1144031966183538774) (lf 1044943973791891526) (lf 819750800901554310)) (node (lf 48933166964805) (lf 7896026214343152943150) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 936857584546742342) (lf 16443547813) (lf 16443547813)) (node (lf 3260743) (lf 7969741118750436147220) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p31217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9a22dc45d07c9114622d84510aad13f627e8556899f0f3430c84cea6ab04148635353832e4d462d08524a69b17a487c53418dba176a183c05526690c0e181830706c94cfe879934d2682436499f90b30426431a9a7c7430dad4cfe38590f121f6075c30e820525260b84827933f24f243a299fc1850c224cfa9a6c70126854d2e3f28876a69320fc43a534783ae08123b7c76f0fe94d1643d886aa68743649a0c229218d4cfe02a83c509ce0fbc3fc87ff10f621843bc8795267d219e43386aca67f02040008160a67b0bf4102533987964ce299dc24106c94b1e96387f0a673012c1f353378c3a4a4a99ac3c50c2213941f753338016006c2fe84c907cd4cc698e880126534ca4316532f8a8e1182996c61f0dee4cae2e8867ea65320fc42a52bb878617a425683da8a170f3495d45098a121514285532780e648ca992c49b0a0d1a6e34d85fd0bb54c8e25783daa64317f426492bc81d30f2c074415d878a0fbc0ae93110ffd4c7e2738ae0a63b184427583ee87f3018c04443138c4a019c1fc431186220d44189531b80ae057298cc7510cfd4c5e27d83f8a62b003c0058168a627002c0b543f3879a0fca988c8610f294c3e03683f685bf1b94373816c85b70b7c1a482daa61b15bc2c885aca4bf01cc92f484f8b7a1b5c427887d10d92f6e1b6836906d62f6a0b8c5410a760e943a8416d82e2005c0b6530b8dce4a42984c1d5008a07a2565c32906360c9456553078242052a05bc01d016e48d2982c7170ad2028c39e864704a64c0e44387bb90c61eea3dfc7ef0f7d4c0630081f0898b13142ab52ff91b2071c4a352fd95322a5418c8a96a5f70e8c18552f9824205aa97bca9303922dba917c2770e3248ba97ac12102a14bc62df85c125e14bce31c866aa5e319fc34652ef81220332974c14325cd49be1cf926e8b6b4a8c97445b38b6a14ec2d952ed85e2224e44987d990f21f62975c3cb0bfa0fa42bd84d303694ba655181bb16094b9e2bd81b4a5cb4b9497381cd15314b9e55192e58392071c5ce41b7834206da971c1cd0392070c54152e1a5c2071c0e08a78a5c32a640dd8afaa5bf06940d080caa5bb127435252db90fa219a96cc09101c94b5e1cf83b6a5ab00642ed52d385420d92968c04b02994b3e0eb86230bb513d609484f5094d4b3608b808aa5970224964c08b00c2045a963c87d0ef54b163fc887b0ef14b0e210840719314b0611c827ea57f2214410c87910414af61e592bb80820f9a95cc5db0e421a842ab52b787260ed2396c36d0e591cae2af872a87b30f0c1ec52b590f61fe2959c5430aaa118a396c7170e594ac60318084a55f06240be81951fa91cae38b872a9a1f343c640817518fd343e0c4817d1a1d1a76390869ca55b0f0c2f0841307b11a7634e85568d9b1b3439d52ab82420532069c42b0aba110a067c0cf001a034a364c71f0b2a1bd43a846b78d921adc2ed473d86ee191c39845338e3e0e842c987510c3e0e042b9873d0c720552225c59325491116222853308954aa62ad851d0b494a9e38e85790d7e1cfa952c71f07421d4a951c1c9038629e2598cb311516070456c4b318376071c59843c18afa1cf20aac71d0e761cf434d85f70bb5053e0a7800f02a90efe0ea803f0bfe0b340f7408d87820d1c1df408b811a002c04552a180c6022a94fc04b07c51da600e801701c91d9e00487690ecd4a7631f8432a537025422780cca5331c7c36e87510a8a1a9294bc88d10814a562f983e0a527075c17d8204a5230e943a744cf89f20fe2261c4c3099e155a947c61d04094a361548364a51715dc2335289879a186c1fc528785420c32942c04b02a11d5638f875487eb0f341fa5283879607540268026a503126c2ab48698472097a3b7c76f10d134266858d090aad49fe300804d07c949f641f87f487eb13ec1fa47ab8c3649e2091c12306c91dc63b887aa8133069404c483390c220ca93dc3cd07e949e61e683f6a4ef18a41405233879a49da40cd233103149de31483f6a4eb189c1025273824205a2911c5752445205640a888f108149c60a38143004d49be11c828487f70f341fd526d879a18a41fd525d83424972103c1d70c52081a935c37f077949a63f9878390e21e0a933c3810779496e0d0925aa4cb223c40a479190c21e423e9c57108c51dde3bb87d2913f21c444f52638e3a1cf2930c87d0fe1497e31482049053223c41447738ee620623dbc8830f6d20be424882e8fb720bc42487daa4a70684929525d8afe496e1bf81b6a4b30df43cd52258afe489292bc7cd10f21e72929c58124a51d3e38f874ea4ab06940725253871a06da928c7cd10f22212927c2390501493604d86450f35492e446887ea4930df41db5247862a0d64144524583b2076c1b2479b847209923c6c8830f351dd63ba878c8f97220c3e55243879e0f442ab5241853e0afa91fc49909e148f61e6862100e20fda91dc2a1247308e41c18364a46f22043f45235836e06cc1c2815081d317f41f340e781ce0054074484d91320ed43f6c7770fd91f1e3bb87c68ecb1d9442685bca45f48bc3a4523390c62252918c277245f22543e1c8630f851f0644787c0a45b0484013522b89361362440c88311012236447888ca4530d24186522786f60eda912c1a1018e488e1c481b68f431dd43d041b5834206d2910c42f08c1487e321835f0aad) (ReplayFast.packedGroup 6 0x17e422d45bb874648ea0aec18721d20fdc8598065263e42cc2dd878b1fe24c5c2ee83f700ca05743ca904e8bbb1ebc400883f10aa061c87486090bba18b23c5d0b30b76061c874860910ea1ebc400883f10aa1e2c0c388670c591ebe1fb87af21f6061c8748609078a0fbc98e84e1209e0bec0b648758b76062c86c486787ee061c2ef85e121f24c8487047af80ca43ca3b7c7e50f5d16ee99e85ba8daf14f428145bb87ee42cc032818721d21dbc878840b0c124c5c87990fb09ca4cd4400883f10aa21d431683f700ca43cc87d85bb0db60b8436b479585f649ca3b7c79521d20fdc3b78187080243841e584cb253e4af42e385f92662413c87a932121f21774304934921664ce486c870321fa43ec39384eb05d61a5c99486db023a21b4942887d055e219a99cc18726924ce2998c03d00c64cc4042534987ee4cfe01e9322a66304849558027018215fc218846690630bdc1b2476f87ee00f43b790b326be436441883f9209d1dbe2ee83f7030e18241e28065262e43cc99f90fb2662413a2eec3f7030e17742f0876e815306a405447958f2a4d0e859933da18e08540c353298d2e13ac3cbc2eb0f2d20c60c38609078a1c0c38490fb21f21a5c2758831263943de02083f88feb4ca43fa4795a62e3fc40c390e90c120fdc03290f321f64cf4878840b09ca4cd440087ff107e218442a88750f2a1b5c17082fb07ce413a36bc3f700ca43cc87d81d7030e081431190f721fa1d0c31685bb0dad4cf61fb806521d2061c99e931f88024c7a99ed31721d20fdc03290f321f6061c30483c5267e413c99e931ca67f061c30483c505f605b427083ef267b200441f88550e1243e42ef862c8f2f058436d934b0f2d4ce610c90b2a6470194044527583ae0c2493a5317a1b2061c11590c6a577075c17e8627040102de2bf80b6a1e7075c879526d9086207e441881ea4bf0f0c2f093228d3b1a742ab8129094d1346039926c898b134426243db87860f6a1fbc3f7218d3ace0eb925e87ef0fdc759525f85f6497a879c62726790fde1168187830e431a1f3c11f02f605820c3c3e721e6061c30d83cd04260fdc75944fd8a0213f27d4c7af0b7a1f94429487380e24c5a260c4c10aad0f9e87981870c360f341f390b290d7186c3d6c3cd07ef019c1fb43e780e60fda0c3d0f321d221ac02781871d66018c0328061209e42cc7d481d30c2a0f9c86c870b0e021c1c87890fb21f2139c17586970db621cc43087ad03ee09b486343e790d6061c759806526be42ca0c3c86b0016006c874818721e6103420190f121c21c2c37f87050be6137c1f390d921f643e47f882db0a52063c15b8217158642cc275806f209d216e43e885a90d743a40c390f310d61c2c95d486ba1d221ac0c392bba1e20ffc870840d26363aca435d0d921d24d0c75990c721e60844859861d21e61bfc87d870521f21a5c0eb820526c20b847f882b710d64aec98fd0e12637010404452bb8bd212cc357486ba1e61c1487c81870dfe43ec34b861110ca21ec43583ed0db51e2643d8788a51f09342f2843f26ad137e2f984de8fbb164c2d844df89964ce20cdc88f0fba0d120c3d0f309be013c0c3807300e2019c859904f1d66066c38587010e0e43c487d90f9030a0bac30984e90d2e1b6c43b87e50f2e058a0cdc06700e642cc759821721b1061e26f804f21e643a40c3819b00c6019482790b30c2a1c2c380870721e243ec87c84e7266a1a5c418c2eb2691001e0c080068ff30e841de413d823e05ec257803702791dbe9a692bd21c1066e87984df030e43a4759870b0e0243c487e90fb060e13943fc887b10624d4a0c3d0e9078a013c86c819b00c6019482790b305c618543b790f1030e4a3a3b7d0b321b2413c17186ff0edd4a3e27383ef0ffe21843ca816283374364759928f21b23acc87492bb009e01bc035904f1f5203cc0cd48358fca1e5a0cdd0e921e2139c759819b21fa20d4000931b0b421e5c9b18524906b139c0cd80810efa1f9441a9350a577436495d90d9078a013c82786ff0e0a43ec87c861109d60b9c98e869726914aee037928f842e42ca566c03d0109137e87987ab09bd21c60eb925e8fe31bb4188476f862205fc56644dfa67e3acc87990e90ede1c2c380870721e243ec87c84e50d2e137c82793372166017c99a87fb10fa1fc4044802900824aec87044df8c220f1402e931d100220fc43a86db05c20bac85981d7251d136e26d853d09bd1dbe874931f21b21dbc87893692166022401e8ff1032621c437c936721f54da687890e903ae187410280890612010401e90fb21c23fc427284af03262b7c570849b09ae14ec281476f878a1bfc38290fb21f21a5c0448029008200f48708ff10bd20adc25983db0ede1aba9b3c05f09ca4cd43fc887b10624d4487e536586fa097a9b1c7e510694c7e82790d9263e05e47f89361807a022298fd31f216643649afc211218d4c7e82790e903ae18741028089007a21c438290f10ffa4c7a438cff121b243e416d82b715811ff637685088f170634878415d830243c2003c059078a139c1f7815d0ffa001c438878b01b94d761e583e6a6b715ec0d9535986b209fa9aac34b04fd1e4e43d8792a67f4d5499f445b8796011c22d534990024d2436d534d899613349a690e0a6af18d432553178c360f3498b449f893e155a22ec5cd0b9e)) (q (ReplayFast.packedGroup 6 0xc3a3c4c53b0a0d00de2df9278800f001c0338037221e1a3601f8088800f001c90c8037221e00fc8c8932324fd001e9008037221e022c90b800707fe10148ef920f092a061a003c037221e00fc0038fcd0c2b01840444007a40238fc7208037221e073c8a68615007e022c0769217232209b400383f92155073e01f806524d103762fa81ec806f022c01b810f241e042c0ee826323223e44124868d039e0372346c0610c121eac3464037a32200dc06ed29f215500de7e680dd241e11c4900806708e600da0e7c157242e480428484e7080a2faa06ec1dd0116485c8c881111f22098c1248181152100ce04782490066015c0d480a70efe1e143c487a501ba0a440e752ad88fe477c0ee91911f22098c232824908762ab294fc2210412087490c914d07ee46c294ac22b2431096e12d81e8a4ff08548a652698c3a17d487ed347040607bc2dd81eca1f318040f750f586a60992829c60103d904f601f81e8806f182490d4009806e0f0c08f8009027920ce033808688d711c4900446588ca14fc23544c784fa214a260c83309ce414a12cc4c70981024e12c863d012543a60909284a1770a8416a504d8482176a269c4d307d13ece32080938126090a7d8d0f520993eae2f2808f006a0934055926907b13e9e13890ba9f4b085487f4f95806e03e4047843b0151149699a84e50a492b862b98736911f15c423045e9a52a17a2424c035111d17a6424921f1f4a435c2f48fa71f2a49fc7d88fab15c13ec627587011f653eae0c0870b1f5517a67d8847100b90f6e2f483da9f63487c4248fa521ae413487e8a9b03023ec2870cba702b22e1a7d8c70b21d53e9687c8f9f1f5a08547d04fa38e06434a7c9d0c909d2434a575c1cb17512126575884900ba43843858aeb00ba212490f8f9521c2435c7d284df1f264c847d88fa71f460b6c0bc82b707da2b0a870d0e921c24a76033931a95d72bac94ac065011200ec9665247868e0c52575d0f910921c2c5755235808243662f983e495d7436c02e847121f921462a385b090930174428884921b23eac86b84051f4d2146428887d80824c8a424c87d00ba487c86d8849246a11c402e90eb248e060438085b321ea2baa43ec05d21b621f293fcfa31f4208447cf510386fe06d2829c4eb220520ce82884e520a514963ff88330a4943e686d805d08e243e293ac0950195497e0328086a493075c3119347004e0a9c095485790ae43748578215218143d627384e921dd21464288067251243d4871841321fd491e2cf90eaa477134c07450db80ce49ea86bc067251121f686b887d21f9435e86b840521b548d68288405209935966b18d650aad48a61d19246a44700ec08b521f80c60fe4007816aa1fb42c486b8211218943ee38284dc9f4b3e9c1fe8fa4a1f343b485882152189220e44190ed0826437a87ac41d08224392878c62107f543a67d684071f4d43867d684131f4943667d5841d1f593ebe91483b8911f10ec9564883880e0ff4872487d880a432410890b490f702bc01348798aea06ca431c47108de3eba424c84921d6101c87f48618a8a136242bc8572196084485b4857843208ac85648538c46080a428c85121d60ff487148518822101486f40098f220022424c41d080a43b234ed2430d39211e0309278907f068491a483d86ee4c1241dc723243d05761e5815c8d370f2c34d47ef878a4c7239ec7170e791b3638e86cc8a6714cc22540d38906034a399c7170e6507860e881e08357067c0d543d787860f5a0fbc1d303ed0fbe1e283ee8e971c643a547478e321d1a3a2c7190e891cbe38b872e8e631c5c39847498e321d223d1c7ef0f451e3e3f7878e904b21244234811909220923f2c84910211df63f2877c8edb20fc3b64787907e1e1a407c863101d201e43188068f67218c3d947cd90f21f323f0c8830fc11dae441876a9017220c40547e3911e1f8a3eac88f0fa91e9643087a48f0321f43c0476390f61d8a31bc8570c6d16f642985bc907321442de4539907614e241bc83d0a711f8e41b85388fc320e429c43458fc20d123efc7e306891dae3ef834480131dac00447638ec600223b6c76d0011431e0d0935aa16718841f9504f8a4e4c32183c40d060d3fc61e6930e90eb075498048678e424b7227ac3d109e921561e7929c87831c741e0480187964a7a3fac39f24910fd603883f48f5f0f2c94a478b8342488a095c1a302551a9639086a484870764121474d8e3e1d323a8c71f0ea11d4e38f87528407075c101420183ae0802219c3cf086506c60d081b0836706840d941b9834206e20f8c1d503e107be0ea81ee83d707540f541ed83aa07b20ffc1d703fd0f8e1e583e287d30f2c1f446438e46190a39dc71d0e751ce638e87388e6f1c7439b42ad83b60ab2253c3d1094d07a60ea81e88e7f1c7439f43e587960f921f0c3cb07c11b26037927487ef01bc99b4207874a1b22102c073040d061e1e5927e82bb115c1f2405f86b20d4c186405d8f1643a40ae83f700ba017c8598187218e08ac86c82fb00c6075c10286230c561a423cac49b0a051e2e99e90b300ba3acc98b45dd8af60542134c5e10fea1e2a131c263069609a202ed04f0bba4d0c1fb806500ba48cc87445dda6860fdc2ee815c8f1700dc92f462d80ce182631092788bbb019c9194313879a13e4189415da18e061c10a815c88b7) (ReplayFast.packedGroup 6 0x126425c850f0b6611fc6e147778eee4dd29f2c6470ad21cca9f1c38d24c54f862b4873ca7bf191493153dd84a60afc3dcc7cd0f714f6e35493aaa7af19ec98553cf825a12da9b9c80f1b8710ac2234777905e0eac9b98a9b03962ea46e18bab279e2a6c2ba838d27ae494c06081b516a60dac5d1812d01362a6c5a9873b24c6191435393490d821afc5d38b77174a145424c85630972208c41387bb0eee094c19e82bea7af0c9c9a58b76a79f20bc14b8b529b870eac9b98a9b03962ea44178b5327ae0a5c6e18565279d370e9ec8bad072a0dac6e1838516ee0c9c1da87e911021cbc9e74dc3a7b22eb41ca81a106d6483c04d80c11746191c39e888711161eec3f68253076a08d411b832706422d9c5bb8b8707460a846e18364a7b315d49ea53d787564dcc54d81cb175215d43ac8bad27ab164c575c4970b6120be41783ab26e64dd454d939b15d54bee41084b8907307e497d476d8eda20e29e9c65d27a319542ed5387864a4ada417c82f15fa4e1c5d493c9837e2a6a9c3cb9506fa4f249c38baaa79320bc57e8b9506fa15b49e49371011a0ef45c3831706660d4c5bb829f26ce4f3e5d293cd8a5a4e329e5c493261d4f264178afd148206ec54d482f972a0df49128ba3105e15642ba85810af62eac54d8ba9174a147c5ca87f9175a1d5c2c4934d16ee1cbc44488250b4a120c5d453c789061692397c3730d521cba417ca9b244a2e8c1be92dd148207245d49395175a4e4c5b3936f077a0e7406b84850b1e10ac3388b8708fa1dcc44a874b0daa4d245d344f1905e13c2058c0bb01614f161c59386816302c401353c385420b629e0c54708cd4efe2fc935ca77b0ed491b8730a7771b5417853b987164ede2b9873aa76b10ac39893b3a63611029d8c42b08814ebe2c985aea75b0a7c9d5c37326b61cba9d4c62304014e9e2ba81b4a74b19ec1d38281274701ac142539b87124e6a9d0c20d22394e7e0fc80e104fd4e76413877705814e6e2ba92dca73317ec0f753978742164c1dd86fd0ea14e561be87f8a7270df499e5391817e494a9c7c1f505dd4e3624b85b2a6d315b49b4538b885611f29c4c06101d54e1e2b993858cc2498a9c1c889270320942d2537f85964df602481eea6f7045c08d825f00c21a329bcc663018609929bbc07124e54dd654d81c714814dce57e8b95037a2a6a3efd30304a11f0e14f81f50fbe1f0c13a5371873a0cc41dd536f87362d9a9b6c38126794dae31283f2a6af163c2159356a6d30a7c9b3c3730d5204e415f87d10f9a1e8444281ab0e66026c9b1c64504c94d7e3388748a6b7494415f53578e92206423e53538b264ca29a8c14903694d36199808ca6971b0439d53498b2214ac2d753438d7e1cea99ec39f07794ce62ba9102a66f1b543a3531f8b224c7a99ac36f0ac60294998c13903554ca6296856f0b5d4c7e29385aea63b187410047c78f8e206a417c82f112d4c6e3f28888a62f17fc0f5530f8866155a986c6470e7a0294982c887101e111a980c80f09aa0f4c22052dd817e06da962c1a92039489e1ce832d244d4a4e02481e8a45b0cc4046521d8bea07aa90cc57524b5483e2ba81b6a3bf01c493d51b18bea453601f81ec9e7b01a491644c7a6020d921edc06d0c11073e25983da822b18040ae4007822a073c12d80072299096e03584c6800f001c12d8f3ca32301140f6510f8c024b7208ad191022a453400382131e793f36024929e9f231a7c1564e4180de4a4a539c0490bfe0b4c0f74a71905613b2533c04707c511ae300804d07d109ee04a8854822b001c79e8fcd2322073c311930524321a14907921d261a46c423582030cf6045410f910e822b390471f81cf0c464d1c17b820304f609e41b2920f000e3cf47e6919101ea17d493492c5058e01148ef846503d63e4408a837d071610ec5398a710eb2299a235c07308d54c3600382291e794c16003822d1e794c063208242a5bb01349ae44f789ee13cc2ab52cd89962002965c5f302b94b160269268a477012c91d415d808e05720b0c16109c20fea94fc5f5059607ba90dc0730f55485e03887aaa403186c7f850ab885e190a822c2a1061d073e0038f3d039e4a7c90c90ab208a3e44022921aa15746440038f3d0452087c8d8910f009a477c3858419242d411694f92190052002c0038f3d2322084c114821f01fa45348d8910f0c3a0fdc024934721564114170805102ee047c04087790f26058427092892402139c3859216a53f001c94f8f3ca55b18a4101529f845a46420e7c0071e7a073c90dd10f043e46420e7c0071e7a073c8a6825b842646420e7d21b000e3cf47208e3f232208b490c926900e601ac90084771f99015e9628080806b0b1c12d4007806a00ec00381cf2362464402b8088806b001c0e791b1232200d402bc065229a08543859218806b00d4907808b021e3f34076929f21563e448c893610112411401f81750066443a01ac47f006a01049654035a3223e44081929f2156477c1e1803508764ab47e6808f00ae4b34033846aa59b4a7c8558f9123224d840449045007e047c88781d104921d8c3bf80aaa55b4a7c855806126c20224822803f02ea4ab4887529fa3220fe401f929f221d4a5601f83f8839f46440e782112299073e8c881cf252949fe410853897d717fc0f741cfa322390471f81cf043a443a3d2c2a10746))) (q (q (ReplayFast.packedGroup 6 0x2fcca15cc85286208b4101861d1ad12fce32594252862087c11082030c3a3292325d4250c96330c110820919b650dc6624bcf834a50aa325c5430aaa25fc0208469069a0d7c13294252876508c020864b1ac210fc5e7826f17e63552325c04104420824325843f1bda50dc6bf464b8412179c01e863500520684589864b10be1dc45f981e1155a04cc689543b9ade0884104943aa87f03ac684542592fe0d341af82650aaa068c0d08543034a4a0c0248469284a37d46708d29087e0934a1ec1a9162550ee6ca8e37286f187410154258a8615540d281a3250611a44bf803f069a0d7c132942518ee084c66282030c3a08b466d5425834a0934a12843f179e2fcc075943497e72f3c2a583550406189c3aa867117e5509664982131afe080c30e822d1bd9508627c830e92ff0d341af8265130250841a6835f04ca068c1aa81a512fe508ca129437050150e610f8ca8a84b508ca1281a501d6068c0d29435286f075c49d8026a84750dca118cdea86f09241268d6ca86b50d4138826d1b2950d62aa854b0a861544676826f1a1150b60d280ea92ff50841a6835f04ca15540d183550a8606946da8cc71b6e356c4bf824f08d20f2c01381d7050235dca12827301d633c2a10c34d06be09942aa81a30a860694a108db5198e50b46ad897f08ce11a41e5802703ae35dc10786851b6125fe6ad824f034606944bf843f1b460f2c01385c707c950ce1068c8aa85b0d341af82651303068c0d28980a84350841a6835f04ca068c0d2942d049609344c08cc2a85b0d341af8265285926060f681d50b8a009a4bfc1a3034a25fc4c08026887350cc21e8439199950ce66a843f1bc550b60d181a5127650b2a18d4310412087c64354319aaa084c642542fa85e088410a8d54a85f35a41048d8ea85b24dc0135427821e4952a10c34d06be0994a1381a3034a364ca10802703aa50b2a10c34d06be0994a138d93284250b61048d6ca857043c07154278aaa068c2a181a503ae009c1e585c508d2509c66f942b03da35b2a15c3cb1be209244c0843b1c4208843428e32a84f150c2aa83cb08d2509c1258981285650b41108cdaa85b150c2aa83cb08d2092c4c0942b199a10e43428cd4a8570f2c21f843d1bc650a611086851bd9509e2e283cb284e09344c0843f03da3582a13c1ed198550960d181a512ea25cc01354238496330aa10c5c503d9507e16681eaa83b19e493c465b8ca6196c2ed53fb871a16049fd92630d621b2aa0dc1d903ae09faa0cd25300864fa2a0bc1c503962832a0ac5890e32067c2b087e0a82708fc142541187960f3c230540f8aba370a365c6590ca2176a35cc6b90d96176a917c23701ae48baa06c5850b1231521f4d2530b020e340da804307d24bac32c873e905b1dcc416522f851e0e6c338922ea81716245d05409a3863c6420191e4a80f0ff420a8ee8a80b15ec35f93faa807151c233846300964efa95fc5650d521ccc95f93fea80314ac9c645ad8b2214ac2d653ff8932145425c53e98b024fa29f9c36b051a4fca9fec58127f70e3439d51079d72441c10d90b8a4a3494416053f98ba21b3a9f1c58127c54fde1d382878dca16543a84283850e0d4c141473d8aba4e0c39e53f585164fce11b8252a7e312643f153ed8cf64fb29f7c05f05014fb61d38752a7d7030492953e9871a06d222cc38d24a611641e042778ce209da9f3c0c103654f962b99262a46319c4918874aa7bf189c100483d846e0a3c41e53bb8d520afa9cbc3810ae64e5c39d52fb8702498a973c06b03fd49760528252975b4bec4424ba98f9a0af23e3c2770f8e11f25d2c375266a1aa43d1888b27c92e8e2b487308d43049435084a6848f091c15d4b8783361ed41284b7786660eea5a9c06f03fd2bf62fd81ea94831b9c3a8477786fe4dc2299c5330eee2e54417c31701190ac615881aa8a672a6c2998777011a2e52299c82f16a614cc5d583770eee2e541988333170e2ddc973829f03be0aec3e487cf0f9a1f54407888514822ea42af81bf24ba2bf45d1837f0e7a1fe43ab8bac94832e1c14f8a41174615c49ba9349175a2e9c8708399277529061bb86470ad24f943548ba50a5a4e342d98a4108fe10ac0518446a6eb12442b887dca63f15bc98f52e7825a04cc09b8afd174a0dfc9734533905e2d4c299837515fa0dbc5bb85810eee2e541c0934aa6df17fc2fd873ea4bb1ddc5ca81bf03922bf4520895181824972299c5330eee2e544a6c3810d9b197c1e045338eee2e541c08951129a2e8c366889126ea2ea42998573175a4dc49a48b87174e163436a933d16ce4dbc338874a8f731ee41605375a7be2eb438c9375174a15743bb8b9507024dc45c3839915361ddc5ca838126e22e1c4178b53037e147c57e8581036a4cf439d812d16ce1a9c360823716ee0a7c18e8537857e1f243e8819b102214dc25c53df8eee2e549e4c3810ff11e362bc878ca6eb15e43bb8b950f1b0e049a146cd8eee2e541c086cd0e7615cc2c08ba927922bf2366ca9b0d9a15cc2c08ba9037e2bf2366c82f16a61ddc5ca83810d9a2ea435387cb0eee2e540468317153606fc57e81b5025a0b3c9f38b768d9b1e341c0937515fa02942b581ab153604cc09a8b770d9a2e929bac38127be494c0da809b025a4dd29f3c2bf053e0ef41ce8b86a6eb1a9c40f880b0d7e4d245d28ba70ac6) (ReplayFast.packedGroup 6 0x331c21d92b30a960d5434086ff1b6e37043a98dbd0e863182078c0030d0e000c02c83071b5e368c01f8d5b007a0d341af825f198e36ac959843b01e2077c2348da7099f0ff42994469869a0d541ad8873099e1c2c69b830f1b7a368416a82e7182510e62a1855121f631721f3c5c90cd50c1e6d1803d1a2a331c2a185510a1e12bc26b86871b564acc21d841118b904be343800280b30134020804b1ab6322c02c8d148153107c29940598a961544111820d1b4235dc87983f70c3a4d1c6de8d3705c201443858daf0a0e13a41f393110ffe0c1c9448da680070d7c1a6826512fe01646da8cc70006368c02680411ab6322c0548227044636c43858da081530104645804b1a2a36bc0c8804d1ab6093c2a58551044e088c1068db11b4235dc87983f71b7a141c69b84e9155d000e02c8cc71b6a25fc1a6835f04ca15542a1855107a6179421f84690872093c6ad803f0092322c68a80031b5e135c20c84af18b9000e0248d15007e322c1e980290342150c2a880a9025e0f643f987f70f061df40f585ff1b7613742598c21167a027c0998002825f106c201812f1b6102a601f8c8b00920d341ad80a9083636c438585e705b102a60248d15007e322c01483d90fe61fdc3c1877d0c1e03ec001c081000602a2307c0491a2a00fc0c48c8a8bcf10643828dae887b17fca0f44398a8615541e9846900b2331c6da834d06be0994a1d412f8f56369a078c1a1162600f40d48d1480b325fc1a6835f04ca15542a1843919be10f42348df10bce32a401f94230c1e383402c8d07284e388421d83fd17d1029e5288b1101422fa202cce0d007e35b42f681d1007a349c1e180290342023c07880590352029c3bf878714f61d8c3d4812f03c1183e304843912fe179c654803f0c1e35b2019c1750065183e1af8355041208846c98e330c3a080c42382848bcf10e41a6835f04ca179c1168e328bcf087c6b685f5042608a40f58d931baa18741979346887b013402094391ad910e64bf834d06be0994307864b0d2a10f42a18041007a1554234883b049a10e421f897d1a42289c3048d1a887315442a18041007a135c12693151bd250a421c8be917da1484556443d869a0d7c132897f0c1e192c41d843d0bce10fc98a86850e7d179e325860f12fe0d341af826510761a543048c971942093401481a5144e4c54649804b18fe179c3d38783015631ec5ea80e48157023c07880aa944f15542a183d307fe11a45f4473f8442329221ec24d069a0d7c13285550a86119c64d843d02061cfa34ac64b069a0d7c132897f0c1e20ec12685550a861a541e9843f08d22d5234ac34d06be09944bf860f0c961a5441d824d03424c54649804b18fe04040d48bd5144d2f5e10e8221191e1c2c65245e78bce09340f0821d04420ae46478ca50e0e32c25eac1dd022650b413e94308d2b20ec12681a1008200f434a93151a3206a453d8209043a08840ba8d7f1b8a37b41fb8d3e8d2b150c2aa804108d200f401f824d087e25f434a4a538c4650741014695887e150c2aa8469069a0d6c3048be91a361004691870505ba1a524bec1a1287920ee2aa854318ee010401f803d08d2508c661822119b620ec34284390e0a32fc66685430aa2335c26b84af17d920ee65f8cc3199a0d342a1835b0aa2338c16e84dd17ad192e325860f045a336c30b8cdb069a0d7c1328213043e08a46628cc319964d1c2fa832f03d51d96a16827d04263312325c60f12fe192c41d8765045a340ca16827d10bb084c6c74765845a1d946f6804d10b3087c6b4476581fa100c3b2483b8c1208b4704473f8236294a325c21f0c951a562a1855508d20d340d085510e7e137441d8bd516262fc45f686a9027234aa325c64b00ee50c4126897f069a0d7c13285550346150c2a881a5250601242fa846904521a54a0f84dd042635fc6898d99087e12cc5f6483b8d0a10e234ac2131af5192e114860f0c2e09344bf834d06be099410186950cea192a3b2c43f1f551a561a6835f04ca152c2a88d5f07ee43cc6968d710e16359c28384e9030a2aba325c013069a0d6c02485f5243a4b3c32586b505b1192e1ad855121e65112307c97f0022004c1a6835f04ca15542a583550a860d6c2a8883b0c960a04a12821f045a08a43b2860f1ade38dc34a8dd68ecb0d6c2a88cc319b6332c34ac5f50c3a43cca23460f8a8615544bf854b0aa220ec1af83550c960a04a12821f045a08a4a208469050a00a40088013069a0994126860f0d2a1d9421f92011bbd1d961268b548d2b06846b48ded009210fca1e8d228c1f183c6f685e5251e10fc201885d24fa0f62307c60f078a093431a861d17de357c6e285f50bca4a3c21f85db10b225f434a876497df18741ad855107ee43cc5f785f5288f176ca22d41f0d492fbe2a583eb0aa214346b08d2d1ae210fc2758beea8830044009835b0aa201346b494451abd50961af83550c960a042a1854b0aaa154441d897f0022004c1ad942528820f4c98a8221043a329464794458c3a17cc87985db28871c1c3525441a84a31dc126834d06be09942aa854308d2324ca1dc43f16a950961a6835f04ca25fc1aa864b050a15542a18041007e11a4a119425021e10e45aa5425834a0d7c1aa864b01ca0a125ebc4b305722f5a98ad315009a01046425315992600fc6b04bf385f64c52325d4250c96)) (q (ReplayFast.packedGroup 6 0x68c0d2821f045201746e692831f9a0fdc8798de31a3e351c713840300ad00c61ec805100b21e9c3fb8029013a000c09880ab087633440ad803082630f6402c87f70f4e00a404e80030aaa068c2a585430aa206949418681026211bc10f8d6e80630584668402f8346069401792830061014602883d98052325c1eb846f19590f5e02c80030f4e1fdc01486810139014602c80290aaa068c2a585430aa206940288409082a377c9418131843e3592028c0590fee1e9c014809d00a204c4668416188de33820adc4710eca32f2098c00308de2c4a055cddf0d020fba028c059043e01643fb87a70052027400185550a96150c2a880511aca11bc098405180b21fdc07e87a700520274028802b042608a46c18dc90c3a4d1c1fb8fcd05c2350c0ad8d1a80a31fdc0d281a325060144015805901fa1e9c014809d00aa0f643fd880324c21e043be80ab015a0204109822908de10e41eb84a9026a1e1c0b044399bea10e467c416182c2344c12d8ce487b31fdc028805901fa1e9c014809d000608a41ec443984b635fa1ecc3d9087211bc23886810aaa0d7c2a583550a8615440d28281287d10e6015861d268e0fdc170868108de05840ad8d5087df11bc6fa43d980aa00ac1098d7b0ece1dec04083d90fe61e0c21c43d9834a068c9418dc507b20f5c2db84a907de1e1c2708d1702d605dc69d47678f0210e60558cf504b611bc6eb4051805601643fb80030f4e00a404e85ef048a0924028877b0ef2498495a84390ece1a040d281a325062604024879308de37246ef8d1b283e073c70a47939bea05846eb81cf283e390a3b3c5550a96150c2a88d651abe0154a1883f721e634b43f78d70887308a402c41318d0235ba028c0590fee1e9c014809d0262015402980511b06350c1fb827d84523722098c059049200ac3fb80fd0f4e00a404e8081042608a40988d831ac637241fb8fcd1a8605dc68d413180b208a4109824903460694237847102624a0c6aa8d6f285609f4675413180b209243d387f70052027400185550a86118c340813102c335bc6eb8fcd1a5104c60c8812d03422cdc09a8681087238ba04ec555034606842a181a519b6329470e8e09005603f420483c500aa05843c982491ad2075494184631bda2cdc4e189c5013a009c0248d2302621dec0408213045205dc6c78a271ba104c6930876702620f5a3c9ccdb194a387470480fd02c20154204802b0aaa068c0d08543034a087c6b481d52506118c6f68b3717d22714013804903c6348c60e81330272020496383d682c3068c0d2843b17aa37b2014c7a700b2068c0d287ab194a2f5402c87a70fee1eac70e8ca501fa06940d183cd1076075c01380290c5237b420a821f1ad201246918aad1a960584170887082c3014408f817701021de43c98160955b3acc556415b80a2047c0bb80810ef21e4c0ad4a6f8d621a9241dca6f190e1fdc64d8c771076186c00183cd00b215541af81a306aa150c2a881a5042250c464781d525063f343858463192631fc26b8ca1087612bc5f68281195a09bc6044bed8bde0d6c2a886390bb61c1c38086a494df20ec3fb80590aaa068c2a18551034a03f41098229286233146c38d7b25063f3438584631afe135c6898d8b087612bc08d8a6e96271a04670485d84922fa241dc7a700b2217465247f780b21e9c0978ca516260d7c41d83550fee0a1410992ad1b1d2c4e3d3812f194a01640d181a516262f569418858962738246528ded1623100c2994aaf8346068402482cb02952ab61148dd0944f2fcc6a54031805600c466649e596a226261d683b31bb925fe10f82291abd20ee34180028fff1ffc20684031bd11ffe6ef84191c0900be017802b19851e9e00187ff0d0614cc02c81a3034a20ec94187a70f5120ee41d841b0842378a41dcc9b0826324a3ffc059045a1ffc3d480588fff14cc02c835f03460d540d292830f4e324c2008c970fee0a1410a92ad190d1fde1af8355034a03ac93b8ff0820f13241f040fd820e03f466a47a9844232123d3c22d00b10fbe02a83ee8f0f068c0d0804902991dfe31c92ce88d3089c6ad405980b236c466384690efe369c3c38c8b00821cfc6d14787844e08bc207821b1ab636846bb804921e634546de8055005203ec5f98d3700af1fbc0bb80568eff01646d8877f0f0e322a3bfc46900b236c401f8d5b041e1dfa3c3c21b0eff48cc6bb4763834613ec0b5460f83c6097a234c46900b236c400186951b4606940d1860f004e0f346d3873f880214ca307c0590c1e36c234ac5f90c9711541f2446980b236c40d181a508d2009c307c1d503ae179e6ad820f1aed11a66d58cc70aaa150c1e58da308c60c1e21d895680b3331c2aa81a30a86069402c8307004e0f2c1e68da31b4e04bc6d5846308760ff44e2445d9b5e0f346d383cb1b46152c2a185510e0e1c046dd84d51b7a140c25684e513d50c1e0018687060e36bc1af81d700b2000c2f78cc70aaa152c1aa85431b5611746d1846308761a046db82810ea6262433889e488bb07546ad834d03420d6c26f8d1526ba13246dd82dd057206a448b43078a1e000c2a585430d0e37042d58dab0b3a258a078c1a3034a117202cc0030d0e01646d180f119160c1c6d78419198e36ac959843b1b5636bc2a585431b8216ac2ce8c5e860f03c464580591b46000c3438dab082a) (q (ReplayFast.packedGroup 6 0x1e4c683408180a6337c02281d50346069401383cd1c1a020407fc4711a0d02060298cdf034a01140d181d5004e0f34706825b08de38ea029c09b0f4e341c04080530ff502063fb87f3195211fc2aa85430136119c20a81871be1014e3f98ca900a607cc3fb802b01fe1e9c68382170efa37547e68d27039e01b40348e0d1a9e05dc0408779256a1fbc3808e3e839f1fdc7e68d270bea1fcc654802b01fe068c0d292831be210ec0d4818901021dec9308781039e02b471e8245283d1fde3d38d0701361fdc3fdcd9300d600a23fbcd6d0fe6083465447f38f4e341c04d806100051e9e3d38ca908e611c471d862d1c191e0e0ea87828f4f026c3c3802900e61e4e2388e0c8f0f364c1098db481e303c493c4783841e35b23becd93043638ca3b3c00b01d51d9603580ea8c9715b41bc87308b6f37041098d9e887336dc1098d94876f0f5c1db43ef837a23621ecc07325590f5e23984711c210ede2aa854b0a86154467f8d0908de33ea0adcd03042a33b2098c1311aee08b46c741318426086c6d84103980e30fc1488d7703ea30c207ec2291af50166014800b1916016463d806b02060d341af80fd04ca0374a1840fd820600a402c8c7b00da01ac0348c8719160d7c1aa8211191e04bc656828104de1c0407e412f8032006c30b8bec820700a402c8c7b00d6321c6458215194903f66408c87192e152c1aa835b0aa232d418a850d09d60bac5ff40598052016464b8c8b00e6321c136835501aa0d7c13f80fc80b3016465080d518ee322c017834d03420d540898a2517ae06a46428c7f155e0edc64783ad147d03f606a802f022628e202cc0d518ee322c017802900160d7c0d08355022601640378c8704fe09b45149431042a08440d48ca5191e4a7c63f40598a1e0fac2a58551190214142738a4680631b94281402f805200bc66380fb01de322c0308cf0805f041408080f718ee018465e4029800600a401780510061015e6668cdb08023342028c5f90082192a018c02901fa00fc02b803100b214cca17923300a103f60448028815733346e281a905963462028c22100a210046b14057805203f402b80aa81fb00c402c81d503ae50ba055c02f00061a0c018802900b2000c055810306be0d5414280fc820700bca13802881fb00c471b802f00522f3c9568d0308ee3822055ce371bda0d7c0d183550a8615440d28d8f050209bca1782110bf600fc0f78dd1004e0efc1658e3909ba348c259898c806304bc017c003006203f401786811c3900be014802f01fa00c4311805900064d1c05585fb007e07bc115832f1b9902ae07e80ab00b103f60ad802f006219b401481d700ae07cc07e8ddf08e210e207ec1a5034600bc0eb8131004e0164018825b01fa040c2aa85430052015c231843b022e2312098c15b00b204c401780290062096c01f822119d611c46b1415b80b204c4001802f0052075c02b80310d02096c07e81a3034a0f34013803f007a056c42487f30f0608846758f951a21056e01f80508263000c01785550a8600a40eb805708c600c4340825b00b203f41af81a3069a06946f6843b02620f34013803f007a097c6b48d23049225f2098cd0308e2382207ec031000603f43408cda81fb0164017803104b632f401481d70346069407e803f004e0f342388cd081fb088466140ab84420172018c0310d2101466f682211ac100c6014802f03ae015c02c835f06aa18741018285108e014412291b1006202ac2678cd504920172055c131199902764a581bd11b901460d2835f06aa00bc30e802904060a142a581d700064d1c42380e50a86015c02c8645069a06842a883bd0b62014404e80ab0e0e0cbc26a873b26f603f45ed815b16162c5458b8a7b16320c1e09b92be82b706f454840fd97a62c3c5558be317c22f9c1b88133257d02ae2f7898901561b844a585db0caa2d42055c1a306aa0d6c0b5830e813b150c2a8870526c213742974051869a0d541de802900b20d7c2a585510dda140c286870b252a097c4f240318aaa152c2a1855119a209246b2402f80b200bc018942f0aaa152c2a185510f56014202bc1a3034a0f2c020802680a3360c1048d64805f00bc055805106aa0d7c055827f0aaa02741a6803104be00bc01480590006150c0ad80fd08c6015c21d885d060d03f61aa835f04fe056c0d181a50082009c07e8986860f11c4675415b834606941fe80570082009c0ad8681286a25cc124886282c329ac51880a514a1056e1a6835b080e10149df8d691c52132426582491c72348c16e82b912ed027604e80ab86be00c4001805906aa50b40558280826309246b0409d86be00c400185550a860f2c231802f00b20d5413f8051013a03f6a1a80ab8d0250ba04ec98b0876015e2388cf880a311c465e4031805e06940d192830aaa150c23181d5005200fc013803100b2000c02884cf199901460d281a303aa00fc01392830bf60c1c6bf803f0342150c2a88051077e37dc0f782cb1a3213740d4892b042a12c46f6870b1bd101461088dc480630f3466883071bbd00be6c38cd5005201640d181a10a8615440d282150412084470e805d1b9a0754941803f1f9a0efc0138de31a3e389426e84b3035224aa014c35f06aa06943fb8029006237fc1eb8e23005e0a04075847719fd00be3fb8031193600a46ff802f00b203f43d3809d00aa) (ReplayFast.packedGroup 6 0x39941048e6287af3e847da820d1ccd03f60d181a501f90efe005927884fb101c299413180364b52097c1c514f1040e0818a15026a28aa081c139026e283207ec1d5008a009a02cc003001303f4004813100b20974014807301fa002402c825d005204c40358103045a340c704847708e238dc3418e1c820703f4004813100b20974014806b1b4e33c423b84711b6e1a0c6d5405980b211a46d84059845a2162004c0fd001201646458ca504ba1ea207ec681077e09740048059020603f46db82291bad03f600483bf04ba0164081802901fa01cc13e806b08ee04ba13ec27d1b4d04be67a822919e1040e38083d7077e0974014800b0bde07bc0048059020636f411482131bb6366c097861d065e10ea1ebc009077e097402c802900de01c403480fd025e10e41eb84771b4e084c6c143d799e2084c676435b865e05b2081c3d706b60d5430e83150a96185c3aa83bf0bde0974014800b03de002402c861d01fa0b347e6861708720d7c1aa82810c36150c2a8870b066613649df85b70ffe1d0c08143d7877e0974014800b01ba17bc0f7801b03aa0d6c2a883f7059a0f5a21dc35f06aa01ac142820087ef17bc1df825d0052002c0f7801b001201640ea835f06aa0d6c2a8830f01fa01ac10082850c72176c35a86a481fb0fdc07e8d7687ef084c10b8da087af1a949e8425d808a09721dfc009077e0f5c6458c85043a323c1fb8009043a323c65c8c810a960d542a185510e161c042838ca1196a1d4427486870d02326c2d58cad0b3a1d0c63943d780120efc2a5855107ae356c4bf83f71a5a1c2c38085071ace35c42748d671ae6152c2a1868700ba16ac20f859d18c50f5e111821f1b4210ec1eb835f06aa4aec9d190f287af0d542a5843b0ea637046db83f71a6e074430e81d70bde0d6c2a88dbd24361c1c30687431b4e14346dd86a5078a13ac34b85eb07ad10ee30e81d717da1c2c22e43d7909e27fc31985da877f50c46bb94331ab50ede0778c76811f1c2439d405781e603ec65e4009877e019c032806100120edc047805707ae10ec23b8d95043238da1ebcdd107ae3682047c687011d0ede341808f877e0184032806700160024045811704ba023c2578681076d12be6c38dcd042236aa12ec5fb04ba07b221dcd830422369a1ebc22b042a35ea0adc40b0a65002600483bf00c2019403380631a6634dc6738d43042a056a1dfc029039f00ec044415b9a9604bc23b8d5080a74b8450740098012002c01d80288013014c004808902ae152c2a8806100ca019c047812f0e0214342f4815b0412361c1eb8cec82b736ac1eb8cf0811f50bc2f38db080a700242fd805303d9015e0ad8cf080a7097496480288013014404581110052019403380530bf607bc165800880a71a1ca1785331b6235dc21d8401095d002604581110052019c032810f00a20c5c2a185510bf60efc0f784dd0012014c6898d15042a1c2c691405383421c2c299817500ae06a453c400986aa0d7c13f8029009e055c0d0854b0aa214140e781d3001234846d78d0119ae09b40d4817514f90026157805319f6377c68d8cd1011e0022029c0531a3202ae1ff853280a7139c0d0817b00a602ac54444af9c12083c6b1443b9ac2083c6f641cf8aa2150c26b854b02ae14146c58d831afe344c029c4e7095e05ec5734033865e05a2001c003001600cc6f885330ef2364c0298d0700da01846548e0d081e10347198e2d2666073c26f85f308751dee38582d880a703543bc8d93006637c4001800b00a638841af834d06aa1dec654808b022236d413f826504da414ca118b4a8ef71e1c3bcc533006637c4001800b00a6388403980651c1a32a42078e3325960d7c1a68db504ca087c06e8d6c806714cc0198ca908063834001801b00161de43c340338006002c1af834d00c2019c0318d071c1a10041ff8e331c5a00cc06e826500a6388407fc111011500ce6a780531c420d7c1a681a1034a00cc66f811104c20322019cd6d03460d340d0835b0066349c0a6814b099a1c2c16b403381de00cc6da400381fe000a083c5fd020d03fe07f8e3300a638841af81a3069a06840d2877d022232a4299841b1be24a0c02384570ef51df607f8e3300a638843be8df10f0200ec6548783883614ca3c0c0ff1c661e0470683cd034606943bc80270f06364a3c0c0ff1c661e04299477d808e1df23c0c0531c42103c2008ca91be200ec3bec45725bd15561af834d0342069406580cf008a098207fc00300a6388407f8ca90f564b2c6f88b111c19073e1068d6c81ff000c078c111010300ec0434053839e341c3c9855500a6337c023808100ce03c2040c1cf0102014c66f847f06be0d34130811901fd1de60d181a503ae01cc0134555839e341c3c9808108fe150c2aa8461039e014c66f877902320d7c1a681a1034a00ec3bdc26101a11de623f85430aaa11840408d6d00a6337c96f803b195208341138d93243638ca0e7cdb5010235b40298cdf08fe0d7c1a6826101fe042ca1c40ff8aaa06842a181a5019e032402384608103014c66f847f0aaa068c2a181a5008a02046c980ff2506118496f8db5039e042c1098ca8839f014c66f81a5008a068c07f81d5004e0f340e740ff8ef2383407f8db500c232a404082131b251de60338ca901021e1a21dc34d06b61c2c16c81ee810302040358073039f))))) (q (q (q (ReplayFast.packedGroup 6 0x34426a5c5791a9537c61ca8bc884eb0a2c13a4ded8f6e09426f4c26500924e6213ac23704e9378e3d38afd2612119235bc5790d6e1cea6c1cd830fad377e95d93a90e993776984929303610bde1b282f704fd376e2f785f70e1d375e1bf87f89bab33d45c74d6d8af606da071cd6d01c6176a6e8c06902d533d667a8aa2898f007415384c681c704c401080e29b9b076c011801902d60c526e4c66711271af439c447d8b1e035c23e415f87321b540af8893271d37161b885672661370e0cf8b049b8315e426a4dbd8bee1b3a426c84d0ef136ee91b92b69b6f19c46724db5841e3c626d8c39902bd280e0998a029b5f4c5c57e87389b57026c9294da78dda05aa6d1c38126e1368613991229b3f0da415f4d9b86da1cc26ccd35b1afd365636f86e927a5364e09b82be9b1f33fc0404d8b8c4a4ae215ec7cd0579361e09b93fe8f8f08dc14787c69b0708dc1b7876a88fb19c423e4d7f86e61cca6bdc5cb265535de18e82be9ae7003400e81509ae3165c2ab4d6fa7d250640a843c187160f02676c01f003233b26b6c01f0032038a6afc6e51abd0bc618e82f08d471a8c25182ac9ad319845f587389acf04b415d4d6585520c326b1c759178d129625286a499cb0e640af86d502b24bb20b1c6a90aca04dc9d5415f8b1a3392002c163000a057a501c137168928065018a009ac315e49a1447d8856121423e4d3f82b234fa6afc5292649356e1be83bc9aab197c39b4ba997520d12332c57d0cca1af439b4d518c36176a6a7c349061d352e35f87369a8f1f341a24d43873a1b9c7d74d3f87321b5497687789a771c9c9204d3784be348e2fd8d229a6707e413f4d2d84c20114695c5f503dd34a61548d278d66219a691c03f03dd0af60ee82bc9a4304e49dd4d1f8d861c5268cc56d02724f6a68bc03d0295345602690f88f3b1e74689c7cd0575020e00780170105344636185da97d70994130804517d5342600f80110195341e022804305a9340e1b582529a03002c0a64cff802a002c0664445888a4c6c9f04cfb8c9e30bc1918ad899f332cc3938caa97f71d645fd4cf582b22f020f3c14503ce0b6a678c06f0505280e4da8759140533b6072941a99d70b5466281ec99cf4c0c12a4ce58daa1d2a671c2a10d8a1ad44314ce18e464cea66fc387269533562bb9280991f323c9fe4cd18946155a278c58d0daa1de428a849902b213c20a4c6c70af60522665ccc523220b52520c3a51481331616a85ff05b132b61c2814505b601140d847c78736035c338858f090a10ac3e34149829232b2661c2d70bf6285265fc58f246132f629a8440997300f40a64cb18fca111a656c529245509de1cd80d704ed32a6112911c994b17dc2f8868899373b0c75482251d99324e33b874e8ca719cc3294c8f859e4fa2604cc0921964e847704c099812086c11390ac99170184032827e990f3b94891820d21a93026755820f1d81078e1c181e318113216330868a990308a411682132249289e25086df0d6a289a63fc4011e0d31de150830a98e70a4c0fa8ec098c7020c040803d0361318643f888d0ef1317e031816898bb0d641324c3f86b2097a179c89305e530c6313806b04050b161628364983b0e0c0f1814505a9304e15086e70619302601d825e980f4ea49ef874e97e301949a34bef8a2a48fa177c7c10faa09d43a182ee92fb15ec4be4205a7be08140ff806f0a112b461508bcf0b761c845f742f382b21b54179464f86560c7c568464d8d824ff22dcc64f0b7219325f7c2a10b760e8c39188628ca7194c855461f8c3e1bda5f6c661095d2fa630b85da97cf198c131413f86a6099a09dc58f26bd000609f800102752f860ed89c297b708e41d3867b0682262c313924e97af0c7c4ce4bd58a764f025e9c723047a0d925e7c38303ca1b1416b4b1789120fb423d42a383460a8c91c4b15a7c24c6c4b94b1380de080a585c141028a009a557c53b037125ce2b4864712e52ab61c98b6e946318e41304a2b87060d64162825e94530d641a5835f1319289e15286a4942b0b5c16c804903d927fe15286b5253127962b4856d167d270e151802690931b1438747bd83ea3ed2379c28f046e0ddc2b48647014621243de87e512551bbe37986ee93170a044c58284931306d44c481b6931b49148268364931701ac9a349898086033242ec85d05b9261e1b29245047a176a4c0c1e504c525fe03281fe85870b0c1b2497d829206e2377c6ef0bb525ce051892b890a370a424c647109121d63dd93f28f530e143d4454d8a9a1182431c5db10b207ec186485d86b2099a42cc6e10dd6176a424c0a304a5211e3f287bc90770e140da4803847209823fdc6750cf2176a05bc00d016d0c1e1b983068fef120ca07471b8b1e48ba31bc71b0c6d1de61cc8778895f0e1c257476380e21d8a397c5650e5d1fce03192f88fdf0e2496e47a98af64d4201ac045006910ee2fe843a8f4f0134829479387024f923c3c04d10e91e060c3845b04bd1df60db941901991de62c693368cd31b84375865a8c67164c1d287508bcf15c424885aa8b6f0e0c0d080bf0b7615040dc44d38dce0c3a257c6c10e7111c61a983470cc60992234c04b098a4efa22ec57f036d0f0633483c086830e9c33d874e86731b8c9a042f58bee1dfa179c2f506720bca19fc341067e20da21dc04b09a510e624a925e87ef) (ReplayFast.packedGroup 6 0x1c7c31083db04fe19fa660c1150d2a0992016c7230e420f346a8402b805600b466044f989f21bda66bc40f08363782667ce2b081e328a598c2eb09d62cc265dcdfd080632ea666ccb71c32100c6fc4cc9991236142018d80998f331c6518e07080637aa663ccc7192a10346f04cc787fe106464c4b3184de2ffa536cc4716622922532c12f154629565ce81bd16092946528840708263782528ce010802379221ec7230e4207541e586010bb5041e7058def0806329a07ac3810e75021e24884970d0a033c07a80870116395a043c0f5092e12440678683010e10f429981071c8a0f6c72984011ca2061c1108e4a820f396472f8a511ca610042058e511caa061c2d481071c96396c39b824b01ee2952528d327042a393221ec43d092e124406780f5010e14cc3168a51030e088410a8f5094a3294420082151eb9294610a8f5e887b18b424b8491019e03d4043853314a2100421e4a5194a208847ab4a5180ca38a221ed25f007e01041108f54810f125c2488e4f0a6618b47b38cc7199210042058f651ed601042d385a9010e0f8c00a84bf10aa155a07ac4970922033c34280f5087a3db410d8f5a887b124424b86830d0a033c5288533081e10f2528c4970922033c342868314a22994310860907e60054005859110aa333466e8cdb09ee3e2420c8a6d1eed13de2d484f6999b106c2118cd70b52149c1f18ccf199a13da66bc5911eea336466b8a6d87c60f942628a6b8bfa48aa532cf7b1ee2108c7bc4a5181ea125c24880cf0d0a1a0c0828a5114d63d843238a6d0f260a5c5324f619f1608547b040f5892e124406786850d064c9c07a4f719efa3e0424b84910b520414299841b1ee6061c0838f571efe1cdc1258a558e4e295221ecf8b1f1e100c2068f771f12041c0c385a91f1a3d6439b87270496041452a40f584b64d047c78f8b1e8e3db47bd80f5043e08a47ac8f71030e10f47bb8f8d08061c9c5708a6ca68308b47b3933b881e14ca99bc33325ad4cce1bf81b0a6631254331868ea6570e1c2b9934aa62b0e843a851f780c64d828ebd1d723ee3c52280c50126d547de8df841923ed475e98a8f2f0806475a98ac3ff081a3c12988c0c108c92f5e5eb89b4a607082c89152ed87da3c22971ceed03023a520f0c03903c13b1e2b784d49d8b3b9c1ff8ee89d633b1c1ff8ec49d5f3abc1ff8eb0a1c7100c87152dd86fe35b296ac57709a94b260328202a58f134437688709a03005c68051d3a3a6475c39391d0a57f3c9c79787271e554ae62b784d50a8a16ba95ac3810e7148ae2b78527245534fe14f8d3ea567197c6a552ad86320ed294fc3a70e9d486e30d83f290070e2c32f8802975b1cbc3548bac80d701aca1b4dc9a436106c207916098270cbc60940b7834202da4f2c38b1b9112962af89e482770e6c09d42ab85561292949c35f00b219141a68264a51f15949b347c3872e1f0a89cc221041244e2941c90f037e2372940cb09037e2a9a91dc6ed0a053f2e77d84131e493ede54b81bf15f1388616b923b05a9387670e8fb71f9609bc7df4e1d9c42387488d527d8396236293bc347061d27ae5c287791741147628b851d13d5498676e820d223149062c48585178948fe8b18edd080645ba91cc589149948de03883faa46718a42ed5231844e083489c522f9dce1004774521ba2ce100c8b95191a336100c8d2485d90ba0f8a8c2ce151c6f3bec71b8f249f5f3ebc79282151d9545067708ed908023b6a88ec5bf07f543fe1a8834705ad43ee00e800f019943e6092814ca157082410f8ec892fb075485546bb870a25f2152c2a50d75389620d91c09903320471250dd808e4d7270ace15239e100c8f850ab83b2098271bc4011e113856207841b236931062ae855b18810a7670a829d1c6d414e2af855b13e9413688784649f6b061c1f088010bfa0b6a2f8c5f10bea0b5a7d7c213045a44f275bceb707c52cd62f9935c94d32cd462480a114d13eae2b0855d0ab62cf242ec04d10b93e562cc85b5141e06fc5124eb7870a051402381b09903320475b821504563b0a75bcc811d9a08447774e438afa11825f0c38517c20b6416b81d5161538fe71f8ecb04123ad271fc21f042642d271ec0a115e538ee1f280110bb502f605e80269c7317ec8a643e78b7e0f9a5a0c55f0ac215745a04e37946e0a5c70a46bb8d76219a4c3c383130d38ce8f19203081e3c5a717c28b181104be0978a99037e2bea097c1cb025d38162fc83e08537381414d4e2d80ce38a601f8086858f028c04f8afe85870b1c1614c9b9c5238bc716820f044e326a717ce29045e086464d4e2d9d5a086c8574e299c5238b41058223193538b6892820d1ddd38a686e90b7042e3ada713ce271c52083c1138eca9c533ad410d90b49c4f43fc792820d227921761c1804700962172712ce25222644741178ec09c4b389477082191dad389610d821722b1388e2e584a69bef01a40358c76988f4b8ca0b8a3e94af157c2ae8bb4852b0a5452b4bcd8abe157462349c3a48a270c1b24a579bee2f3414c8a569c4309c413691409c3b09cc8c2445d8182117214dcb6505162d4214ac29b16960a5451b429b851a0a6c51c4e1596a20a6451f4e1192ae24ec9f0896c9c1b0e5c9c74e098b324b9450781cb147d38161488297169537fe2c284ec9bef0a4c1458a4e9beb15ec3f74d118d66)) (q (ReplayFast.packedGroup 6 0x125c6638ef71db60b4c2ff88cb0a36228a169c3cd092e006c07b81011cd64b6472940e587960f3466385e10bea475c3028497079a0f2c07291b51c2a12448b881050766231445e83d5011a232438383f081cb0f2c1e68e15004a004c010840301ca15bc2b885730aea125c0658f7501f6233c45488c5258a02940a988b30d0e474c169826281cb0f3c1e885570b22125c201801b079600840728fc701e61802302c3cd1e120f2c77d8cc70bc2181c302801b1dbe0a2408092d91ca9181e24b85f48c0b17fc300c3ed119517fe98f85911192490c1ea8571118917d61e683cb0bea3bec78483fd1e2d17d61e683cb0bea102420a91b48beb0f341e591c10806478a2f0c3cd07961ffc65045bd879a0f4491d454f8ae25042108c211079a0f2c2a74553883631fa2a7c54f1dee101477c454f88220ffc78342118832084227cc37b266d00c61e683d10061136621593b288eb0dec1de43f187960f4476342cd8e3e164c9214211879a0f2c20f840d236504c600981310cc632846518edf08ea3ad41f88d2b1d962fb416682111dd90b361e58efb059a3f3479584db1d0a4afc25989f488eb0f34784866303ba087471f8eed04064d1c17e8e410e0e200c7968e9d0a124afc27589fc88c3100c8b842698c0e105c13442f985f220c221ec1b114c90fc60eb85db0262004c87e42e986fe4cf2144c289020a03dc73642899f7e03cc76f41159b924502056c221010608948aa4083a35608748bf404f8ae603d2026c49924fe4ffa01bc08302a100ae23a87e2800314cc027802b030e013400080ad0c5e00da056c0ad0812100c6f240ad993a0ff464a4037809e00ac0c3804d006e331c00085f519761c2c38281d50e421c8c2ed834f06ae1c7434383b9015a32346488cf9075e26ea026c04f0056061c01b80010bea331c37f8ccd0e461c8438e871f03aa32646f084151c021a147098e1b0e86013430e85db0e0a1a1c5058e170e4e383a026c04f0056061c01b8c991992084c6d4402b8002013421e86190c3a3454887804f006e15241ab835d0a9e00ac7e684df061a140c08a8289196e103471842898512328c6488c8909ca06641728ace851310346e782171b19045664c8d85042e372a026c04d0922013424a8357069e0ef407f40ad880636941148dc6809b154c2a0846304ba1182015c34f0a820d742a786c70ef61362000c04d009e00dc0838ca71c161e9c68a8187221e10342048245055e10d42548ccf1c3e04542658cdd1a4a00ac07d81a9031202b400087910f09074e66b8c9908023252095c5b51f2a292207fce0925ca2922026c037009e4b0c07f840f080232540268c9c81ff00dc02792c31932380420d804d1bc1013e01b8361069e00fc0e98d2b03d234540f785fb009e382c528808b02220992027c1d31a2a00fc6958037009e03fc095404f94a2013a0e9c68d00c200dc0e9801b0e461c840ea82e914a20fc47008cfd1c1617d414485da87e31a3401b81d305d2294400d87230e42075402785f50c5e176a174c7a7030e0ba404542898c2e0a22174c361069e4de2144c4731c25074e346806100c6019401b8361069e022c08883f103a6100414487a700a20992144cd81042a3692026c04d0f4d074e01b868d00c20194031808b02220fc41ab836104fe006c3918721069e15242a781d503a6353469c91b10bea09942ed80510c32185c6a0850d07fe0a243858d4883a70fc4391872103aa074c6c88cef0bea176c30b84771b2d074e1f8835706c209fc39187210a920d742a781d503a6341467985f50bb6186430b83150a1a34345988d0a83a71c8c39081d503a609b41398db31b7217d45f441d387e20d5c1b0827f1526074c6d9817f05d1074e2a0834f036e2bd410882e919ba074c0d482cb1a490ba638f83570a922dcc391872106ba153c0ea85f50bb6186418a850d16c62db423b82e919c90fc62a0834f036e0d5c1b0827f19fa36146a28cd31b5209b457a8a93035205fc10a8d1d1b963f34705428986ae0d7418a82891aa611dc6744289851233bc1088cf685130a246be8d9d1b2e13ac173827117fd0a2623b82111bb1074e6c882111ba5013e6f783fd1c3d00de01b8d51009d04ae1b0834f03d207bc2fd8264806f00dc660812b1bde33040ea86010c6e336a095c037045a086c09593271b0104ae0ea86010c6e35e2027c1d5006e325430086371912330427c8ca6806f0f3439183610aa61c841b1854906ae150438f835d03aa0f0c65885e1083600dc31b8d8b0bb61814310812b009e01c4036806707e2320c18a828918fa322465b8caf05d609cc0e98bff180607dc33786d31f5104ae658841b03aa00dc31b84130256322427cc215191904ae0ea83cd0c6e0d842a9835d0a9e00fc71681ed07f24d840958027016202640878dad042a362201bccb1082e106c2ff85fb0b7e17841e1835706ba3fc401b804f00e201cc0338c831912328c6558cb318fa182c66c8caf0c6a09cc2de8cb70e060c2c27c45bd83a61a5c17585bd0ede07da658ccc11962329c6a8c0670d1933060ea85f5005932c620c8e2b19620fd4660887119b736441098db299831c0c1ab835d264e0c52658c3f51ba60d5c1ae8cb1042e364227cc7210e3e189427c4cb190e2508426846378e461c841e69232809b01341b0834f198110b62168cb10c6d3366391836106ae) (ReplayFast.packedGroup 6 0x14cc02b8967090e191402c82110a6600c4287805712ce00844a68ccd079e117c921858312da157c9c1848e879f084429980310a1e015c4b38021129a0f3c1e584630ab2161c2d288431102123c49981bf1209123e398864b06ee244a108c53300ae259c0568021129a15fc1bf88c50a9e0844247877b91a61d5c467421180360842247c05712ce123c01883cd079627ec385923f25ae25d22a7c0210a6623141bf857f00ae259c00d81b5159a121c1e683cb1919008602b8967192e0b34347805712ce153c2e985c50cd6278c0108cc100610086009802101a202b416685c513ae1dec7b48f831f0e1d0c7c287011ede07b410e805c8bc30874775454f859a1a42108cacd0369015e02b85e10b52328a083c40708423bda02bc5e117d2169c24b854f0042004c24880cb0036084465d89231152041c02b924297d30b345f485e0997723740dd88ae820f0f341e58357069e041c38583ba8a9f06842a792430bc2169c651c2cd17d3330434845cd80ba42ac930454f86fe0d5c1de42cd8ba617346518967059a18045f488dd1946259c16685750a9e19bc57588ae8a9f252c6518967059a18044b885830a9e19b43ac83950e92224444088dd1946259c2f085a70a9e1c94166866f115e4e6c4628e108c0f159424c81371759153e1668ca312ce1784012852d194225b2166c09d0c0e328c4b384910a9e198c00985c5079615c42e685d30c8a0164166867f267a0dec0f8808d0d020f3400d833101124d1c29989fb1106331c08a4607813a32ec65189670bc2125c2d485a70c0e490c666c35719930d3c1de4cbb813a174c2e68cbb27264e5433f4cc7843e08241108ecc997732ec04e85d30b8a19ac2f0869319831c2c0464cbb813a174c2e68381267a1fe433f4cb3a15e43041098eac9963444c1079158995f03ac08c4ca3966202b42e985cd0cfe0ba49414ca18c9a35ba64ec5a50a66143c0184c978906121c4e24c8da39a47bc2018f22991346ac8cc8401234131fe8bf9163080245ba609d0d51807443410a90be97ff274c3ab89d697d30ba433f4909920a1d5c48444cd9e0a133478a490f9112143c9c048c5879e0f2c46244cd88023cda0e9d3fd099a4fa204ec09d121d041e0e98106918b15fc4624b3191ba072c4a54a5191ba072445749bb871226ea4fdc3cd079627eca0484011417103c77c49fb879a0f2c8d9855323c921164078844815b27ec05649fd87da11e24fdc1cb11b912ae25587e291670e9c4594815902a1692056c94b074249ac9414083815a020a4bac299052625d24fac3a506621b9c6a7937093e30dec1d08b7693c74ff404687090bc127062159304937702fc3cd49b38cc24f8a4c2c65f27c51df62c0838d27c61b343be48fd8716198439c48cb87164e12464c1df052e43023bec6610ef9200e40191911ddd23160608462917b198497d42bb9a8e0aea459c67b0509228e73c8e7b041239da42fc7050e123bba0dcc38d03710b661bd82d8906315fc9f344d385420e942694803a45e103c20d9196865b434485e82131d750b66150832d05b11ffe1ce830a8f23161c3c2c4830e791dee49189c5014a25ea3b8c3a518251d4694b85a48da7152c2d7466f838e252a303c01b00264b7c01446058e021d42077c0ef01e639621dbce7101f63d2202bd25500ae0edc63d4601834215d416645ff8442082489e45f58b2214122f0c0310a65175e1cf92c08a3b0ec428e45bd8aea16ba28ec3b322a111868b9841722c10f469418966806300c4108c01b002602220f0d171230610048b24031806208440f0821f07a107861e583cd006217142e6821103c21ffc663801b002643f42308403042644ca230c3cb042644aa1e8c1e100620f341e590e321d508460f08031079a0f2c230916483c300c420c840d07960f3409887ff198e006c00991610426087c893926921bd04c670a840d084610648db40e58b2a155a018c0310e4a08442e2802500260f2c09880e51df61814343868527c612bc7938edf1e5207bc0a985e50c6a3ad4742824b0c92217c3b881e1043a0ae477687071e55039601883cd079608442e2801307a21a1c07284af03de1c1c7578ec50a3a0ffc10e8ed88a3b087476d43d1879a0f2c2f082d387fe102c77e40e581ca00c409882d3042217342e283cd0036004c1e583d10d0e12bc39b81ef0a763abc28185bd0e024d1c762820b1d6104c635f85fe806303944b38131006214741e683cb23ae1d5c10885d70c0a1a1c95f87070119175e2918908806314741d080310bae145c29188fc8baf084430286870d0a4afc37c874e8a3b0f341e591d70eae1d744e080311366145c9764131879a0f2c8eb813113761d6c505851d0a2e180228ec3cd0796475c1d98ede826308442e985cd0b8a175c2fa86051dbe147424a8131119e0a644c2451d8c0a0f2c77d802500260f4428e808d0e0e0ccc26d84d50af6052a2fac5231209084610885f48c0b0f341e58e368c0300c44fe45ff87960f446e0451d93ea0f544f142d38a3a27ec28989f08063165401840e587960394169840d07fe0f3410891d708163bf41e884971db20ecc2ff88bd011a0fb446585910e02140a2ffc4970796006c07b81011cd24b6472845e19dee0fc620b8f0a85a7039410883cd07e2325c16943f1892e0f341e58419032e458408288a285a70f341e580e50422))) (q (q (ReplayFast.packedGroup 6 0xedc4b485750022008c64e852d02a206d41c4852b126e24fc2ba81b5071200642e783fb0b8e00449ae8023107e007c47c88c7010a22fc0668137092232a247cc83112b2254c4af88a58c8e0c1a1dbc8d925fe03242e785c70022006401185d902960edc45288f9271a125c296852b0d9e4d741fd8b31026606f44d189db13552cc62e3801126ba247c493813713b71aa4815902107fa40da47cc9b7037a24ba452c8b9037a22921dbc98f037a245a077c0ef076d00c601892b6916f15bc9d747ff83ae006401181db073a2cc40eb81db0ffd22862e7801924f10bc636a82f08193173c2e380110032008c2ec8c970a5a14ac253935d07f6328c0648533114223e44708011004605442b9871d1ade235409c83ed1a36406445b83d50b6223c42a3865f1c85228664b852d0a56328c06485330032173c1fd85c700224d742ec8023094e05442b9871d13b601dc6b78ad11952228468d88b693b714cc2e3801126ba008c0a88d6f13b62b4609a8137122d276e00c85cf07f600444ed80891d0122de2ea801f116d276e00c801113b6022473f49db8032173c1fd801107aa276c24980891951276e1f689da916f169c9e540c9992e14b40118d6f019223bc45f81bb123d22862078403203e0654385900c856b3a0473f8e7708023a1c38587051cfa0ad474640c9992e008c2968d6f002200640428ca30b9e14ac1fd85c726ba054406488a1116e06ec48b48a180fe04dc1948e811cfe39f4200885f8e163a1a064cc97004614b46b780c9002200640428ca30b9e14ac1fd85c726ba05440eb81d511c2228446a807d02723a0473f8e771cf2391c200820b15a2217c9dc4ca9995232c48128415203132c62018409203532a67408e7f07fa3a0a651cc970a5a256264bcc97280a008c6b74c979216325c64ed38d1155325e0dd88d88193004400f80c907823422646c3ed0a6513062608fb121d52ffe48588d9037a02344a346c78b2a357a0a6c0110046076c0ea82d705aa1b1c0a64be983ae076c376830c97c3035c49e497792ee237c0998910975b19ec1404b319b4e0c32585c39f19d92b4646a809f11bd0bc614f82f08ea7194456887530a76151c931834b0c852b461a3835324c614fc3214a518dde4a42514c67b0ea9063e5148e9b20e6063c7ed4a2994523a0c0c19010945305e40bb8eea93f70b4c77b40cb802a002c0654839854220e24f1c7170aca1f8229ac4430a6a12da33ec6e30cfa4a7a4ebc28d256d274e2b183d50891257600e801712b927162c99314806300c43f349c38b2a1d324c6c64525f5261e2ba934885cb15d49d742e385ce0b8c8904091a0d60b9482a40138122010c00948638b920cbc15085cb0b7e218a319c6e70c6501b6036927a92f718e431085da8f0f11943c3805c92eb12642c284ee8f2b16443ca49718ae2124c2d84861a65214b4430496d821a4bba31dc63b012a10ca009c0131e79259e0098e3a92bb004c5f049578026261a4a5c01313851ade00986b69277004c585493380263442491c0131b29244e0098ce29213004c4c64905802628a2476c01315a11bbe00986ee8673004c19c4669802619a217ac01305e9237600993d290c7004c43147fb80261fea42cc01310b1234e00993fa8d97004c365465b8026196a35cc0130d71233e00992708163004c05848c580264922457c013259d055600981548bb7004c2ed40278026009a454d2790b9210ca441c7ab0016436243dc5950dca1d3242bc32f250d1dfe26590e88ef712642b28bac8edb1174532474580820f8a337c03110fd14960258b3480ab015420685248c9707445ad4601883a14ca101c0650b7e080a2f0c2210bc117b610a80010442355a2f0c2091b21174e20985328b8b00f495844d58936149c26a454f80260e8c11c82a10b760a8c0d292931a0e009c6fb8d3287a30d641a582d4879f220c02e40bd802602cc05e43cd802602e443d43cba55e39f40ba8e9481fb004c2fd877e8053004c07e80288677003c98941d195e606fc548403983a217b401c876c84234f3c9f4402b9042203200dc58d0e3212642ad85a51082223441487470e8a13b419d802a8027004c457801b042219bc4764211838e237204ec38b0cc24a9a018c88d0275009632293e28027004c4b3801b1661004e00d894b0a6600c4296801b0ba617140128013079602742ba939b107e0304108866b12da0f344ae895712760f5432391e0879b14cc018852d00360274108896d0c021d644b842cd8b261d32108c025194107be7e18da12325015e1cf924e8037006c1be805712ce1714009808d077a0ccc1a981ef07a22944056c0bf04bd00863ab93e08037015c4b3928313c6015c4b380ad003600844a882108043006c2e985c50cd6192a00dc05712ce006c829802108fe153c1668889104a161c64e42cd859a174c2e2866b0d1602342f083ce803715ec2e9854f0b8a1e3433581a1199a490c02b8967015a0dfc16683cd004a006c9b8808d0d1605a438085970e161422325c05712ce02b41668bff011a1a2c2f0c70b0061153e4a8805714a2259a247c857091e087411082092249123e658820b1951117e1d0874e879f25ec4e293e113a508463bd81c912110086010805712ce0b342e2801b0026253405685330062084434889090e1607b4044807f090e0f341e5923f0bc20172108c2cd0d1e) (ReplayFast.packedGroup 6 0x258e93e8962863f0c7c5eb875d133d25a64a389690eba258a4d3c38508b925e60fa9060926f081c37389368bbb17740d8491b92f2246c05289a68fbf0ddc9f086470fbd32762c8852b0bcd280618f832b11c90ad615a8a00829b05340644c9783ea3e7a609c55f27061cba4dec4f50aad26de19980c885c712442d842b585c626f43ab89b682bb075c0ea8cb302ba0ad25f3d3a927be1d325d6c6910c721a4a182c30506020d92598c5bf07c9219e37082a9061d15e62bc86bf1a961964328873b0e1a0d2431788670bb52c5e3188d1e95a3002c93d44458c8e111242ac095089e2152514c4910b65282601f932293b7068c0589292939f34542324083810601724e6c6772615244e197891292eb14444ba42d3881a0b4a2a9c4130aa5271e18e8d3e8f2b149c3ca495d874e28a2482c00f12b913562b784d489a70cbc269463b86a62412229c4530c7518de0eb8636936b000469742ef87320bba17bc3a305ed131e0d184c692270e8c489485d9c0a21724d5c3791a41264e2c58b1691db0cbc4764991873632fa4c6c7a91d6d0b0e00082c292ef0cc46a1490586c224124b3c2a90d49250e1d08286926f075c6e644d789ae24dc4b3837d0712250a4b3c96703b2075412f8977017e260e97f88aa92ef250c4b3d33d127924be1c5892e9173030c5f344d7926e135c4b38291052622e24b3c4d703b20754056894289af07541be897d0cc6171c0eb80110032023426b86870e16022429983e51c7e173420f84111e0917862f08fcf04da453a4afc1d903b61c7c1d0836492b30df4199814c815b0e24056494387de251a0a9c0110046054a26bc1d709ae24fc891820f231d24fe1048221229505760eb81d51966082410f8ec282a7054c0ae493586320a7c6cf492f8cc225f248ac1d703b22452496c94d0702160445e898880130e7c004492783ae07547a98f5b04163d8a253c4a7261d247e3418282922f4cac0644915874e2eb2488c1db03aa0e0c16a490b8032008c450c16911421422369c5430da50fbe1f7890a91ff164c9f64163853e058a46fcf2f214e05dc81f48d98afa355246acfdd21460ae482842e38eba1d6c50441b98b0206e2125d34d0495024646a82e30122418a171c2eb05c6444a46ad15d05c641aa451c1d703aa4354981915e8497092c1cf839d126e24fc4a1893d03ae075414581f503be42b22f6c1df051643522f0c66d03de09c41378fba85db07d41764451897e1142125ccc904950ede0eb81d5076e36cc6ae820f1af10ede0eb81d50bda17846b5424b83b2076c125838106ca150c4c680588497254c1db83bd011a0dfc1bd80110046092c0a5885f8192075c0ea832d0e0e1c246048cc71f5e217c0c688ff0b42135a125c24b12ee228c3938997125e04cc48048a383ae075445188e1190e0ae446a424b8022008c064814b0496237a46acebf042642fa125c1d703aa092c393899703be3fb47f582131ced092e7fc824b2015228e451824b03123afa451c1891dc90ede02c924512a60eda116c1d703aa084c11690b70d0242e2196c32d1146447c1068ee2876f0dec064802306fe00441bd814b11be23541db899511fe24b40ef813310bd0ede0eb81d5076e30240ef828b09ae23640eb81d9125e24543ab82810cf624d246ac08d06f60dfc46f80230022052c0ea870b11aa265447f892d139a077c099807f1ced23560ea83b703be236448f88d500fe148c75a48d9837e23621dbc3b7122d23d60ef8ff691bf24444c181bf11bd23c68019009042a4102477cfa52169217e0eb81d51fda3fac10a8ff489af075c0ea8c12895b085c85642b59dae0834889400983b2076c1be897d00120d920aec2b502ba075c0ea8c9b0e0a231c46c415d856a0324384815d095a0b8419a84d711b112b642f81bf095a0cc44ce485f91fe23940e2833111d1057606488d5125a2b4428f815c876f06fc47042b5856a23620aec1d703aa057473b8e791d0a083c42f415d83ae07541db8feb1fe6086c0ae43b7841a089c1db48a3843e082476944ad895a072c0df891a895b24b40de89b4856b2b440eb81d5127e0ca415a8ffd1fd639e41138197076f40043858ffe856b171c00881d5056a39dc73e820f1d0e1c2c9ae8e851cfe12b474642b5832e083410d8fef1fe605763858ff48193171c0eb8011004617640ea80c9076e0574367815112a64d74477933911e20ad4568899100fe228a478c3b70022008c0ae8151267203244a988ef1326271c493807f0266075c0ea88a2856b04dc478852100fe173c00c81d51d0a14ac1fd82b491e3075c0ea89cf0d52256474648ef8b8e00449ae802302a2176436781d703aa238448088f511de1aa44af88f107aa3c04898820d21cd257e47785cf003215c4248910324f232a409c88d492b33fdc106900292a7004400c808891f3062c73a48c7918e06340cb81991cf9231e4638eed03163a12463c1950312404a26bc7ff0032008c26b833102d11ffe46387ff02fa06247ee47ff918e3a140ba8e9c89af006401187ff02d2231c95783cb02fe3a720aec0232652151429685b30ade17542e785c7002217640ae814b09ae12444b348c7831a065c0c08e74917f06540be907482bb0edc29685b30b8e48640ae92b9263e173c9e680110032021429983fb011a1c1c09881151c6e075c0ea8cc71d5d0ede97f80c911b2)) (q (ReplayFast.packedGroup 6 0x235c48c814f011601ec29081371d091fee35c8949128625ba2e7c5910bce173c3fd938d0b66230c45388d1272a4a9445880a5010d1fee35c87fa8b9f1ae42e787fba71a22ea2e7c7190b22179c36583c307920f141e3938d1186230445384810ff6067c2c788cd0b9e20dc40b880f08f2110422186710c8a191c04d88b524b222c2365c5590b5d179e2c885e68bff0f241e285fe8d73228435c86ca919f1ac40aa46b9a79a1ae44aa88ab8aea125c451c0c11062500c4b848a18d72228446181c711e52286450852b114214b4455896b114622b2455c4910ae2197c33285b10a8e2f5486e8e4291471244451937512dd228e3ac83c5129e236c03d848923de436c79140e9808e03a2450ca290d722552377c8070ddd218e1f9927b0b7e002c1f2485f87ca1352419c8330a42146c4f4483391ee144c47d479787e64dac41946b98d72125c3cb46b98d7216ca3fdc5730b5d1ae635c896f0ff61b2a42cc5cf14e120ce33b82cc8ff74f643cbc8db038e22b2377c3c3078a01ec21246b98a5614b4287895b0d721b2e46d81bd12191ae635c881d104620a4403853307860f241e288db12c21634277817d0902109235cc5750ac60f0c1e484b7025a20ec46d813712811ade92990fb19411a6e02088328cd322a400683e48cb72b441f146138ada159c4f945ff8b9e20ac27745db910e203c22445d99056207c25b4531935222ec9f5891c897712ec29884bc8baf17fc47742a784720d2415382610f36011400f440f881e477420191fe881f106c20791be8bab08e45f545cf878e0f243f045cda1fe31da2e3c4551c09167633192588af31984347454f86661e340a744d789d2139483843f7847e02621f7c389036d0f36838907b09ca41d21dbc3b7079a2a1409c8ade879b04cc09b8b38876f2c7c5608135183d00260048578867300244ed40138012004a196c00914a10c7e004897a85bb002443142c98012153a15ac009079902f600480bc805b0024016424b80121ada116c0091275087e004893283b7002449141d98012244a0ebc00911d9075600486ee8327002419c4173801219a20aec00911b9055600487fa82a7002442c414d8012234a082c0090d95038e004865a8193002435c40b18012233a02bc009016100ce004869a804f00240aa40238012176a00fc009004d00662158992802350140a84009801224bc125891712c500260088019011200cc2ea85cf0b8e176408280091616038a004c1050066092c1be897d0192015c0048cb103ae00440ec802303aa02b40868bff12b217340a5885f0d4e007c385845b1c7e136c2ce8152803f00cc125837d12fa191402c895f01924cf49b8801f0012075c0ea8cc70d2224f411681f51d510416019824b06fa25f4322805912be032402b9371003e00240eb81d50bae047c082814d198e0464341893d03ea3e9a0a6c24b06fa25f43438118820b0024019824b06fa4dc412581d503ae047c2eb837d12fa0414136893c820b0064011816903ae0414663821f0d023b44138893c820b075c0ea90491d5204140be8a0e80af00cc4db8056823f0fdc109821f1f3d015e0468032803f267c4d0875713390026019824b06fa25f4322805912be32c42ea85cf03ae00640ea801f18120edc07880091965007e019824b06fa25f42ea85cf0b8e075c2ec81d50d02015c4a9801f01c622ac1eb401f8066075c4a9824b06fa25f434080570d0e006400f8cae819300cc125824509ae2f82019c94700660a5c1d984d68067047c01981930dca24dc295890a806700cc0eb801903aa03249b08c088193053408f803303ae006401181d50e021c2c9b08c87056a032419788a0829b047c45181db056a254c0ae817317d20d1c4c3814c83b724dc008801902e602240ae4173940205cc4cc411f8326032401981db023e251c1f78575059217542e381d903aa260c22e80ad0cd64f5424b8ca30d25076e2e7801907f6228c0ed82dd065a0ad449b831f0c250cb64a9832d122a184c19589010eb2241a309c9a307da26ba196c1d70032075400f80eb07ae22ac24b811885bb254c0ae41db83ae075486291170416454a0b9c32311d1047e0eb801903aa4d84643403397c2047c01982b5126e006401181688067047c00c8023019200cc064811f03ae006401181db03aa123c16a82db12220d1c1c287050df20c341f782dd0bce16440b942dd8022007c068891b124d047e08f81d503ae254c604419392d22f8208fcbe103ae075408f870b0e0a1bfc16d8311012203244cc88e1133d047e0eb81d5023e432488d820d12a63b7a08fc1d7002200640ea811f1fda3fec10680891cf5047e5f081d50326412c16e811f0e0e434208fc17b023e1c040ea81d7215a016c7c990d30c261a5c3cb42dd83aa412c0bd90c111ca0b6c86882b7131d064e5f082dd065a23940bd819320c50cb60ea82db065a0ae44c7c0c9131d23960eb86f90622024447248e18eba2672196c1d7223e082c8ad42dd83ae07544a9899505ba1c1c19642dd8d4e0ae40ed81d511d2238416e838507dd26560bd81911d25263e4c789970eba26525f0c1d7002200640ea8089190d22ae5f088aa92c7258c4a34cb38cfe1a4249bc3a5126d2bae2b98aea996307640ea93650495328e15a870b0b652f5e8838bd7228a08347984bd7844e083c76749ed83be0b020a9c15313d9) (q (ReplayFast.packedGroup 6 0x111c5c6831716fa1ca469d45bd94ce200443c459388fa206409d45678eae1d7462a4531978213be52381c9154113b614987bc896b2d641478b6c85cb4ce490c857503421c7c2c9844b138a1f7417288550bce1a842ab4449a6361fda153c15d054d10ee338848326ad10962c088bc8603323c046416f8dc60b32093c301024e01bc0b7426b912209ac3b543c987160f041f08e050bfa1ce2015c02b084a06fc46d43c78e1e18c44b38022878b087c38786311a52008a1e1c0090cb2194416cc6e90dbe008a10cc6730ea5055e37a895c8057055c01589648423011c975402b8056236c291894e8057243410c84250056236c2b381c9115a25442af83c3078e084404d80bf12aa24e432385db004108464a8895524b615ec2c4895b090613ba015c219084a2434108896b0b121c6446d81c9115a25444aa855d00560b6217ac8450b490b66929809b27d20f0c1e483c727fa4f8c21d86451bf61122015d25301364fa409685a327fa00ac35f895a8423109410889b90396240a108c219084a243410889850eb616241e183c7078a0b642ae85a51086202c17a43c589060b660e588f28423109448682d91352120c108940513590b6621a88eb084a07242984219921a0b6410c896f078a12d46eb89b0896b250c4a443c592d6055c25a89650abe1d742de8961078a0f1c43d866d0b0e120c27645bd92c222b44aa8287068e117225ac157039a25921f4d3e1051a36ea10cc4b527c6086432f89e6843312d410c898513b908661c68d6127fa4f8c2c082190d9a0fa2108c55d07860f1c10882f59b56110a108c3c307922034410821084331ac42fb83c3078a21ec18f82f50d0246d489391b7011e08648cb44b5886a055c1e183c9078e4f8ca0293fd029a19142de86a70bfe12d4411880f0882120c4fc85d9140917fe4f489f70bb319dc43d45cf890a110a224c7e3101211222dec1570b7a27bc2b189de8b7b156c2ae89d885b30b6446d44ed902a11e216cc90d084a0b642b385bd0b0a0f0c1e385d912a2256c4aa857b0aba496c04d84ed0b9e16922ecc1c91159173e42284428b7b256c3c6896b0eae375c4b745678396252229cc6470891142e05890c6884b055c4b242d982ae259421284a909c2055c1e182d90a1614bc6f3450b884a0b6425484e102ae0f142978e030a16327c2ad83c307920f140be81890bb225d216cc55b0b1a1c641e183c905b1142e033911d0a150b6630985ff103a0b62277c55b07860f24929933312d604b43ab84b724da1692212c15707860f1c4b2890d12de07242c281cb0ab622b44a4895112aa109427684430882026c929896b0c8e173a276c15709062592212c3c307920f14404880d1052208427782d982ea12da015c3c307920f1c01541578ff6253c21282d902ae1b2c289896f08961ae44e242d98d9610941e183c90e321fec2c684ed033e159c309881d129e144c40284b7096a1b5409681390d4e251416c894089db243429c857109da1fec0ab86cb084a0f0c1e4910312a204b44a788ad0a2612dc46d86ef104514e64aa84ed0ff61b2c21283c3079214e44068821121a15d4881894f025a144c25b453982ae1b2c1e183c70886026c90c890c89db10942b189550d9610942b2894d12d5055e21281570aca159c2b186cb09da24c44e889e12432030424488cc89db1b2c1c08157084a158c366895482af11fc2de8539139620b44ea84ed0b7a272c2c685b30a1e15d40ab8920905b16f429c89cb08fe16cc28786cb272e27143ee89d10da215d438b8921033e162c402453988fe20b43ee896f08fe20b43fd84ed8b62160c2d9850f0d9610941e183c9078a055c486910306fe04b49b884b7103a20a427686d51289055e38c86cb084a067c29c88050bfe0e7419893710da2055c6a745398e320f0c1e483c7033e14e440288210daa12dc09a88e6905b11fc2d9850f106615d42b8882d0ae611fc2d9850f0d9620dc2c5848113ce27844e287170da2201241bc5bd09022772419c5750ae220b42c7890d084a0f241e183c70e3214e441084b50d4e12dc09686cb026a04e441988050daa238c16c88e6906716f447d482d833e120449245318a6226e235cc66d0da220b2309c3c9078e1c642c687e2884b1ae430989ad0a5a184c35c8425137e22dc4d64613884a184c9a9896e905b0f241e283c70b1611e441684ec900b0f241e288588c2723dc2de89c9106610944fb939713e61c5c40289290c26067c4f48633133605642c585fe900b10941bf880513ee27141d082e50e060eea402c52d05ca25ba2f3c5a70aea440c90c81a10e3e112c42a8258884b1b2c3fd84250bce0f241e2894f12b624343d4837f12824dc446d89450a3605641cc82f10fb613ba3fdc5bd12c1179e2de858d12c11096365895b033e1c642de83c307920f141e3878d0a5a4ca42d9858308fe25844a788db12d6146c2b685e70fc20564402881710562514212847909da0cc40c18743235d1b2e35c89488bcf1c642c685fe8b7b14ac2de45cfa72a24e2015c563088600ac25b42e38b220b8a217c42f004516f62c885bd0bce164435c83c307920f1c36585cf0ff61c6441b891d134a26a40cf848d0142110c404858f0fc520de3fd85cf0b22179c36588a1033e2554050871907860f241e3858f106e16cc407847f088522862e7931f011a24a449080ed0666) (ReplayFast.packedGroup 6 0x1ede0518e3c8f4b2f2c9f08b5e8ea32a4c2918b668e9719744c046c786f21b1a365c62316251b1e1b98af68d8b0e0436084af17da11d4199835119851a6645e8c850a7a14ec47987888c0f0a3c5af455187362a4a1ebc38b0aa1047e08f83d68bab241c10242d186e2238a162c2d10589156e2e487a48aab145430342f187320bc229bcbed0ba90b761d182dc805f03b4017425f8fea08e41cf929306fa097a00dc51100350bc60ac82f0897b15bc43042c987060b22216d405194100ae015842d03962a72015c02b0973120c5cb40c9870e032439d442d890600aa1f4c48315a50f0e2ae855b15c50af61b987170a3e04dc354853684f704d460a42558a520f0c6a5402b8056072c0978e09153a2a4c2c38255154a1d7413d8aa70276224444b8881104a4f845488df5153e4aa4299427b840e234454f828706a60db43ae8a9704f62a5497e829f0e5e1aa406c888515220af4056427b8bb221ec33986e5144e09ec01183170c62212213dc3850b2a1b941b6875d0726161c2ae80d915221fbc05f81b111ce143c2d2884b0fda0a441da42558396382413d925327222a9c04d8a910eb604ec11b828d11221edc0128d02823b0dac4eb40d986da0fa2049ccbd096d00ae0158bcd025e382454c8b65172e2e7c2c3809317420e6c33887570e92224444b8881104a00842d28b510a3e37d45cc4093805604bc7048a99173e2f3404985950dca081c143834701b22e64363852900e24ba40b440d990f619b41438347040e2e142ca86e5172e10ac2c38e090a3e058c39e85a516ea2d4442087ef017e499429e81b10aaa11e40a080d507d6143462f811281272d942d08207050e2e141a38353071e23445cc811d16ea0c7414f83730d5204dc04982bf046e1f345a88885017e036208ec5d910f619cc4688b99040e2e142ca86e5172e2d9451381b9004618c43878b95131a377c1ea81f5225244c43418727225d036e01e811281b34d8c39940938e2e1aa418e829f026e14da015c27b025e4fa4096925301360e342c08e092722502c38e93e327fa337c6b0864501261a9c6b78c41024604741c78a9916ca2e5c5d08b5116ea2e6421587f70ce208dc1b7851f10122034409842d111a499441087bf0e96155423c84b9097a095434c861101b2036c015427b8e3a165443d812f0b02494c9f4941904f6230436541f18ea204ea0a2c385028a06c20dcca270d8a008a022c1f1009201140dc43d1807622b2014c23900510a9e349868f0c5e34ac153867e83c700fc01e83d103c5241e1ec92bb05f61422481c52926e20812161c2c300b91e060c3878104c1178610093a90c3a1a2a0f7c5e103dd15562c3938a858744e488c820f22fd0a9e11e8a30805307e4153802906c900be02c802f0c8a1552153c2a903f60a9a12fc2c304bd039638f80e4920314ec99746f189421bc44b345d78bae432488d820f2305154636f855091f704c473682d31cd523de69682648caf448c8c7820f21a9154637486fd0cad11062a884408caf195c39c48f3a42e140a091c1a302450206065808091df157c2ae8ae491db1a445d6867e91d72dcc3ab8b7091d32af43ab8aba82ef40c478b81772131239e29e878926ee140a472c2650bf6097a351c1f902ce1fc2220c4a10d462f4c01140d388561574069924d0881238e14f81331aed238601e930691bb108c20b8ef891b7176410c802291af035c5b248d38d221a3c317815c8a9b14f42a6485d87c217f442e40718936140c038932488f7161c215848308f5055e2ca815691a314a424d85950dca1b1c466c9c3247a140a45ac5290dd222d2461d10f04c523060d18cd08207040c5198a1d0266296a45dd10f277e099a2e8c38903690ab62e882ad263117462e585d1263122de0b38165003d1e2629e8788859f1c341678712858b000416246cfa812154c50591b2899b1b3c317870c855b0ab45e9440f881e133245ac49b043e0b641ee92d491634c9c1ed924e915b00f40dc48a789421a92450c00d02a206e2377c0b50ddd21664d98b9e9053166409588292726382242acba10eae2e7a427c48b255120a67048829084a4e5441b8845949a1d5c5254837839220b65538757154920a6704934d105228e441492251486120c4148a3b105238242129395105a14c45228a0f147a14a40fa8205228620ce2918532905b48e4507851f1826292a414c1c91c1248944a18a93154e164c54e48198b0e120c609443b873610ea0b1c31d02c50bd617a87f6902b0d4c5f548058bfe16043ba894d117a1ada3fdc2f900720554140445388a635c23e2c1d506811ef600b800b02a11e960c9867708bd00de01e80368eeb291c5cd81c7154117561c586610baa23f23a9c9e503251ca60c9929e8d6f501435b46f5804a1fda377c0c5003d1b2e1c6864d1ac20542333c32f0f49195e333865700451ae631386f68d43032c96c444387aa110a2ffc5ff1785184e0458c9a8bff2a8413b81c7148d00e6390928c805700ac01c45e78056213a13bcaa104ee291c0dd8b028bb71a44317898a8a630df49b844b5826604d461144858aca1aa46bf42e58e06023213bc531148e2e6c90c933905ca026c09682e9090a48945e28b6d16b212d406b823704ee1f143ba8ba700f612240844485978a2ec45b685690de61214215859308fa2d6440b8d5b0f96202c1ce808d269a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146421d86a308f62f2a351c581029a023c3179187220a088490a447b9722271c5c0443b88762dcc5af88c1170510ee28c8785169a271c5a742dd96da2d642f68b7c8037120c36a801a859306fc015934d011a0cc45818b0915ee271c57c41e7871a079a162c2e911c227aa0f3c64d1ac24bd49f441d78a8a1a92004cd4b00121964328815281a71c4c187830d0c5e2c4a015c0d300562a720b2c1d706c60b2206ac6ed074606841c2832f05ba0a8451386670d463384011816503b233140f3801f05ae08fc162402b8396034c5cb802b01a60ba42a740d38056034c42a8a9901aa1d6c9fb8aa681ab2154704802b27ee034c42a802b01aa2a6409793e924a604b404d93fd0c9a4f8c47486a7152a191454b843b12690356553858915320e54552885915224f8443f888d0e9219b44448825110e203c93286470aba120c39e812f0fee0d1c1a5828501aa11ec9d883ff15351fde3fb809b036e15ec54f884f153521662c48a990aba120c09788e1017e0e244dd87ef036219140ed853b11ce243c6cd485581a600ac1cf88551286499c416485580564db401580d3154a4e4c548864727c2221c40782e914f202943fb47e5954e1d5c54647b1828e22b442a479b8bf217f495a4739894229ba395ca5f0eae2972069c0d300561ec41748e088bab1604047451f87464b4a255ca25014a28da19bca2d01462c32069c02b27ee034c3d885d50aba00ac419853711d25014326814d27fa4f8c33c862f0d4e1914348847f27d204b40e58b8517322dd45a88b95063a0a7c1b783d5057e4ec412ac7e50fa1055e1c48239017e23920a4c2390159034e0e580d302ae17545c287b10aba00ac9fb940b09721694287851f033206345cc849b04aa15ec0a48df5173e2dd45a8842b275a4f8432386a72602221a069c1570baa1ec4069802a812704b404940d390861f2c5c280d3173e2164a02864d27fa2d445cc8b750d4e0c7439c40d3a7ee2e84a058719108622042ae93e116a20e2405f879b0c8a1cc4395833706e62dd40a48b990906210c40588410aba10ac25580d282af072c47185d50aba055c2918b9482af00ac0ab940b09721692471c1cb11c523a61c68581029a19e431781fb05061a4408681b691c7210c440880b0f621754015842b11c22d449f08b9f280a4f8c9298b990c8a026c4e9853291c306841c48239017e075c05688e526fa06c245ec147115b050c44bc0df01c2007a014c001005121561d18283282607e405845b78b6e0b14056483390aa1d6c3ae8bca905304b49e142c9865e0b223d8c5d5025d1e965cf873d16a11756015839f24d6175239cc29f06de364a2eac02b0baa06fc39c4751826e077c7fc4739a6da2c1a2eac9430baa1b1e3ab8609837e2c222eac02b09f2250c0df9393011a2c2457986c715ee0c5c198802115f2077c3c88885053e063468941ef822e046401d80d0805700ac4a181ee8a9f2a740df8afe8893191c2244275872e09d2135d3950f222bca0f7c1ef0a9e09ac5b4454f83de2eda13ac1f504e909ae0f78a9d03de09ac3ab87a5176909ae3d2883314ae162409d8897104a1694102c4870a6507be01581ef04d60814929809b27d204b49fe86a727c619142128b4b24d602341ce8317191e2d8c5b0836f053e0afc21dc8490f9d09ae0f7826b105210ec55d88e914262c54554443b839228e2135c1ef152600ac0f7820506fe2dc4475934d26e20ef45b08b6306a6058c2818b6b1696377429481df0ea24412102ca93037e2bd20f7c02b04d60e049b8934d07ae02343d2843b0b024f8ca0c92530c121754047868312da168410281ee8877499c1c7808d070236bc2cc854f0c962a9c14582370e3210ec2d08a9505670dbc0ef8d5921923fb4384873921a219141598b868f4b00ac0468381269a0f5c6d785330f1a06fc29185d50a9e2bcc57b8b010516077c09b8fec8bab02341eb838126e216049f1941924a61824047868312da081470e448b915a1d5c476426b84d620a42458aa5154e1d5c471448b84d620a40e48a4d149628dc01087570cdd0bbe11b828b0e2e191c1cb81f5053e077c6ba8b8684d700ac9a682ef04d60dfc93583530a063774416843b952a17b4548426b85de20b41778aa700564d342cc826b0c9608dc1458a95117a2a92135c39b0e3202341988317269a0df454b8a79152a2a940fa819f06f20a7c68c8a9f1206448c21d826b02750bbe015808d06620c5c9a685d506fe49ac1a9838f0a063774299848b0a461e9403f823116be2f2c5c98b83046e191c1bb828b03be1c5c14f8d59170d08c63ab8b9117022d740fa829f046e0a2c0ef82ef0f6208c23d2c8e116be1e945e58b93170608dc1bb828b10fe1c5c14f8dbf033523862ae858903e117560df8b0716122be457b875703ea058c58085290baa450c0cb818d03023b5480388e120c123b654781c31445238e548871b141d230611b828b117b077c3ef48ad951a070c51048618c8e02942244849901e1fda40aca79154a2a545d28a9e8f7f49ac1a9934d0a0518269a6878d070216040a6842d011a50649f4862f0dd2005c04792f50d22182428446998f7e1a4a281c37f017e02b46f4933287af0e0447e866117da205447e86b1117a14ec29e89e517da0e041dc8d6907ae1c2411e85030d321884011480d83be3fb23facb410f1a3eaa3dfc3e711d9) (ReplayFast.packedGroup 6 0x2a4c54b860f152914de54c8aa30a6e2a7402986b70aea4d243ba8533154a162c29693af154e1d643aa83890ef22a4c2c98a0e8ef308e403687810116475a3aac759141e2c54548458b8ad21c5c215853307da15d49a48a9f0b7a0f543aa8aa70eb237ec8df858b24f6202400b800b0886026c41f47558aea4d2447f87971526039c7e280d7141d1ade9e286b68ea70d0c043440f881e14ca29bca9d1546125c9c6852d09a614cc54f83d50ea60ecc29b4753a71a14b454f853307aa125c3a946f58c8e1bd49f047538902473239ec81515211bd643a88868b17162c9f846e7864a2b22221c5630856120422146cb93160f9c317868a8d8f19ec1a086e313151b062c5842b090227f233bc16d20d90fde29f81af045a037c1fb461f91d22992307c29f02bd18264b98aa48bab28843e38aba8af3375c553454f8c62197434945378902458a28cc34b047e2622036c06d07e5134e70287af0d2505061c2883b028211ae15a81b682df19dc0b7426788d6099a1c7d1c32406106478c406d80da0e3a263d185026227ea1d2ca8315aa04e455f438f8c424c9c14143438686028c0508a7a868728340528a10865b14ac2d942d58dca0b32125c6ef0f1503269f186591366160410c838d03421c7c1d280c905aa092a15ec1591711079e0e58b968193086406485bf03cd07960f2814d009a072c6eb8b96856743ec67f816a84ab095459081371679095609981351841079e33b832c829b0acc02681e504aa1d6c3ab8bb50b02232c0158bb1283219345cb81e7029909560e58255056701345db425583ca013412a934d172d0956015804d17622e5c5bc837f138e4dc45c4423194c6027c5ee41e58a9e01360e5804c83ab4c2c3b886cb09a501360268e09009a08c42cc81719bae04aa026c02b0462079402681710a32375c2cc87a917320f140b684b90f5214cc4c6852f07aa42020b8cdd71735013611881e51bae07542ae802b173614640b8816d0972168c5ba8b85063a0a7c12a804d16ca0d04299936b07da41c4381908a84ab375c4d993e327fa4fa49298b510c8a1a9c096809b06de10ac15f8255088d01366eb8b9f072e0a7c18e8dd70aba10ac0268b991bae0aca026c7170b0a04dc15e86a906860132159cdf516a2191c15941719bae2e6c9eb8dd716ea0e940d0871f071e375c5b2842b0b4616145cf86e726160dcc0b8866d0fde2d4432382370536077c12887b524ca27f4299438f936608641c693e30cb2092e1968677098e092c08280391f66228412141e5846207944f8812e83cb0794118838f025d12e60ac8b84871f4f24015816d087614640df82f5272a023457c8af715e6056432381df05660e3c57a8703068107960f28230878b0a841d286e726160cbc1a086730cee0f1429780d283cb079409742b3846e0a7c1b781df03fa0a2c6f687d6855b1f6c5f7423185660ab40ea82310972193441944b9855a0acc11881d50aba00ac4198b9b16ea4f8c9fe940524a619143538b990136361c4248822871f428457e905084630754015837f09724dc40b6934d029b0dfc9b882e90a3249ac046838f1bba0c5c118878d0b0205349f4808f0c5e1ef40ff85d6846323ac1188b8316be2e4c0ef828b02b2412a118c7190eae08c45c88b8116ba05f4178829f051634d46c144b986fe0ba49a6808d1bba16845e28b5916da2df43ab81df05162f0c2ea90c885670ab4159812e870f0e1c36084af065e0a8466142b383aa166425c83810f1a06fc2d0864b0c124db49b88af915ea1b1438c8399051608dc046814f1b5e0acc57b44b983aa12d6304875705e90ce63548d8685db159c62942ad85da19841c593e317da04bc6ad83531ad10a9e29888fd0d6214dc5f688cb0a8614ec1c586610e3a15e4349861f1ad20a9c30b8353001e0ab2176c1d505da20cc3df81c910890bb617682f5837e2c1a176c1d50eae1b1c41987bf0de90b5610c87c50cb2498a162c219119623f429d89e50ea61ac43a682a38cee008a0eac1cb03a909ae33d930b17b507560e4826b03aa04bc929809b00562e6c28c858527c6191425c855d05e9075601581d504d62e6c28c858509721e92135c02b058a0a8c28c8dd7279206fc1358b068547375c21d40f5a7c6160407a85f70ab6053211dc4b5164604dc5a141e592ee1b9c98589f50c460d0458941d583ca08ec51f802b058a04bc5cd87ef0a76015c5b281d5170a05b40ac8be712f10756162805703aa04ba11dc1e5025e28fc0158df527222dd45cd8b990aaa2e7a0fec39705d9015e38f83a7054608e41c188b3274a037c19c80570c1e252a0f2d3950589075616283a50e3e0e0c15081a106ca08ec0ea832f09a61dc416a8b1303fa08b20eac0bf074a1c7c1c182a103420d9411d8bd303ca07541979045250e2c4c0fe8623045a2abc3aa42c583960b1223dc23f0a3d0b16162847b039228fa389c12302a111ee162847b0deb072452642ed86460bb2281c1c9037e28d223dc2c50a0611ea351c1591479140e01588050392140c9a68a3a8a0707241bf89c726e228f223dc2c51f2910ee0df8b028593026c37a42c580560b2423d8b9b281a2e8421d84b9174214642ae85a5108222343bc82c5170a23a43d2443b8a3210ec5b2447b859204ba21dc55d05bb120c0f842c980560b241bf82e9269a4dc4935808d06a649042818ddd05ba)) (q (ReplayFast.packedGroup 6 0xb5e150851f00020b5a1f8c93f0cad0b4e2b0855d150d04c68c284c702620b4c1f847d1881247c23e7cf2d1d3a13ac78447538e0a0b6a2f8c5f1142916963bc8753269a16923e2c22d036116963e2812f0f52161454f851109321664704873d153a120c2cc8e090e7a1f3c4778a99154a2a743ae812f0f522a7c2d2884308560a446df89e28f9f193409747c5a69a1f123e5c48315391f160e585991c121cf40268b968def170c2df86f68423084450747118a5e1c4221dc43b15411f0e576875715dd1f065a3875716911de69a687788b13162424381f08f731a3c34887a58c5e038a17ac2f515491e7652681c9154d1de63bc879d0f4a013455047a58ef22ec43cec77900551e1e5cd875d17851de62cc873d1c111a6624a86988373289c37285d910f619cc0dc80230c621c323b5c11b0c2a045a30bc67f0c2e1a4a3b3c1172712046a3aac1e515ad1d4e5b0934d0ea62a4a1c3cbed070d1d4e0e58b64878b081c1e2473d934e299239bc3ed23c51b36247813d19011b2e0e486b795921d5c563404583ea0112271c42b282a138c23c46998186198c82688b885bb161416e46658dc234a2307c4950186198c4e788b881b7010c06d42b18ada1c5c1b780a50c1e4f8443f888903361e841584649892a030408b442f81c610ba31dc67b0d21187e31d828085770a7c1cb82ba8c1f191c0528ce727c1182624a8de28bcb1cbc354813924a1119602e8afd0f0d086e10d8f9e885f119494583dd085d15f62be8ebb2212086c85e44778a6e11da2eac349248d16e65fd8bf88b173bc40c490168afb15f410782271da515f68a3820d1e6514de29b88dd071d14de208841d083e3bf225dcf191c66102c78344779f963c5a21fc04b07c90f5e7939211043644fa1e4cb5b03be2dfa1a1c00d0ecd0a9e7cd847720e102762fb93f90cd5009601283c10139095e09092d0813b00945f6809d26da009404e939107560d0c3c68da3029e0b141eb82a702da37541e4825714062dfa12bc661071609143928fd31fd23f847eb87610bca227442d86490b7218d421f8fe31e9635a42f0868504ae04446638fd087bf002c0a542bf857e0f5429087d1102212ea133ce0504cd02761a18025013a26cc47e814f07920f7c60c8c45189a30f4501852107aa4074384832920190f7e01289b306860f7c012809d07920d0c4d9814f11fa0c9c50181bd167e2d1459d852107aa4074384900c868700941e0858a804b009436280250c9a2992128c0270c4e0a0a10cc325119107fe2be865f0e6e1ac436683470cca08640c98c930045023e06f9412808b448c9ef9194804b2d6c5bf8343004a1e340a7894d00320e0499e8b6f1b5e0a2c128402586861e3429b894d00320e04012858105d2440c02293fd27c60234929808f025a1ef435387070c8a0c5c04d81ff26c217547178bfc8bab0dbc14f82bf0f9e1eec9fa85d70a6614846054537804a2e3a123c2470fad0ab62c682f10daa0564156434386862992123c36f0f96091c3b5436b8ca2196408282d90e710d0e5ad8b7f173a261429b8025064e494c04d8335068500966d1861f00490946501880c804b29940128be51832077c602828b15b20ca411b836f27c64ff4a0286450d4e313412881370f710096532898527fa4fa492985370d4e04b404d8b6f16b62dfc19581df06d6009416043df837a2c9205ec0bd07bd164e984813d0225144e289819502fe3a8a289cef302fa41e2072c49b01c90f7e232846707be10c400f41d38642074a221d359062901161c6858126de01121a2d33502721e721a1c297055e23249848f62804f08641a093ed0a76009a13ac7c104e909de14f87190f860d143a187d91c19094e49a8025846e0a343e787bb004a094a0e9c3951099006655185370b162a7400c81d304ee2a9c50784430a5616cc289839f267a4e4c046834b06860cc42c9451380324c7c54f853307aa283c13b8aa701ce183c108837d1ab60d4c3c0808b00fa39a2221d36d278a183a13bc9430031074e4c38019953a110c1d581d304ee283c00c837d1ab64e4c0468353073a039c108816d0a5a14cc3c0808b257201f41448e610dfa13a47394019941e0064221856f0a262a9c0e987250686183c1cf933d011a0d2c29683310b66164e04386ca8a27112c9ca87530fb9074e221811f8f1a2a9200cc44326720ba41bf880501ce074c50782110032356c04683530a5a14cc3c0808b257229cc38388fb09a2047a00cc2110e4a14cc00c88171522202c304421181ae2a4a0e9c1d3278a2a920e9ca0f0af20ba490c844319fe074c2ea8ab283a70dfc90c8793009e074c28982110b6603dc34380f10a6649ec08a451385d2039c1bf9219278a1e4c02781d319fe08442d9868701e214cc93d88fa88872a742c9851308862a7c507869906fa356c9c9835301ce14cc3c0808b07aa01f473480f71db11a66392860f267a0dec39e4513954e4e5447f8a0f15261bcc5484443875609dc2b492192672026c0968533153e126428983d5096e208c40784428b27164c552936d278a283c307ca930f8e2a422c9caa5272e2a9a2c5caa3280214dc5518593153a125c9c6808d0e161a443368709009e0cc4296934d062e183c1be8d5b27364e4c1a98aa50b162a245738acf26d22b0a307c4970e821a64174873c8b2714dc551808d271a1c0c4e28aa68b17) (ReplayFast.packedGroup 6 0x23409e833107421fe41a586c7180e0b22177c1e90686164a164c803272a175c38181d1154a2a4c22f81df0c8e0a2c34190cc827b1a14380845e806b0b2402e8035027a046a164c1df03a1079e2d182ef0fca079424a860900ba183c164875703cd0bbe046833107421fe42ad939506920d9c1a586c7180e0bbc24a86090ca60b0c31887072532008a177c1e5150e2a3453f8a8114f60bbc53e427b874a09ec180c133026e2cb2129c027025d079e58c81df164d009e0f393e30b021c740d084e10b32009c6eb830124b6440c3c6804d9ade0494229402783ce2614013814d0fb5009e0f38985009a009c21a80c90b02232c9fe86a7152a2a645488a93152e0da492993e9013604b412941e783ce0e344a88832871b079c0a6882c83cf0e343ae81e7004e125406083ed086a13842cc852f0786145c5d540b7892a030405b8117017a03aa1c6c1e7092a03041c683ed88ba0d241a3834b04a2194c10f9299085d0f0e1f9936b0b9616fc266438d89c216642978dd703ce009c21a849508ba20c41a387bd04a20fec28b8b9484a31b8c64941e79bae079a013c3c307da0e341a0867b04a2009c30c8691021a494a1f6c3c305d21cdc0f3c80d009b01340f343e9893210ac2c287190fc2205c41584990a221b041f687431bfd0f0e1e182e90fb50f0e174883327d60532164c7291635047608e80b3023f006c0e581bf023e25444d38b74823f1664532837b15ed02ce059801b0786375c08e82c90aaa072c08f8b98878702cc08e82af003616640df8a65272a074439b83c18c12216a059c2c9023a155400d849509c216640e583c112a220c422e834f01662e621e0c11d0b324a0453289c7245a3eda16ec1cb173d0b2608e801b03960b244a88985173d0b260df81cb00360b24169c94d05e90b261578b3307824acc587814f165a18243a842b1a7d6006a08ec11d05620dec54a425f8186097a158c01b0b321cf454a411d80360abc08e89510c1e1824158873703a217b454942b1823a023419882af003618243078951092a074455381df00ba167c8828fb70e061b54888411d803604740ff812f106204b4552877b153e047e41881470182125408d80bd0111047600d812f08ba0d3c418812d27d612542708599154a1dec54f80b3816602f606084950c92018408d40b38afe03040d080b1028610c405e84630b2e11a2010cdd70875006e01581e50166008454f87d700360794401802b153e1f5c08f402183ca29e401580b30fae2a7c5508a9d023a0ac4010939526da21345488aa5174a2a52158ca79153e10d4401814f0272207c55293c924ce2a9c1ce808d207e3edc38186d5208d04760f280b3005616645328a9f0fae047400dc1e500562a8454e82b1152a21342db8057152e006c55342b183ca047e54e88190aba2a94421925310160b2208ec1e507862a740158aa1153e1f5c08f8aa71526200c21a8a9910321574552884b272203243f68a9125fa047208fc2dd152502ce0f2811f05624db454e8aa505a64e546eb8a910166218453c42d3823e0ac4174802183ca2a9c9b68aa5153a29e49c9802115210ac601581e50b32299454e8aa11bea501454887911549047e0f2811f0562375c9e4939514f22a7454880b310c22a92158c12f03ca200c6fa940515322a745488a93154a0c9406c411f87d20b4c0f2802b023e0dfc550878d26e21f6208fc3e905a607944018a79153a2a445498aa70aa2067c11b82b1023d0086052802087d30b4c0f284830b36167c1f49405153a2a443c28aa489070b4c0f288030aee07945498aa702762244a02888101650b4e16981e50f950fa624181c507d1120e2418a8685a737d40f287b905a600ac2c3843b153a2a4c2718aa68f73079453c457785a600ac0f287b9038a2b4c56e8577281a2adc271c67103e2138c09d47b983ca2a3c53e8a8302761ee444c4803886a2a52271c891112a1dcc2714617892a198c30b93308f731fb41b48291270d18ee40183ad0229057e14f815e8a2f145c31d423181da08c22bbc02b0ea902f62bb80bc8bcb0dc42f2426794ce099a39cc3a327dd15762ae88548dbf0da43dc43c58c660f1229bc50f0a6d182630786088673159419c43c387860062169c1e505a5169636f87388ab716fc2ad4435855e1692026c43500991fee1d187fa87170e2c6b4485b95ee17b457a479b929a1e6c1f04337866e2caa42cca3b03862bda40fc1390ef514d6405881f0a691ee61c892ac8f2314cc28b87908e6f125433d83410dba1ee2394c1df165118ee24387368bdf19ec31d88410bde1ca2128c8b30696094242ac587278d11960ef846489c71614271484f838a2d220afc31b02bd1dee288877a909b0dec704837b0b3221340f2802b15222a7453287a90fae1e443268aa4909b16641bd873c8a07140c47647d983ca1f62424ca3d03922a5a224caf3038628da010c44900410dee1bd82af06664b5c2d242518cf6094494f48418cf61a3a412c3a727ae1b1a163c7b7058e2d5240ac3e70d1520460348cf088f7069423d4231814208c22dbc3a3047206842db480d954a1d7454c47f795de1d6c56b47db954e1d6c54c47d981662a9c6308a968faf2a7c2888aa081672a7455293e11521026611f80df086202cc04c47699916022232bcbf1050515863b48dd0898f454c76d822f22e50fc632b83f11805))) (q (q (ReplayFast.packedGroup 6 0x144600d8c0a8a07006c63744ef803631c2276c01b17ed138e00d8bc0899b006c62844b580362eca245c01b171d121e00d8ad88907006c62b447780363112238c01b17b111a600d8ac488cb006c61244638036309a22fc01b1831117600d8c2888a7006c615444980362a2a21dc01b15e110d600d8bde8863006c5ad442f80362f92216c01b17e90fbe00d8b2487db006c5a243e98036287a1e4c01b18190f0e00d8c048783006c632438f803631621c6c01b17910e2e00d8c6a86f7006c607436b8016005c1b4c5dd07dd0d9e80d82f5a066100481242ef8c8a197402c802885bb15cc2d542d38e421c8c01142c986560c8c53041ff81da07fa158c34721e9097e00d8b6e840b15d441d41f180362eea0f2c01b1609074600d8025178d073631d85328397197c46c890101d22f5208fc01b023d06fe0df85328393006c5ec8bf90e5e2fd20e2c01b0b71033604a80cc8387115c53341bf88ee14dc0df838f082a473a0dfc4211c49053600d8be503be306209ec01b079104be34088f6823f358c5e4411d826214ca059c01b178d015e00d8b7e809b006c524402b851e08dc4c84021973a006e01581c5039629e4010804d003600ac0e589a7152a00ac0e5804d0042006c91289a701822a442998487092a1192026c02b03960734507402b825e0134059811f0042006c02b802b037e069c54a811d092a183c21d81d1011a182418b81df00ba17942cf8a9f0a524412097c02b037e069c40184350042013400d8a930c1e18242f681d0816700ac0d3812e809b013401540578056069c010804d003616641698a64809b069c7ca402b8056013402b8f9501660bbc08fc0210036097c42640b3855e00847ca801b00ae4e4c24a8de3027a081402e40579f2a02cc02b814d086a008430783c103a102ce21a8a7d10063e54010801b0c1e29ec30485ec809b04bc015c02b05d200ac0f280211c12006c06089a701324894418812d15322dd45a880bd0a162e6439786a9110a01163e6804c8057079408f8057005607240e1855f00421e7451c85330a461622015c02b244a00845498a9103e21c6c0e18a0e8057070c0f88a9300561c942ff8021141e02cc2988045109107c602b8aa6823f10d40108e0903e2047c55f41f1840a2d947048021003610d424a853305620084704801b244a030402b940b03ca07c42918465155507c6010855f03e10ac602b8ba083cb079495181c9154a03b416480ed1c11079615882f50562008416e894d03ca006c50642dd825e0ac615882dd0386292a16ec2dd05630ac416243458186167207ac0b5005308e41d1803902aa08e41d18039249e07ec014815d04c1011614986d5008902ce01081e5153a20f45484057804203d4059884d068a015c7044345886a02ce059834503962a521a2c0b301ea2dd2059c0b301ea04ba160c2c114890cde51280d715e902ce19b8021003611741a38345039602cc1438aa0868b0d140108337003603d42cc836a868b0cdc01080f501662e6a16ec2dd15b50cde07a8e088563008415842ef952a06fc57b41c38042254400d40f59bae250c0108f95023a10ea010c0211c120bbc36281c305de25340a680f515290bbe1bd81c305de03d436542ef81ea008439541c385de070c174843485df03d417781c915290bbe07a80211475070e07a802113e2216207ac1c300420b1407a88370386008417782c5858a1df2177c0f5004221120e1c021188e070c19b82af00420bbc22441c3866e4db407a8367029a00841a281c30a062a1c3e38a7c868b0dbc07a8367029a0cdc0108a1b141a368c3c68a17068a28721b3c337129a0084623433781ea12d4010848a85df356c1a9838a859324b4162c01d08590b0606b8b6a83cf018c0b540f583ce008416080f51f290b060f3939507420abc01082c103920b141bf82e926e2212410882c91526039c6ee8c07192d0b0601081e7128613bc9ca83a1058a0dfc174937102da301c16042c580423e52160ca4b147a28e45078a3706e607d40ac8d31058908c606b84ec83ff08c419b41e780423822013d13d2256106c765402183fe009c015894d092a254401085a3269a183c0f38609037e017435b81df05dd01361b781df06520b02013c02103fe009c1b3878d0d8a1c742cc843b03424f8c2c09253009a4fa21b3c1ff0042009c3e1814d12a206fc3e0402183fe250c013802085db0d4469341ff8b3229940ff82ed00562614419434583be0d12176c0270ef20d9c24a81ff05da1824307898506d21d6c4274369804e305c5f181df00ba121c61d436783fe009c0a687f685db159c176875b18e907fe013836903fe0d9c3aa81cb15410da62cc836900560dae14383470ed90da6013878686cf17641438351068e16941b5889311b50b1614581df046e1c5c1cb829f06362e1c3938ba884a70d2493b403586fa12549bc80c30cc611c411e8bd50d260ee43028616804f094c1bd8253004e00d44a6878d03ca1fd41b382c514f2067c0f28aa70a662a741f48a9e86cf094c01a936d004e094c01a8da3129a07943c68a7910060dc45488a9d152e0b2454f8345853e0c6c1a242ef956a1d5c55942c99006077c548413d83be2bca01ac253004e16842d181e7037e20b40df808d06620e843fc939506961b1c4018035092a02343fc939506620e841a586c7037e200c01a82ef153a) (ReplayFast.packedGroup 6 0x6417a818f07961d4424682c8820f1c9400480a3051e14b410d8105278a4cac3c9804f129a2bf438282c501160bd408384d10c250bd60a780cf003205b487083b7013e3d2a147c725001216cc05141058e4a002405184970b661c9400480a3092e15cc05381050e761c1434841058e4a00240518497014e1a44392800901460d2431787050dfe2b8408286a50a8a2baa0f0c3231821002614786590ca2054c0f0857305ea002431787050e16041439d82a9068e0c34187806f0555002600481e1092e029c34842f580124e340f04009858a07840048387029e0a3c32f80190cc2033c0f08009070e368c04585330e5e4b8420e810300fe293c51780a51c8d0a3e9f18761014e1a2c31786310ae62b8493186b10e0a0d2c0118643049b151c2d7424386560ca422f40a78e4a029c05181e19b460a3a0b7c115089211a409c8522822b179419283ee814f029c2d981150d021c145704115814e086c85985330a5a045446c8ae11c0a029c10d8107243e14b408a88d915c23814053932b278a2bf41e786510cb24ff40a780190436090c0b7823b03c21dc40a9840309d60e6c15c848116f1090e0f08c7f05ea1c0c20183670476088427591e482df05bc81383fd203d05be203816e83c31d5c0f041ef820e14ca0f0d09b20fe1004844416f8826406208ac0a704361ac435e90b30e121bec362852d278a4cac38e8bad0d26008c45786450cbe1cd4702816f00b214cc083808b022a0c440f08089002a005c1218f9106ca02341d441e1801a0f441a181ee822b0cec36740a78e4a1a0c34284af1a964f8c3bc86bd07d6028c2488497278a1e4c04383e1013e029c2958709216600640a7808b022a18ec2c58101049a1b8a053c68327c61c941f580a30922125c9e28087013e15cc6a587790d7a0f843c986c50d0a029c0f043eb8ef21ac435e86c50d064f8c6a586850e3a368c3bd85730922125c9e29263010e0f841a48347069a027c05383eb03c30a540f043eb8a5618fa053d3492165027e04f80a683c30fac23081e0883f022c20f463f8b4e1bec384830d061e22bc31f869c8ef7009434193e302551de63418763a7c62b843b0c02502551b1635e88ce801314b4004441d837a2892205c3e514d60f8a1ffc41d0a650fae1f581e107fe102c8b345cf84be04ec1c6436f8a620dba1c0d0cd0e4e43420e0c36d06ee10ba051c0a306de0e0400c81c1130a11220e0c019129a070424340d781ae097a238c2b104fd0fa62a7815511a50dbe1b78381814610ea1b7c0a3004a0fa2051c0a301660a3e0128a6d004a0b12051c0b3004a0134362847107024cf44a681bb0862079402b848b096a097c11b828f01460dbc9f193fd27d20a7c18e86450d4e04b49ee4471804a109409542ad855a11c225dc42b0b9d107e3b18018883b12ec20e841f0ec23c2217ac2f519111da60be81891fb1075e1cf83bd0696075c3b48497011a16cc385811b08b61a4a3b4c0410ed1075e046839f077a0d2423a9393245a125c9c6940103d21c0c385870902da01b434886930cf2075c00c8533020e2fc416187718eae120415e47578eae104c203907c83af25c40eb80e28ec7053c46346d785a62422365c1ab0266015a0f4c1e9261200fc08d42ab914e0aac0b5444387464e7a0b0c3a30885027e12286cb02c2027c59b467f8cfe06440bd8e488cff3d2c0c28e4689ab18e41f3867e8603135442f427b84f60c0458e44d589aa012c91546cb8f6e0582232c185084606447ef44038806119490583fd23b5119620384012395100e8f691bd082647f21cdd1fb23d6104c8dd43958dae16ba1c7d1992342100c77542f58d960bd480d817920fd0bd6200841305ea05e4844437386e60f0c1cd838e86e70e541c9837a864b04d423241c5838a10ba15fc3730d5204dc15f42dd864a11a210dc5910a560b72106c21b1cde3ee41068fac8437086c732820f1cc5086e113821a8ec310742038f248ebf01749188db51d91107625d841f083a1014785441f8842107c3e844bb897638cc211840d23c9006e00d80b28ebb2e640de8b008e5f2bfc0de8b9684af132c12b430587b20c1428646cf87ea0fe408344d789ae469a2a9cadb157e1aa456a413f868e04fa083c72f0d9e154c083475b8ec6343a3abd09b211a0ff484147559cfe3a0c2098e86857b0af45d8475186560c8c616473d83e607d43b8848a8e5f1b3c397841507fa3c2a397cefd081246da395c53f10a10c161828b528e53126c25181508e3738144614011a6560042156c64b15e606ec0de8a3716a24e34a00808d0a5a2d64198870316ae2d3c4e282ad16bd1b8e24b8a4e8d97426c8d5817920651b061e592af11f11ade24886928ca70dfc90790fb1add193e18e829f0d52366219ec6d50ce2264419e8ce48b17162c0ca818b1d1118662f985f90d2515761e181f50ab9185e1a48c3e8037006c281c36d27790f061e083d50a0518164e183f28037006c55645e58036280a012c01b0049177600d864e8033006c00c4055803601522dcc01b14a916ae00d8cf48b4b006c6ea45a3803637c22d0c01b1b85167e00d8cfa8b3b006c61b459b80362a8a2ccc01b1561164e00d8bd08b13006c55c4587803631a22c2c01b0ec115de00d875e8acf006c636455f803630022aec01b185d154600d8c388a6f006c633452380362ba228bc01b1899)) (q (ReplayFast.packedGroup 6 0x3e7226bd05520d209cc7cc43cd879a135c8d184eb2359135e27384d68a67107c3e745118a5a4efa1bac19703023a9219ec6470ad20dd442384a684bb1e9c447825d0fa50ab615685988533057c14c8a44865b057c52281f117320a660e38a9e83e32a7c0af8a45065a057c52281f117160c8c2888b57053214cc5808987067a2ee2288cb8b02be291403c808b27262dac1498c7325ce0b0473342e582be29140f88a9f193a2ee45ab82990a222e2c19182e5067b057c6eb82e9177e2dac160833c8a67057c0dd8a448a23057c5228a9f065b1ddc172c1bb1601057e0f8815f16ae4e6c580853317324d340af8b5705ca2efc0f8939b160214cc5cc8d5b073a2e2c1be835326f2125c2d981d716d602345bd832d0e0610445dc8a9f029e14440fa86d5026640120afc1f102be02345cc85470a8a2eba0afc15f0a7e0ccc5cc453f82be151c5d789a70a7d057e0af8b990a8e2ebc0f885458ae2125c54f81bd11462c020afcb7b05ca2efc0f8849703ae16cc5b5832d245a1c2c5dc8b8b0d2219b40af42e583e2125c2a28b990b660b944e245478a7e15145df8009177a1d649f0887f111a04ec5b581f1092e261c5dc806d191a10848f7454583e24f6429fc3ab0eba2a7a29acc8d211114ce0de8a9e86eb0dd492e4521814a1bd412f451b896a10c406c825e8a33188491b451187b24c744bf81ee89930ffc26481ee895f04ec28844ab89de1d6428b44a7814a191c22344a1991a107c7e4448d86a634dc158448984fa1cfc8e4424d8a7e0932240d173226a082487644658bae0b0c300832708c344b48b3820921c9112688d911701564452213c4270a6510a62148532883310642994417882e14ca03ec07d0a65108e2468532884312042994415882a14ca20fc51b0a6510362068532881310242994405880a14ca20ec4230a65106e2108532858b0a84162436b87120daa209c2390a310d163b680fe806b0d1401a43a584f60e92208ca670e35101e0c7879688070e143e244018be64af21fed32b02550fbe1d386c687db0b4c4ab43eb8aea21e401e883e87bf17cc21f43db802e0f7a1eac7750f1a17fa16ac775272e17fa0c7c18f05aa14ac372934905c648f43c44327882214ca0c7c18f128603fa0c7d3f7031d0afe2cd81bd03c90a1e0b181f0840f11a410c85988403059c07081f902c1063e2ca818f1482028a0dcc5650ada0fb20c7c207091608042cd81b900ae0c9c0c781b900ae0a7c468860f03e212d415f85328403250c010418f840e06e44a183350372165437285d9040221ec143867306a21b3431880230942229c382818e837316544a181b927da006a1e8c2970522164a1e7d325093623ca1e5c5210a650e6e3ba92fb0bfd0d9611c837d073e0d921cac12102d21bb497c42e38b220e5203dc07b0a6508462b1853480570f2c2bc839b0032489490c80c10aea0ba41718211100a1b54548802b15250f2e90c80190182283a1dbc4890a650e6e3bb8a96872f004c463438f83de0f6c348438783420d9e970841d147d0cfe0c5817f1fbd0c6e44b828281b7231c00c40bb809202ec06d417b801e005c044417782ee0c6c0bd81911d350b261648532864b007400b80ea817702ec4348342863740c47ed81851d0507fe29981ff251232a2095c02502550bd60008187221e113466a42dd8bf24af2164c38f280e3b9c2049196858f1e9c71042c5865e388203fc07f0a650a3e12182dd090d09de30c935c82571934095427587aa14ca022c885026e01120fec0210c9a02cc08f825f051a138c3d481f109320e142cd80ff0eda0f1425a85a502da191c39e82750b0610ac24587a903e21934059856504be0a341c2873d04ea14ec0db809b27e61ed43dd87d5067e07f213acbe720a9006e010825f01fe0094059836d144e29940d083850f5207c42cd856504ea10c43f780bf0a8206c43a58291065628ac13b801b256e19143f382b1111a255c2ec85ce84ef047c14385d902ba0ac213ac02501661ea40f885650b36269c25a838504be191c13b811f078a21ec245866d0a6612041ea93b104ea202213bc25f0dea4f8406c809b10fe0c840db888d091614ec52085ce84d310c41bb837f055e1ddc245813d1bba0c6c1458397046e375c6ac85ed04ee0e3210dc6550ce61a3a0dcc52b0371063e37288cd0a0d04c62958774820b198c35b40a787e6172c2e4821a804f0b1c2558a4280131c9400480a30ae6029c134804f0e1204140c793c5129a1bf4383878d26561e6c9a4808b02da0bd40138871026109a605387250012028c995833483ff1d540ff901b0842407a0ffc41b082a40ca04fce4702fa3d2a013c019029e027c01381ff08ca3a1c20b8e7e83ff40ec742841b2039009e0678019020601ec13480271e5a395474e82eb03fd09a60bd8e9f1d2e09a4752409f819e00640a783b7013e19fc7a6421ba4f6005400b84a683971ffc00c418f814e0414392800901464f149958985280a194c19a40a7820a0b14053818f0e4a0024051849100320414995814f039614ac0b6808b020d072e053818f0e4a0024051932b020a124420f418f8e4a002405186bf0a5a352c3438714820f0f2c0bf86c0814f1c9400480a3051e14b42b980a7020e16c40e583e11c0a32945704107820e002439280a3043605b4082828f011614b49e2932b0ae60b142d8814f0396) (q (ReplayFast.packedGroup 6 0x16fc1ee801524f1177e743827d1d01176684d84152105173e588841523d100c61b68759006116ee2dd8f268b971c2c3a945bb881247ca26fc3291829124e58890888183124c41880c109bd16de9b590b323be48a22cad083211a2c4474f45938b26133c2048f048b273c5420a91be83ef07dc8f58f1f162247222c5d209082a3cc22c1c5d30f063c6a2bcc5790b06056c99d8f268b073c3420e91f2897b4d4c38684bd0dee10fa2bfcf130f0646f22bccf31242210348fc45598a3a3c9c77f84171e61147628e91d1083a476228ec78308324842269c4d31e1a3c9c0558efe89a7134c8e8840d2371134e20c8b1123e507de0fb91bb08123c020fbc41503ed0f762e083dd0865027e04f818902ea39221c0d2cd08160fea12ac4d302de125c081816f04aa38143d784110701024ea008092872f042c1cb405580aa45948be84151dbd111637688568127024c9138a6481270cbc04941af817e1d2c1f6414596223bd2049c5790aea489c04985b70035024e0a2847f0af215d4913857f003215ec2ac80211f6a0e140e8836d096a057c21883cb04ea191c28e84450e62026c4428887036220844078092828b15e41508583070a05140d78cca828b05143b54583854202fc60e876a8af315fc2ba8019009a071c913802087a3145c13a847687870f441e1828b085d1546012804c8a8f1c043838631114e05522a2d1ab23321cfc8d044e18e7e3ba2134c269269a015a172d16d22f62c4477241059e462c448f7402b8032166c9ba859b003212442d9808d154e00ac5508a79245a4d34385852d0e062a5c6468a95020a1a44172814f0daa42cc09c902c89bf15c42d8872b0b662f543e9804b0a2112b611c83a30b761c4a238caa70b364dd400c40bda2f245d4393917a8133026441880bd016108c6145823088ab3b7c5889164889f10340558ed888770d1c9aa4401852e0012118c1df0009035e0468331009a100424592f701ae039c733897f046110e60e3801888030ba407f42938526097a1c0c68b0f6e021a193c6a500450ade1e582b683c34bf456581e085d73cd420b8f02856f09d477d4273923e08e4238422f9ca2394c0558e54842f3c0c2678f1281e7472c8f68b111e41025604a80f283ef3c442678f1e83cf079c0ad80ab23b5079e909873f23a906167898f2d01563c0a095cdc524ae26aa079c44f0865015602a80a9064e3b6202acedd0832458a002c005219203cc755812b209606140fb90d300aa43140f390c1264e12b20fbc1e7218203cc75580052192085c856840d258e43120f3c0f31d560014864841d21961c04002812b20963e4c86980f31d56432420e90cb03ce431430d80a900ba1a143438707219e433486890d50c0a002430686350bc61c9c34b8743140e179a0f3c0f31d56001420690c88257016c86580f31d560014864840d242e431202dc0f31d560014864862b181208bc364805b2182434c75980552189016e079805b1d5503ce00290c901e643140ad84050156432c02e90c308aa48d207dc59119a903ce3d680f300ba019c00290c90b7e186c86584172186010421d83e481e70014864860110d6432a02dc005032e4322002c00501e6302407990cb000a3aac99d81e6800b03cc8658005215a21f415b90c2800b001427080f32196182c07d812b21821c0c384852921a6434434b83812096016c17586db10ee1dbc0fb808b021e12547d0874504e6430c867873f0c5a43121c0c52901f603cc86584fb218a1cfc86184010e89001607990cb21b6431439f90c3264243442ef80fb00a2182c09590c102f643dc82584390e06434c86a869709d60e0436d886d10ee4b6c41a86ab0d5a001425482af026e4a147f64439825643041758fa281f703cc07d90ca825703cc865812b01f703ec02e412b862e03cc865812b21861cfc8629327091d04ae095831701e6010421c848e88771254042440180821254958412b81e6432c00c8401218a1cfc86192cd025510060bf83f520950ade39f81e7a64e431207dc5d304fa430c94e90c481e703cc86280fb1d560adc0f3805d099e430c20080410a4e18542f441e7856e03cc862870b011a079c00c8493191a04c20f3c0fb1d561c2c86082b702fe062c8258fed00c6048401e80f103ce149c1f592aa856f03ec755843b056e006422ac49501150ade38580fb1d5603cc862805d099e430c99090d109be3fb421d90c105b60adc234443b81f63aac07990c50e161c1486080090876017426790c309be43dc7f68179209510ee86090d50d0e02341c082e787622e7a095c18b1fd903ee07990c51622430c26f8fed03121c1407d82e700ba03cc8628b112186006422a854508d204ac21d838121a9151686880f3218a2c4486184df1fda0adc38590c081f70b9c02e80f3218a2c4486192cb1ea6137c7f68879031206a407d801909262832173c0f308124312079c2e710d63aac079805d082a430c2f9852b0a5a4a2429fc00b26b903ce4358eab05ce21cc8259201092e3e840be80f3141d0b9e439904b0c361c2c37f870521aa430486990d105ce1a5c29f90cf0d020e04051831100e6294a29fc66d0c1a1d0c30286d90aa221bc188889f07b215dc333832b0dcd140e28185650531135e38285f084e307d403f8e9084df0ddc0ef8329026e1aa49ce833884db135c137827104da417a137cf9704de) (ReplayFast.packedGroup 6 0x11fc08681e5245a0442089c56b0166043c21841118ad6028c21a810f88564c32086c4970eee122a072d22d0abd02ee24b84950969023e24b8495096a125c04b8431085602ec24b80e5014615a423f808f27c2221c40784a705d2079205dc49701ca028c2b4847f012e03fc05d843081cb48b404740b988620a5c1da87e911024f8425a408f892e025c2188497017201d40518497092a11fc0af84b50aca09d404740b9892e03fc0128495012e11fc05980b9096902ee32393e110fe221c446880f02e209d49d840b9886202e49f08275017502e62b48647017102ee9258170817307049da408fa7c2191c26c4075892e025c2188497004a11fc24a808f245a01d401080b30172191c25a40b9896a02e413a8298817315a49d8880f110e047c9f040b1852e10c2057c1c5052e00140ef834108b901d603a922d071501d62bd8075021a22f40d9407580ea0e8c221827f050a19d407280bb0936044c05c80af116e02c446240e58af604440d98147011102ee24b808f0b2e15ec0d0846b02260d3c04a849f056901d62bd81a1011e125424b834b06c208fc12084330176044408680b9036a11ac3d881f90d0a01d42db859704b2131408e40bb869635b203ac201116e13f403a408f904a19ec24b80ff06961fe40478a650af61ec40da408f8cfa12541d3867b011e0904219834b0ff20d7c24b80ff0032167c05d810f0f5215ec0da8147028622f4235833506362044289932701ca1694153410f86961fe453240bb821e195a05bcee91dde1cfc30a4097847a125c5328097047208f405b9327092a125c1c489bb029223840ab8df50f021a1c2cf8a09039a185204bc0b7012e044403280bb07124d840d840bb892e08f45324097892e02dc11e809700d609ca04bc497016e08f45329327034202fc1c48df50fde06c4089853d0a76150405d8c310eca025c472830504dd09ce1d58112847b4d3424b80b7092a11fc00c80ed0f7e0dbc29881e5094a0de49c992e712fe1784089864501361b2c3cf9373096902de05b934d016e0df41578111035f12341de405f847a054c02f40b7892e299415781112526043c1398497092a0e2415b8df50fde00f48fb8019011203fc29e853b00ce0dac51587bf035e02dc29782ca835f1fbc29d853d144e024c28683a90dd206ba165ca2b0e9603fc949850504be387434186851af60ac416783ed0dd64cb2157c3ef0f7e09cc24b825f092e125400c83ef064a0abc05f807f004a120c35d80ff08223b641e882cb0c0a0b92192c29100410abe1f780bf04e60abc0898389017e0d0c192836887df125c1f78453095e07d424544af892a006424b81e5095e04cc157845300fe39e41ed814f24e63a442d2852903023b2a257c38b269a120e24b805688a714c453243ef84e6125c12f427387de043c088827287df4e4c1f78495092e006464085b902af02fc1c4814902ae4dfc0d843ef8d0e1a149278283021a0ac21e2c239116209fa1e0c5a300410eae05f8a648717125c53240c9875a03220e6c1cd07a105168d48145233d0d06229875908bd0b961e08586859713bc13a838a856f04440d842a382fe3bb2137c52f26ba04720b8c4af09dd03fe0b880ad01fd05c6056817084d70fcc859921b102908461d683b105c902de1e5841f0acd02b605b83c5015908162109162816f02b44f8859f016d07f61f7863d0bdd03268d483b3026102b605680c9031e166c0af843109c609bc02b415187660cb4271855500ad03ae28b84cd08be09bc21740b794ca05442cd818f015a032405b80ea82a306840c7867d074e4fb439b83ef068214ec1ac834b04821b749b5852f0dae06dc2f7863114ce044408e40eb804203ac21881fd0a3503ae196843109c612d44528056815b063c10285a502da09ac9ca825f14ca0e2405f81b10176167c056836b1ae60544075817b022502b63f7853b071202fc0d8939504d62f9c15182cb015a0d4c10842a3a0c6415c148855c842327fc10842518436090e15188d284231d2c949838304a20fb40ae8c5c840b2904298853b0fde29920cecc8d09c5032605180c9001248b424140c981460eac53280c9016504c68a983b122f5040e523802b02da053c08186a31fc901e603c8a3f0262090c00c832b14861ea4196857507fa16b43ee8a4b100a29343ac84f1147a022c4c6807f04ea0cbc7734131848600641958a430f520cb41c2920f01360814096847f0116263403f83cb04ea0adc1088ee70a561e6419788050d46067203cc2430032071c03c8b970f520cb41c2920f01360814096808b131a0adc09882750ac6126428a84b71046203c25d4243809a4d349724207862e090c10345e782a60c52234c46903be16620f0c32b03c1120624085e68c43323477446159dce465c99d919a8c173b6476d873f1dc11816195803088d715ec974846a89c33b9c64d8eef10e213822e7c5cf1e3917b62f69162820b04148e645f9a2a2454c05591568bcf179c8e245cf8b9e471a22ac45522e117c627e936a8bdb3b74588916e8bcf479c5888f1a8bcb45ac26791768903120426784091dfd12068dc84151e19118623084cf09010e3e1c78497279a22ac2de800927b22e6c5e18bc5065a2ec43ac842104ea47321c7d3cd115616f49c68575220602349a6870b0f7a4d8424b838f023110fe5cd81bd16050f7621f84c5002b))))) (q (q (q (ReplayFast.packedGroup 6 0x10b2036c0b3013a0db4088804500da016c0fc81fb0746191412280af1b361cb49f085650d4e14dc0b980e305520aac43340af91161fb4058832b0b3502769168020808b016c0fd80d7009a48b41d1864500b2009402282a1029602740578690813b18c404e86d6815f48b402d80450206191402c82790a3e02761c28a64808b4f5c06b804d245a154403680e1038a016c0fd80b30c8a00941a08afd0432077c022805d0cca038c0a4406d80b6035c026922d27ae0bf419782fb00da1c2c04e80b901ae1544059834115fa071405781df264e1ff426084cc813b01b434087070e1618ac02d82fb065e0c5c0fd81f301ae013491680b30c8a009407080fd0cca027499380e309b6006491a817711be02a42028f1481fb070406b8551008a044405887e90fd622043d98d9b03921594291807f052e08ca070c0d7009a48b405cc8e114c902c605883b4808b121c217845f0a2e12143548044813b035c026922d0f622992036c32f00b607ec06b804d004a1a445d6825b00da134404e866502ba008c07e861903de04f42f4409d80b6035c02680250d2201b412d832f062e48b49eb80b30aa2299447081c115fa192400c80eb022202bc05c406d80b6035c02680250d2209e412d8bad05f60cbc17e81fb245a191402c855100da1c343fe85f7043e18dc3fd8a650712192404e406d80b6096c0fc81fb01ae013401287090a521bc4a0e80e31c0a07bc911932280b7035c0268163025218e4340815300da0804a0e80e10a52058c19781290cf201b406b804d245a4f5c340863902a60804a0e80e10e121bc40ae8afd01c6009470281ef01124d8401d805b0baa10f202dc0b301ae0134012855107e20b0c0578341095611840a686a90912016c10a90b081c30cbc06b804d004a1ff41ff8d2307f20104232406d81ae01349168163025218e434081530cf20e8c012806d02ae14bc33280230c3207bc90f85d502c203842358a6482af1c341ff85f7243e008c15485e682a7035c02680250e06054c30c85fb08c904a60b180d7009a009409487010d2104a60ce80d7009a0e8c140835902c6009418a81290d220e8c38386f1033504a606b804d05060384140835902d604a40ab87070d4a066a0cec0d707460a041a5924f245a15441a283e682c7058c37586790e71058e1d1817102c6066e31886810c3d058e1d1817102c6055a0b8c6e11ac9058e0aa85fb091d055e06b804d004a1a420a0cc8d2115045e06b804d0282299206fc13d000902fe01080b3071a097c2ee81428063453471c92f080370084018801b14ca035c0268297052210c44dd825e8063299401880b1003500c632280b30cc600c40af838d012219bc12f409186da2e8c25a40318032035c02680250166035c02680bf0712055c3f78117036203841fb401b81ae01340128021003621c42cf83c101660db40af83b50fce22348bd918108de11b43a4838c8037167c532801b22aa00842cf80b306da035c2a8804d07820e34245859b023e163c01881d3076a097c27187e7111a1d243a3866d08de1b4414191530122037c07084fb072e100c285828700ad057e06b8551023d006e53283350b3e0e141a280d70aa2006c08f84770f5226341e8820480370d141e080b302be289c00d83e9038202e4010415f8b4a19da0abc0d70aa20134245811f057e015c0b18df50659052e19786e10d6a289c33287108167035c2a880b28293108423b41478bf2082c2244143852200c209ccb350177010405d412b9bc60012089c4cf1d31035e2da92e5022603b403e829301ad044e17492e48223168c1c9839104be4f5c24540498246052c02480430c2d0436797870b0219043e1518e9c821b3a9c0bf8ef4820b065c45f401186fe1c941de839d01460dfc04685810e761c24076842527d2506492985b308b243ec00841038e460d841b1834f065e076416b40d98b26041205ec0bd011a0cc451e40bd817a0064196804d01160b84296931f148e05b40ac841f00fe3a7205ed34d017a00640048a3b01b20c7414f8371034e067c16887c9149a292c38c83990256066c013823506fa4a3a06cc6a9149502f617081a7009a4e5c4e2818f148e27c405e84a9149628ec354813900320b7c0a781030652056437e8fd4817b0cb49a9804c8177011c08d40a5a35200640ca818b02fe3c5481785c5212d025e25e92b8811f0d9c00c40758862029425a40258176125c0108497004a01d408f849701fe025c03a8495004a063c13583b3011e03644e6930b0d0619cc10f819d0179036624a8497012e01d41d98025031e09ac0b685a5033a419a05dc0d90176023c24b8495012e11fc086826903c9043625a842b046e0a2c19e40d9892a006423f8495092e023c05d84b50856097c2b4837705d2079427c84a7014a204c3d186ca8177125c04b8430811f125c0e84075892e00940598497012e10c424b810d004201d424b825f00ea04340478497012e0a3411b80bb01b21f7c29081dd03ca1ea41034075892e043404b80750146023c012849508fe07042458021096a044c218856903ca191c9f0842b0f522214443888b00ae1f3440787ed06320a7c22386df013609246b390c6821b02ec24b810d05c2028c2b4808f012e11fc08792dd013610c432389c127c1043e05d8497021a0b84051809708fe07943258569021d043605d8497012e) (ReplayFast.packedGroup 6 0x1ef497a85e7062a16fc31887030dda0fec08e4031a44a068411c83a3071200e4598815d04720e2468a8260804703143c54021895a4bd41ae830a803b0414971401b88aa006c22791608037115422784191db5001606b804d004a008c002801b0756046a00dc00501ae01340188023051e006c01280490166007401a80448037015400d866501ae0134012868f0c8a007401180d7009a03fc1b980b30aa20014018860f0032008412f811f0079015600d866501fe016200dc031000a008c06b804d004a006c056821b0a9e064c02486b31a4e0d241a883590e9e04bc19a870e8093153c1284031800a008c06b804d004a00c400d80ad0436153c0c982a5048501160118020807b0a441958502806300c4002832f03c60a845e78383000a008c06b804d243e0224032805f06221bac370815d07560992018c005065e078c04483f900ca1fc2002c03d000a035c0268025003a008c02280bf078600c40248055065e0f64041805700ca024c08b4057898e09f42048ee080ab0094317806b25920462024c32f05421fc42478445068e42ec26b82c723ee0152018c32f00921fc402b92951901001601e8023003a011405f832f0786035c0268025000a012402b80311901015e3d3832f054246c402a84d70dfe0d1c42b40498f4e0f6402481ef01ba002ca1b404984064532002c03d0046007402280bf065e0f0c06b804d004a001402482250446016c1ec80571dc2020c8b992c90c4611bc8c54057803a016c06b804d004a015c035811880b7008c00e83c3000a01241058223007a011405f832f091e3b0402bc023003a0f0c002803d008a02fc19782a10c5e435c96480570e0a1be4069805b068e0b1202dc03d0046007402280bf065e0f0c0a3405785b61fcc2e64049807a008c00e8045017e0cbc1e1915f02be0082022c03d004600741e18741031e07542d2816d08e201fc749897f20aa1cf412f403d804600741e180d7009a00940f480de806b0e340a1825e8047035c026803d015a01141d084750ab6375c38f8025043600d41be854f043e064c0119299262a12741ac80490a761e0426e4045807a48b40518dd703ca0de438b83a108ea168400e874108e220bc245825f00ae10c409e8133046e0aea01ed34d01ae013401e80250d1e1a4402280610c8a016c1b78531006a1efc46981db03ca12941bc848b00ae04cc327806d05da356a030c01d01ae013401285890032198c3d28599144e0a2c234812a80b7015c00e825f01ae0134012803d0d2218c40f582310861011602d8045007a035c02680250d2218c42458531244e07ac218823100ad016e022801d01c9011606b804d007a166c022841f004a1a4400e82e10b5605b402d837b0daa0234380870b2149016e06b804d004a00f4348801d05c24c740b685ab0b36011420f832303ea415c385905c808b035c026859b004a1a44318801d079201142d2816d263a1674138826d03ea0c8c86b806120b6415c82c93610d1a4d34383870b080a23542314045803a0f24298922703d613b41188462807b0074336803d0b3648b4046831704be0e34271848b03ea0bcc6d8403d803a00f41ce937106621bb41a48253061a059c429403d808a4d3406b803d003a154426a80d7009a006405187bf007a076c340801d2752016c3868529022a053c03688f10d52015a02dc0a301ae01343df81e506f2129401e837d0cba00643228681004a1544353873311121e84365809b00b236f418f81af0991016600e8d7a807b035c02680250d2618c4317934d007a0df447b835906a6190422083b905b2510c011403da43a00f2022d34d01ae01343048035007b007421880570462097a00ec59b01ae0134012801d108200f402284f900360354532404581ae0134012801d1082011400d85b911c207a402c814d00ba1a4c00e80d7009a009421084772622026409c4045807a007406b804d004a1a4c347808d267a0d242a3403d807a011402d80d7009a059408182a1065e48b401285b9195a0e144828ceb112e11ec116811900c620e202dc0d7009a48b401285b911c207a40108059886204f4200404581ae013400e80450cea19e410f803d245a076405985b911c24c5c075815101bd00f606b804d004a0074420801b09f20ba41cf803c808b035c02680250d1d007606b804d004a01140fe801b09f20ba41cf801d007b006c06b804d0b3616840f280a30e2e009402b8d5b055a07a41948133071a122c09e84e3053e0e6417882470009007602280a301ae013401281fd00360ba40f2856d06f213e4322805900b60c5c00e86a70e0e17dc3998691175a05544428679043e1c8434f87cd02de0d9432589ed00ad007602d804501ae013401281fd00360e7c3228059012200742ed869106b20d2c318862f0e02349c36b401d812214a402280d7009a00940fe801b05d213e431c86790d021c3416c88b503b618642fd84db037e0f6c1ca8bf1007a345c00e80d10032079432580570bae077c03a81811e9d024602280d7009a00940fe801b05d20e7c27c80a302de053c6ad82ad03d201b402b86a911e901b60f8801a80b7011406b804d004a07f4046801a808b016c0fd80b30c8a011404e811106da01b4332815d01c602bc048406d81ae013491680b3013a0db408880450c8a01b40588d9b017202ba058c0d7009a02cc2b281b911c2)) (q (ReplayFast.packedGroup 6 0x93c031804b1d1e02b40d48af300ea217412a406380ea0f8a02dc015242647f402d8f35162210248ed920b00c205f40c490a92086095c265804b0242070c41f405ba3fa014490584cf23b6010400a9213231a016c82184cb221e442c99182092291016e02d81752151016e028920b099e43dc8ed4051804a022a00ac50f083e00cc098801500e2016c8fe840503ce0144905405b8a1e00cc0ad84170c0246f48f680518082014404280630a1217fc02d839a80e301c4789815b1e6901c6206841d23f900560cb813100e2027405f8173196e0bac65a801500b205da05fc1310a1e00cc033869b159a06348218417204501c686d841f0a1e00cc2ff8775017e04c40b982eb0d2a0cec1ba4015813a04c42878cb705d632d40c08089093601c42ab80150cd1060609882eb100206347474177889a155c27f837482e705cc905841d1e4105ce30080a91e6904c6098817702e504c6287817702620604789840500ea3c820c0c50f0066107c03d840d03221064523902d237a034429241778a1e05be019808a826305bc435817702de065c0c09207082a04c48ea4181806601ec521816f2402486c04e868511064c9c1e791d51c3a0a0c13a8a5882ef05bc7968173a42e0dd20b7c03302de107c0458173081a06143d780d107a905ce7898191083240b41ef91bc82df00cc0b7808b1e5905be8fa8b1123aa0f7c0c4903c82d70d541a683bb070d03ce0798217082a10248de4143804a050c8bf4167a67609f47414165a3fe106c78a4141883e05020b1c089013212fc0ae4161a64e0f120afc09d0112126c0aec55700d600761a7801c82af1c14318832682ab421c267909e82a7323421f4005966200120a8c75b003105368b1916704fa4582099c1332065052e13e90828293108439741479d363a5c2e98e9e828745bc39f9162827b47b4905873f239504e67969213267647d202ac05522ce460c20c8ee08267409439f901a826304c4026886282631ebc1f0874507c616fc1df83fe825f0edc2108a4280a70d9c02940c9819204c2002c3810009025e04b800482570e3c00240c181820012094c5110009048e12e800481f703ec002411f87d6001208bcc9d000904563e9800482234edc002410f849a0012082c6d30009040e171800481ff0b5400240fd8816001207ac301000903ae0eb800481cb101c00240e38e560012070c9870009037e2de800481bb0b3400240d7a7b2001206ac8ff0009034e319800481a31e540024087810e0012063d3390009013e0278004818b13dc00240bf8f26001205cd20f000902d69a4800481674c7c00240b1a6520012057d39b000902b643c80048147112c002409d8b22001204cc5a70009024e2938004812314ac00240898ade001203ac491000901ce2d9800480db16c4002406b8b5e0012030c5a90009017e2ba800480b715cc00240598ae2001202bc62b0c164cec3c1916080ab01548b287831dbd015620e84171db1013682780048087186c9938ff1050500f66468aa0806f14b40024033a71a0012018c27d26763c82011c0050a9215042d7801d800a00741ab8491092e0ef4047401d800a0d5c00e8b770922125c03c40218046001200ec0050a5a00142a081b50f7a14ac93d8541036e070c1ab81b50086009497a87bd159a0ef40028021003a008e2488018803b00740be89b5044e1652010c35706ba1bfc385830f007a016200ecc99194e1cfc64a4001800a15d41c481b5000a4e6c1c4801d18c60134010939304720684019833521e60be40fd800105a600c429680230e121c2c6b9805a806300141c4823903420be49cd92f90eea00c4063801909a200dc0be81971a9100de3e78c8309ce3262019c005009a4e6c00e92f90712318c0109393047200dc01e83a303f6015c02a835d061e0b4c318872309a20474019871480af00140109393006e00f40fd83a3009a007497c8389047214b40118d7300ae0d7400082d3061e18c437d805b85de180a02bc389034212b40628030806f00149cd8389003a318c0268021047200dc01184d100b2015c9a3861d0c4e1c3c9128a73003201fc27040599b9632445888dc680af0e8c1c4801d0472015609186ef006100de002804d2736007497c838927261dd40108239034213441e68627268e0c0c6e58dcf09ce34f200ed2250032001401b87bd272600840fc833500ca01bc296801c809b00141c48575036a0014010804d001601cc03787bd0e52149c2fa404d800a092c01080170946048402693470dda00142c8852b0a0d013600285910c4e18a42864039a74e0012010c005130e4894010816d2726015402680390032015c002939b003200849c980498eea01243514057820a00f474a4055a726008419a404d800a00e4010939327360e242ba9225036e06d4062852d25ea0cd4002852b0eea006401e804d0d4601fc74a404d80f63a54024c1c70971008e002852d0712008c02580c71175011683f90890e7e426a01ec1e125f900e6002939b011500de0028389274d00a69e28004804300141c48575004206d2011c0050a5a099a010c00500460e8c1c481a10052008400280290a5a06841c48b1701ea00c200ec01d006b0414087401d83320072018c78b000900a600281a1071200d4256852d006215d40db92b9016a1b0c0144035800a00c41d1939b0a924ca4391835d006e) (ReplayFast.packedGroup 6 0x44e01b83fd27fa053a077c01703de1bfc079870503ee1a5c1648681042204bc0774107802e07bc06c870503ee000c39387630592023417340f9817a0ebc5cf408381063a62068c0d1211a106c84440bb9d1640d42049028802f03e404880370176005c087807500321d14083410f803a018404c833b26ba0f8c2e1844d137902ee01b80bb04ee03ee023804b015902ee0468053006e02ec13b40f9811a150c2a581a100a6009403640cd819a41fc2498e9a819b0334204841520f903d60aa909681e3174c267908c81df03cc06c85cf0c1a1d0c238857711364d1419186d881d71c9c2f185850d5a4b6c44e40e982960112058c50f00e6043c082841f07960b040af85fe81073a7c13e8e9a801b0244006405b80b603ac8138409206500360068083016203c400c40b1806e003405880ef010602b4074832f01ea146487b807f00b603c412a4083801a43dc07a8519016203a40418037017e0bec197870901de443c22d80030ec6158407d807f0afa1d7c106805b0e4e03e453a813714b903ee2be875f041a1c9c07c8a2081d300dc00680b10106443c07d804701d24d742e185bf0b8213d41e383090c2503ee01b80f50a32003405880ef21ee02b407880191f6a095402d80eb032a4052078c0e300b203c423340f5801a1a24078c33b025103be88782570efe0e1416240eb80b6059c20d9024806300c49058f35081247f2058c09102d9020e00690f7006e019e08d804704ed003600680ee807f019c161400d87f203c401d8037243e13ec054800d23ee018c0bd8c5f07f200fc01d811f0105003600680eb0ecd020e05882c317e6020a058c0b101260bec033c06708c2174c13e90de81630eb40c5821d150606a4058406380c604ca078d2a101df0fd40f740ed828e17643c1841b20fd03360898e96811302240d090c70ba2155c02380cc81b712fc044855708a249d2068c4092676426a05fc0d102ca02fc2048f3681a348348f7933b1e4502fe13e81648127024c2a240bd804a001e00385ec816b00940a9829b1f7a45bc23985e48153009405481428167052400c40b19eb2174c7aa40a9829a133c2e9917280cf0884230405d80ce0172049c093099e174c8d24093a33609f48cb405d804a435c8788690800f001c26784151db5001e76c840922c1000e02e8003000e120404987af00b22cd402380b08127001c04980a90812103401b92048153024c001800723ce02a401b85ba8127000c78680071e3610142dd805d0902024c02380371669024e0498059000e02c65ea806c8127000c003848100ba3c3478d84050b7600dc3d7405d800e000c02e8f0d1e3609f4798405d80ba106c20491f880bb482499d91e6802f018404c92cd0996115c226801702b9001e003807500fe0062019c0bd1449001e01280031e1a00cc26985791e4e017438387011e7e3cec00380930d2e1844272910f166a3ae402585eb1d1212c415c86af10ca1a149a2934f1e71024e044800701a213941cd405d8066000c269857900ea0f7c06d403380c200940018f0d005b0244646839a802f012c092883f21f1000e001801707a600b42ac805d013201840198cab00ea024405880a680671e0c993803280bb00b400b85830b1500b601680ed2436186c7f887ab01de02d402f8059019500b690d809d002e02cc0168025008201ac02c8a4304ea0cb2020c091243500b690d809100e5005e00b8041264e00b4019d14504264622016c09300ba005c016800324361eac00580331669024e02e801723b2045c90d405d802e00b40208003264e0134897821322d10136431809d00ba03f4006800b24f222a42df83e1098603d2016ce351be617cc0164041802e3bfc79885f30c3601041df83e4808317cc655800324361eac005935d006703ec226804c802f005c77f80411e4e180478d8cab000600cc0038501012618949b5805d24f2002c07e409380b211342f8403380823c9c3008f1b006618ac001809300b24c9c05f809d05ea2f5a05fc39b23be13a475040938c56061c9938bd68083024405f4017808201fc00b405d87ba200200bc41d0c56005c02e84d107ad017620e841b002e4814001809d05ea089c88040178836000c00c8017017e024c887822700b902fe01b8085a4f60fcc2df853e802f018404c844d02c60574279927b07e6005c7114041883618ac28e91c500420fd4842817d1dfd001600c819502fe39d40cc8fdd000a3f6405f8fdb004a018402080810ba2363a020c01902fe065473a80051fb202fc7ed8025062e02b40468052800b00640ca817f1cea06647ee831700ce0c4c7f380051fb6009431680f101323f8c0568f4b1fd21d343a183b1011a29a2002c019033205fc7ee81951cea001404285d310d60cfa002c0670082001205fc27d099e0cfc91a8fd6810b05fc7eb406380c609f42e9901880c7409c267901e80b7177c741401580b6018c00a813d0ba609f48de401580a20052031c01502de005402d808500c6443c43e90ef041e44da031c015010a443c031805b04fa017443e820f2275021602d80630996021400a8175017e09f487b9094817f01041fc909c810b40b413e903880c7005401b80750e89005602d8015027200c4031857f0e7e4cec781403180623c4c20d91ec80c700dc0318f13031240b4038c0752599018e2e38007221e070c99d8e5d1d7a))) (q (q (ReplayFast.packedGroup 6 0x68c0a88d01003d001e012808b0026001c01b81c3015a171c0128091221e00b408780530056027c00b837d027e0ef200bc02500ea009a003c025002600b40308099000a1c24381870b012200dc00b80c701661744056803900420d2400a800706764a6c0ae84f5055601d467f40178042009402980050e061c2c00a802500261c240488331009e17fc0b68007800e1da400b81751d0100b600280910342014c015833102da343a009c0050e061c2c0488709022601c40108015004a17fc01680070026005a016c005012200dc1ad87bd25f1004e04880050e12044c3858071081e008401b817d1dee00b4198832d00ea004a016c005004a00b4199807500f2023a016c091000a00dc19a81f100ea09d415e4017a11a3a643c1907c800f13ac2ca933b0e7e3a5a002c00500ea010437f8705002e023404880372436001c238802d0eea00ec56a8a19191a0edc8d991ef23d647b42598743204a47a4089868115b61c9c8f3403b812200b400384710082486c00b803b0eb2022c06c403b811a02440168775000e0104048921b001228840458c8d076e01f4783402d800e0244020921b005a00f4064402d800a00dc00386990082002406084710122486c37f8705002e023456b8adb191a00b40bd91b11972172c2a983a5205500b616481f701e6036405e87270e8608a400186811e1d001e048804124361bfc3828005002e023401b802d000e03040b6833b01a64aac90f82c903ee03cc06c80e9001218c434c80f903da1c9c16d800309be09ec34080690e8602ea003c091005a05b4004802d000e01bc0488127002e010490d92a101b21c140fb82c9011a1bfc002832b173e1c9c00182ab0f49001e00b80910082486c01686ff0e0a001401b800702e213d402c862f0f4a48841e34007802e010495086ff0e0a0014046803706a20e8c00384f500821bfc0028059002e18bc3d2922102ad001e4b3854d0cc60a54003402d8092022c0028017005a001402080c10092024490d8059002e023401d810b01864c8c03689010d0205ec18d80b480930244020921b002e03340bf82c88083024400b804103de134464040418082005c002805900da038c480866300ca048c2474041839e001400b802d81c60452009c27500b900160168041002602440028019011a4dac024405d81262e5a024c4d10622012402e8c8080830fd400240138122004c90d8004805b01040024013800a006400b8091006e004c07680250132018400e816b014d004e002809121b500160528017002601dc0028c8d20f90016002802d0026005c03b80f5016e0ec405286ff0e0a023401b8535099e424c84a8009173e1c9c847868101ba42443a18c4f04ea3122052c017002600b403b80b7000a03d406686ff0032023404880370166029406b80eb06420ebc1888c35186609d483240d78166310c6258b2f04ea04d47eb40b7a0e641c4267906e814b024404680b3006e03ba03bc005005a004c00c808d0122029403b80b701ae10fa077cd0126c103ae00b808d01221dd4074803714124cfc2e5823b065603ba074c2c901b20ebc05e40d78dfe1c1400b815901d2044c0de8b0715f2034c1888b09267e1d6406c40b780ee029400c8037065a09d40de8afe80ef029400286ff0e0a00b40098019002e0234048803727fa02cc196807704ea0af45da80930622094c06c8555267e4f0c5bc4077800a00b401b801901220234059832d0e0a4ff437f8013002e01dc15e8bb50aca02da03bc0170dfe024404680b301d204b401b832d093218ac2878563096e208c40380d700ee108421440e981d213ac8cb8179203103a68ce8179204502de24c862b0a1e0c4412980b7096e208c40380d7267e00e206bc2c901e6060c2758426816f04b401c40a5800a1bfc382862b002600640468091006e143c05293fd016612e41968b97173e094c24c82750ac602dc4118339096e20a45ba40b7900e203c05b8a3f084601ec21440b7815e02e45a8809b085614e2059c12b0ee9029600286ff0e0a00b40098019002e023401b850f014a12e41968afb172e034c1298499026a067c2b582751742044425b87190b1a2e7c40e882706f21f8c3d1817f035610dc8cc40a580320234048843e81270af45da80d30eb22eda02bca4b0eb22932022c04501e2015a002c02d002e024c009801902fe0114002812e80af03a483e4005811a005c0168093002600640bf804503de00143488693175a02cc0048091006e02bc06b866b09aa376c37b936110721ef2002c01903160012016c02d0026005c02b80a5016e41bc39f9076816f015c0168019002e05f402880b6814b015c0168025002e46948cb878301163ba202bc013004a02340488775003206540bf8c8d01163a62016c0250012023404887750026006400b850f0e0a1bfc342868701ba022c289802d028a0654086402d991a00b43a1807f1e2500b6001802d0e4e01fc788402d98b6071c53b4013811a004c0128019020e02443ba8017005a01fc6468ee91e1608ac02b402d805a004c083808d012200943ba801900fe1882016c6ff0e0a004c0838061004a006400b81950d0e000c1088329005a02947898f110d2e03aa083c025254103be808900d099e403a009c0130122487a034cc1b060e3152009c019002e024416480ef023604640098069031607fa077c0ef020d) (ReplayFast.packedGroup 5 0x3ec07e80ad0566072a006c07501be009400e8099259a12fc044400b8096002c00780750032072c463833b02d20bfc04e8105020601ac2a0804c801300940294007801201d400c801300f6001c01280e700060384402808b0055002600980f70026001c01280e700ea00640048011001a02c4001808b0511003603a8019002601ec01280e70116399a004c0750032004c03d8007004a039c23f801f11ae2e5c5b28009002e2e7c5d0800d08fa0e2440d878f002a042200fc01300ea10e200bc003031e039425080fe802b026c05c4013804a01d400380191472004c00a8a4c8027009403a8a43085611fc3a086710b1e007c51f8013027622543b98479191a005a00fc019269a0dfc04683bd14760c5c1ce8a3d053e36dc00bc0e1148d0056001818f01ca034c07f816d0d460502003c02500ea007c0038075003200940dd8336800f008401280e700ea00640dd808f15ea2bfc00380170ce2005423e80291ab6205c58382b1101615a43228683125604047e0402b883e39b2010c075004a007e019808e800f01d400c807b004a039c065808118fa31ec00f8e6b000e070c96580471cde056c736809901b5001e01280750102006403d80e70196001c00fcc7b18fa01d4026927924f61eac73485c91cde025420b80c51cd9001e0018006802f005c03a801900f6007c342868304c6061c0108e451e8e3d0c316873f1e89008603a8017004a00849ca8052803f01d400c807b004a007c01080a300a500865db80a11611007e012808b1c89005e03a8025004e033c04380530146181c7a0401595e62bd43e38afe8027002402b400d972e2d443798b64800f39a473680ab1cd500160398003806e00143858007003e005c0038005000602440158037003e1c2c033805301f64efc3494003803e001c002870b012200dc01080030cb62004006802c8007008400f8007000a1c24381870b012200dc02c800d00ce00e49df8763000602141cd8015017e00c4009817d09d63c4439383b7149500e6005804b24f600b602d81750025008600f8007000a1c2c01b8016803f007c045801f000e00143858091004200ac86d80a9007a00b41d98a98805b47bc8ff85d3237d00860028709005a4ff4010402d801a007c00380050e16024401b80ef00590086048800d000a007c003870b018202bc86d80a900421a44349933f25e617ec01f402da1b60086022817500c5007e00380050e1607bc04890b30d21005600380050e16004c00380050e161c0c00a80910bfe13ac03f8f06802f0b74349400d800e0014385800c802703440414007812200dc04c8061003a001c86d807524f6002c05381a50342)) (q (ReplayFast.packedGroup 3 0x394c0268e508013000c000800705d201d401286870d0a0034019801900f6010c028800900164362006c6a124de033a004d259004e08ba000c00300120144003800100aa1a14021801a800300340038075004a014c03c8000801b009414e400980120034007809d0029003e03a8009004a0144003898d000200340078775002202e4009856125f201bc21d401580be01aa009c051001200943ba80750032003407d90d910c60f9400380df030e035420f85c300fe389c2998b1705fa1ae2008c0750032107c0128007131a0004006800f01f60f942fe90d901be017c20981a112da06b467f802325f200d417b8096801f) (q (ReplayFast.packedGroup 1 0x417480090006003403d802f01160e7c005823906fa05843c0811c8017033c013800a801b001c00082e900ea0094019400b9cae395463c815b082e) (ReplayFast.packedGroup 0 0xa01d400c8025000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31217 : (runProg 6 (evenMask 217) (s31217,get4 s31217 0) p31217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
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
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h39 h76 h79 h80 h88 h100 h103 h120 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31217 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,Z7221,(R u1 Z5 1)⟩,⟨(R Z984 u84 84),Z4702,Z7789,(R Z984 u84 84)⟩,⟨Z1821,Z5527,Z1821,Z1821⟩,⟨(R u113 Z2558 113),Z6572,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z163,Z3874,Z7355,Z163⟩,⟨(R Z1196 u88 88),(R Z4909 u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2031 39),Z5966,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2867 120),Z6755,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4114 u76 76),Z7547,(R u16 Z367 16)⟩,⟨Z1400,(R (R Z5066 u15 15) u79 79),Z1400,Z1400⟩,⟨Z2232,Z6142,Z2232,Z2232⟩,⟨(R u124 Z3087 124),Z6845,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 Z572 16),Z4336,(R (R Z7666 u88 88) u128 128),(R u16 Z572 16)⟩,⟨(R u93 Z1530 93),(R (R Z5245 u15 15) u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2365 109),Z6412,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3373,(R Z7008 u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,Z7254,(R u65 Z30 65)⟩,⟨(R u20 Z1002 20),(R Z4749 u76 76),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1837,Z5618,Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z6610,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z262,(R Z3974 u76 76),Z7378,Z262⟩,⟨(R u93 Z1281 93),(R (R (R Z4931 u15 15) u76 76) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z6002,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),Z6774,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4151 u100 100),(R Z7576 u88 88),(R u65 Z434 65)⟩,⟨Z1419,Z5118,Z1419,Z1419⟩,⟨Z2257,Z6206,Z2257,Z2257⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6861,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4510,Z7697,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1583 93),(R (R Z5267 u15 15) u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u16 Z2454 16),(R Z6450 u88 88),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3456,(R Z7083 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,Z7280,(R u65 Z65 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z4774 u15 15) u79 79) u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1945,Z5718,Z1945,Z1945⟩,⟨(R u113 Z2720 113),Z6684,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z288,(R Z4011 u100 100),(R Z7501 u88 88),Z288⟩,⟨Z1333,(R (R Z4981 u76 76) u100 100),Z1333,Z1333⟩,⟨Z2166,Z6036,Z2166,Z2166⟩,⟨(R u124 Z2985 124),(R Z6806 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z491,(R (R Z4203 u15 15) u79 79),Z7614,Z491⟩,⟨(R u29 Z1479 29),Z5163,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2316 109),Z6256,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,(R Z6889 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z791 16),Z4552,Z7741,(R u16 Z791 16)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z5298 u15 15) u79 79),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2507 113),(R (R Z6490 u88 88) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3536,(R Z7114 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R Z7331 u128 128),(R u65 Z115 65)⟩,⟨(R Z1143 u88 88),Z4838,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1971,(R Z5760 u100 100),Z1971,Z1971⟩,⟨(R u120 Z2775 120),Z6732,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z332,(R Z4070 u76 76),Z7523,Z332⟩,⟨Z1360,(R (R Z5015 u76 76) u100 100),Z1360,Z1360⟩,⟨Z2189,Z6086,Z2189,Z2189⟩,⟨(R u124 Z3029 124),(R Z6823 u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z536,(R (R Z4231 u15 15) u79 79),(R Z7643 u88 88),Z536⟩,⟨(R u93 Z1497 93),(R (R Z5222 u15 15) u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),Z6362,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3290 u56 56) u60 60),Z6966,(R (R Z3290 u56 56) u60 60),(R (R Z3290 u56 56) u60 60)⟩⟩,⟨⟨Z908,Z4615,(R Z7762 u128 128),Z908⟩,⟨(R Z1759 u100 100),Z5457,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2525 49),Z6536,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3593,Z7183,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R Z7235 u88 88),(R u1 Z18 1)⟩,⟨(R u20 Z990 20),Z4730,Z7803,(R u20 Z990 20)⟩,⟨Z1825,Z5552,Z1825,Z1825⟩,⟨(R u49 Z2578 49),Z6578,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3878,Z7362,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1200,(R Z4915 u76 76),Z1200,Z1200⟩,⟨(R u39 Z2037 39),Z5980,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R (R u120 Z2887 120) u128 128),Z6759,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z376,(R Z4120 u76 76),Z7554,Z376⟩,⟨Z1406,(R (R Z5072 u15 15) u79 79),Z1406,Z1406⟩,⟨Z2239,Z6154,Z2239,Z2239⟩,⟨(R u124 Z3094 124),Z6849,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u16 Z576 16),Z4386,(R Z7673 u88 88),(R u16 Z576 16)⟩,⟨(R u93 Z1534 93),(R (R Z5249 u15 15) u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2385 45),Z6420,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3382,Z7016,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3716,Z7261,Z35⟩,⟨(R u20 Z1006 20),Z4754,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1844,Z5645,Z1844,Z1844⟩,⟨(R u113 Z2617 113),Z6630,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z269,Z3980,Z7386,Z269⟩,⟨(R u93 Z1293 93),(R Z4952 u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,Z6010,Z2136,Z2136⟩,⟨Z2965,Z6793,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),Z4163,Z7589,(R u65 Z447 65)⟩,⟨(R u20 Z1427 20),Z5126,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u124 Z2271 124),Z6218,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3173,Z6865,Z3173,Z3173⟩⟩,⟨⟨(R u16 Z682 16),Z4519,(R Z7704 u128 128),(R u16 Z682 16)⟩,⟨(R Z1604 u79 79),(R (R (R Z5272 u15 15) u79 79) u100 100),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2472,(R Z6460 u88 88),Z2472,Z2472⟩,⟨Z3495,Z7087,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,Z7307,(R u65 Z69 65)⟩,⟨Z1107,(R (R Z4779 u15 15) u79 79),Z1107,Z1107⟩,⟨Z1949,Z5724,Z1949,Z1949⟩,⟨(R Z2756 u56 56),Z6715,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z294,Z4024,(R Z7505 u88 88),Z294⟩,⟨Z1345,(R Z4990 u76 76),Z1345,Z1345⟩,⟨Z2176,(R Z6056 u88 88),Z2176,Z2176⟩,⟨Z2989,Z6810,Z2989,Z2989⟩⟩,⟨⟨Z504,(R (R Z4211 u15 15) u79 79),Z7621,Z504⟩,⟨(R u93 Z1485 93),Z5182,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z6268,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3235,Z6896,Z3235,Z3235⟩⟩,⟨⟨(R u16 Z795 16),(R Z4563 u100 100),Z7745,(R u16 Z795 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5306 u15 15) u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),Z6498,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3563,Z7138,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3848,(R Z7339 u88 88),(R u65 Z125 65)⟩,⟨(R Z1147 u88 88),Z4858,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1975,Z5809,Z1975,Z1975⟩,⟨Z2780,Z6738,Z2780,Z2780⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4078 u76 76),Z7531,(R (R Z351 u79 79) u103 103)⟩,⟨Z1374,(R Z5037 u76 76),Z1374,Z1374⟩,⟨Z2199,Z6108,Z2199,Z2199⟩,⟨(R u124 Z3033 124),Z6830,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4246 u15 15) u79 79),(R Z7647 u88 88),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1501 29),(R (R Z5226 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),Z6378,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3320,(R Z6974 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z930 u84 84),Z4651,Z7772,(R Z930 u84 84)⟩,⟨Z1763,(R Z5464 u100 100),Z1763,Z1763⟩,⟨(R u49 Z2530 49),Z6542,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3615,(R Z7187 u128 128),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,Z7240,(R u65 Z22 65)⟩,⟨(R u20 Z994 20),(R Z4736 u76 76),Z7818,(R u20 Z994 20)⟩,⟨Z1829,Z5587,Z1829,Z1829⟩,⟨(R u49 Z2589 49),Z6586,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3882,Z7366,(R u65 Z221 65)⟩,⟨(R u20 Z1206 20),(R (R (R Z4922 u15 15) u76 76) u79 79),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u120 Z2070 120),Z5988,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z6766,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z392,Z4130,(R Z7566 u128 128),Z392⟩,⟨Z1410,(R Z5092 u100 100),Z1410,Z1410⟩,⟨Z2243,Z6178,Z2243,Z2243⟩,⟨(R (R u124 Z3101 124) u128 128),Z6853,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z580,(R Z4430 u100 100),(R Z7680 u88 88),Z580⟩,⟨(R u29 Z1554 29),(R (R Z5256 u15 15) u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),Z6428,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3417,Z7029,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,Z7265,(R u1 Z39 1)⟩,⟨(R u20 Z1010 20),(R Z4758 u100 100),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u109 Z1906 109),(R Z5671 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6648,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z276,Z3991,Z7492,Z276⟩,⟨Z1315,(R Z4961 u76 76),Z1315,Z1315⟩,⟨Z2152,Z6018,Z2152,Z2152⟩,⟨(R u124 Z2973 124),Z6797,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z466,Z4183,Z7594,Z466⟩,⟨(R u124 Z1446 124),Z5143,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2298 45),Z6241,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3182,Z6869,Z3182,Z3182⟩⟩,⟨⟨(R Z718 u80 80),Z4531,Z7725,(R Z718 u80 80)⟩,⟨(R u16 Z1625 16),(R (R Z5279 u15 15) u79 79),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6470 u88 88),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3508,Z7092,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3773,Z7313,(R u1 Z90 1)⟩,⟨Z1117,(R Z4803 u100 100),Z1117,Z1117⟩,⟨Z1957,Z5738,Z1957,Z1957⟩,⟨(R u120 Z2762 120),Z6721,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z298,Z4047,(R Z7509 u88 88),Z298⟩,⟨Z1350,(R Z4997 u76 76),Z1350,Z1350⟩,⟨Z2180,Z6066,Z2180,Z2180⟩,⟨Z2999,Z6814,Z2999,Z2999⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4216 u15 15) u79 79) u100 100),(R Z7633 u88 88),(R Z509 u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z5211 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),Z6278,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3260 u128 128),Z6946,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4583 u100 100),Z7749,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5426,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),Z6510,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3569,Z7174,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,Z7344,(R u65 Z129 65)⟩,⟨Z1158,Z4874,Z1158,Z1158⟩,⟨(R u39 Z1984 39),Z5846,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u39 Z2807 39),Z6743,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z356,(R Z4086 u76 76),Z7539,Z356⟩,⟨Z1383,(R Z5049 u76 76),Z1383,Z1383⟩,⟨Z2212,(R Z6122 u88 88),Z2212,Z2212⟩,⟨Z3041,Z6834,Z3041,Z3041⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z4252 u15 15) u79 79),(R Z7653 u88 88),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1506 29),(R (R Z5233 u15 15) u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),Z6394,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3328,Z6986,Z3328,Z3328⟩⟩,⟨⟨Z934,Z4656,Z7776,Z934⟩,⟨Z1811,Z5479,Z1811,Z1811⟩,⟨(R u113 Z2550 113),Z6550,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3633,Z7207,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,Z7248,(R u65 Z26 65)⟩,⟨(R u20 Z998 20),(R Z4740 u76 76),Z7835,(R u20 Z998 20)⟩,⟨Z1833,Z5603,Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z6596,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,Z3886,Z7370,Z244⟩,⟨(R u20 Z1213 20),(R (R (R Z4926 u15 15) u76 76) u79 79),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u45 Z2084 45),Z5996,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2907 49),Z6770,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4139,(R Z7570 u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1414,Z5100,Z1414,Z1414⟩,⟨Z2249,Z6194,Z2249,Z2249⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6857,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z584 16),Z4470,Z7689,(R u16 Z584 16)⟩,⟨(R u29 Z1566 29),(R (R Z5261 u15 15) u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,Z6438,Z2435,Z2435⟩,⟨Z3433,(R Z7056 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,Z7270,(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),(R (R Z4770 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1936,Z5701,Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z6662,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z284,Z4006,Z7496,Z284⟩,⟨Z1327,(R Z4974 u76 76),Z1327,Z1327⟩,⟨Z2159,(R Z6026 u128 128),Z2159,Z2159⟩,⟨Z2979,Z6801,Z2979,Z2979⟩⟩,⟨⟨Z478,(R (R Z4195 u15 15) u79 79),Z7606,Z478⟩,⟨(R u29 Z1473 29),(R Z5150 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2312 45),(R Z6248 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3206 u128 128),Z6874,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z722,Z4547,Z7736,Z722⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5292 u15 15) u79 79),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2491 49),(R Z6480 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3530,Z7101,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3810,Z7323,(R u1 Z101 1)⟩,⟨Z1131,Z4819,Z1131,Z1131⟩,⟨Z1966,Z5746,Z1966,Z1966⟩,⟨(R u120 Z2771 120),Z6726,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u39 Z316 39),(R (R (R Z4054 u15 15) u76 76) u79 79),Z7514,(R u39 Z316 39)⟩,⟨Z1356,(R Z5007 u76 76),Z1356,Z1356⟩,⟨Z2185,Z6076,Z2185,Z2185⟩,⟨(R Z3021 u60 60),(R Z6819 u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z522,(R (R Z4226 u15 15) u79 79),(R Z7637 u88 88),Z522⟩,⟨(R u93 Z1493 93),(R (R Z5216 u15 15) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,(R Z6353 u88 88),Z2329,Z2329⟩,⟨Z3268,Z6953,Z3268,Z3268⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4595,Z7754,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,Z5438,Z1735,Z1735⟩,⟨(R u113 Z2519 113),Z6520,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3575,Z7179,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3861,Z7349,(R u20 Z158 20)⟩,⟨Z1187,(R (R (R Z4904 u15 15) u76 76) u79 79),Z1187,Z1187⟩,⟨(R u39 Z1998 39),Z5956,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2820 120),Z6751,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4098 u76 76),Z7543,(R u16 Z362 16)⟩,⟨Z1391,(R (R Z5061 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2223,Z6130,Z2223,Z2223⟩,⟨(R u124 Z3080 124),Z6840,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z568,Z4326,(R Z7657 u88 88),Z568⟩,⟨(R u29 Z1510 29),(R (R Z5238 u15 15) u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2361 109),(R Z6404 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3351,Z7002,Z3351,Z3351⟩⟩,⟨⟨Z979,Z4675,Z7782,Z979⟩,⟨(R Z1815 u100 100),Z5501,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2554 113),Z6564,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3642,(R Z7214 u128 128),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,Z7224,(R u1 Z8 1)⟩,⟨(R Z985 u84 84),Z4706,Z7797,(R Z985 u84 84)⟩,⟨Z1822,Z5531,Z1822,Z1822⟩,⟨Z2574,Z6573,Z2574,Z2574⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3875,Z7356,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1197 u88 88),(R Z4910 u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2032 39),Z5968,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2869 120),Z6756,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z369,(R Z4115 u76 76),Z7550,Z369⟩,⟨Z1401,(R (R Z5067 u15 15) u79 79),Z1401,Z1401⟩,⟨Z2236,Z6146,Z2236,Z2236⟩,⟨(R u124 Z3088 124),Z6846,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z573,Z4350,(R Z7667 u88 88),Z573⟩,⟨(R u93 Z1531 93),(R (R Z5246 u15 15) u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,Z6414,Z2382,Z2382⟩,⟨Z3375,Z7012,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,Z7255,(R u65 Z31 65)⟩,⟨(R u20 Z1003 20),(R Z4750 u76 76),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1838,Z5632,Z1838,Z1838⟩,⟨(R u113 Z2614 113),Z6614,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z263,(R Z3976 u76 76),Z7380,Z263⟩,⟨(R u93 Z1286 93),(R (R (R Z4932 u15 15) u76 76) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z6004,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2939 113),Z6775,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4152 u100 100),(R (R Z7577 u88 88) u128 128),(R u65 Z440 65)⟩,⟨(R u20 Z1421 20),Z5121,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2260,Z6210,Z2260,Z2260⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6862 u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4514 u100 100),Z7698,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),(R (R (R Z5268 u15 15) u79 79) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u16 Z2455 16),(R Z6454 u88 88),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3458,Z7084,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,Z7281,(R u65 Z66 65)⟩,⟨Z1091,(R (R Z4775 u15 15) u79 79),Z1091,Z1091⟩,⟨Z1946,Z5719,Z1946,Z1946⟩,⟨Z2731,Z6690,Z2731,Z2731⟩⟩,⟨⟨Z289,Z4015,(R Z7502 u88 88),Z289⟩,⟨Z1335,(R Z4985 u76 76),Z1335,Z1335⟩,⟨Z2170,Z6046,Z2170,Z2170⟩,⟨(R u124 Z2986 124),Z6807,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z492,(R (R Z4206 u15 15) u79 79),(R Z7617 u128 128),Z492⟩,⟨(R u29 Z1480 29),Z5172,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2317 109),Z6258,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3216,Z6891,Z3216,Z3216⟩⟩,⟨⟨(R u16 Z792 16),(R Z4553 u100 100),Z7742,(R u16 Z792 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5301 u15 15) u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z6492 u88 88) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3540,(R (R Z7117 u88 88) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R Z7332 u88 88),(R u65 Z116 65)⟩,⟨(R Z1144 u88 88),Z4840,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1972,(R Z5774 u100 100),Z1972,Z1972⟩,⟨(R u120 Z2776 120),Z6734,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z347 u79 79),(R Z4071 u76 76),Z7524,(R Z347 u79 79)⟩,⟨Z1368,(R Z5022 u76 76),Z1368,Z1368⟩,⟨Z2191,Z6090,Z2191,Z2191⟩,⟨(R u124 Z3030 124),(R Z6826 u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z537 u15 15),(R (R Z4234 u15 15) u79 79),(R Z7644 u88 88),(R Z537 u15 15)⟩,⟨(R u93 Z1498 93),(R (R Z5223 u15 15) u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),Z6366,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,(R Z6971 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z926,Z4616,Z7769,Z926⟩,⟨(R Z1760 u100 100),Z5458,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2527 49),Z6538,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3594,Z7184,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R (R Z7237 u88 88) u128 128),(R u65 Z19 65)⟩,⟨(R u20 Z991 20),Z4732,Z7806,(R u20 Z991 20)⟩,⟨Z1826,Z5567,Z1826,Z1826⟩,⟨(R u49 Z2579 49),Z6580,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3879,Z7363,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u20 Z1202 20),(R Z4916 u76 76),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2041,(R Z5982 u88 88),Z2041,Z2041⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6760,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z380,(R (R Z4122 u15 15) u79 79),Z7555,Z380⟩,⟨Z1407,Z5089,Z1407,Z1407⟩,⟨Z2240,Z6156,Z2240,Z2240⟩,⟨(R u124 Z3098 124),Z6850,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u16 Z577 16),Z4388,(R Z7674 u88 88),(R u16 Z577 16)⟩,⟨(R u93 Z1535 93),(R (R Z5251 u15 15) u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6422,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3385,Z7022,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,Z7262,(R u1 Z36 1)⟩,⟨(R u20 Z1007 20),Z4755,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5646,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2628,Z6632,Z2628,Z2628⟩⟩,⟨⟨Z270,(R (R Z3982 u15 15) u79 79),Z7390,Z270⟩,⟨(R u93 Z1299 93),(R Z4955 u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2144,Z6012,Z2144,Z2144⟩,⟨(R Z2967 u60 60),(R Z6794 u88 88),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z455,Z4164,Z7590,Z455⟩,⟨(R u20 Z1430 20),Z5129,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u124 Z2274 124),Z6222,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3179,Z6866,Z3179,Z3179⟩⟩,⟨⟨Z696,Z4526,Z7706,Z696⟩,⟨Z1606,(R (R (R Z5275 u15 15) u79 79) u100 100),Z1606,Z1606⟩,⟨(R Z2482 u128 128),(R Z6462 u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3496,Z7088,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R Z7308 u88 88),(R u65 Z70 65)⟩,⟨Z1108,(R (R Z4782 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1950,Z5732,Z1950,Z1950⟩,⟨(R Z2757 u56 56),Z6717,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z295,Z4028,(R Z7506 u88 88),Z295⟩,⟨Z1347,(R Z4991 u76 76),Z1347,Z1347⟩,⟨Z2177,Z6058,Z2177,Z2177⟩,⟨Z2990,Z6811,Z2990,Z2990⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4212 u15 15) u79 79),(R Z7622 u128 128),(R Z506 u76 76)⟩,⟨(R u93 Z1486 93),(R (R Z5208 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z6270,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3237,Z6901,Z3237,Z3237⟩⟩,⟨⟨(R u16 Z796 16),(R Z4567 u100 100),Z7746,(R u16 Z796 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5312 u15 15) u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),Z6500,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3564,Z7154,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3850,(R Z7341 u88 88),(R u65 Z126 65)⟩,⟨Z1151,(R Z4859 u100 100),Z1151,Z1151⟩,⟨Z1976,Z5810,Z1976,Z1976⟩,⟨Z2785,Z6739,Z2785,Z2785⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4079 u76 76),Z7532,(R (R Z352 u79 79) u103 103)⟩,⟨Z1380,(R Z5042 u76 76),Z1380,Z1380⟩,⟨Z2209,Z6114,Z2209,Z2209⟩,⟨(R u124 Z3034 124),Z6831,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4247 u15 15) u79 79),(R Z7648 u88 88),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1502 29),(R (R Z5228 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2338 45),Z6380,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3323,(R Z6975 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R Z931 u84 84),Z4652,Z7773,(R Z931 u84 84)⟩,⟨Z1765,(R Z5467 u100 100),Z1765,Z1765⟩,⟨(R u49 Z2531 49),Z6544,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3617,Z7202,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3679,Z7241,(R u65 Z23 65)⟩,⟨(R u20 Z995 20),(R Z4737 u76 76),Z7821,(R u20 Z995 20)⟩,⟨Z1830,Z5589,Z1830,Z1830⟩,⟨(R u49 Z2590 49),Z6588,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3883,Z7367,(R u65 Z226 65)⟩,⟨(R u20 Z1207 20),(R (R (R Z4923 u15 15) u76 76) u79 79),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2071,Z5990,Z2071,Z2071⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z6767 u88 88),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4132,(R Z7567 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1411,Z5093,Z1411,Z1411⟩,⟨Z2244,Z6182,Z2244,Z2244⟩,⟨(R (R u124 Z3103 124) u128 128),Z6854,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z581,Z4442,(R (R Z7684 u88 88) u128 128),Z581⟩,⟨(R u29 Z1555 29),(R (R Z5257 u15 15) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2411 109),Z6430,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3422,Z7039,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,Z7266,(R u1 Z41 1)⟩,⟨(R u20 Z1014 20),Z4761,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R Z1920 u103 103),Z5674,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2681,Z6654,Z2681,Z2681⟩⟩,⟨⟨Z277,Z3992,Z7493,Z277⟩,⟨Z1317,(R Z4964 u76 76),Z1317,Z1317⟩,⟨Z2156,Z6020,Z2156,Z2156⟩,⟨(R u124 Z2975 124),Z6798,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z471,Z4184,Z7598,Z471⟩,⟨(R u124 Z1452 124),Z5146,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2299 45),Z6242,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3183,Z6871,Z3183,Z3183⟩⟩,⟨⟨(R Z719 u80 80),Z4532,Z7733,(R Z719 u80 80)⟩,⟨(R u16 Z1626 16),(R (R Z5280 u15 15) u79 79),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6472 u88 88),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3512,Z7093,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,Z7318,(R u1 Z91 1)⟩,⟨Z1119,Z4804,Z1119,Z1119⟩,⟨Z1960,Z5741,Z1960,Z1960⟩,⟨(R u120 Z2763 120),Z6722,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z299,Z4048,(R Z7510 u88 88),Z299⟩,⟨Z1353,(R Z5003 u76 76),Z1353,Z1353⟩,⟨Z2182,Z6068,Z2182,Z2182⟩,⟨Z3011,Z6815,Z3011,Z3011⟩⟩,⟨⟨Z510,(R (R Z4218 u15 15) u79 79),(R Z7634 u88 88),Z510⟩,⟨(R u93 Z1490 93),(R (R (R Z5212 u15 15) u79 79) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z6280,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3261 u128 128),(R Z6947 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4584 u100 100),Z7751,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,Z5432,Z1712,Z1712⟩,⟨(R u113 Z2516 113),Z6512,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3570,(R Z7176 u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3855,Z7345,(R u65 Z130 65)⟩,⟨Z1167,Z4875,Z1167,Z1167⟩,⟨(R u39 Z1987 39),Z5856,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2815 120),Z6746,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4087 u76 76),Z7540,(R u16 Z358 16)⟩,⟨Z1384,(R (R Z5058 u15 15) u79 79),Z1384,Z1384⟩,⟨Z2217,(R Z6124 u88 88),Z2217,Z2217⟩,⟨Z3043,Z6835,Z3043,Z3043⟩⟩,⟨⟨(R Z564 u79 79),Z4314,(R Z7654 u88 88),(R Z564 u79 79)⟩,⟨(R u29 Z1507 29),(R (R Z5234 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),(R Z6398 u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3335,Z6992,Z3335,Z3335⟩⟩,⟨⟨Z936,Z4667,Z7777,Z936⟩,⟨(R (R Z1812 u100 100) u103 103),Z5480,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2551 113),Z6552,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3635,Z7208,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,Z7249,(R u65 Z27 65)⟩,⟨(R u20 Z999 20),(R Z4742 u76 76),Z7844,(R u20 Z999 20)⟩,⟨Z1834,Z5607,Z1834,Z1834⟩,⟨(R u113 Z2604 113),(R Z6600 u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z3887,Z7371,Z247⟩,⟨Z1215,(R (R (R (R Z4927 u15 15) u76 76) u79 79) u100 100),Z1215,Z1215⟩,⟨(R u109 Z2110 109),Z5998,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2921 113),Z6771,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4146,(R Z7571 u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u20 Z1415 20),Z5101,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2251,Z6198,Z2251,Z2251⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6858,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z585,Z4487,Z7691,Z585⟩,⟨(R u29 Z1568 29),(R (R Z5262 u15 15) u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u16 Z2444 16),Z6442,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3452,Z7057,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,Z7272,(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),(R (R Z4771 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1937,(R Z5711 u100 100),Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z6674,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z285,Z4007,Z7497,Z285⟩,⟨Z1328,(R Z4977 u76 76),Z1328,Z1328⟩,⟨Z2160,(R Z6028 u128 128),Z2160,Z2160⟩,⟨Z2982,Z6803,Z2982,Z2982⟩⟩,⟨⟨Z482,(R (R Z4196 u15 15) u79 79),Z7610,Z482⟩,⟨(R u29 Z1475 29),(R Z5152 u100 100),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2313 109),Z6250,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3207 u128 128),Z6875,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u16 Z788 16),Z4548,Z7738,(R u16 Z788 16)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5293 u15 15) u79 79),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2492 49),(R Z6482 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3531,(R Z7106 u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3811,Z7324,(R u1 Z102 1)⟩,⟨Z1138,Z4831,Z1138,Z1138⟩,⟨Z1968,Z5752,Z1968,Z1968⟩,⟨(R u120 Z2772 120),Z6728,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u39 Z319 39),(R (R (R Z4055 u15 15) u76 76) u79 79),Z7515,(R u39 Z319 39)⟩,⟨Z1357,(R Z5010 u76 76),Z1357,Z1357⟩,⟨Z2186,Z6078,Z2186,Z2186⟩,⟨(R Z3023 u60 60),(R Z6820 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z4227 u15 15) u79 79),(R Z7640 u88 88),(R Z533 u15 15)⟩,⟨(R u93 Z1494 93),(R (R Z5217 u15 15) u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),(R Z6354 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3274,(R Z6959 u88 88),Z3274,Z3274⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4598,Z7757,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,Z5441,Z1736,Z1736⟩,⟨(R u113 Z2521 113),Z6526,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3578,Z7180,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z159,Z3866,Z7351,Z159⟩,⟨Z1192,(R Z4906 u76 76),Z1192,Z1192⟩,⟨(R u39 Z1999 39),Z5958,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2822 120),(R Z6752 u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4099 u76 76),Z7544,(R u16 Z364 16)⟩,⟨Z1394,(R (R Z5062 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2224,Z6134,Z2224,Z2224⟩,⟨(R u124 Z3081 124),Z6841,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z569,(R Z4332 u100 100),(R (R Z7659 u88 88) u128 128),Z569⟩,⟨(R u93 Z1527 93),(R (R Z5240 u15 15) u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),Z6406,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3352,Z7003,Z3352,Z3352⟩⟩,⟨⟨Z980,Z4676,Z7784,Z980⟩,⟨(R Z1817 u103 103),Z5502,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2555 113),(R Z6565 u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3644,(R Z7215 u88 88),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3653,Z7225,(R u1 Z9 1)⟩,⟨(R Z986 u84 84),Z4707,Z7798,(R Z986 u84 84)⟩,⟨Z1823,Z5537,Z1823,Z1823⟩,⟨Z2575,Z6574,Z2575,Z2575⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3876,Z7357,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1198 u88 88),(R (R Z4911 u76 76) u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2034 39),Z5974,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2872 120),Z6757,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u16 Z370 16),(R Z4116 u76 76),(R Z7551 u128 128),(R u16 Z370 16)⟩,⟨Z1403,(R (R Z5068 u15 15) u79 79),Z1403,Z1403⟩,⟨Z2237,Z6148,Z2237,Z2237⟩,⟨(R u124 Z3092 124),(R Z6847 u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z574,Z4364,(R Z7669 u88 88),Z574⟩,⟨(R u93 Z1532 93),(R (R Z5247 u15 15) u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),Z6416,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3376,Z7014,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,Z7257,(R u65 Z32 65)⟩,⟨(R u20 Z1004 20),(R (R Z4751 u15 15) u79 79),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1840,Z5633,Z1840,Z1840⟩,⟨(R u113 Z2615 113),Z6618,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z267,Z3978,Z7381,Z267⟩,⟨(R u93 Z1287 93),(R (R (R Z4935 u15 15) u76 76) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z6006,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,Z6777,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z441 65),Z4155,Z7582,(R u65 Z441 65)⟩,⟨(R u20 Z1424 20),Z5122,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2267 u60 60),Z6212,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3158,Z6863,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4515 u100 100),Z7699,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1592 93),(R (R (R Z5270 u15 15) u79 79) u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2456,(R Z6456 u88 88),Z2456,Z2456⟩,⟨Z3472,Z7085,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,Z7285,(R u65 Z67 65)⟩,⟨Z1095,(R (R Z4777 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1947,Z5720,Z1947,Z1947⟩,⟨Z2734,Z6713,Z2734,Z2734⟩⟩,⟨⟨Z290,Z4016,(R Z7503 u88 88),Z290⟩,⟨Z1341,(R Z4986 u76 76),Z1341,Z1341⟩,⟨Z2171,Z6050,Z2171,Z2171⟩,⟨(R u124 Z2987 124),Z6808,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z502,(R (R Z4207 u15 15) u79 79),Z7618,Z502⟩,⟨(R u29 Z1483 29),Z5173,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),Z6260,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3232,Z6892,Z3232,Z3232⟩⟩,⟨⟨(R u16 Z793 16),(R Z4556 u100 100),Z7743,(R u16 Z793 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5302 u15 15) u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),Z6494,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3542,Z7128,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,(R Z7333 u88 88),(R u65 Z117 65)⟩,⟨(R Z1145 u88 88),(R Z4849 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1973,(R Z5781 u100 100),Z1973,Z1973⟩,⟨Z2777,Z6735,Z2777,Z2777⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4074 u76 76),Z7525,(R (R Z348 u79 79) u103 103)⟩,⟨Z1369,(R Z5027 u76 76),Z1369,Z1369⟩,⟨Z2197,Z6102,Z2197,Z2197⟩,⟨(R u124 Z3031 124),(R (R Z6828 u88 88) u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z554,(R (R Z4235 u15 15) u79 79),(R Z7645 u88 88),Z554⟩,⟨(R u93 Z1499 93),(R (R Z5224 u15 15) u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),Z6368,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3318,(R Z6972 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z927,Z4618,Z7770,Z927⟩,⟨(R Z1761 u100 100),Z5459,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2528 49),Z6540,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3613,Z7185,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3674,Z7238,(R u65 Z20 65)⟩,⟨(R u20 Z992 20),(R Z4733 u76 76),(R Z7807 u128 128),(R u20 Z992 20)⟩,⟨Z1827,Z5572,Z1827,Z1827⟩,⟨(R u49 Z2586 49),Z6582,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3880,Z7364,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1203,(R Z4919 u76 76),Z1203,Z1203⟩,⟨Z2043,(R Z5984 u88 88),Z2043,Z2043⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6761,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z383,(R (R Z4123 u15 15) u79 79),(R Z7556 u128 128),Z383⟩,⟨Z1408,Z5090,Z1408,Z1408⟩,⟨Z2241,Z6164,Z2241,Z2241⟩,⟨(R (R u124 Z3099 124) u128 128),Z6851,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u16 Z578 16),Z4396,(R Z7676 u88 88),(R u16 Z578 16)⟩,⟨(R u93 Z1536 93),(R (R Z5252 u15 15) u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2394 45),Z6424,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3397,Z7024,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3721,Z7263,(R u1 Z37 1)⟩,⟨(R u20 Z1008 20),Z4756,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u45 Z1879 45),Z5654,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6634,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z273,(R (R Z3983 u15 15) u79 79),(R Z7489 u88 88),Z273⟩,⟨Z1304,(R Z4957 u76 76),Z1304,Z1304⟩,⟨Z2150,Z6014,Z2150,Z2150⟩,⟨(R Z2968 u60 60),Z6795,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z459,Z4170,Z7591,Z459⟩,⟨Z1440,Z5141,Z1440,Z1440⟩,⟨(R u124 Z2280 124),Z6238,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3180,Z6867,Z3180,Z3180⟩⟩,⟨⟨Z714,Z4527,Z7716,Z714⟩,⟨(R u16 Z1623 16),(R (R (R Z5276 u15 15) u79 79) u100 100),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2483 u80 80),(R Z6464 u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3503,Z7089,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,Z7311,(R u65 Z71 65)⟩,⟨Z1111,(R (R Z4783 u15 15) u79 79),Z1111,Z1111⟩,⟨Z1951,Z5733,Z1951,Z1951⟩,⟨(R Z2758 u56 56),Z6718,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z296,Z4043,(R Z7507 u88 88),Z296⟩,⟨Z1348,(R (R Z4992 u76 76) u100 100),Z1348,Z1348⟩,⟨Z2178,Z6062,Z2178,Z2178⟩,⟨Z2991,Z6812,Z2991,Z2991⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4214 u15 15) u79 79) u100 100),Z7625,(R Z507 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z5209 u15 15) u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z6272,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3258 u128 128),Z6910,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4570 u100 100),(R Z7747 u128 128),(R u16 Z797 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5420,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),Z6502,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3566,Z7165,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3852,(R (R Z7342 u88 88) u128 128),(R u65 Z127 65)⟩,⟨Z1154,(R Z4866 u100 100),Z1154,Z1154⟩,⟨(R u39 Z1982 39),Z5838,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2787,Z6741,Z2787,Z2787⟩⟩,⟨⟨Z353,(R Z4080 u76 76),Z7533,Z353⟩,⟨Z1381,(R Z5045 u76 76),Z1381,Z1381⟩,⟨Z2210,Z6118,Z2210,Z2210⟩,⟨(R u124 Z3035 124),Z6832,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z4248 u15 15) u79 79),(R (R Z7651 u88 88) u128 128),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1504 29),(R (R Z5229 u15 15) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2339 45),Z6382,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3325,(R Z6976 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z932 u84 84),Z4654,Z7774,(R Z932 u84 84)⟩,⟨(R u39 Z1770 39),Z5474,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2532 49),Z6546,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3619,(R Z7203 u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,Z7242,(R u65 Z24 65)⟩,⟨(R u20 Z996 20),(R Z4738 u76 76),(R Z7822 u128 128),(R u20 Z996 20)⟩,⟨Z1831,Z5601,Z1831,Z1831⟩,⟨(R u49 Z2591 49),Z6590,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,Z7368,(R u65 Z227 65)⟩,⟨Z1209,(R (R (R Z4924 u15 15) u76 76) u79 79),Z1209,Z1209⟩,⟨(R u120 Z2072 120),Z5992,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2893,Z6768,Z2893,Z2893⟩⟩,⟨⟨(R Z402 u88 88),Z4134,(R Z7568 u88 88),(R Z402 u88 88)⟩,⟨Z1412,Z5095,Z1412,Z1412⟩,⟨Z2246,(R Z6186 u88 88),Z2246,Z2246⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z6855 u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u16 Z582 16),Z4450,(R (R Z7687 u88 88) u128 128),(R u16 Z582 16)⟩,⟨(R u29 Z1557 29),(R (R (R Z5258 u15 15) u79 79) u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),Z6434,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3427,Z7054,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3732,Z7268,(R u1 Z42 1)⟩,⟨Z1042,Z4767,Z1042,Z1042⟩,⟨Z1924,Z5687,Z1924,Z1924⟩,⟨(R u49 Z2682 49),Z6656,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z281,Z3995,Z7494,Z281⟩,⟨Z1322,(R Z4965 u76 76),Z1322,Z1322⟩,⟨Z2157,Z6022,Z2157,Z2157⟩,⟨(R u124 Z2976 124),Z6799,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z472,Z4186,Z7599,Z472⟩,⟨(R (R Z1460 u76 76) u84 84),Z5147,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2306 45),(R Z6245 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3202,Z6872,Z3202,Z3202⟩⟩,⟨⟨(R Z720 u80 80),Z4534,Z7734,(R Z720 u80 80)⟩,⟨Z1628,(R (R Z5283 u15 15) u79 79),Z1628,Z1628⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6474 u88 88),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3527,(R Z7095 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R Z7320 u88 88),(R u1 Z92 1)⟩,⟨Z1120,Z4811,Z1120,Z1120⟩,⟨Z1962,Z5742,Z1962,Z1962⟩,⟨(R u120 Z2764 120),Z6724,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z300,(R Z4050 u76 76),(R (R Z7511 u88 88) u128 128),Z300⟩,⟨Z1354,(R Z5005 u76 76),Z1354,Z1354⟩,⟨Z2183,Z6070,Z2183,Z2183⟩,⟨Z3018,(R Z6817 u128 128),Z3018,Z3018⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4219 u15 15) u79 79),(R Z7635 u88 88),(R Z511 u76 76)⟩,⟨(R u93 Z1491 93),(R (R Z5213 u15 15) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z6350,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3263,Z6949,Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4587 u100 100),Z7752,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,Z5434,Z1723,Z1723⟩,⟨(R u113 Z2517 113),Z6514,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3572,Z7177,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3856,Z7346,Z139⟩,⟨Z1170,Z4887,Z1170,Z1170⟩,⟨(R u39 Z1989 39),Z5862,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2817 120),Z6748,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z359,(R Z4094 u76 76),Z7541,Z359⟩,⟨Z1385,(R (R Z5059 u15 15) u79 79),Z1385,Z1385⟩,⟨Z2219,Z6126,Z2219,Z2219⟩,⟨Z3044,(R Z6838 u128 128),Z3044,Z3044⟩⟩,⟨⟨(R u16 Z566 16),Z4316,(R Z7655 u88 88),(R u16 Z566 16)⟩,⟨(R u29 Z1508 29),(R (R Z5236 u15 15) u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),(R Z6401 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3337,Z6994,Z3337,Z3337⟩⟩,⟨⟨(R u20 Z941 20),Z4668,Z7780,(R u20 Z941 20)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5489,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2552 113),Z6554,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3639,Z7209,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,Z7250,(R u65 Z28 65)⟩,⟨(R u20 Z1000 20),(R Z4744 u76 76),(R Z7848 u128 128),(R u20 Z1000 20)⟩,⟨Z1835,(R Z5608 u100 100),Z1835,Z1835⟩,⟨(R u113 Z2605 113),Z6606,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z255,Z3888,Z7375,Z255⟩,⟨(R u20 Z1218 20),(R (R (R Z4928 u15 15) u76 76) u79 79),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z2115 109),Z6000,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2927 113),Z6772,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z406,Z4147,(R Z7572 u88 88),Z406⟩,⟨Z1416,Z5116,Z1416,Z1416⟩,⟨Z2253,Z6200,Z2253,Z2253⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6859,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z589,Z4494,Z7695,Z589⟩,⟨(R u93 Z1580 93),(R (R Z5263 u15 15) u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2452,Z6444,Z2452,Z2452⟩,⟨Z3454,Z7064,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3738,Z7276,(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),(R (R Z4772 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,(R Z5712 u100 100),Z1940,Z1940⟩,⟨(R u113 Z2714 113),Z6678,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z286,Z4008,Z7498,Z286⟩,⟨Z1329,(R Z4978 u76 76),Z1329,Z1329⟩,⟨Z2162,Z6030,Z2162,Z2162⟩,⟨(R u124 Z2983 124),Z6804,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z483,(R (R Z4198 u15 15) u79 79),Z7612,Z483⟩,⟨(R u29 Z1477 29),Z5158,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),Z6252,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3208 u128 128),Z6876,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u16 Z789 16),Z4550,Z7739,(R u16 Z789 16)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z5296 u15 15) u79 79),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2505 49),(R Z6486 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3533,(R Z7109 u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3816,Z7325,(R u1 Z103 1)⟩,⟨Z1140,Z4836,Z1140,Z1140⟩,⟨Z1969,(R Z5754 u100 100),Z1969,Z1969⟩,⟨(R u120 Z2773 120),Z6729,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z321 u15 15),(R (R (R Z4056 u15 15) u76 76) u79 79),Z7516,(R Z321 u15 15)⟩,⟨Z1358,(R Z5011 u76 76),Z1358,Z1358⟩,⟨Z2187,Z6080,Z2187,Z2187⟩,⟨(R u124 Z3026 124),(R Z6821 u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z534 u15 15),(R (R Z4228 u15 15) u79 79),(R Z7641 u88 88),(R Z534 u15 15)⟩,⟨(R u93 Z1495 93),(R (R Z5220 u15 15) u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),(R Z6356 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3280,Z6961,Z3280,Z3280⟩⟩,⟨⟨Z883,Z4599,(R Z7758 u128 128),Z883⟩,⟨Z1755,Z5445,Z1755,Z1755⟩,⟨Z2522,(R Z6530 u128 128),Z2522,Z2522⟩,⟨Z3589,Z7181,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3868,Z7353,(R u20 Z160 20)⟩,⟨Z1193,(R Z4907 u76 76),Z1193,Z1193⟩,⟨(R u39 Z2001 39),Z5960,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2831,Z6753,Z2831,Z2831⟩⟩,⟨⟨Z365,(R Z4100 u76 76),(R Z7545 u128 128),Z365⟩,⟨Z1395,(R (R (R Z5063 u15 15) u79 79) u100 100),Z1395,Z1395⟩,⟨Z2229,Z6136,Z2229,Z2229⟩,⟨(R u124 Z3082 124),Z6842,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4333,(R Z7660 u88 88),(R u16 Z570 16)⟩,⟨(R u93 Z1528 93),(R (R Z5241 u15 15) u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),Z6408,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3359,Z7004,Z3359,Z3359⟩⟩,⟨⟨Z982,Z4688,Z7785,Z982⟩,⟨Z1819,Z5516,Z1819,Z1819⟩,⟨(R u113 Z2556 113),(R Z6568 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3645,Z7216,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3656,(R Z7226 u128 128),(R u1 Z12 1)⟩,⟨Z988,Z4729,Z7801,Z988⟩,⟨Z1824,(R Z5550 u100 100),Z1824,Z1824⟩,⟨(R u49 Z2577 49),Z6576,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3877,(R Z7361 u128 128),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1199 u88 88),(R Z4912 u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2035 39),Z5978,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2878 120),Z6758,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z372,(R Z4118 u76 76),Z7552,Z372⟩,⟨Z1404,(R (R Z5071 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2238,Z6150,Z2238,Z2238⟩,⟨(R u124 Z3093 124),Z6848,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z575,(R Z4382 u100 100),(R (R Z7672 u88 88) u128 128),Z575⟩,⟨(R u93 Z1533 93),(R (R (R Z5248 u15 15) u79 79) u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6418,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3378,(R Z7015 u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,Z7259,(R u65 Z34 65)⟩,⟨(R u20 Z1005 20),Z4753,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1842,Z5638,Z1842,Z1842⟩,⟨(R u113 Z2616 113),Z6622,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z268,Z3979,(R Z7382 u128 128),Z268⟩,⟨(R u93 Z1292 93),(R (R (R Z4936 u15 15) u76 76) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2133,Z6008,Z2133,Z2133⟩,⟨Z2946,(R Z6778 u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z446 65),Z4162,Z7588,(R u65 Z446 65)⟩,⟨Z1425,Z5125,Z1425,Z1425⟩,⟨Z2269,Z6214,Z2269,Z2269⟩,⟨Z3169,Z6864,Z3169,Z3169⟩⟩,⟨⟨Z671,Z4518,Z7703,Z671⟩,⟨(R u93 Z1594 93),(R (R (R Z5271 u15 15) u79 79) u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2466,(R Z6458 u88 88),Z2466,Z2466⟩,⟨Z3491,Z7086,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R Z7292 u128 128),(R u65 Z68 65)⟩,⟨Z1096,(R (R Z4778 u15 15) u79 79),Z1096,Z1096⟩,⟨Z1948,Z5723,Z1948,Z1948⟩,⟨Z2754,Z6714,Z2754,Z2754⟩⟩,⟨⟨Z293,Z4022,(R Z7504 u88 88),Z293⟩,⟨Z1344,(R Z4989 u76 76),Z1344,Z1344⟩,⟨Z2175,(R Z6054 u88 88),Z2175,Z2175⟩,⟨(R u124 Z2988 124),Z6809,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z503,(R (R Z4210 u15 15) u79 79),Z7620,Z503⟩,⟨(R u93 Z1484 93),Z5181,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6262,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3234,Z6895,Z3234,Z3234⟩⟩,⟨⟨(R u16 Z794 16),(R Z4562 u100 100),Z7744,(R u16 Z794 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5305 u15 15) u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),Z6496,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3543,Z7130,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3843,(R Z7334 u88 88),(R u65 Z118 65)⟩,⟨Z1146,Z4850,Z1146,Z1146⟩,⟨Z1974,Z5797,Z1974,Z1974⟩,⟨Z2778,(R Z6736 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4075 u76 76),Z7528,(R (R Z350 u79 79) u103 103)⟩,⟨Z1370,(R Z5036 u76 76),Z1370,Z1370⟩,⟨Z2198,Z6106,Z2198,Z2198⟩,⟨(R u124 Z3032 124),Z6829,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z558,(R (R Z4236 u15 15) u79 79),(R Z7646 u88 88),Z558⟩,⟨Z1500,(R (R (R Z5225 u15 15) u79 79) u100 100),Z1500,Z1500⟩,⟨(R u45 Z2336 45),Z6374,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3319,(R Z6973 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z929,Z4619,Z7771,Z929⟩,⟨(R Z1762 u100 100),Z5462,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2529 49),Z6541,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3614,Z7186,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,Z7239,(R u65 Z21 65)⟩,⟨(R u20 Z993 20),(R (R (R Z4734 u15 15) u76 76) u79 79),Z7810,(R u20 Z993 20)⟩,⟨Z1828,Z5580,Z1828,Z1828⟩,⟨(R u49 Z2587 49),Z6584,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3881,Z7365,(R u1 Z195 1)⟩,⟨Z1204,(R Z4920 u76 76),Z1204,Z1204⟩,⟨Z2048,Z5986,Z2048,Z2048⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z6762,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z386,(R (R Z4124 u15 15) u79 79),Z7559,Z386⟩,⟨Z1409,Z5091,Z1409,Z1409⟩,⟨Z2242,Z6170,Z2242,Z2242⟩,⟨(R (R u124 Z3100 124) u128 128),Z6852,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z579,Z4426,(R (R Z7677 u88 88) u128 128),Z579⟩,⟨Z1553,(R (R Z5253 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6426,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3399,(R Z7026 u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R Z7264 u128 128),(R u1 Z38 1)⟩,⟨(R u20 Z1009 20),Z4757,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 Z1905 109),Z5658,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6638,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z275,(R (R Z3984 u15 15) u79 79),Z7490,Z275⟩,⟨Z1307,(R Z4960 u76 76),Z1307,Z1307⟩,⟨Z2151,Z6016,Z2151,Z2151⟩,⟨(R Z2970 u60 60),Z6796,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z462,Z4182,Z7592,Z462⟩,⟨(R u124 Z1443 124),Z5142,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6240,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3181,(R Z6868 u128 128),Z3181,Z3181⟩⟩,⟨⟨Z715,Z4530,(R Z7717 u128 128),Z715⟩,⟨Z1624,(R (R Z5278 u15 15) u79 79),Z1624,Z1624⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6466 u88 88),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3506,Z7091,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3767,Z7312,Z88⟩,⟨Z1114,Z4802,Z1114,Z1114⟩,⟨Z1954,Z5737,Z1954,Z1954⟩,⟨(R Z2760 u56 56),(R Z6719 u88 88),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z297,Z4044,(R Z7508 u88 88),Z297⟩,⟨Z1349,(R Z4996 u76 76),Z1349,Z1349⟩,⟨Z2179,Z6064,Z2179,Z2179⟩,⟨Z2997,Z6813,Z2997,Z2997⟩⟩,⟨⟨(R Z508 u76 76),(R (R (R Z4215 u15 15) u79 79) u100 100),(R Z7629 u128 128),(R Z508 u76 76)⟩,⟨(R u93 Z1488 93),(R (R Z5210 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z6274,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3259 u128 128),Z6918,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u16 (R Z798 u15 15) 16),(R Z4582 u100 100),Z7748,(R u16 (R Z798 u15 15) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5422,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),Z6508,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3568,(R Z7169 u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3853,Z7343,(R u65 Z128 65)⟩,⟨Z1155,Z4869,Z1155,Z1155⟩,⟨(R u39 Z1983 39),Z5845,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u39 Z2801 39),Z6742,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4082 u76 76) u100 100),Z7537,(R u16 Z355 16)⟩,⟨Z1382,(R Z5046 u76 76),Z1382,Z1382⟩,⟨Z2211,Z6120,Z2211,Z2211⟩,⟨Z3038,Z6833,Z3038,Z3038⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4251 u15 15) u79 79),(R Z7652 u88 88),(R Z562 u76 76)⟩,⟨(R u29 Z1505 29),(R (R Z5230 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),Z6386,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3326,Z6984,Z3326,Z3326⟩⟩,⟨⟨(R Z933 u84 84),Z4655,(R Z7775 u128 128),(R Z933 u84 84)⟩,⟨Z1789,Z5475,Z1789,Z1789⟩,⟨(R u113 Z2549 113),Z6548,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3620,Z7204,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,Z7243,(R u65 Z25 65)⟩,⟨(R u20 Z997 20),(R Z4739 u76 76),Z7825,(R u20 Z997 20)⟩,⟨Z1832,Z5602,Z1832,Z1832⟩,⟨(R u113 Z2602 113),Z6592,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R Z7369 u128 128),(R u65 Z232 65)⟩,⟨(R u20 Z1212 20),(R (R (R Z4925 u15 15) u76 76) u79 79),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u120 Z2076 120),Z5994,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u49 Z2895 49),Z6769,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4138,(R Z7569 u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1413,Z5096,Z1413,Z1413⟩,⟨Z2247,Z6190,Z2247,Z2247⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6856,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z583 16),Z4462,Z7688,(R u16 Z583 16)⟩,⟨(R u29 Z1564 29),(R (R Z5259 u15 15) u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6436,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3430,Z7055,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,Z7269,(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),(R (R Z4769 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1928,Z5693,Z1928,Z1928⟩,⟨Z2705,Z6658,Z2705,Z2705⟩⟩,⟨⟨Z282,Z3998,Z7495,Z282⟩,⟨Z1323,(R Z4968 u76 76),Z1323,Z1323⟩,⟨Z2158,Z6024,Z2158,Z2158⟩,⟨Z2978,Z6800,Z2978,Z2978⟩⟩,⟨⟨Z475,(R (R Z4194 u15 15) u79 79),Z7603,Z475⟩,⟨(R u29 Z1471 29),(R Z5148 u100 100),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2308 45),(R Z6246 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3205 u128 128),(R Z6873 u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z721 u80 80),Z4546,Z7735,(R Z721 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5284 u15 15) u79 79),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),(R Z6478 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3528,Z7100,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3808,Z7321,(R u1 Z99 1)⟩,⟨Z1127,Z4815,Z1127,Z1127⟩,⟨Z1963,Z5745,Z1963,Z1963⟩,⟨Z2769,Z6725,Z2769,Z2769⟩⟩,⟨⟨(R u39 Z310 39),(R Z4051 u76 76),Z7513,(R u39 Z310 39)⟩,⟨Z1355,(R Z5006 u76 76),Z1355,Z1355⟩,⟨Z2184,Z6074,Z2184,Z2184⟩,⟨(R Z3020 u60 60),(R Z6818 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z512,(R (R Z4220 u15 15) u79 79),(R Z7636 u88 88),Z512⟩,⟨(R u93 Z1492 93),(R (R Z5215 u15 15) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z6352,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3267,Z6950,Z3267,Z3267⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4588 u100 100),(R Z7753 u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1734,Z5436,Z1734,Z1734⟩,⟨(R u113 Z2518 113),Z6518,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3574,Z7178,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3857,Z7347,Z141⟩,⟨Z1172,Z4903,Z1172,Z1172⟩,⟨(R u39 Z1996 39),Z5954,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2818 120),Z6750,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4095 u76 76),Z7542,(R u16 Z361 16)⟩,⟨Z1388,(R (R Z5060 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2220,Z6128,Z2220,Z2220⟩,⟨Z3051,Z6839,Z3051,Z3051⟩⟩,⟨⟨Z567,Z4318,(R Z7656 u88 88),Z567⟩,⟨(R u29 Z1509 29),(R (R (R Z5237 u15 15) u79 79) u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),(R Z6402 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3339,Z6995,Z3339,Z3339⟩⟩,⟨⟨Z962,Z4671,(R Z7781 u128 128),Z962⟩,⟨(R (R Z1814 u100 100) u103 103),Z5494,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2553 113),Z6558,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3641,Z7212,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,Z7251,(R u65 Z29 65)⟩,⟨(R u20 Z1001 20),(R Z4746 u76 76),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1836,(R Z5610 u100 100),Z1836,Z1836⟩,⟨(R u113 Z2612 113),Z6608,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z261,Z3889,(R Z7376 u128 128),Z261⟩,⟨(R u29 Z1255 29),(R (R (R Z4930 u15 15) u76 76) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),Z6001,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2928 113),Z6773,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4150 u100 100),(R Z7575 u88 88),(R u1 Z408 1)⟩,⟨(R u20 Z1418 20),(R Z5117 u100 100),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2255,Z6202,Z2255,Z2255⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6860,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4506,(R Z7696 u128 128),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1581 93),(R (R Z5266 u15 15) u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u16 Z2453 16),(R Z6446 u128 128),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3455,Z7082,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R Z7277 u128 128),(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),(R (R Z4773 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,(R Z5716 u100 100),Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z6682,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z287,(R Z4010 u100 100),(R Z7500 u128 128),Z287⟩,⟨Z1330,(R Z4980 u76 76),Z1330,Z1330⟩,⟨Z2164,Z6034,Z2164,Z2164⟩,⟨(R u124 Z2984 124),(R Z6805 u128 128),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z485,(R (R Z4202 u15 15) u79 79),Z7613,Z485⟩,⟨(R u29 Z1478 29),Z5160,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2315 109),Z6254,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3209,(R Z6877 u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u16 Z790 16),Z4551,(R Z7740 u128 128),(R u16 Z790 16)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z5297 u15 15) u79 79),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2506 113),(R (R Z6489 u88 88) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3534,(R Z7111 u88 88),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3817,Z7328,(R u1 Z104 1)⟩,⟨(R Z1142 u88 88),Z4837,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1970,(R Z5756 u100 100),Z1970,Z1970⟩,⟨(R u120 Z2774 120),(R Z6730 u128 128),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z329,(R Z4062 u76 76),Z7522,Z329⟩,⟨Z1359,(R (R Z5014 u76 76) u100 100),Z1359,Z1359⟩,⟨Z2188,Z6082,Z2188,Z2188⟩,⟨(R u124 Z3028 124),(R Z6822 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z535 u15 15),(R (R Z4230 u15 15) u79 79),(R (R Z7642 u88 88) u128 128),(R Z535 u15 15)⟩,⟨(R u93 Z1496 93),(R (R Z5221 u15 15) u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z6358,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3289 u56 56) u60 60),Z6962,(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩,⟨⟨(R u20 Z894 20),Z4603,Z7761,(R u20 Z894 20)⟩,⟨Z1756,Z5449,Z1756,Z1756⟩,⟨(R u49 Z2524 49),Z6534,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3591,Z7182,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3873,Z7354,(R u20 Z161 20)⟩,⟨(R Z1195 u88 88),(R Z4908 u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2030,Z5962,Z2030,Z2030⟩,⟨(R Z2839 u103 103),Z6754,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z366,(R Z4102 u76 76),Z7546,Z366⟩,⟨Z1396,(R (R Z5064 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2230,Z6138,Z2230,Z2230⟩,⟨(R u124 Z3086 124),Z6843,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4334,(R Z7661 u88 88),(R u16 Z571 16)⟩,⟨(R u93 Z1529 93),(R (R Z5242 u15 15) u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2364 109),Z6410,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3372,Z7006,Z3372,Z3372⟩⟩,⟨⟨(R Z983 u84 84),Z4692,(R Z7786 u128 128),(R Z983 u84 84)⟩,⟨Z1820,Z5526,Z1820,Z1820⟩,⟨(R u113 Z2557 113),Z6570,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3647,Z7220,Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31217 ok31217)
