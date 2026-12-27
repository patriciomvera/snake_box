import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s39211 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244303) (lf 13959856148) (lf 286725)) (node (lf 130304007577771) (lf 878300894926897196) (lf 130304007577771) (lf 130304007577771)) (node (lf 118210990497927) (lf 116560312827956) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 9932333076) (lf 7449927719) (lf 7449927719))) (node (node (lf 13422895236) (lf 3342663) (lf 8560118009296671146032) (lf 13422895236)) (node (lf 7583834161) (lf 1135017070347386952) (lf 7583834161) (lf 7583834161)) (node (lf 8707854109071898083468) (lf 138553498501216) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057627309) (lf 1130537660042870852) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5704687637) (lf 3309943) (lf 134156257230956) (lf 5704687637)) (node (lf 135802102669479) (lf 13690830864) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 7896026217641687826484) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662515) (lf 6493992579054663139336) (lf 16443662515) (lf 16443662515))) (node (node (lf 125906229502117) (lf 918823944650850332) (lf 125906229502117) (lf 125906229502117)) (node (lf 1126004372394033306) (lf 1135043453861691408) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6510338135) (lf 9372062998708729348180) (lf 6510338135) (lf 6510338135)) (node (lf 9372063017957162926262) (lf 936856484028383244) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1335443) (lf 3440925) (lf 9076626829067826954262) (lf 1335443)) (node (lf 61026184060967) (lf 864786796906020910) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147973) (lf 138550679928886) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258185) (lf 1130500274499485732) (lf 7047258185) (lf 7047258185))) (node (node (lf 42334217805837) (lf 3375445) (lf 127555160834096) (lf 42334217805837)) (node (lf 12148170899) (lf 963886874261880899) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 9150404810258172526636) (lf 5839167571) (lf 5839167571)) (node (lf 62129856700463) (lf 138005085552756) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118209782145171) (lf 3408255) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 810743593928343568) (lf 3825655861) (lf 3825655861)) (node (lf 136354475966664) (lf 864791189248278582) (lf 136354475966664) (lf 136354475966664)) (node (lf 136905641320661) (lf 7231916385199915925512) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1035923583015338118) (lf 11544059948) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8523341879) (lf 138548935098396) (lf 8523341879) (lf 8523341879)) (node (lf 23623114844) (lf 1130500272620437512) (lf 23623114844) (lf 23623114844)) (node (lf 136905641238713) (lf 82472901722126) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 11074183301) (lf 3506479) (lf 9002758795676143108132) (lf 11074183301)) (node (lf 131404458762415) (lf 954870335466537012) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560226109437932765320) (lf 131954818023496) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621465800) (lf 1130533259983028262) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1171471) (lf 3375457) (lf 8781695115361749106744) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 1117015865977405536) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308438262509764628) (lf 8855401020266358947884) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1080995317913796782) (lf 6051162634893771505672) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 153935386148872) (lf 98966985670672) (lf 153935386148872) (lf 153935386148872)) (node (lf 991289) (lf 918834384642424848) (lf 991289) (lf 991289)) (node (lf 1827027) (lf 9372062982216054931510) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618513076) (lf 936856483759947784) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3825508361) (lf 13423370312) (lf 3825508361) (lf 3825508361)) (node (lf 12953575609) (lf 95669054717996) (lf 12953575609) (lf 12953575609)) (node (lf 1892515) (lf 10402988040) (lf 1892515) (lf 1892515)) (node (lf 139104664527069) (lf 8560081961807954444302) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208417415) (lf 3375425) (lf 936845490656772134) (lf 11208417415)) (node (lf 35737416622125) (lf 954868679756505152) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082829) (lf 16643981390) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722466349) (lf 1130537658700693552) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1224988445433233416) (lf 3244397) (lf 127556637229126) (lf 1224988445433233416)) (node (lf 1499191) (lf 1144052852273938499) (lf 1499191) (lf 1499191)) (node (lf 65427317907479) (lf 9371846805035894243374) (lf 65427317907479) (lf 65427317907479)) (node (lf 132507192074449) (lf 9076437670186895654920) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1835164) (lf 139646432993296) (lf 1835164) (lf 1835164)) (node (lf 516139) (lf 1080973869248479248) (lf 516139) (lf 516139)) (node (lf 8389369941) (lf 8855446071655795523656) (lf 8389369941) (lf 8389369941)) (node (lf 136905775538391) (lf 936826797213990924) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 15772000427) (lf 15033983072) (lf 15772000427) (lf 15772000427)) (node (lf 97926681079912863791333380) (lf 105564793733166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 9529679886) (lf 6778560549) (lf 6778560549)) (node (lf 1148555360443547838) (lf 134149948997646) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 134150351650836) (lf 1106053)) (node (lf 97318390243469) (lf 900827139401121836) (lf 97318390243469) (lf 97318390243469)) (node (lf 963880284776317062) (lf 136351522422836) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577798375) (lf 1130494776001740822) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 3457353) (lf 101166881374256) (lf 13624254603)) (node (lf 132503030849709) (lf 963882476215304259) (lf 132503030849709) (lf 132503030849709)) (node (lf 12322848423038629232654) (lf 139654083887216) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104127393965) (lf 16845930564) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136283283) (lf 3539321) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968418967) (lf 15033171984) (lf 135801968418967) (lf 135801968418967)) (node (lf 16711868629) (lf 7822284277342989189172) (lf 16711868629) (lf 16711868629)) (node (lf 9224480056519836713138) (lf 9002749773083725561864) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1026915284114751620) (lf 954852741669879836) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8389140541) (lf 95667980976156) (lf 8389140541) (lf 8389140541)) (node (lf 8523604055) (lf 9298240000213807661152) (lf 8523604055) (lf 8523604055)) (node (lf 66528440393785) (lf 1071971069919608844) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 872488965) (lf 3195173) (lf 1044949472826425366) (lf 872488965)) (node (lf 61026049777679) (lf 1116988373153112110) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638012103) (lf 12885540928) (lf 15638012103) (lf 15638012103)) (node (lf 8121032777) (lf 1130537657895387172) (lf 8121032777) (lf 8121032777))) (node (node (lf 112710479093899) (lf 3490133) (lf 134152230699056) (lf 112710479093899)) (node (lf 16308920467) (lf 1117009263874179139) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 8265006130714777223212) (lf 16309215443) (lf 16309215443)) (node (lf 69826438291535) (lf 1130533264412213352) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117659959222418) (lf 3539327) (lf 117659959222418) (lf 117659959222418)) (node (lf 66524816023607) (lf 918829986595848208) (lf 66524816023607) (lf 66524816023607)) (node (lf 761883) (lf 9150449851752004452406) (lf 761883) (lf 761883)) (node (lf 134706483601589) (lf 8707655911099364409352) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3825524773) (lf 11677491246) (lf 3825524773) (lf 3825524773)) (node (lf 17114341567) (lf 783712102304301084) (lf 17114341567) (lf 17114341567)) (node (lf 827459) (lf 1130511267736879112) (lf 827459) (lf 827459)) (node (lf 1024123) (lf 8560027918612425900046) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4764803079) (lf 3424565) (lf 8560081973902582349860) (lf 4764803079)) (node (lf 131403384971407) (lf 1116999922052169780) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758980235) (lf 13690847308) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 11141341222) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961448974183116652550) (lf 3490145) (lf 134152767569976) (lf 9961448974183116652550)) (node (lf 99517816152213) (lf 1117024659922944112) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 9298276000423524368428) (lf 117112149942421) (lf 117112149942421)) (node (lf 1974385) (lf 7305541231908302716936) (lf 1974385) (lf 1974385))) (node (node (lf 1269899) (lf 109964249595920) (lf 1269899) (lf 1269899)) (node (lf 136902151184565) (lf 1116992771199516688) (lf 136902151184565) (lf 136902151184565)) (node (lf 1728715) (lf 9150548936441364922432) (lf 1728715) (lf 1728715)) (node (lf 9298276040562678857908) (lf 108860778528776) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7046897713) (lf 1335374) (lf 7046897713) (lf 7046897713)) (node (lf 1597507) (lf 109962706092076) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 1130494775330652172) (lf 1990851) (lf 1990851)) (node (lf 1139548161054703836) (lf 8560117990604973473806) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1122313) (lf 3506497) (lf 96768163708966) (lf 1122313)) (node (lf 3288719377) (lf 1135012670153392192) (lf 3288719377) (lf 3288719377)) (node (lf 121510062301381) (lf 123159530176596) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016382146554406048989228) (lf 1130512370469748792) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1543675923) (lf 3285391) (lf 1108013065641574504) (lf 1543675923)) (node (lf 65424767508503) (lf 864776894657298448) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248672278) (lf 1135002771931119662) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 132507057856689) (lf 6789068426640514777096) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 303139) (lf 774704902311346204) (lf 303139) (lf 303139)) (node (lf 417819) (lf 1135019264605519888) (lf 417819) (lf 417819)) (node (lf 8389369885) (lf 9298113888429124780108) (lf 8389369885) (lf 8389369885)) (node (lf 140204444672183) (lf 81373255860236) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1417261) (lf 16107724912) (lf 1417261) (lf 1417261)) (node (lf 112713432342661) (lf 116559910174766) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 698140415546802196) (lf 15638241445) (lf 15638241445)) (node (lf 3187075) (lf 6789194534027151147028) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 91269531746326) (lf 1597573)) (node (lf 792728653582860428) (lf 954870334929666092) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1646665) (lf 109963377180726) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 1130537656955863062) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 3391821) (lf 936857585955946544) (lf 7453250302387237781643)) (node (lf 131953275027628) (lf 1135019264605519939) (lf 131953275027628) (lf 131953275027628)) (node (lf 132505178579145) (lf 7084333445201925619756) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007368015970476) (lf 1130531063107223622) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 810733704834072708) (lf 3391869) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 17046683664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101239497) (lf 8265042163909842763828) (lf 15101239497) (lf 15101239497)) (node (lf 68727597867093) (lf 6789149491433807593480) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3691372583) (lf 1080949679992627228) (lf 3691372583) (lf 3691372583)) (node (lf 4094009373) (lf 109961632350236) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 1130481580922486792) (lf 17114587351) (lf 17114587351)) (node (lf 1693419988264484920) (lf 135249326424076) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 4630814725) (lf 3457321) (lf 127553416003606) (lf 4630814725)) (node (lf 91277957943850287122169870) (lf 819754099167117364) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035269) (lf 136352327729216) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803301) (lf 1130500274633703462) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112711552835717) (lf 3473751) (lf 936857586492817464) (lf 112711552835717)) (node (lf 64324987412501) (lf 1144030862041055299) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 9371810775139363586092) (lf 1744981) (lf 1744981)) (node (lf 132507192090799) (lf 15838961772) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3825393685) (lf 107212852920336) (lf 3825393685) (lf 3825393685)) (node (lf 4362543157) (lf 1116988373152940048) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 1144014369366589494) (lf 680011) (lf 680011)) (node (lf 136905641205973) (lf 7231952413996934955016) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3288653833) (lf 13087703092) (lf 3288653833) (lf 3288653833)) (node (lf 1144019871287656622) (lf 9298023790048298139676) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1892581) (lf 114359612276744) (lf 1892581) (lf 1892581)) (node (lf 2056435) (lf 936839991487938574) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 8560118002699601379364) (lf 4765048839)) (node (lf 7010555477762724118670) (lf 100060793167926) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551661581) (lf 131955086458956) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 828759096714264624) (lf 15772246187) (lf 15772246187))) (node (node (lf 95667109314694) (lf 3195235) (lf 1044949475913433156) (lf 95667109314694)) (node (lf 134702591025317) (lf 1135039055815114819) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295802005) (lf 9371765740242601426990) (lf 14295802005) (lf 14295802005)) (node (lf 62129722695729) (lf 8781280757807751200776) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10478164998020038606868) (lf 131952334995472) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 136352328261814) (lf 105558351282192) (lf 136352328261814) (lf 136352328261814)) (node (lf 1663131) (lf 9298167925027583557696) (lf 1663131) (lf 1663131)) (node (lf 69827109511223) (lf 1107999866670202888) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10920940896786848202760) (lf 14227767363) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 680003) (lf 117659287601196) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 10403020812) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544902529086) (lf 108861181181966) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4899086345) (lf 3195205) (lf 101166210285606) (lf 4899086345)) (node (lf 62125695688721) (lf 954873077803057219) (lf 62125695688721) (lf 62125695688721)) (node (lf 130306960629957) (lf 139652204838996) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 1130537659237564472) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161191059) (lf 3457393) (lf 1108016364176457838) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 1134992876326060048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134423) (lf 8855446057362144362542) (lf 14430134423) (lf 14430134423)) (node (lf 1085498367919587504) (lf 6051207670890045292552) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1351843) (lf 878297595318222876) (lf 1351843) (lf 1351843)) (node (lf 1564827) (lf 136347495546896) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 1144030862041055310) (lf 15101304989) (lf 15101304989)) (node (lf 140204310421687) (lf 936839991353720844) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 59926672416781) (lf 16644595832) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412634141899923931268) (lf 136351119769646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 1130494775867523092) (lf 16443547845) (lf 16443547845)) (node (lf 3416479) (lf 936849887495389204) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597575) (lf 3490073) (lf 96767089967126) (lf 1597575)) (node (lf 1062946280693858444) (lf 1135014320024813612) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 57729259970569) (lf 117659958689846) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 747687708499165220) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740152582149) (lf 3539277) (lf 1062963873080770608) (lf 24740152582149)) (node (lf 1466419) (lf 117660831105102) (lf 1466419) (lf 1466419)) (node (lf 131955422757064) (lf 9371729710346070769708) (lf 131955422757064) (lf 131955422757064)) (node (lf 69826572574823) (lf 16845946950) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 954862087519248516) (lf 3506557) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653868811560468630) (lf 94563234840592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159665344712) (lf 8855446060660679245876) (lf 123159665344712) (lf 123159665344712)) (node (lf 68727329169461) (lf 8560036922513145774088) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 127005338427527) (lf 1134992876326379548) (lf 127005338427527) (lf 127005338427527)) (node (lf 4362592311) (lf 117658213859356) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818524) (lf 1130493675550572552) (lf 193520556818524) (lf 193520556818524)) (node (lf 16712130793) (lf 6493929531958414721038) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 13221568645) (lf 3506477) (lf 135249997512726) (lf 13221568645)) (node (lf 105015240155303) (lf 900827139937992756) (lf 105015240155303) (lf 105015240155303)) (node (lf 15638077641) (lf 13422411848) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579048063176) (lf 1130512369261789222) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 918828891447050372) (lf 3391835) (lf 1071971072872398904) (lf 918828891447050372)) (node (lf 64324987297813) (lf 1117010363385823299) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262509879364) (lf 8265060173910305767468) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140203773485231) (lf 16375832692) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 153933104447496) (lf 94568939094032) (lf 153933104447496) (lf 153933104447496)) (node (lf 8120639541) (lf 900818886352863248) (lf 8120639541) (lf 8120639541)) (node (lf 1810643) (lf 9371954895824997842998) (lf 1810643) (lf 1810643)) (node (lf 139104664461493) (lf 8707691939896383438856) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7046750217) (lf 12886237248) (lf 7046750217) (lf 7046750217)) (node (lf 1441187619047702584) (lf 8265060165114212745244) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 1130533257969762312) (lf 1876131) (lf 1876131)) (node (lf 14020088513050675347516) (lf 6789194530728616263694) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13355786375) (lf 3473723) (lf 127554355527716) (lf 13355786375)) (node (lf 8781505959783715618958) (lf 1144014371850010678) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249124504285601153036) (lf 14227767374) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68726792478797) (lf 138002669371440) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 26939175854093) (lf 3178857) (lf 129755526299716) (lf 26939175854093)) (node (lf 1098979476296319140) (lf 1135043458626453624) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002017000365523092) (lf 8855301942174068244526) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1657386792527921200) (lf 6493893499862860808200) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 14832345229) (lf 138549404860432) (lf 14832345229) (lf 14832345229)) (node (lf 499755) (lf 918844280247222288) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 1144024264971239496) (lf 6510321741) (lf 6510321741)) (node (lf 69826975162455) (lf 130851011411976) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 3020251147) (lf 14362001475) (lf 3020251147) (lf 3020251147)) (node (lf 1728707) (lf 138550008840236) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 114359612325902) (lf 7315693637) (lf 7315693637)) (node (lf 140204310388959) (lf 13959806990) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 109960357789828) (lf 3162439) (lf 13960003622) (lf 109960357789828)) (node (lf 35737416605713) (lf 1080973874818842696) (lf 35737416605713) (lf 35737416605713)) (node (lf 8117504253868195217548) (lf 138552827412566) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823949) (lf 1130512371275055172) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1220629) (lf 3195253) (lf 129757942218856) (lf 1220629)) (node (lf 105015777091751) (lf 12080021520) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430036119) (lf 9372026949020989390894) (lf 14430036119) (lf 14430036119)) (node (lf 1085497268139327664) (lf 8559964864919107715080) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1351717) (lf 864780749122306076) (lf 1351717) (lf 1351717)) (node (lf 2056371) (lf 1117009263874179088) (lf 2056371) (lf 2056371)) (node (lf 16980353229) (lf 1117024657037197390) (lf 16980353229) (lf 16980353229)) (node (lf 9372063017957968363734) (lf 96766418878476) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 90673421238059478307651596) (lf 17046986878) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 47834058006599) (lf 105565196386356) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449944167) (lf 1130531059751780372) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 107762072190996) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548871) (lf 3375377) (lf 127553281785876) (lf 548871)) (node (lf 95119232770189) (lf 819749701120606252) (lf 95119232770189) (lf 95119232770189)) (node (lf 127007083520135) (lf 117659824472116) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986798663) (lf 9933119508) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 3375433) (lf 8707691961886615994416) (lf 1006739467)) (node (lf 7583703057) (lf 1144024264971190339) (lf 7583703057) (lf 7583703057)) (node (lf 61028197556295) (lf 139653010145376) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590605) (lf 1130538759554515012) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801187861) (lf 3408249) (lf 135255768875116) (lf 46732801187861)) (node (lf 135802102669463) (lf 638992) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 8264961099116549947444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880275) (lf 6789140484234552836104) (lf 16577880275) (lf 16577880275))) (node (node (lf 125906229436549) (lf 918820090991370268) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362575925) (lf 1144050653250650128) (lf 4362575925) (lf 4362575925)) (node (lf 6510338127) (lf 9372081013107238862932) (lf 6510338127) (lf 6510338127)) (node (lf 9372058511608756486326) (lf 936857583540027404) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1597587) (lf 3473693) (lf 101165136543766) (lf 1597587)) (node (lf 34637904994319) (lf 918829992434565166) (lf 34637904994319) (lf 34637904994319)) (node (lf 110514274869385) (lf 139650191573046) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 828752501791981604) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000834017446539126980612) (lf 3391829) (lf 129754184122416) (lf 81000834017446539126980612)) (node (lf 16308936883) (lf 963886881576763476) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 864785691690139692) (lf 14430150867) (lf 14430150867)) (node (lf 69826438324303) (lf 1703963) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 118209782145159) (lf 3441023) (lf 118209782145159) (lf 118209782145159)) (node (lf 66524279136309) (lf 819750793317302288) (lf 66524279136309) (lf 66524279136309)) (node (lf 778333) (lf 7822284278442500816950) (lf 778333) (lf 778333)) (node (lf 136905641320629) (lf 7305703361494888349704) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1035927981061849222) (lf 11543273516) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8523341871) (lf 139648446742556) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 828747552714588168) (lf 1843423) (lf 1843423)) (node (lf 16712114361) (lf 6125057700878335901710) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 13221666949) (lf 3522863) (lf 9076545771971115532324) (lf 13221666949)) (node (lf 131403519221903) (lf 963869282075697204) (lf 131403519221903) (lf 131403519221903)) (node (lf 1663051) (lf 136352864600136) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449416) (lf 1130534359494672422) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 43431850270731) (lf 3408225) (lf 127555697705016) (lf 43431850270731)) (node (lf 101716973740197) (lf 1135030262339436640) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916741) (lf 8855446056262632734764) (lf 14295916741) (lf 14295916741)) (node (lf 1144046262788374702) (lf 6124949611188743929864) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 237595) (lf 98960543219728) (lf 237595) (lf 237595)) (node (lf 106115288719541) (lf 100060793061392) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 9372080996614564446262) (lf 1827019) (lf 1827019)) (node (lf 9298276040563618382004) (lf 8560172030501967134728) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7046897701) (lf 13691543628) (lf 7046897701) (lf 7046897701)) (node (lf 12953575601) (lf 98967589650476) (lf 12953575601) (lf 12953575601)) (node (lf 1990891) (lf 16845438984) (lf 1990891) (lf 1990891)) (node (lf 139105000128748) (lf 8781442890692871716878) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 8560081975002093977638) (lf 13355901063)) (node (lf 26941189365777) (lf 1080969474624847936) (lf 26941189365777) (lf 26941189365777)) (node (lf 130305886871749) (lf 16912449614) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792429613) (lf 11811553307) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1225005488064806924) (lf 3260781) (lf 129755660517446) (lf 1225005488064806924)) (node (lf 65424767508531) (lf 1144052856904466556) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426780905495) (lf 963865983540903982) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192074417) (lf 78074452492296) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15033958556) (lf 10469531676) (lf 15033958556) (lf 15033958556)) (node (lf 516123) (lf 1135017065582231568) (lf 516123) (lf 516123)) (node (lf 6241820701) (lf 9150666034429723279432) (lf 6241820701) (lf 6241820701)) (node (lf 136905775538359) (lf 8559928838321111941132) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11745452171) (lf 16107044899) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115941660810297348) (lf 109962840309806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 10403037198) (lf 15906709733) (lf 15906709733)) (node (lf 1148555359906676926) (lf 936831195797438484) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1138821) (lf 3490065) (lf 9076536757075279380502) (lf 1138821)) (node (lf 130304007577765) (lf 918828892922937388) (lf 130304007577765) (lf 130304007577765)) (node (lf 1035937878814244998) (lf 138550545711156) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 1130511268676403222) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3490121) (lf 7305793455477668479024) (lf 11476787339)) (node (lf 132504104607919) (lf 1080976073842098252) (lf 132504104607919) (lf 132504104607919)) (node (lf 12322920480632667160590) (lf 138555109113976) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9298240007368016167116) (lf 114362498113606) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 99516339626117) (lf 3187075) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 16107044880) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101255881) (lf 8265006135112823734324) (lf 15101255881) (lf 15101255881)) (node (lf 2007157) (lf 9076536749378697986056) (lf 2007157) (lf 2007157))) (node (node (lf 1026919682161262724) (lf 954848888547205148) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4094074925) (lf 98966515908636) (lf 4094074925) (lf 4094074925)) (node (lf 8523604047) (lf 9298276037806919712880) (lf 8523604047) (lf 8523604047)) (node (lf 66528440295481) (lf 13959790604) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 1107999867609726998) (lf 4630585349)) (node (lf 91276186993368266130636814) (lf 1135002774548742190) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13490512009) (lf 116561118134336) (lf 13490512009) (lf 13490512009)) (node (lf 108807751488355205487820872) (lf 11007123492) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112711552835723) (lf 3539285) (lf 135251742343216) (lf 112711552835723)) (node (lf 8929043885775664726162) (lf 1117009268907638868) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 8855301941074556616748) (lf 14430134419) (lf 14430134419)) (node (lf 69826438094895) (lf 1130534363923857512) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 963870385950048390) (lf 131954482479139) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 466999) (lf 95662746484752) (lf 466999) (lf 466999)) (node (lf 778323) (lf 9371810780636921724982) (lf 778323) (lf 778323)) (node (lf 139104933028069) (lf 8781442887394336833544) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2617548809) (lf 13087653934) (lf 2617548809) (lf 2617548809)) (node (lf 12819292335) (lf 7084360458003596869660) (lf 12819292335) (lf 12819292335)) (node (lf 876611) (lf 891787497707888648) (lf 876611) (lf 876611)) (node (lf 1040507) (lf 8781388847497343172622) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1543626759) (lf 3473717) (lf 8707655926492527198244) (lf 1543626759)) (node (lf 131404458746023) (lf 1144021519816441908) (lf 131404458746023) (lf 131404458746023)) (node (lf 1053954476615417994) (lf 116561923440716) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726059) (lf 16845684774) (lf 15906726059) (lf 15906726059))) (node (node (lf 81605370723237347941498886) (lf 3514795) (lf 135252279214136) (lf 81605370723237347941498886)) (node (lf 134702322573477) (lf 1117024657037197379) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443482325) (lf 819750794927980590) (lf 16443482325) (lf 16443482325)) (node (lf 62129856946281) (lf 936825697433911304) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1286173) (lf 116553870237712) (lf 1286173) (lf 1286173)) (node (lf 105565532897460) (lf 1135007169977434128) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056403) (lf 9371909865326282195008) (lf 2056403) (lf 2056403)) (node (lf 2023543) (lf 1044949471886901256) (lf 2023543) (lf 2023543))) (node (node (lf 7046832137) (lf 639043) (lf 7046832137) (lf 7046832137)) (node (lf 565315) (lf 112161729380396) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1130512367516958732) (lf 1990819) (lf 1990819)) (node (lf 2089087) (lf 9076626824669780443150) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1140924423) (lf 3522881) (lf 936849888703348774) (lf 1140924423)) (node (lf 7583703087) (lf 1135014321366990912) (lf 7583703087) (lf 7583703087)) (node (lf 130306155323589) (lf 131955623329876) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091627) (lf 1044936279022436408) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3422724115) (lf 3375473) (lf 15570960488) (lf 3422724115)) (node (lf 65424633258023) (lf 900805692213133328) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104419007622332438) (lf 9298113871936450363438) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 132507057660081) (lf 936830095480487944) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 319523) (lf 878296495806578716) (lf 319523) (lf 319523)) (node (lf 94905178124558540946620442) (lf 1144026463994478608) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305045) (lf 8855446073854818779212) (lf 15101305045) (lf 15101305045)) (node (lf 136905775440055) (lf 8707538819708075819020) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 59926403964941) (lf 16643981347) (lf 59926403964941) (lf 59926403964941)) (node (lf 125908377247941) (lf 117659421818926) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 1130485979774369812) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 9002803822876323872788) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3408153) (lf 6789194535126662774806) (lf 1138823)) (node (lf 1062946280693907620) (lf 1080958479508570156) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 57729259987013) (lf 112162400469046) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 10066550806) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3440973) (lf 8560181059691454447664) (lf 1155085)) (node (lf 1080969475564880044) (lf 1135019269370642508) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132506252353741) (lf 783720898397323308) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298226494919463764140) (lf 1130537660177088582) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954848892909928580) (lf 3416479) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 783720896249823248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950549) (lf 1008905279020580916) (lf 16711950549) (lf 16711950549)) (node (lf 68727597867061) (lf 7231871349203642138632) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 88859811120685952352403462) (lf 1116978477548462108) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8389107757) (lf 112160655638556) (lf 8389107757) (lf 8389107757)) (node (lf 139653010940118) (lf 1130484879457419272) (lf 139653010940118) (lf 139653010940118)) (node (lf 1693419988130267192) (lf 6493920524759159963662) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 9463472261) (lf 3375405) (lf 9076870023447705403414) (lf 9463472261)) (node (lf 97318524510375) (lf 864790095440904244) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638012101) (lf 138551351017536) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388489) (lf 828753601303609382) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112711552966797) (lf 3490135) (lf 108863999754296) (lf 112711552966797)) (node (lf 31339638464533) (lf 1144030866671910996) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135158341) (lf 7527172396562072010796) (lf 64327135158341) (lf 64327135158341)) (node (lf 140203907735783) (lf 16846258284) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3825393673) (lf 1335312) (lf 3825393673) (lf 3825393673)) (node (lf 66524816023605) (lf 1135002771930857488) (lf 66524816023605) (lf 66524816023605)) (node (lf 614427) (lf 8855401025763917086774) (lf 614427) (lf 614427)) (node (lf 136905641205941) (lf 7305739390291907379208) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7046832167) (lf 12215148598) (lf 7046832167) (lf 7046832167)) (node (lf 1581121) (lf 7527172387765978988572) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 138002669043720) (lf 1925349) (lf 1925349)) (node (lf 2056427) (lf 8560036925811680657422) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9597689991) (lf 3522871) (lf 8707691955289546227748) (lf 9597689991)) (node (lf 8781505959783715651750) (lf 1008906383028650038) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249124504285601153092) (lf 136353133035596) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9224444023324234301610) (lf 1130504673351368752) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11678113930) (lf 3260771) (lf 1062963874422947908) (lf 11678113930)) (node (lf 134702591025301) (lf 1135039060579942512) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443416725) (lf 7379562416274619760686) (lf 16443416725) (lf 16443416725)) (node (lf 1657386792662171752) (lf 76974940848136) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10478164998020038606860) (lf 131948912074768) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 136352328261812) (lf 954868679756480528) (lf 136352328261812) (lf 136352328261812)) (node (lf 9224371956932425629850) (lf 9372062987713613070400) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440148023) (lf 13959757832) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10920940896786848186376) (lf 14228676692) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1614019) (lf 123156845821996) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 16845471756) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902398014) (lf 1044949472289554446) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4899086345) (lf 3227973) (lf 108862791794726) (lf 4899086345)) (node (lf 4362477613) (lf 954873085252239432) (lf 4362477613) (lf 4362477613)) (node (lf 121509793800333) (lf 123159664394326) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639725) (lf 12349300792) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013723795) (lf 3482023) (lf 15973613678) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1144000075715018768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038151) (lf 9150593962542034059310) (lf 14967038151) (lf 14967038151)) (node (lf 8892402629997261095088) (lf 6493929528659879837704) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1368227) (lf 810737553593761820) (lf 1368227) (lf 1368227)) (node (lf 2056383) (lf 138546787237904) (lf 2056383) (lf 2056383)) (node (lf 14832804045) (lf 1080981565829988430) (lf 14832804045) (lf 14832804045)) (node (lf 140204310323415) (lf 8707610877302113878028) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 59926403915789) (lf 16912769148) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670170696942895236) (lf 138550143057966) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 1130500273425743892) (lf 16443547813) (lf 16443547813)) (node (lf 3449251) (lf 9002839851673342902292) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 3522841) (lf 7231952421693516349462) (lf 1204363)) (node (lf 1433647) (lf 1144021519279570988) (lf 1433647) (lf 1433647)) (node (lf 1477220814650114056) (lf 123157516910646) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 9076870068535266164902) (lf 1130494776941264932) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957921293) (lf 3359055) (lf 1071971072335527984) (lf 24740957921293)) (node (lf 3691421747) (lf 138546787237955) (lf 3691421747) (lf 3691421747)) (node (lf 131956429430988) (lf 7527082324569524437036) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856897071) (lf 127557308735592) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 954857684640038928) (lf 1515577) (lf 1515577)) (node (lf 136354475983060) (lf 9150593965840568942644) (lf 136354475983060) (lf 136354475983060)) (node (lf 112434676557187077582389332) (lf 9002758780282980319240) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 127005875298439) (lf 1135014318951071772) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362592303) (lf 123155772080156) (lf 4362592303) (lf 4362592303)) (node (lf 193520556818524) (lf 747682759421771784) (lf 193520556818524) (lf 193520556818524)) (node (lf 136905775456441) (lf 6789077437138304417806) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 6494001601647080685604) (lf 10000375941)) (node (lf 97318524477583) (lf 918833290969448500) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399305) (lf 116561655005256) (lf 14027399305) (lf 14027399305)) (node (lf 1117024664621465828) (lf 138002669289510) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 918828892453707914) (lf 3440987) (lf 1107999869891428408) (lf 918828892453707914)) (node (lf 93089501971846011145191444) (lf 1117010368419266646) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544200348022960848916) (lf 1008900880974069804) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140203773452463) (lf 16846323828) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 153935386165268) (lf 107213926793232) (lf 153935386165268) (lf 153935386165268)) (node (lf 532537) (lf 954862082686615568) (lf 532537) (lf 532537)) (node (lf 1810635) (lf 9150666024534118629430) (lf 1810635) (lf 1810635)) (node (lf 139104664330421) (lf 9076626821371245559816) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3825606693) (lf 12885450816) (lf 3825606693) (lf 3825606693)) (node (lf 1441187619047702576) (lf 9298077833243826683932) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 1130534357481406472) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675216444) (lf 7231916388498450808846) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 10134610055) (lf 3506491) (lf 129753378816036) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 918839888039215168) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124504285601103884) (lf 14362001486) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68726792478765) (lf 1044931880975925296) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 26939175854089) (lf 3211625) (lf 1044949476047650886) (lf 26939175854089)) (node (lf 1098979476296319124) (lf 1144050653250650179) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1761367) (lf 900815588220796974) (lf 1761367) (lf 1761367)) (node (lf 132507192107241) (lf 6789041405042750504968) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 990878240020267148) (lf 138546787147792) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499739) (lf 109956397858832) (lf 499739) (lf 499739)) (node (lf 8389402717) (lf 8855392028460266979400) (lf 8389402717) (lf 8389402717)) (node (lf 69826975031351) (lf 135249057988616) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3154468875) (lf 14362894422) (lf 3154468875) (lf 3154468875)) (node (lf 1613893) (lf 139649520484396) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 138002669092878) (lf 7315693605) (lf 7315693605)) (node (lf 140204310388927) (lf 127552879132686) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 109960357789828) (lf 3211591) (lf 127554489745446) (lf 109960357789828)) (node (lf 62126769446957) (lf 1117002666804314179) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707800064226900869260) (lf 139652339056726) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823917) (lf 114362363895876) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3556941843) (lf 3277173) (lf 9076870068527682142312) (lf 3556941843)) (node (lf 105015777091735) (lf 12214255632) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577650839) (lf 9372062977818008420398) (lf 16577650839) (lf 16577650839)) (node (lf 7986913395) (lf 9076473698983914684424) (lf 7986913395) (lf 7986913395))) (node (node (lf 3557138469) (lf 878307490923020316) (lf 3557138469) (lf 3557138469)) (node (lf 1400987) (lf 1135023662652096528) (lf 1400987) (lf 1400987)) (node (lf 14832738461) (lf 1144050653250650190) (lf 14832738461) (lf 14832738461)) (node (lf 9372063017957968363702) (lf 936849886958518284) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 90673421238059478307602444) (lf 17046683715) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 98531217785703672605851654) (lf 109963242962996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 1130533258775068692) (lf 7047274567) (lf 7047274567)) (node (lf 3383707) (lf 936857584076898324) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548883) (lf 3408145) (lf 129752305074196) (lf 548883)) (node (lf 130303739125925) (lf 878301994438541356) (lf 130303739125925) (lf 130303739125925)) (node (lf 127008023044231) (lf 123157382692916) (lf 127008023044231) (lf 127008023044231)) (node (lf 6912794663) (lf 16845537300) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 3408201) (lf 8781478938181588418608) (lf 9597722763)) (node (lf 62126769446929) (lf 1144024269602144328) (lf 62126769446929) (lf 62126769446929)) (node (lf 61028197523471) (lf 136355548954736) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590573) (lf 13153894427) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339626131) (lf 3424633) (lf 134156391448686) (lf 99516339626131)) (node (lf 100617327796375) (lf 14227767312) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101255893) (lf 7379562419573154644020) (lf 15101255893) (lf 15101255893)) (node (lf 16577880243) (lf 8560027915313891016712) (lf 16577880243) (lf 16577880243))) (node (node (lf 810742502000967812) (lf 918841536836894748) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362575917) (lf 1144052852273938448) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 9150666042126304673878) (lf 8523620447) (lf 8523620447)) (node (lf 2039929) (lf 1044949472155336716) (lf 2039929) (lf 2039929)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 936856484699471894) (lf 7158066364012550996100)) (node (lf 61026184060943) (lf 107214061289518) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027399367) (lf 109964048269376) (lf 14027399367) (lf 14027399367)) (node (lf 8121098345) (lf 1130504672546062372) (lf 8121098345) (lf 8121098345))) (node (node (lf 81000834017453136196747268) (lf 3424597) (lf 9076870037741356564528) (lf 81000834017453136196747268)) (node (lf 12282388627) (lf 1080980466318344259) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 7822284272944942678060) (lf 16309199059) (lf 16309199059)) (node (lf 69826438324271) (lf 1704091) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 100065692762246) (lf 3473791) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362543159) (lf 864786790262095888) (lf 4362543159) (lf 4362543159)) (node (lf 761939) (lf 7896071254737473241142) (lf 761939) (lf 761939)) (node (lf 139104664576213) (lf 936845488643506184) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8486322024707295297670) (lf 13087637548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575607) (lf 7379472334386467536924) (lf 12953575607) (lf 12953575607)) (node (lf 1843421) (lf 1130504670667014152) (lf 1843421) (lf 1843421)) (node (lf 16712016057) (lf 6493992582353198022670) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 13221798021) (lf 3277107) (lf 91270471270436) (lf 13221798021)) (node (lf 96218744414351) (lf 963877534721294388) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302231115) (lf 138551887888456) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 1130537658029604902) (lf 7449976939) (lf 7449976939))) (node (node (lf 43431850270727) (lf 3440993) (lf 129754720993336) (lf 43431850270727)) (node (lf 101716973740181) (lf 1135030264486920288) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443416787) (lf 9298167914032467279916) (lf 16443416787) (lf 16443416787)) (node (lf 1144046262788341934) (lf 6493884492663606050824) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1286299) (lf 105564055535632) (lf 1286299) (lf 1286299)) (node (lf 136901614297269) (lf 954863182198259728) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056415) (lf 1080969471202017344) (lf 2056415) (lf 2056415)) (node (lf 9150688575524852891828) (lf 107761266884616) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7046733833) (lf 13690830915) (lf 7046733833) (lf 7046733833)) (node (lf 12953526449) (lf 100067101294636) (lf 12953526449) (lf 12953526449)) (node (lf 1925315) (lf 1130481581190922252) (lf 1925315) (lf 1925315)) (node (lf 139105000128732) (lf 96766553096206) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 9002803832771928522790) (lf 13356032135)) (node (lf 62125695688749) (lf 1116998271643877440) (lf 62125695688749) (lf 62125695688749)) (node (lf 112713566560397) (lf 17046683726) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 16845766704) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1225005488064806920) (lf 3309933) (lf 1062977069367787624) (lf 1225005488064806920)) (node (lf 31339772698647) (lf 10469212176) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672326) (lf 1008901980485697582) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 132507191877809) (lf 6051198663690790535176) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1835200) (lf 13087506460) (lf 1835200) (lf 1835200)) (node (lf 1007679) (lf 112155421147152) (lf 1007679) (lf 1007679)) (node (lf 8389369933) (lf 9298239987019668127816) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672231) (lf 78074720927756) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 15772016811) (lf 16107462768) (lf 15772016811) (lf 15772016811)) (node (lf 117111747322053) (lf 112161863598126) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 9530466318) (lf 16443580645) (lf 16443580645)) (node (lf 9408965512754617893054) (lf 82473304375316) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 90170020102166) (lf 1204357)) (node (lf 130304007577741) (lf 918841537910636588) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486466154191170060422) (lf 139650057355316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 1130531059885998102) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3539273) (lf 936856486444302384) (lf 13624270987)) (node (lf 132504104607917) (lf 1117004868713644108) (lf 132504104607917) (lf 132504104607917)) (node (lf 12322920488879339945998) (lf 139654620758136) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298240007368016167084) (lf 138002669551686) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117108525670533) (lf 3219847) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322663) (lf 16643981328) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950551) (lf 9150449850652492824628) (lf 16711950551) (lf 16711950551)) (node (lf 68727597867123) (lf 90169080578056) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 8412526040113556504708) (lf 954870333855924252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094074909) (lf 100066027552796) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 9372063014101892137072) (lf 15101321431) (lf 15101321431)) (node (lf 66528306077753) (lf 8707908114877520871436) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 13959872534) (lf 4630618117)) (node (lf 91277957943850287122169894) (lf 1144009973803499566) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147913) (lf 117660629778496) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803303) (lf 16845668388) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 95118293049477) (lf 3359063) (lf 7305793459875714990136) (lf 95118293049477)) (node (lf 1482805) (lf 1135023662652096579) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 9150449846254446313516) (lf 16309182611) (lf 16309182611)) (node (lf 110621361578709332567834670) (lf 16846225512) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 117659959222406) (lf 89620666875920) (lf 117659959222406) (lf 117659959222406)) (node (lf 8120639543) (lf 954858784151683088) (lf 8120639543) (lf 8120639543)) (node (lf 778315) (lf 7896107283534492270646) (lf 778315) (lf 778315)) (node (lf 139104933028053) (lf 9002803816279254106120) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7046750245) (lf 12080930868) (lf 7046750245) (lf 7046750245)) (node (lf 17114325175) (lf 7379508363183486566428) (lf 17114325175) (lf 17114325175)) (node (lf 942147) (lf 1130512367248523272) (lf 942147) (lf 942147)) (node (lf 2072827) (lf 6494001589552452780046) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4764852231) (lf 3522869) (lf 9002803831672416895012) (lf 4764852231)) (node (lf 131403384938639) (lf 864791194952532022) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 117661435084876) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 828759092217905179) (lf 16040943819) (lf 16040943819))) (node (node (lf 95667109314694) (lf 3539297) (lf 936857587298123844) (lf 95667109314694)) (node (lf 134702322573461) (lf 1117024662070427760) (lf 134702322573461) (lf 134702322573461)) (node (lf 14832803989) (lf 7896026214343152943150) (lf 14832803989) (lf 14832803989)) (node (lf 62129856946225) (lf 8559919828922833928200) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10478020865789331144716) (lf 117653516083216) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1116998273120780468) (lf 1144014369366392848) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1728667) (lf 8855446067257749012544) (lf 1728667) (lf 1728667)) (node (lf 69827109511283) (lf 1062963870396416008) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 7046897673) (lf 1597518) (lf 7046897673) (lf 7046897673)) (node (lf 581699) (lf 11543363628) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 114359612309516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 69826975227999) (lf 101164599672846) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1140924421) (lf 3547567) (lf 8560118003799113007142) (lf 1140924421)) (node (lf 35737416622097) (lf 918844280247222339) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912724033677) (lf 136353669906516) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873101) (lf 1130531062167699512) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10134659219) (lf 3408241) (lf 1071986467645800556) (lf 10134659219)) (node (lf 65424633159703) (lf 85767141687312) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134471) (lf 8855401021365870575662) (lf 14430134471) (lf 14430134471)) (node (lf 132506789224625) (lf 9002677715489687502856) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 352291) (lf 783715955829489692) (lf 352291) (lf 352291)) (node (lf 1564851) (lf 116553870327824) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 9150593979034708475980) (lf 15101305037) (lf 15101305037)) (node (lf 136905775308983) (lf 6789140486433576091660) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 26941055082509) (lf 16644333688) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670172896167502018) (lf 123156980039726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 1130493676355878932) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 96766955749396) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 936845489583030294) (lf 1204359)) (node (lf 1062946280693907596) (lf 1080971124496269356) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 40136939708425) (lf 12214452278) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 10403102742) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740152582155) (lf 3457357) (lf 108863462883376) (lf 24740152582155)) (node (lf 131954281685166) (lf 1144026468625399884) (lf 131954281685166) (lf 131954281685166)) (node (lf 132506252353737) (lf 7895990184446622285868) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007367613317292) (lf 1130538759688732742) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087519248530) (lf 3441021) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076626847213796245654) (lf 864785690750451728) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711852233) (lf 9371900851529957670964) (lf 16711852233) (lf 16711852233)) (node (lf 66528305913909) (lf 7305658325498614562824) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 100617059360903) (lf 1116999920441557020) (lf 100617059360903) (lf 100617059360903)) (node (lf 8389107741) (lf 10469621788) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 1130485978969063432) (lf 1843297) (lf 1843297)) (node (lf 136905775554793) (lf 936830095883141134) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 130851950936086) (lf 10000343173)) (node (lf 97318524510351) (lf 878307492533633076) (lf 97318524510351) (lf 97318524510351)) (node (lf 13490495625) (lf 139650862661696) (lf 13490495625) (lf 13490495625)) (node (lf 136904835899593) (lf 1130504672680280102) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 774704907278172292) (lf 3539287) (lf 1044949475108126776) (lf 774704907278172292)) (node (lf 64325255864357) (lf 1080981565829988419) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327672045637) (lf 8265042159511796252716) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192058031) (lf 1130537662861443182) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3825377289) (lf 548880) (lf 3825377289) (lf 3825377289)) (node (lf 466997) (lf 1144009971319816208) (lf 466997) (lf 466997)) (node (lf 104576584825608356753915930) (lf 9150548930943806783542) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641074869) (lf 936849886690082824) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3825524745) (lf 12214362166) (lf 3825524745) (lf 3825524745)) (node (lf 11806208975238779568176) (lf 7822320292945868685340) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 1044920334828765192) (lf 1990885) (lf 1990885)) (node (lf 2072701) (lf 9076545759876487626766) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 101166076067876) (lf 10134560903)) (node (lf 8781442908838841073806) (lf 1116992774085738550) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12249052438445024641036) (lf 138552156323916) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1941613) (lf 1130511270421233712) (lf 1941613) (lf 1941613))) (node (node (lf 11678113926) (lf 3309923) (lf 1107999870696734788) (lf 11678113926)) (node (lf 134702322458773) (lf 1144046259834699888) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 864786791201767470) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657386792662171696) (lf 6051171642093026263048) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10537312397) (lf 131954482479120) (lf 10537312397) (lf 10537312397)) (node (lf 516157) (lf 1080969471201902608) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 954873077803106376) (lf 1810525) (lf 1810525)) (node (lf 69826975260759) (lf 127552476479496) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1400875) (lf 14362001443) (lf 1400875) (lf 1400875)) (node (lf 1630403) (lf 131952938975276) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1130494775464869902) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544365527102) (lf 1071971070053826574) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 598025) (lf 3260741) (lf 1044949473900167206) (lf 598025)) (node (lf 3288702993) (lf 1080973869248479267) (lf 3288702993) (lf 3288702993)) (node (lf 130305886822541) (lf 131955757547606) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 16845832248) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161207443) (lf 3539313) (lf 16376266868) (lf 14161207443)) (node (lf 101717107957927) (lf 11543085072) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967038103) (lf 9371954891426951331886) (lf 14967038103) (lf 14967038103)) (node (lf 1085498367919390896) (lf 6789077433839769534472) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1400995) (lf 878300893853155356) (lf 1400995) (lf 1400995)) (node (lf 1466539) (lf 139646433083408) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 1144031961552699470) (lf 16980353237) (lf 16980353237)) (node (lf 140204310323383) (lf 6789194529629104635916) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 90673421238059478307651620) (lf 16912449603) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412670172895966150788) (lf 139649654702126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 1130504671472320532) (lf 15369543845) (lf 15369543845)) (node (lf 3482023) (lf 101165002326036) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335435) (lf 3375389) (lf 936849887629606934) (lf 1335435)) (node (lf 34637904994343) (lf 810743601377476654) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912455614661) (lf 131953610063926) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 792723697592205339) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 3457359) (lf 1107999869354557488) (lf 42333143965709)) (node (lf 92487031301390908245950482) (lf 138551552344142) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131956429430984) (lf 8264952087519248678956) (lf 131956429430984) (lf 131956429430984)) (node (lf 69826572574799) (lf 138004280246376) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5838921751) (lf 3359103) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558581) (lf 1135001672419213328) (lf 35737953558581) (lf 35737953558581)) (node (lf 136353804878024) (lf 7379562420672666271798) (lf 136353804878024) (lf 136353804878024)) (node (lf 112434528969722038816768052) (lf 91268592222216) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 819750800901554310) (lf 1144000075715338268) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8523358271) (lf 131951865233436) (lf 8523358271) (lf 8523358271)) (node (lf 193520556818524) (lf 1130494775062216712) (lf 193520556818524) (lf 193520556818524)) (node (lf 16712130745) (lf 936831195394785294) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 11074117765) (lf 3408175) (lf 6789149506826970382372) (lf 11074117765)) (node (lf 131403519221927) (lf 918841538447507508) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035209) (lf 117661166649416) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992019110461640) (lf 1044926383417786406) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7527046286980775231620) (lf 3473755) (lf 13960151096) (lf 7527046286980775231620)) (node (lf 93091568025198314593337380) (lf 1135024762163740739) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262509879316) (lf 8265096202707324796972) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1144046262788374758) (lf 16846340214) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1261038683465875464) (lf 95668450738192) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8120705081) (lf 1116991671687872528) (lf 8120705081) (lf 8120705081)) (node (lf 2056413) (lf 9372026953419035902006) (lf 2056413) (lf 2056413)) (node (lf 134705544077493) (lf 101164197019656) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3288637449) (lf 13087801408) (lf 3288637449) (lf 3288637449)) (node (lf 1441187619047669808) (lf 9150539909450900865052) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 1130537656016338952) (lf 1990887) (lf 1990887)) (node (lf 14020088513050138345532) (lf 7305703364793423233038) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 134151425392676) (lf 11208351879)) (node (lf 1450033) (lf 918841539252813888) (lf 1450033) (lf 1450033)) (node (lf 114912724082885) (lf 15033172046) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930637) (lf 1130531061630828592) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 26939175837705) (lf 3228009) (lf 1062963874557165638) (lf 26939175837705)) (node (lf 1098977826827436180) (lf 1144050657881211000) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 65426781003847) (lf 7896107279136445759534) (lf 65426781003847) (lf 65426781003847)) (node (lf 132507192107217) (lf 936826796945555464) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15101075613) (lf 138551552344080) (lf 15101075613) (lf 15101075613)) (node (lf 1007677) (lf 954873077803057168) (lf 1007677) (lf 1007677)) (node (lf 6510321693) (lf 8855401035659521736776) (lf 6510321693) (lf 6510321693)) (node (lf 113038991888536552793096246) (lf 6124958620587021942796) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 11745468587) (lf 15033720928) (lf 11745468587) (lf 11745468587)) (node (lf 46734412161093) (lf 98967723868206) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 1130533258372415502) (lf 7852564549) (lf 7852564549)) (node (lf 1148555360443678942) (lf 129751902421006) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 109960357789828) (lf 3227975) (lf 130853024677926) (lf 109960357789828)) (node (lf 62125695672337) (lf 1117002671837872200) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707854109071898132620) (lf 131956428636256) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091597) (lf 1130531062973005892) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3557007381) (lf 3309941) (lf 134155988795496) (lf 3557007381)) (node (lf 135802505339063) (lf 12885426192) (lf 135802505339063) (lf 135802505339063)) (node (lf 118211661586583) (lf 7084369478396991160372) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896691) (lf 82472499068936) (lf 16577896691) (lf 16577896691))) (node (node (lf 88255274414894044026257412) (lf 900805692213452828) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 2056363) (lf 1117024657037197328) (lf 2056363) (lf 2056363)) (node (lf 16980353181) (lf 1144052852273938510) (lf 16980353181) (lf 16980353181)) (node (lf 9372063017957968232630) (lf 8707691942095406694412) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 97318390292645) (lf 17047249022) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821732469624815622) (lf 112162266251316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 1130534358286712852) (lf 7047274535) (lf 7047274535)) (node (lf 3195149) (lf 108861583835156) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440913) (lf 130851816718356) (lf 77978150488493595035746308)) (node (lf 130303739125901) (lf 864785697394393132) (lf 130303739125901) (lf 130303739125901)) (node (lf 1035945575462789314) (lf 131953475846196) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927463) (lf 738675561106538518) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 3424585) (lf 9076626843361478115376) (lf 11476770955)) (node (lf 106114751783085) (lf 954875276826345539) (lf 106114751783085) (lf 106114751783085)) (node (lf 12322920488879339946054) (lf 138554572243056) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 130307497500845) (lf 13154345028) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108525670547) (lf 3449251) (lf 135256305746036) (lf 117108525670547)) (node (lf 135801968418983) (lf 14362001424) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430150857) (lf 7527136372163099492404) (lf 14430150857) (lf 14430150857)) (node (lf 16309182643) (lf 8707601867903835865096) (lf 16309182643) (lf 16309182643))) (node (node (lf 1026919682631049378) (lf 107212853329948) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362575901) (lf 94568469331996) (lf 4362575901) (lf 4362575901)) (node (lf 6376054863) (lf 9372026971011221946454) (lf 6376054863) (lf 6376054863)) (node (lf 66528440393833) (lf 1062963870664851468) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1089541) (lf 3522845) (lf 936857584211116054) (lf 1089541)) (node (lf 61026049810471) (lf 1008901984982138926) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455614601) (lf 112163071557696) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584161865) (lf 1044925283906158628) (lf 7584161865) (lf 7584161865))) (node (node (lf 95118293049483) (lf 3473749) (lf 130853695766576) (lf 95118293049483)) (node (lf 16308953267) (lf 1080980471888609364) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 7896071249239915102252) (lf 14295916691) (lf 14295916691)) (node (lf 61030076637231) (lf 2056400) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 117657878806662) (lf 3506559) (lf 117657878806662) (lf 117657878806662)) (node (lf 4362543159) (lf 900815587817930768) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 8265006136212335362102) (lf 761931) (lf 761931)) (node (lf 139104664576181) (lf 8560081958509419560968) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3288653861) (lf 11678277678) (lf 3288653861) (lf 3288653861)) (node (lf 12953575599) (lf 8264916049926136627228) (lf 12953575599) (lf 12953575599)) (node (lf 1843409) (lf 882780298318929928) (lf 1843409) (lf 1843409)) (node (lf 1121531563521933496) (lf 6789140487533087719438) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1105927) (lf 3391797) (lf 6789194542823244169252) (lf 1105927)) (node (lf 131403384971431) (lf 1080962877555081268) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772262603) (lf 139651399532616) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 1130538757541249062) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863553039) (lf 3473761) (lf 130854232637496) (lf 43433863553039)) (node (lf 134702591025331) (lf 1117024657037197347) (lf 134702591025331) (lf 134702591025331)) (node (lf 14295916693) (lf 9372026947921477763116) (lf 14295916693) (lf 14295916693)) (node (lf 1144045712696983726) (lf 6789032397843495747592) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1269907) (lf 109962102112272) (lf 1269907) (lf 1269907)) (node (lf 136902151184567) (lf 1080963973643681808) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826971) (lf 1144019866924728384) (lf 1826971) (lf 1826971)) (node (lf 9298262528114529304756) (lf 936857583271591944) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3825606665) (lf 13691805772) (lf 3825606665) (lf 3825606665)) (node (lf 106115624272048) (lf 105564659515436) (lf 106115624272048) (lf 106115624272048)) (node (lf 1925283) (lf 1130485979237498892) (lf 1925283) (lf 1925283)) (node (lf 139105000063196) (lf 936849887092736014) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 7305658333200028598407) (lf 3473729) (lf 9076590809066900946982) (lf 7305658333200028598407)) (node (lf 4362477615) (lf 1116999922857476160) (lf 4362477615) (lf 4362477615)) (node (lf 130305886871693) (lf 117661971955796) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623630630988) (lf 1130511270958104632) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1225005488064790536) (lf 3162479) (lf 1071984268622545000) (lf 1225005488064790536)) (node (lf 65424767508519) (lf 810733698323546128) (lf 65424767508519) (lf 65424767508519)) (node (lf 12617996332616565440534) (lf 1116988373153202222) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 132507057856721) (lf 6124985639985762959368) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15033958556) (lf 774708756574732316) (lf 15033958556) (lf 15033958556)) (node (lf 417835) (lf 954875276826345488) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 9372026963314640552008) (lf 6241755165) (lf 6241755165)) (node (lf 140204444672215) (lf 5534689831825006821388) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8633859947400709554314) (lf 16107044931) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125907840344261) (lf 11677581358) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 16845488142) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 6789149498030877360148) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3211543) (lf 6789149499130388987926) (lf 1335429)) (node (lf 130303739076749) (lf 107213927071788) (lf 130303739076749) (lf 130303739076749)) (node (lf 1035945575395639430) (lf 105565330604086) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 1130533258909286422) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624500363) (lf 3375437) (lf 8560172052492199690288) (lf 13624500363)) (node (lf 105564995961004) (lf 1135019267223158860) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085556937) (lf 139654889193596) (lf 123709085556937) (lf 123709085556937)) (node (lf 8855504637150434525356) (lf 1044943975603830854) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136348821) (lf 3375485) (lf 117110136348821) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 16912449552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711868617) (lf 7822320306140008218676) (lf 16711868617) (lf 16711868617)) (node (lf 68727329415253) (lf 6494001586253917896712) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1368103) (lf 1080953531236483100) (lf 1368103) (lf 1368103)) (node (lf 8389107765) (lf 105563585773596) (lf 8389107765) (lf 8389107765)) (node (lf 17114603743) (lf 1130480481410842632) (lf 17114603743) (lf 17114603743)) (node (lf 1693419988264583224) (lf 127552744914956) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 4630683653) (lf 3408169) (lf 9076843001849941131286) (lf 4630683653)) (node (lf 91277957880799342247591950) (lf 1144021519413788718) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14027399365) (lf 131954281152576) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404873) (lf 792724804284579878) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112710479093893) (lf 3408215) (lf 936856486981173304) (lf 112710479093893)) (node (lf 64324987412517) (lf 1135023667417153620) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929188018558074372242) (lf 9298023798844391161900) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140203907735787) (lf 1130537662727225452) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1543675913) (lf 85766403489808) (lf 1543675913) (lf 1543675913)) (node (lf 8120639543) (lf 1080959575597105168) (lf 8120639543) (lf 8120639543)) (node (lf 778267) (lf 9371846809433940754486) (lf 778267) (lf 778267)) (node (lf 139104933028021) (lf 96766150443016) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3825606695) (lf 12080144436) (lf 3825606695) (lf 3825606695)) (node (lf 17114325167) (lf 7822284264148849655836) (lf 17114325167) (lf 17114325167)) (node (lf 106994141370981130044981282) (lf 114358336315400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2089211) (lf 6789149494732342476814) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4764917767) (lf 3359031) (lf 96768029491236) (lf 4764917767)) (node (lf 131404458745999) (lf 918834390481076278) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928551710789) (lf 123158993305676) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 828759098861748272) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597698182) (lf 3162467) (lf 108864805060676) (lf 9597698182)) (node (lf 101716973625493) (lf 1135039058432458864) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416773) (lf 8264961095818015064110) (lf 16443416773) (lf 16443416773)) (node (lf 62129856913457) (lf 8707493781512778776584) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10478164980977407000588) (lf 123156241842192) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 136351858475188) (lf 900825483422728208) (lf 136351858475188) (lf 136351858475188)) (node (lf 2056395) (lf 9150593972437638709312) (lf 2056395) (lf 2056395)) (node (lf 69827109511255) (lf 1071971069651173384) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10920724719606016802824) (lf 14228414548) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 614467) (lf 116559775957036) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1130531059214909452) (lf 1876069) (lf 1876069)) (node (lf 14093884496544902529118) (lf 936857583674245134) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 139273) (lf 3178821) (lf 8707691956389057855526) (lf 139273)) (node (lf 62126769446959) (lf 918844288233209928) (lf 62126769446959) (lf 62126769446959)) (node (lf 130306155323533) (lf 138552693194836) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873069) (lf 1130533261190987832) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013707411) (lf 3441009) (lf 15839395948) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 954848888546885648) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16577650899) (lf 9371909855430677545006) (lf 16577650899) (lf 16577650899)) (node (lf 1085498367919587536) (lf 81372987424776) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 417827) (lf 783712101566103580) (lf 417827) (lf 417827)) (node (lf 1564843) (lf 131948912164880) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 9298167931624653324364) (lf 16980386013) (lf 16980386013)) (node (lf 140204310421719) (lf 6494001588452941152268) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 59926672416805) (lf 16643981379) (lf 59926672416805) (lf 59926672416805)) (node (lf 7822338331541218279556) (lf 131953073193006) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 747682760227078164) (lf 15906676901) (lf 15906676901)) (node (lf 3326211) (lf 7231952420594004721684) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335431) (lf 3473689) (lf 9076590800270807924758) (lf 1335431)) (node (lf 1062944631225090188) (lf 1116999921515298860) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57729259986953) (lf 116560447045686) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 16845553686) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143932939) (lf 3490125) (lf 1044949474571255856) (lf 42333143932939)) (node (lf 131954281685164) (lf 117653516173379) (lf 131954281685164) (lf 131954281685164)) (node (lf 123159329734856) (lf 8264925065921484406828) (lf 123159329734856) (lf 123159329734856)) (node (lf 1957999) (lf 13288562758) (lf 1957999) (lf 1957999))) (node (node (lf 954862087049461892) (lf 3473789) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651826838) (lf 900814488306286608) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950537) (lf 9150548929844295155764) (lf 16711950537) (lf 16711950537)) (node (lf 68727329300565) (lf 936839991085285384) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 127005875364007) (lf 1134996726765027356) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564735) (lf 116558702215196) (lf 1564735) (lf 1564735)) (node (lf 193520556818524) (lf 738675560167014408) (lf 193520556818524) (lf 193520556818524)) (node (lf 16712130805) (lf 6124994650483552600078) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 11074084997) (lf 3457325) (lf 9076897045045469675542) (lf 11074084997)) (node (lf 131403519221931) (lf 900818892459933748) (lf 131403519221931) (lf 131403519221931)) (node (lf 128106595131529) (lf 112163608428616) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 1130511269750145062) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918820095354028164) (lf 3359067) (lf 1062963873617641528) (lf 918820095354028164)) (node (lf 64325255864341) (lf 1080981571400237142) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 918828887218683948) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735727) (lf 16846274670) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1261038683465875464) (lf 1597456) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8120639541) (lf 819754091852234768) (lf 8120639541) (lf 8120639541)) (node (lf 1827037) (lf 9150593966940080570422) (lf 1827037) (lf 1827037)) (node (lf 139104664461525) (lf 8560117987306438590472) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7046897703) (lf 13087719478) (lf 7046897703) (lf 7046897703)) (node (lf 11806208975238779568176) (lf 918820091125661724) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 1130531058946473992) (lf 1876163) (lf 1876163)) (node (lf 14020088513050675347548) (lf 91268994875406) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 13959987236) (lf 11208302727)) (node (lf 8781505959783715651726) (lf 1116992771199623222) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12249124496039062568972) (lf 139651667968076) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68727060930667) (lf 1130512369932877872) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9346855575561) (lf 3342691) (lf 13960249412) (lf 9346855575561)) (node (lf 828761849185206420) (lf 1135043453861691459) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 134704470204565) (lf 7896071250339426730030) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657386792662138928) (lf 6124958618387998687240) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14832345237) (lf 136347495456784) (lf 14832345237) (lf 14832345237)) (node (lf 499763) (lf 1135012667535654928) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 1080973869248528456) (lf 6510321749) (lf 6510321749)) (node (lf 69826975260727) (lf 129751499767816) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 3154485291) (lf 14362632278) (lf 3154485291) (lf 3154485291)) (node (lf 1663171) (lf 136350985551916) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 1130511268139532302) (lf 7852630117) (lf 7852630117)) (node (lf 115457101795695841518534718) (lf 1107999867072856078) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9195012228) (lf 3293509) (lf 1071971071664439334) (lf 9195012228)) (node (lf 7583703085) (lf 1080973869248479299) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898132676) (lf 136353804124246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091621) (lf 891820483057057819) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7748434236364146507923) (lf 3178869) (lf 16510484598) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 11677319184) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577650887) (lf 9150666020136072118318) (lf 16577650887) (lf 16577650887)) (node (lf 1085498367650955440) (lf 936831194992132104) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1466531) (lf 878301993364799516) (lf 1466531) (lf 1466531)) (node (lf 1466523) (lf 1080980466318344208) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 1080987063388209230) (lf 14832803997) (lf 14832803997)) (node (lf 140204310192311) (lf 936845488911941644) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 90673421184014633310388236) (lf 16913031292) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1630279) (lf 100067638165556) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1130512368053829652) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 936856484565254164) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597579) (lf 3391773) (lf 9002839852772854530070) (lf 1597579)) (node (lf 26941189316623) (lf 819750800632234030) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490512069) (lf 136351656640566) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642343) (lf 792723704772952100) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42334217707533) (lf 3539279) (lf 13960085552) (lf 42334217707533)) (node (lf 12282405043) (lf 139651063988302) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069898653896) (lf 8264961094718503436332) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 69826572574767) (lf 138004682899566) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10256777044238822162438) (lf 3383707) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3825655861) (lf 1144008871808172048) (lf 3825655861) (lf 3825655861)) (node (lf 136354475983048) (lf 7527136373262611120182) (lf 136354475983048) (lf 136354475983048)) (node (lf 139104933028083) (lf 6789194527430081380360) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1035927981531652258) (lf 1144021518205829148) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4228309039) (lf 136349911810076) (lf 4228309039) (lf 4228309039)) (node (lf 23623114846) (lf 792718755695558664) (lf 23623114846) (lf 23623114846)) (node (lf 16712114409) (lf 9076473702282449567758) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 13221601413) (lf 3457327) (lf 8560036937906308562980) (lf 13221601413)) (node (lf 105015240155279) (lf 954862087988478004) (lf 105015240155279) (lf 105015240155279)) (node (lf 15638012041) (lf 123158724870216) (lf 15638012041) (lf 15638012041)) (node (lf 1117020816129425608) (lf 1130531060959739942) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918828892453707908) (lf 3318163) (lf 8707908139066776682552) (lf 918828892453707908)) (node (lf 93091568025198314593337364) (lf 1135024766928781398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308434414017740820) (lf 9371900847131911159852) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9372026984762366017710) (lf 5239505895649074839560) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 153935386165256) (lf 107214061027344) (lf 153935386165256) (lf 153935386165256)) (node (lf 8120705081) (lf 1135006070465789968) (lf 8120705081) (lf 8120705081)) (node (lf 1810587) (lf 9298276005921082507318) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513108) (lf 7305793433487435923464) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7046832165) (lf 13422362691) (lf 7046832165) (lf 7046832165)) (node (lf 1441187618913452080) (lf 9371900838335818137628) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892547) (lf 1130538755527983112) (lf 1892547) (lf 1892547)) (node (lf 114852565098911132447113276) (lf 936845489046159374) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 6789194543922755797030) (lf 13355835527)) (node (lf 3288719405) (lf 105564055650368) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323595) (lf 16107044942) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930605) (lf 1130533260654116912) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10035244958226898321416) (lf 3195245) (lf 13960265798) (lf 10035244958226898321416)) (node (lf 1098979476296204436) (lf 1144052854756982908) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 47834326425623) (lf 8855337970971087274030) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507192107185) (lf 8559928836122088685576) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1573020) (lf 139648916504592) (lf 1573020) (lf 1573020)) (node (lf 516147) (lf 1008916274136809488) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 9371909869724328706120) (lf 6241820749) (lf 6241820749)) (node (lf 140204444672243) (lf 6789041407241773760524) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11611234443) (lf 15033172035) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115943860034904130) (lf 100067235512366) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564517) (lf 1130537656418992142) (lf 7852564517) (lf 7852564517)) (node (lf 1148555360443678910) (lf 130851414065166) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13422895238) (lf 3293511) (lf 936849889374437424) (lf 13422895238)) (node (lf 4362477585) (lf 1135017065582231619) (lf 4362477585) (lf 4362477585)) (node (lf 8707854107422429315212) (lf 136354475212896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091565) (lf 1130533261996294212) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5704491029) (lf 3252619) (lf 135255500439656) (lf 5704491029)) (node (lf 101717107859607) (lf 13422362640) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 7527091336166825705524) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662547) (lf 6125057697579801018376) (lf 16443662547) (lf 16443662547))) (node (node (lf 99517413499013) (lf 900827138327379996) (lf 99517413499013) (lf 99517413499013)) (node (lf 2056347) (lf 1144046255204073488) (lf 2056347) (lf 2056347)) (node (lf 1826911) (lf 9150666041026793046100) (lf 1826911) (lf 1826911)) (node (lf 9150697582724241866934) (lf 101164465455116) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 97318390292621) (lf 783720904101576748) (lf 97318390292621) (lf 97318390292621)) (node (lf 127008023060679) (lf 12080234548) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 1130537656821645332) (lf 7449927751) (lf 7449927751)) (node (lf 3244301) (lf 1044949472692207636) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p39211 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c426783f2a4cf002400a926589a2044a0ffc1ff0701498e438887aa4c3002400a84d305a6045a92fc77d0efe183c8ef525d8a8611da92dc20d08ea02e227ac5c30d8d13c627a84f10aa549662e1873ea32f01948cb52578dfa17c42e646c587a61b12912c03b02aa489292ac3c502bd0c5e30184e307f90c5618a836d062d494e2f2879f0c7d23fe2f287a10c7d200647f8800a4a300340048124a49f0024093440787aa101a926c43f00fd492e02f840aa2eb01948ba524989ee101a923c53d0a6e0eb43f0412d806601dc00980b8825304b400a81289a1b1da48e0474982e200f40c2474386820cec68646958e9216d43a146918d2a16cc3485245891e15b424052438f52159404f91e50cca07e4920c917106f23cc41b523f83ae08c291ec5f50319132626485528ff709f43fd523b810a02d291cc2fd05ee0e027c3c09f1f0d48de1d5830ea46b03b409352338b661afa7eac0c70d423f5288ec2310f5644725dcc09f177148c60768116a45f043c16d522d810a03323c0c08501711df63be85bd0f0148ae84c909b0d96425a22dc3a708b521761b5886d10b948a6179892310a3241c4285227842608640ef80b6a44b021405b44a5894a1c2247cc90d11f1488e04280cea44305d40ef8024a43f005c2e6521d8c0a0fee1e683faa4370f3402883fc91f723a447d5219853e0e0290bc043022548560b986130b99484e309805703412cfe9098b3f0e222cea909c7130e2a2dea48ec91d123e2282908c1dd04a137fe73882b31bfd483e25c920d922a229648388a4a2371ea488d520b8b9a1ec43818552a413181c31d5207865e0cfc68e520587360eda3f8c7f11186166a482c9150f1e1fce3f98904a4070e243dc52018ab61eda1f0c3cb07c121e64858878a3ff14fc2a884788f731ea43dc51fd80aa01e28fdc7a9071e1ee28fac7b123e947e61638380a3ef08041c051f58dfe154a8f9c1dd011603328f8c73b0f8902fe0768112817702ec00580bea3c7478c2cd51ef8ae60f9423c51ed8f5e16443bb87e0a3d718dc24886f8a35b0e6c8d651e98e6e1c942e651e78f561d3c3e751e5872619943de51e38776478646488cb10d11f1e3d783a90b1e1f84307856f0f8e191c08a51df8b1e476222dc1dd050e095a22bc4570a4e116a8eec5570b2d476e2b2865d223547663d783a90fc5475e2bc87c682331a7487941158f5a1f143e386fd0bd61732040c115001a046203fc081001201fa8eac04307dd474e00d8015019d4746326844aa38f018c8e351cf8f5e1d7c3f085410e1147362ce87d52397445446051c98282231440ac9071029471e1ea85010c2a103a8e2c3af0fc9470e0b982ff034547061d687dea37f134c28d51bd8c1a068a8ddc1730c1a06828dcc08b048a03328dbc5e50c7546d60b2857102bd46ce1538380a3630a7c18851aba35603328d7c043022d46b61c483baa357006c09351a981da04aa3f2c7af0fc923f6251855291cf242c47347ed8fda23f28d3c5f5008a0fc28d2c8bf10ed20a64868828a347182c8cc51a181de0e028cfc04105aa045a048c1490121467611c82330701466e04680ce88130f54204519987aa102a8cbc3d5232d1ede3d487b6a243033c00d8124913b448444e51978c32102a0d2c173034946560798124a32703b40925191821a041c012518f829605828c6c1dd04ad462e30a918987aa103a8c3d16f0b3946161ea8619081d460e0b98619034945ce3409172a30315b42478478a2ff1a5c36a517d894613623ffc8ff0ffd226e48f889a91c323fc470517b8dfa1cfa426c56d08f11fe63fc884ca2f315bc8bbc7ad0f8d21c64868870a2eb18640d148ad923e22b28b9c49108f545c640f88c2906b244c41a516fa232230a459c8cb116545b6424890710411f7e3d787dea2d721c448688daa2d30a141378b26a2cf1c4c1c787baa2cb18940bd9048a2c7191c34648f191e21b528b0c849120e2452321c1dd04a5190632085b10c85457e2de85c30d7945762d885b30d79456e108838102f20a6415e5159904a24628abc0930caa451a8aac60f0ef5454e36b88f1923a247c47547f58fea23c2894c3912251454688a890ea29f1eac2c5869d0f9d44ee1c6913aa29b0c648a5c37504b545260ba81770701451e0ee8214a2231eac34e9110a28b11242a94b61850209fc5b051438f5a1a243e451418c4a1b5a415c7a9105544fe00580cea27b016c067513b8f5215a438987baa27324441dc513790c6207e489881ea26b24441db480b90d2038c3fbc7f71015211e4898846a2670f5c1ec8552a263128425e512f894213a2896c2c3224944ae32f81f8a25315a432f87bca24f0a7c892c1dd0701448e0a1856902a1444e3d483330e260edc3dc8911a232218a3fdc7a90726197c36a88eb11da1fec3f8889b12221ef42919112905715a43dd46c58be20fca361c90b1055035636185bb0d89034e069801301a9233e49483b710d71fe443548438ff2210a3f4c7e9119e16ba88ed11d0fa944864798924a23f08c488ec925107f23cc41f483b923e20ea88dc6d50f7a23b488cc9131221445e02980cea22b247c48e51138a4e1232888c39d0b161f541dd910f923a247c43048258fee2092886c1430136054c071910b903e244c40243bf8b0616721dec3bf06aa0ef22d0c44708ed167e2d085230b3d442619383990779) (ReplayFast.packedGroup 6 0x18342f4935190ee06840c5824b03114d3e2fa818aa69b0dbc10a534b887601fa9a4c6ed0c794d1e2fa8188a68b08240c4440b80b2102a9a1c03703094d0610b828ea67f00dc03b533d89a6045a240c01b022d11ee23d853b09014cee34086f2a673093430981a4899b093489544c7899a131a99bc71f0b994cd61e28164a667081c3259320a6630e941e3532f8b36215c461532d81da46ba995c29f05ad4ca630b81a0a64f0a9c252532583ca173226bc4d707e94c8e3279321810e079a8b5d16b0c554c7e2ca8162a63b4574904531b8c0e178c36d863aa633178c31d53178b2a146a98ac6e32411479e02a91e6a6270eb41c053118b2a0582987c20d0dbe0a42986c56f0f914c2e2ca8164a613015491a53078c224622982c42b00fd479e8f38076a607055404053018ada11da084c10901ed4bfe2ee83e2a5fb30f497dc11d18214be62f383f0a5ef18243cd863ea5eb00e4979c05900f14bc602b807aa5c718243ca92aea5730a9407b503fa07e414481e81b3208d4a5e02b9166a50b09ec888525791b218aa362c4d70d89490e02c8408a3ef1124048514d875645328f8c05523fa479e0068126a3cb1e7c26c51db811211948e851ab8bda0fc281fd1ab209206bc81f51ab836e072481d5167847a44ae30981a0a253186420651218bd647da07ad13301e944363d491da923f0e44886491380764b8a486c3932485242e02d91aa920f016c89048f3872644aa236c3d308d923a6029807691af181c95c41f18d9a07c246ac5e32509234e1e9925691971e8c94b4317879a0c5a464c7a923c922fe3d691f08f8f1f1c8ef48bd8b12479a0a8c14302a11efe3d487be82fb05a40be41538286054a0a6c1430299053e0a1814e87bf0f2c1ef419382d6064a1fec3cd07f91f463d587d08faf1eac3eb47d38f561f4a3e7c7ab0f9d22ee3d4912890db1ea48b347bb8f521eea3dec7a90f791f563d587d490a721b4429482790da209a40dc86d10352036436880c9153232c4644897919622a2445c8cb112d217e465888a9033232c40c47ef90be1fba3f5c8bf0fd521fe45f887e912b23cc44a488991e62222418c8f3106120264798808910f241c4434849920e212242bc91310ad1f9e48987e69123244c4484859923e2162427c91f109d0a76474829c8ffb24343fe40079216001a2d7c8d70b5d22e646a85ae916f234c2d74535917614d242dc8bd0a69216645b853490af22e429a436b90b60daa422c85906d51f9e42b836a853b211414e40078fce001a3f5c7eb000d1fbe3f78006a5df170c34652ed8c22101a2ffc04d0bfd4bae02a929ea4970f54925523d82e248f2909c173242512963d884a4a43b014490e51d187ae47428ebc7ad23ad47561e991d4a38701848e151b980ba46e207bc14701ed1c263d8870883cf05d40f347dd8f5e1f723f0c7af0fc11f8e3d787e2834305cc0d0419f82e6067a225c3d70895056e0a2815a831b05c40c6418b82e2062a0c3c171030d06260b88188833b05cc0ce43ef87a60fba1fac3d307e9194e3d986528f8b1eb43e247c38f5a1f0a206c3d508190aae0bb82aa895f0f64257418582e206123e4c7ad0f9120ae1ca882a87e30f4c1f843ed87a60fb2280c6150a0149be030926e811705d404551ed875a47b28c1c0652305469e1e991a6a28715e48a1446d88da0fc2974c37506de0c42973c0250b7e0682972c6cb0c554b8e0aa811125c3006c05a52df80b24b763089198a5b7191c34552d980ae01da945c5ed25154b5e14a9125052d449e02a807684970eac89341a380ae05cc9098613048e092c0d152d580ae49e2416c85f10594b4e224847c8347068c968c2f507014b3e03b92cd80160342965c039086a47f2964c60f0c8e173289fd13f00ed4b1e0b983010c2e067a93cc17324f1492630a9248a58b230c451c91311454b0e89b83b481eb47d42a980f5095d135610682968993135426443e387960f8a045c64b0115103e1ea840ea583134428e440f80ca103a95fc05f23111fc63f888a2a4f3185c93c52bd840e0e028c2c06523094aee41685af10be235a263c4c70aa514061ea80630a0210328e6c58523994ae6371863ca56f052c95ac3b302bd237e48688de8bb3177425b871c83e307c42ec8451252149ae2f384d124d5215648f885506d54ace1e28296a4f7182c93d52b1846e0e02957c6fd0ef1032e24280cb0bff17fc24283faa55b170c36052ab806a01e2205c3d50c1610b4205517582e645d2954c76d06294a9e2698520a37b05cc8de43f387a60fca43ec03500ed032e0658801900221f2952c5b30d814a8e304863aa54318ec2e681e50d62095a94fc03300ed4a762f2863ea53700cc03c5299886e49fa945c3d3007e4a2a94bc2d309a61d1294ac2d306a50c0e1818350a5270b141c052918c8a19a217ec2f705fa07fa947c15502bd4a362df85c100494a2e23a83f088e711cc2328552a4f7179c93d528982aa00ec05b408b846a080404581e6a50f1d7c2e652858dd218ea186c307061a0e02941c3c50529234648688d10b5d47de8fb868e90ef05cc0d147ed8fda21da940c60b084249fe2f3863ea4fb191c347527b884218e293cc301034549de1e5802b07c549d632386c0a4e71b6c30386c0a4d70f4c935527183ca0e02935c04324d549be30691c2a4db0f4c2f3926b88660fca934c0090032)) (q (ReplayFast.packedGroup 6 0x219a6e6cdd91b9a035c6d85265828e0514932550d828a057aa85c82712361ef2a84c5e30c79541e5f580c718b553aea758ea4a94f0404a534b598c8e49ca575cb5915d6028458b55058f4a18eaa81c71f0f8954060e38e6aa9ff05140b054fd8f4218eaa7dc34505b5527e020949ea9f3170c34954f780920ff2a7ac147028a010408954f38c8e4852a78c17f042153be2f6842f08d60fc2a73c68d29ce1f12946c14702924a32a76c34702bd32ce2dd8692974b2c5c5d2809d1965028e04180d9014553ae0a285a702c1539e2f294e6a9d3114420c83e0a9cf1e7c31c48e591ca46941f054e58356367aa71c1a720ad53866e684511cf5537ea6f81a7037a366aa6fce190362365a0f6c1ed141a25ac04e893a917f15d445f54dd85a2061aa6dc0a102a5536633686790b99535e2be87c522ee1c7ca6454d58f6619342a954d382ea05cc12854d18aba4fbaa4fc2d5293d533e0f18256a99b131428d54cb8ab25152a64c6770cd61732a63c7270e721732a62c585279e472c2cd54c384ea530603780e6a23b075c063911ca97f16f42d88744a23b098c1d186ab223952f633e847ea9771574a5653cf87424f3aa5cc55d295a52de8b8859ca96b167c07194b3901a2332a58c27500e701cc07354af8be21b141f981fb815e056a0fbc1fb06b207daa56c3910136054a868d0d11e96105486d54ab8aee52a639687c4a94f158438c87bf241a44c2a52c6490895528e9c28552a94315f48bb549f8be60632a4ec3af29371d9c12cc5910fc1095612c836f04a923262ac91871191526635b93dea80f4ba412953db8fa64f6c1999406a92f163c9efc3af0fc522be457911927bd52563558230a8cf1c4c1c9865f0f72245448b8849106e519aa49d10f0fa552460498458a23f1aac88f87d6a91f1a5c0c783a704a552362f98188a917185c0cf54898ab621b2a43c1d704c62432a42c4ab01ed520e02e819ca90302840fc547f8a0244a41885449a8922452a3ec62504ee4282a3dc59123b151e61c5817b066e0b02a3bc5ef0311210e11888430919501607c9404a73717ac9cd868ea8eb15943de516584ee4592a39c703095d51c638293a6a8df1e3c9ed87d2a8db215441981f4a8d7413c85194698bde061a8b0c7690fc10af6389886d22c20af2a33c27702f607d41b382bca8cb1a7c3e854638be617bc3e453cf8b0a4f3aa30c1d704ca07e2a2fc6650aca1efaa2ec5651191516e4358898a8a720d44239452a8b31adc686545786be0afaa2ac44508b1514e0fc8367057d514639787c4a4fb17ac93e544f873a23c634e858b11e151365fd8713057d512e29584bca893229425e5447832a48da3f5c7eb117119be33d866f0b9951161ce94138b12504aa21c39d0fa550562c59414a883246c9ef543f8c3a1bc2a1ec0c71fbd43061708191065a41b4a0f90c0a8770e3c38c87baa87322cc27453f791e21b5429693f711d92476250874f097a24743e9541d8ade163c1d691770fc21f8c339941ca86f1a7c3ea5435853e0b6aa19c54308f950c62f683f2a26b44d43dd53c58ac21e3c9e287baa85f24443de542d8a9211f2a15c56f0f8950a69e08452a84f111422954258c4a1e42a11c38f27da1eeaa10c56f27f1507e309819ea83b183c08a541b8356418aa0cc8271155505e4358908a82b1a743ea54138e9e1f4aa08c211281f17bc0c5540d8c4a0a0c36c540b8caa1ef2a04c7f50dad501e38a878ea80b1c2c16d540383220bc2a00c7511a594ffe222848ca7fb017401253fb8d3e23c29dbc65d0f6d081e1038381055616d49db53f98cfe45da478c8f10fa94fde4488458a7eb183c3bc53f38c2a101a9f8c6ab0fa936163a8875b1b094fbe07e8150a7db458415f53eb8faa227424653e985ba4f9e1ba8212a7cb0dbc10953e38ac21c443dd53e18b164f429efc71110554ab692f860f25594f763c793db8fe6248a9ecc3a704ad4f5e2628552a7ab1d6c3e953d3823a0bca9e8c3a1279f1d443e953cd853621529e5d3c308a94f26303863ca78f18340cf48439086227a9e2c7f312294f0e44a8822916722cc49353c1911624629dfc5f3030d4ef648a87f30f254eee48b889508b14ee640f8812a76f170c34553b5808206129d9c11b0e960c4a9d8c5e9030d4ebe0318408a75b17a49d5c03703114ea690c8744a74f03bc155537fa6fe0e0299cc05d26714e9602d8126908b08c441f8844a747163c3f053a180be4b729cfc2cf01014bfe25b92fea73b17d4217846c899b0174266539b8b861d129ccc5bd25594e5e01e8188a72b17a490444f38bea13ca9b9c04126e54e4e38082aaa72317d40229350a71f06841258876a71b01042f982d503154e2e45784e4a71300fc1f744ff89fe46229c3c5f5008a0fd29c2c08923a14e0e15585b503154e060f38380a6ff193c0f3537d8b8616cc3a2537b81da0b3c08b537985a2062a279c04507e513b627984ed0aa54dde2d383c502cd4dd62d385188863179c218846c8d8b010c362446d807e11b242dc459112a216a91dc15524754dce2f49371859e062a9b7c06323454db62f083e0a6d7111c32953698c1618f29b3c29f06254d963d284390c814d4e0309352a6c718640d0536183fa0e02966d2cd00f14d7e31f86070de914d64528534a6bb17cc0c5535b853e0eac18953598b6246629abc03700f94d562f48188a6a7) (q (ReplayFast.packedGroup 6 0x42bab1dc7bd22b25372a19c537286558e61b682d6ac6f1ecc0f08380ac6b060439982d8ac67447462e42eb85d608b2b18d5d901c923ce63e88f317a558be32f81d703e9577e05995deac5b218c1dd562b83223ebab14c1810e660b7ab0bc84f107606441929616844f0d9c11382f0ac4f44643de5625828e0a8489256238ad20e54b0e8150ac4341e481682e521794f1638893c4a78351749e095fe83f7042c0fd561f9f72520c82f561da2b220aab0dc8371045586624886810ddd585ea01836704554cee248933aa45b48b40048780aac3080cab056158cf6060410b54a382b202cca51561380c20682b08c73f05b5579e082810b0049473e1d6829f0c6e473c68687692bce47b435786b306220c4c90f92150046049ab07c53702b5583604e889528a9582e385878eac1344dc1dd56078ae656a2b02c3e508f5580e385922eac030f54adc55ff8aca1994acb55fd8c8e084aafdc6a118b94a962d892a4abf3063c8d855f786ea0dec99255f586ea0b62af9c2a30e1117662ec92feabe30b6416d95ef8082062240cc81910d157b632f8cb8a39f0a8c39191ceabd711fc217847cabd30a840125409a812219aaf3c7330f4d5796892914905461732af1c1911f59553e02b954eaa170e4c2b4950b2afd5786388878eabbf15ec0ad55dd9c5e0b72acdc7752b35576e1c081d503f157663fb8868abaf094cae58256abab111c22481e6aba7078c12d55138a7e1544a89847ca64b45249928380aba300f49aa55cf80de5662ae6c0d32b763f12ae5c05d10ed572689b83bcab8f01bc072490d84f22432ae2c70b0f71570e31b86f6ab830a8c1c055bf8b6a16c43bf55bd870245240f085ccab772fb40638c5cab7301dc22055b785864d82adac03f07e956ce38185ccab6311bc24d55af80ae0672ad6c1dd29d644b410855ab86ce08b2ad4c3e508ed569e10995a585860e02ad1c10f02b556862bd80b302b60b3c10c559f8d761732acec26d2359566e3b885ccab33031c0725597813e5152ab6c6652ad956560f0936aab27055423f559190d60ee2ac7c81f2a6d56360598214ab171ae49b5490d87125174486891b06c221ac1dd5345807a4d12ac4c91b10d6551aac3c54908ed561608780b302b551d632e9474ab0709fcabd558182aa11eaabfc569295955f645d856922b252b2abdc33b077955e62e6956f032e0c42abbc2c9042d55d632f90a2aae7086410b81dd052955c60bc81f6aadf1d8c3b585ccaadb027c0fc556b911620e2ab4c83b10c155860aa82d6913f203444f553d851206040ee8212a9fb027ca6154fb8d621ad42e651cd8f564732a5ec5772ac1032e02680caa86f1cd4a7d52e5874650da74dc5f925c939ee73d8e9a87f71834a7e404980920feaa53c38f294d44762c5911ca8cf15e4a5e4337866e519a9f7c38d27dd496e01f925a853b05bc14e54db8722536a9eac3a127a953761ca953ca6db00c49b6545f8be65372a1dc56128754bfe01792fe89ff184427f52498726517a46ac3d524910c5e30688d4809f013c18b51138712444aa99c5ef2a6554b6166952c89af17c426b5347808a4d1aab3c57d0f8944a60329128a47b011491e52c98752476496487e0a9b7159ca6d55658aba558e1c6859b22e25342ab0ce2f0bde062caafc10d02b553ee14f810f29f550161ca8569103e44640a89405105555762b080ff072a05429eac58927a9556e3b1876b29b155662c4839d0e9e524caa355578b1e0eb43f05555870a09e41da54af8af652baaa9c563295954de2b39536aaa316142cd554f80a60952aa6c53d02b5552e2c095498aba166aaa3c33f07790bae88a87d50fa214bc1758854aa8b0e8460851cb8b36472c3e955438a4a148c1ce874f28721f4aaa0c72f0f854ff61298257010a4ff29f3d3e705b154fe1c493e2aa7b15a40a9553b8d423f7a264c043099250c2a9cc68923ad54de04e8152aa6b0ebc35b87dea50f1d949435533807a083c0c6447188c611c42a955318bd653caa97c3af01a51ab632286acaa5b03bc9c944d78086135a972c5d125c954aea95952d039606e47d6552d9f8206c47d9552b9dae3b640d98edeaa4f3e947d681ab1db1499608e8c1e9d17051c0a492649cf73a2c2098e7aaa031a0405b54e580ba488a90fc019243d537e2a383710fc52b9e08080ff15cd49960b8803d004911ae2ea83e0883b10742354e5ba30e1ef2235c46b234d393e72d81cd0396393a72dd5011cb538be01e95269c3f537c71794e51c3d39ae03081269c7b0114a8c4e3391f61c72713c6df1c79388e7118e271cd5388e6d1952b1b69366e7198db51b3606dc6d14d979c46365c6cd81a91b451fb602192648bb31fb42ec4e3d8c2608f493a4e339c7a54b2711ce23038206d470c4e239c6606ac7114e6b9cd607147114e27839a389aa96ce6b037238ca71ec1cd036a38f2a95c1c3039a365a713cdb50382389aa94c6e90c1a5422a93c5ef041e0622a92ce6b1c4e06a471e5523aa46070c0db8e18aa47388c0d68e32a5471e6c9515521806e5462a8fc6e90bc61a3a9b4c6e90bc64da2a8ec147029217142e38024a4ab051492a551b8c1e1b02a8cc20b28ed4de62f9937887f710541fd55178dda4d92a8ac033016d090e12180d2aa2715440a2853f029202ec05a803f08ed54462b483950f794d8e0329362aa1f15a43de4dd9906e) (ReplayFast.packedGroup 6 0x1bec2ec5049adea4124a0d8f26ae0f0b3c0ad56f5adea06e40e2903aa7d7449c94f8057063123862c593ea91bb238446e57058ac60e1cb81c0ff02a15b3eb6790c2ae03014c02b8250adff21dc1284cf399e60592b7ec0d71e3d5bbe3a8878e85ab0b54b4fc20f02b54f9633f93e5078d51961cf946499e75bbcb4f8cf329fe058495ec7ad0afa559c95e94a0adf7189485052bd85a60b1c95e815aadf33cbc83481ab209d5bde16196d6adeb3c040d68f0eade752840b056f181fe44c2b77c3c12d3f5a7cb56c3a72d5959d60bf9674addb16fc2e286bcad6354e43d696b0adb721f401a8015022534de1958d36ad3f5a7c1468cf30f5a54e41e181612d6305142be9567294219cc1069121059a056a795c06f1e555a7e1e383a519e60584a50867f18362fb48f9819106565a7c82f56a98c1a18eab4fccf3031e067ca0f94832b5e1834b4f91f32d515a7e33f86f0ad1f02740a751f384d20a0c6784cf399e647cc1d38164ad1715843db5679872a54dab0fc1c7039606c48365123872a448a7cbcfaf05d23e5a8f9c16519e60f0467983a52cf2063c8f9819f290656bc30683a517da56ec134961e8ec312a43b087232be559e667983a52d6147ce1e18cf399e60592896c43d00fd33ce67981dd050e44b4b6d8161028a59e4b4586130332116c911821123e656b2b45c343069205cc14381dd10ee575c00c80572d1e126cb76968b0302084c98d90572d3e06f484f56ed8f6636d2b4fd69f2dbf3d540df8f0c9c9f370c73281cb1d5936d632395a69b3f393c6da8d9f0392368ab45d68b242944b667982872db644b467954f188263d1a896c1dd02c2051412894f100a644b2a78c161028a0774a78912d80de5b7c6e1912cadd701bcb74cf1d1e5e06cc7aa56e7853e0c3ab6dccf32d5b0a1c1e34cf399e65ab4b6d81652dab0d0cad796d517d95b96038813eadb75b6c0b256e39e5e014c7e256e180de09a40c896d900a656ec7d656df9e3a3c340d38f2eadbb3cbc7f6812f20315b6eb568343183633cc0378bed04d20644b6c807f08764182b1dc3950ad258eab6cc26903223c3ab61d6c31cc95b5e1028380adab09a4b3d56c39b86036c6f3565dacba3cbaa80d50104215af688a93d4ad5b059467983c6ad57394c6d281c91b6d59c61a096709ca7368472981cd1cb95aa6add961eace301bc78f561f9db2587c0e68fc0acd7482431d86090fc934de1a08d36ab6f0dd410855858686059299ad6711e3933ce99a8cf2aa9b56dc10491f3859e55326e8c5772b0933ce0b2828d19e605cc8f9829f2cd60c4c30b81a10032017402b8dd0ad1b3b5476d81c31dbd374614f968d1ba218ec0c085e505b13746b46829f2d521e54b1b82d9041237446f1568d853e5a34b1b96a92cda0e0463e8c7f03fa18947aa90c303824162b54c29f2d515a3671182091fb637466e080d71ba159ae67991f3053e01848dd81a10b7e5aac0b081452d4e59b41c081fd2cd6488240bc809102d59b673a8ead039a370aab0c5692aba03fcb6151f399e6067cad794830c1a56ec7edcee31fb607347e64cf3ad620a7c18796bd2cda47ccb568cf2a3e75ac414f81652d7a0a340b081452c6e0c3cb3683112d1a1ebc3b883812ac207f4afa95a30e7e1794b6091f32cb7596c7bf568dad1a31f2b56c06f2d595a3663f8c830d3e5a32b5ec29f06220c3c3b1876d0ed60a7cb1a966d02c20514b1b921f024e5af4011956eada73f349678f3cada318ec90486090fbd5b3e304877aa8830e5489188272881592e34b964aad9b188c36b500f98e60cac08e900ead63306c5f696c72d615b2e2578552ad93537488580dead8f064460d56c5ad82430ab61d41922615b06b5781b7036a3d52b5fc3a328255af68a4806f1b851fde3fb88409aef1aac6bb56bb85920e02b5cc06f2d495ade0ea8230ad6b03547ef56b383225ac61959070acdb0154b368076ad5f41c478e81c120895ab61a08f3cad574b64b36c17f2cd95aa6b1a956ead4f05fc08582d6a59f014c96756a583220cac78856a3853e1da418856a18d2e1f8ab4fcf2f00ae53c6a78807691eb039436b880d901a23d2b4ec0d31f5d5a6e0309166a3e739cc7e6838100b647cab4cc3a7078d4f9e0c093e6ad2f507ca4587dead2b015c994569384ae0944309969180ae21daa78d29f29e15a3ea9e86b10d6a5a2ca7d568d8c4a0d0486190c70c0e1afab2cc32b2cb23cf2b45c7b12bc95a2600980b6ad0f0ecc0b25685909e2042b41c06f2d030644b3fcf2f2b5e41a2b3ec58925c959ee0378f2eacf3577c05982cf042159de9289126aa7b19eca9e5675815a0842b39c11b225d4ece9d9813eab4715dcad152578fd2495ab38cf0d035a3d52b37c399064e0ee2b36c03505ad59ae15080ed05ad59a615082d8accf0dd416e566587121eeab31c7770fc959863979566aac30514ab08380acbf19fcaa0565d9ef2035c7e254658ea25192113c2270fa1596e06b8f3cacb356bc83856578cc235bab2ac093013e056c2bd8d6eaca71a0410c55fb97da57ec63e56518fbe16443bf564f8abe218c4489454ac9b034c7e2564b8e961f92b04d6092a6d59268998114ac8f19f48eb56458d02084aac8c3872a6d4fc62c593f09253564449456438a72152423f562d903e09e4b16564182ee57a2b1fc28903ba0ebc35b95352bae185c321563d88a2)))) (q (q (ReplayFast.packedGroup 6 0xe4c63e865f13c2277463487330ac23dcc3de8eb3045d5cee3328d6aa7834f040b2571783c602a48fb56c78172056ab4ec51509394f06640806f1006306c0ab828b078a3b140b08c7d0cbe317419593c11e7a431485e8c4f00fe54840fd843d20aa4b6486181ad20e157162f196d0ab0b17a42f282de90075c5cac2880302c955d634895751ad5524e1cc91090ea2162ca4952a1873a162c1dc910f27a1200eb8b8803078201bcb9d834919e631fc9508f2f00fe31f45e9947d25ab10f484f52a1ae76055ca9a86b71e5e4b54129825503c6445a851c11d18e5200e640806f19e65c5c1a48bd32e7631fc4018c7d0cbe51f4b4e90a290075c5c1a481612e7631fc40190a90e225714797807f19e604b4248909e9007055cb8b834902c20f04a7f973b19e62f4c1c989e105a20b4cb638e65209e3de47979149253e014c02b825520d21ad40d68c1b1006428439e872925415cee6799736ae73170c2dd877eae6f09d45e941838216060c16f5735a7be1f7c2c886170efd5c6e0308254ae3324a43ea5717ac5e0592b87c17502e6094ab85c5910fc95b86ad1810f11e5200e641880318fd539612b94e504a5534e06794d2adab0b5c1168188ad8f024c04f815b0af6313a938c5ef0d191f5e3ad87d68e670a7c39987232af149063d99270845f4904117569d8bc618ecb19c5bb0d1958beb4c8156ab831ec4ae05603a44632e2afdc2750506330a65cc25704a22ee6309887691fb15cc47e4ba797722e9c04e8cb8abf34a7c019801301692036073880d0da93dbe7928fbf01ae3dda5dcc09b17711c3638687e883f715ec0fd4c9790fa4a7c0ad415799e6055c0b08165192e0f141a18bd317da5b5460d806f03225b84b6c887d253e056c7b7857b013e313a9e9c75327a5458e25184d90a0e4a2a459c8b309c945861748138a23f0e141dd5085a3ea1cfa7eed3e30f72580c6344dd980e25662485c735245d23ce116939705ad200e3a8832f278a31a2175c3ad22c108b616b85f305b508ae6ec81f882af0594679822b07520f1c148816104560ea41e381572ace1cbca5088bf0dbe47642c8851a8457055c0b095670e5e33cc5f6822b2e2e31fc17583a518360cbcb19422b82c22fb4b8781572ace1c9c3978cf32c8e2f4c13181d7045a31fc627809f00de0d04add80df1006201c41d8815045604fc0c7819102365b9c60d422d84c652841d289dd1906278463f8c4f18361d44a64809f065e5c6491683c3210e3ee48aa9085210e08a430b905e82af055c679822d07520bae14883c6845f0b641c0817903aa07d2116cc8119e605840ab8bd3045e0e4c5f6826303ae31f4641865f0d3e242c1168833121e23ccb4e87bc845b5c3c3d4911510760bac3e8822d18361d2cafc490b8d3e075c1c987a906da0e9416c8c1b02f20bac419962e845f32040b08157223e0ea41e3825d1d8a1c2c679839317da075c63e95fb0cbe56ecb63883d046208bc1cf818f183647b4b73890b1fba3f7c2f59162ad8f20d488c88f30f7e5a7604985612b8b568c634511f82ae33cc5e98bed190231f464182630726197c34f95c5122e1fde3fa86d482af058467987f702ae1ebc1d480d32b76447c5f6829f2d2e306c0c8832b2d39447e0a282d905b657c41c085b30bd2079c009887d1fb5055e3fb815717da33cc7b9806f053e306c0c896589ee70b642f795f082af3b143fb8cf3192e2fb46408c832e1e055a76dc58b223d055e0b08bed03ae33cc0378edb053e0b6416d95f100824d1c0aa81570bd23dcc627847f2b76317422186ab0b16210a7b9c09f0cca3e347be8ecf036e4b647b94edb80de2fb460d81910656034cadd8edaac670f0c84454af87264f8a924c09f0cca07da3fbc161028a1c2c5f687f70bd652bc3d783a92e2a452412e86df01a656ec3ef86fd1d8a075c64089e12492313c33694d92e16566c30b8d372c56306aa57c7f70caa2fb4762826303ae320464183932b8a243c41d949518b9403e0ad921f24691fde6798161028a1fdc04995a3201e1ebc1d48ec5013e313c2bd815b059a0e04aea847d08fe1244a57561babaa0e02807cbed1d8a58cc6414ec599e62f4a3fbc7f71d8a2fb463f806f06823cf47bf83c325d600cc96c96e72d8e41c23fbcec504ba2fb43fb872302c22fb40a287af0752526c8a489e12e161abc68696970252306c0c8900e8fef33cc5e981d7190601bcadd8c5d01be1fdca4a4ec597da0f1c1b683a51d8a33cc5e9826318fe306c19790889d8b1c2c0b08cf30e66586c5e9973523d601fc0378ec502aa02bcb8d573583ae313c9248c80ac3733cc64b4fafac3607e2175c3a310760baa76dcedb2b5e3ebab99c39d07755cc604380b4ae5f0d04b96c06f0281089e1cf9115109e089c42a572ba82a32eab94c53d0a9e11dab93c76906255c9648883baa92b0e8c0639494ae470d047af57218ae611dab8fc821102a04e2a20c0ff28815c761a0813ea4930e4c92492412ad95c6e0c482d69a730e7c1d18d38ae330f0c7ba571784e2098c661561dac3a55fab8ac3a9078d5c4e0e19062ae23026cb64570f8746320ab86cf111dfe070c78c570b8e66173494386b30fbd325e1348275192d5c2629588a309795c0e33f94a081c7031c0715137a26e0ee29fbc27107461a7c9fb56f5a216039a9dcd3b902815a262b19702a8374a7c01996888bb3) (q (ReplayFast.packedGroup 6 0x35ba65ec15702f6346caf64cbb9a36415264fd5fb02ae058464f82971a9a32a40bd946b0caa197ca508d50993f57ec0ab957529425f4c32a8cbd199e05ec6618c9f074223c465d4ccfa8d60f146819054997b55d4ab3871f0e56055cbe98cf10f5a1ed40a283a5068e35dc667946d054a5f5c65e806f02020cd47fa8f3d006a045abebc17b2cab0cd482a5575afae2f4cafd815702f65954ba78093013e5f541e295751add5f562bd815b078a4ed4827574f878a5dbab2ac17b02ae340caf6d74f20aa5f5404993b52caa056c2bd95ecafaf2f4c1a3815702f65f5c19a974f20aa4ed4b2a57d782f60d1c0ab8c7d0cbe0cd4bead0c528d24152be9d3bf28d21f0abdcc87d006a005408b55db8126576aa36d14924820e048ce957925d248dc00c80231c3b1db40934ccfabf6055c1488d771902559ca5093bf0caa2f4cbdc8ccf0f560e2c0bd8e1d28da075c5f657d18e92061401b8ec69aef0e946bb57cf841a056abe2c65f2f895f36114906883b30e0c15f409583b202540fc565780820842662d5ed2cae3312be5c20d05254fb61c487bc844f4454113852f27a11efe9f687beaf9312a42a9520b8c2a482abe3c10122615f1638987b8af871a04ac657c18d564ffa3dfc38f0f7d5efe28a8496af7b16f427a57bb86420afa240c00b09015ee614d8c1aaf6f12bcbdac5930aa55cee056815a855f44643dc88350fce0abc0fa4d89abda35bc66286611b1157b6b9d865d2bd95ceeb9d8cc2ab930cc4ae493eea9a7007400b94d2af5b15cc23f97ad08f95ece2f88744af63084432385ef0d151a6e00e80170199187e34d861f0dad5ebe00d801501a15eb61f2849c85e70c8417951fb8e2a44c241ec231108620f429787e6a2b70e3c8ad82151092195448a91fa88cb15cc2a9846509b15eae32a8218a79b0e7c9e6516da2da4fbabd4c38102f20a64ba4c38d01fa5d249f75755872a5d52383c70709560aaabd3c67f2e561f0aa54c39d29515e9607c82baae330a9c1885229873a5c623ebc3a10fae1d6c08e9228af475e7c84f57a19fb2427c06d8f52af3f3e2c06e8f52af3b0a14888579b9ea64004bccc12f20595e5e2e085c70d795e562e4802305555e4e00d80b6a8471c642b0810128455e4634f95bb01a603547e147d78b121f5a113c29b044d5e3e3a7878eac130e1cb04578d871e51d2bc5d75922b250eaa54c331226e4fba6bbc347078d33c62ba94a899cb35dc678869d19c935de34f8d76aeff0474bbf5787854a0c4a113c7ab0ea2089a199c39d06660ee2a33c861222a504a405c80b077934661e983d72e7e519a689c5792f0d342e6858d131a315e2632a9176af0f1a0cbc2c72b0f91598e1d69662a66f15e48eb87c50ce21a0c99b4d398c161732396c72d0f9133d600480d0999f34e466783a119e95e0e21d851eaf035d84bae577f87421d6c91493d4aed717bcbb5577d860a0942b06d60d122d5dee0ee91472ef3084cbbbc03d2eeb17a40c55773854e1c84252577184664ba2bb7cf790e92413abb6c1c521015dae01b818aaed309d4b8857678bca18ec2de8740aecb17a410c560589225812bb1c1c11f515d86413891b2275346e19a83411a355d7e24e90568e631cc43908774aebb15a49f7575b8c1a572abacc38d0ac6040c0a8575787320ee2ba9c3950ad2207c88c9752aeab59e48ac9474aea753748ab87bcaea30e84a0a4d13a222344aba7cf7f0e924152ba6d3431e795d2e0e290c2a69f01149a757499042212415d574785165a62681c32b066a340aba2c00d002a01dab9bc7310b995cae10a821326bb00f49ae56fd803a003c05b56518a8611e2b00c03d00760b5aacfd72b19854ac6ba3851ea01f3dec79a80d71f8d3dd61ce941499e70e140fa4ba79eea5bf47dc47758d72567a0abc15702c908be41a81f882af08bc0ab83a72e6e1dd41e294ff02c2559c1639241045e15f4ab382d302b6528439c8cf30d1e11bcafd909e8eeb055c1d3822f0f5a33cca7f8ba7078e580414f91ed256249048ce81610f8a5b9c1888d370e4e1ce43ba900eac03055c1d3822f174e22fc3d694ff22925cdc67981610afa5984a5095670e4e1ce4b6896510d1e07ecba28375059a056c23784750a425d1cb0086bb2e6a096ab00c7390e4e531c90f9600ae8f488c02f805308815d1611795670e7252846798157074e1eb48a487272cc2594434781fb078e0e04b6a823723b216448df562f8012044a5d3cba7053e08bc679815702c215f4a7f87ad1a6e056c08581052c5e46744f083a7053e5d14b73872f0f5a0e040f19149004a048c8df57459ee61f22ba1c2db00820b62ba0c3a111e134de0aa88f2974f5cdc1178cf31a6e1f14ab38579174e02ec24d8f8aad9f004c00480b89a6f08bcb9b872f0e4e31fc60d8d3718fa320c3a890cb0c4a5b3ab28c3a70b8a16ec35c965125914ac61d385370a7e4ac48ec573f803e004405a573d8e7615d43e4573782ae0e9c14583c719e60584b9b8cf3045e591c2be956705a6056c096967aaba715cc23f854909b14f06208936c9a4f0cec1958d269fbb3dfcafc8f3c845f08bc6404ec58b7e183cae98024900706dc78e422f82ca055c9e0880306860a2c0b0822f19e60a7cb708ec5072631f432f8c7f18d23f7431283410e224ef2117c15727820a7c1d58161028a4904679834310065b84145825d1d8a) (ReplayFast.packedGroup 6 0x2c9e5a78267164d42deb1e90b6ab9b17b41f655b58bda56d2ae2c36d05b956ee01a82dcab670eb43b89718aaeb01649ab550f813e026c5c95313ab361f92987c7af053e4c4a97bd6c52d824bdc0d681c52e194bde78181b92079418e97b905f20c6073478752f7a5ee3c9c0db8f1ea5ef06e40da9080a44f17a42f292270432084c01d9666a5ab17a497b527d80b60174b7350bf8ab6156462a4cd784c6335a58ad0bf162949ce8a495e90701324648883bc962b2c546488275164948ce2de85b10e7d47ce1c497252cc9459e8f9827f22cd47ce57b826715f9459e1348be0a2cb54fc1c49138a17f42fc5e0826d15e942fe130827915ed41be5e3827515f93e564e389a528ba27da713d45d161d35a62ad85590aae35a26c4c2db0dfa08b4b084d6f9152167a6a7c38507122c7268dc0710835340eb1883bc962b09a412f8b148e431c84b9b48cf873a233ca09472d8aea1cb2662d56724fa528263ed34728d21d2423d463582f609dc82742498aea47a43e24207a412181c91941eb872a207c88c94dd2a1e024cbd541a3867a42220c2c16502ae07ac1d48161028a1ebc0c282490c6a0d3ca4d81292146331463e8283040e3e64add81dd08b609440d1806f1de5081e0b08185049218d40f583a9069e526c66281e9028a1ebc06991d303ba56cc1c087df25aa55d410882130166081a662d0a3025257ec80c4635878a09260c281eb02c2340c12495bb2ba509261d483c7028a09242c887e123b2340c3d782370702342cba2806f1e79092668181292146408a0c2c1eb075205840a287af0c6a346c6a781850492077419bc38105ea0942124c1eb0c6a0d1c63e83a91a9e31fc12495c528d230148b28bd284930584a508336830b07ac1d48d4f0c6a0d1c63e81852b8a31fc14196fa830b05840f58d4f23da18d41a38d1b030a0774bbd914704265634056818b0bea126c958418582c252840f583a91a9e18d463e8d1b028a1ebcafd8cc51ade0934124838105ee06143f04d6f82c2353cafd94a103d618d463e8cc52382476418081859ade002402981852df1353e1e286349a3718d48f983c52b9918d60f583a90c6a0f1c6a7828718fa3624ae28c7f1a3618948614d8982c2528463f8337980a2f4c19b8c809adf474c2a18537019e488c0058f9502b51ae6183919c8c6b05840f583a9078e353c14391ed0f5e05143b48d0d2ee21ae435d823d07020c54b8c82a5024e002490f818518fa35bc31a8335180935be2f185eb0f4d18d60f582eb0a861da492381612942389c31a8d6f093a362485b4e2797a6389c32f8c809c4f41bc85f81ad20a5353e06995bb1a9e346c7e64d4f82c207ac8f683a9078e0a44add80d30ed20bac68692470a86353c7138315062203cc093800900aa459c987864724e6056c99e87a6a2cf05848b3849b1dba06d47d851678166577c7cad7ad022d389e14891671c4e184c00480610d8216cc327818b042e02cc0aa849b1f2a04c47ce4d4f83d60bac2a18769248e34340b083a9078e0a44add80d323da353c05995df2bda0c54188923501e6002408b969d1f8d57b68b38e27002a5eb48d7847eaba701bcb6955ab828a56aaad9c3a90f5e474c685838103ba2f4a851d0a3183556ae2be9648ab3f17cc3a040cd8d3603342e652cd80a64b32abac3af028a1ebcab3872b0e3e45241c097950ee9557e00d800d2d8d4dfe2be97cf2941426600d82a526fd33163488cc509364262a36c131200151aeb2d8fcca27f014c89f4cf5801633d296ad2d5228e17bc0c593bf8016002406752d5807a488c8cac18b002a16d4155515b8b221f8a7f6d1332b66154a066d21f003e03327e4d68d039a5d8a731cfa71f920714b464d6f8c6a179c24e84769adb474c1554d6b85560e026a8c6850e561f0a6a7d5bb09363f1a6a6c3a92da217942f187c29a171c141554ce58b16031cbe04245848a0c62196c191065a56aca014cc3919e4f52117c22f11d907ae0f58c82997b5c0403b41eb82ae30140f58164993b06e4834480d8aee02b4aaf42b1813a5bd4a9b41eb83d632f43d68c7d02ae05840a2857d2ace528432a82b1193a07741d38287070232ec1e38093069e0bd4321806f0d2e0a0c4064c9d856231f40ab91f318fe346c0378625193a0f1479790a125aa01fa64ec62500de3cf4861807f087a42f2158c1eb197a0584ab3857d028a1eb40ab82b103ba0e9c14383811aee32ec64e9392856307ac65e8cf118fa0584a50857d028a1eb40ab82b1040208341e283c30702056c0778117006a01bc19a8f3c997b31f40f58161028a32f41d38287078e330c1418157069e0c6c0ee8e6507020bd41288c7f190201bc06087131e5e5b8c94f915a99870a1c6bb828300de330a667c0612329330e797807f2cee406460d850f214532f606a8ce52b76034c7ef4cbb82b64e341084c9f835a3d2a64ec0152c050ac65f691f32f2107ae0ab95fb193e0ecc0f58c9d070a342a0f5cc9f070657ec1ce83bb10c6218488a83b3052e1eac0ab959f1cc605ec827946b2ede4efc9da81eb21523fb415887e699534efca348749247a4ed4ae94c9f993e055c6024c9fabf6055c64f816119760a5c6a68ca91a9e05eca3e93b1209d32ee5e995fb02ae32f4be98cbb02f64acc8274cbb82ae32f4be9817b197532f6afd8157197a05ecba78093013e5f546b58d6d066e))) (q (ReplayFast.packedGroup 6 0x151429e8171008a4d1c2fa934f3056469c27981e92b6a482c1568611089a12c47208e351c8e390c9bc92911c8a238c37d8e328c431e14310982b0cd21e2c3c38ce130923aea334c54507aa05c429e87b30a9e0dfc2fa920b1d7918863c287b10f5e1884c268e828c431e143c587871cce612474045ad8c8a1b2c334446d808e0fdc2088e8909e6133c750441d9a7236dc3108db308da16b40238da902e217d4ada8d9d082213cc258934f055a34e46db841d11c623ec31481b70e3a36941688dbc88db05c40238da90bea56d46ce982b0c2236ec2a283d50a7a1ecc2a7837f241636fc69c8db702d6104427984b1305617dc9a782ad099e36f43c386fb0e3a23dc3f486451b7206cc71e8da0883b60ac3088dbb234e11349a381e90bea34e46db837d083a11b410a8db9307a4a42023c3d50f660df42a787b106fe15141b9853d0f5e0de40b883cb30b6175420c924b2b6a482c2e685f70c224d5c023806300be01642028d950632096c6c88d9d1b7e36ec176822902d633346658cd103261a8c3aa92baa6af616c20c841126ae370a925d85b083210442fe95751b6517f62f985ef0b6217541e5837306f2492c9ac804700c6019402c8d951b3a36e46de8d910bfa61146dd8645045261746df9851061e60e2c2ec16b0df60bb42d7882d905a064ac2dcead1a7305c42f48d38b08b1ecc3d78611308a616637286bcb0731ec43d78615307156d63d987b107aa56d2c2bc3d51d31196632c800111a15f5627984d12fa961563d887af30a7185c3bc537b80824deac28c7b10f5e1e74c26584f88264bfac24c7b10f5a6122c26c61509ee1de2c25c5d5083249da74ace930f0e3a529cec04506fa4e72750c5d10ba63abc750841d1d25567e3d887ad05a21e8cacf584985a2567ac23c5ef0df161163d9837d06e61ebc30893a104a21b1a9ced39d29de0852c21d1d3274961063a78ebcb07713ec3bc4d398f661ec41ea8d38a9d31bacc1d4e71826a37ea670c7ad0f0a1e1c73884cf2465337e670869d19bd00a601485d129d160fe22883e09c8338ec71b8e39083a3902c1dc7b30f5a60eac1ec7b30f5a1b243658db93077082c938583989ee1e0ac1bc417083239e2c1ace9930673a2420a8dc2b06312c428c582f9cea1e2c75e582d89f24ebac15c7b30f6205c41e985f50b993a467488e7d082a36dac14c5d50ba63a02c13c4f3091e4e1ac12c3492e8d4e9e32e97e885930b249d35823859e1d22bbec3752ef9608634f91ccb03f1a0437a581d8726197cbf4531387564c4ac0dc56f28a15d5e1949756b0330ea43f0581788764a6a9aec2d126b9605689296370d815abeb5781b503523c32c09c1a920d16046208807eb01f10dc03f580d84124d1a9a4c2092ba1486e21e934891cb181490d41f188a200b447281f0b01707047ab58098ae611fa494c9292885601e0d48f16b00b5e541e35803838e0704825562f802a58bac00c36f078d52dea5b814eafff155c2c087f122615ff62b8815aaeff0a6cbbf57fb84f6447ab32c9052cc95fe638885650f5212842c091dd1182230c451911909721eec3db835b089e2162bfbc38904f6197ca17911eafeb1a741df97f38daa5fc63fa88c6afdf0ce43c757ed875e1f7abf5c60b080d5c3e338936aa89316042cd4fc9a8761c64a244e639f92398a847c3a32395422e8478419082e422a791c1452dee14f479156a3868a5a8ab47c5672d1d473e1a291ce894f0e1c253558b83ca562a9f8c3a327e10fee2f283faa9a30e34a6844ff80c613fa9fed70f27f924762c4891ca8a70e2ca2950c184364302bf4c55b1cb551fe031947ea7b70e749ed5137870e44da9f3c5e527cd5f9e1d189aaafcb0e4c3dd57e38036044abf0c55b0aba266abefc39102a53c160e481c703763c12253c391094d589e1c49626a5cf05cc9735137a26e054a830cf2503564182beec8c1222a4f3abedc98d13361c444ca57d9903e5572beac4cf05b55f4e2c28b10af9f4564a2e57c180c248d2bd5cf6f01b60364765569f8026002405a55b58c321732849c4752b693cce0e281ab20e93cc679884131e65423e847841521253c8e167969e9e433c9c79084131e455e561b682d8af23167c8f083bcaedf006c00680b8aec703c4089574f834e06f478b570d82e25c32b9bc57d0f915cce22083d307ce1732b92c1b91c6139b61ce91cc9ca739b472956ab86ea0a7caeb44a7872a32ba084c4a70211129615184a4ac3f13cc104847a9cdb5aac0e381cb1cd9418eb0f9062ae330e1c0a9570d82ea084a837d45d17e5334e837827f19a52abe2ad8557155d5bee1c49732adeb13cc23d56e38ab2155c5b34e279c4e2bd2b69d1a707da47542f882dead973c940da9060a4b317ac92c8692ad8f17942f482d8ad8b179c1f94d498ea21d6c6a456c1873a478ab46d16f0f75225e25c889710d1599e4db89fd298a27c2b2dd4c70f91472e2c291caac3f587cb2d81b303923c42b2dd61f1e3206bc79b563d82265b52b08c2a12c2153e62da94f8ac6319dc33e83f4ac230de415196caac07590416d82d902e2579aafdc57b08ed57b657a8ae529b62c02af4c09d170d27fe13c826d13fd04261508108aba717bc9d54cb38b6232ca9ebc12901ed2eee2ad855d0ab22eea669caf504e641ba252c72909492d3e2ad855916d1132e26593d6964f2c9c13f826919a5) (q (ReplayFast.packedGroup 6 0x176416793b50b9e16c42f7834f0ef20c0426d934b11c639f46db8ea91c7e00ac47281b110f63974438820907c211446e74001805e11ac00086c90c0610741e680472b3e10ec74480291b6e36f42ea87870c56236c46c887110f2613c0278d931b2a17649bd84b107bd00a6000846b005e3a24301841d008e17fc2ec82cf0b9e17bc31084cd11b62364438887924ee013c258937b0102383c01481551b8d18862ec85ef0b9e0b3c01580471d521884706804f10f621c493b83e10962114404081551b9d18862ec85b1059e4ed49bd91c30a2a38fc1a9828d0c4117fe000846b1d121074756959f0c06011c2ea84cd11b623644388879009e011c0dc81cb0cb24bfc7088e451cc2470c17f80610c2653a42d8819d1d6a17fc7574659839606e40238deb1be237cc8e182ff00c2184ca7485b1033a37f46fd85ffa68a08ec2ff80291b8900be23580011d12567c3648603083a011c3ff802f027a175432c84b126f623dc6de84cd11b221e438d44cd8d92011c266862a8e37180c38d48f78962175436486030f0e12dc31588d910f2364c38dd4f709b64dd232cc13d0baa107436487ff005e567c30183cd008e14f42a583df0bb2136453a8dbd1b261e1c8b592fe87bf011c2d885ef23860f7c47b8dbc87bf175437d87870c56236c43888f930960f8c1ef871b0cb236e253ac06f16b91ffe7568545008e1d2c2a583f70a06180c2ea84cd0c56236c46c887110f2013c3ff85a73062612a3ffc07f1b2911ae09e8e89000217543648603008e39d43c581b7039a18ac46c8879009e370c01784311c11028e6dc94e91b4100be01b843b23f90006000841d0f661ebc7568eb71d12028c73286bd0c2600ba051c0a31d661ebc8ae80470ffe4d146e9845108d621bc43c804f1c2e29d455b969b1c952ade0dc91271b8529d63d987b1002200dc90a88e39b8621ce0dc8e4a8fff009c01681890412374a266c74b0fd2567cc1740a38baa011c3d987ad1c5e17bca74868b24e2374c732844d03d200b41f088730ffe028c6f384cd005f06cc7254001827a000436786cb0f9a3992000c41d000216c409e8047005e29d4acf88e31ac610ecb364a758c06107402387e93052358c315843b11b629d4b36402f883a00042d8813d0c061d2c0238785005e60a43d3862b11b629d643885d912573aec744984f1c0917660209370805f1e141fb841d000216c409e874b0d2e186c30180470f661eb49c6959f1d1238142ea802f0c56236c46c887110f20f84027844d1c2e1a2c0308eb308a2374cc0b966c886300dc21d92f0827b10747564001883a1ecc3d881710002173490f85d91d5a567c30183cd008e1ebc471813d0ba210c2471c74b305d04f6acf938d083a04f4729892b29d239c4737413d802204f22ecc1710f621ecc2e680110316487c301841d079a011c3d787e91d5a60a421888e30bb204f4495cdb929d2394a2ecc7af008e0f34301841d0fd260a421882ad059e176453c843b1b85176620e87e9008e1762471c7af008e0f34301841d0fd260a421882ad11c60b3c49585d99d661b3ca748df31caa1764730492b959a06e41a288e790ee392a218c6cb08622b342878a7891c710740348e530f9b53a4759413d887601f2000c41d0bde000475986cb1d59000620e85f30fd217bc2e78603008e00047548e7f1d5e18ac46d88d910e221e4c27804f0bfe37ec7078ddd01da016c9d2933f09b653dc6dc4001883a17cc3f485cf0c060f340238645000239f4740862b0df6236c46c88d110f205ac53a804f0bfe38dc21d8e0b1bae470cb09823b1ca50006322841d0be61fa42e786030e960fdc1e680470a8a152c000850302361d2c3d687af11c6143c284850d0f4e359c6b28d5b1ac20c6c8e187cd0ac2165c7258ead1d7623140dc84b7102a04f2471c7ad1ac62b1c6c585071afe3ab475d870f24ad1fa675686ad8f0e3aea000c5f30b9e10740238ead0c8a180c1e687af0c56236443c88e7009e17fc00087e90df638446ef805b11c61d546b386ad0876086c6de81a111ef06e472248e39aba53dc21d8dbc8003180c31588db10e200045638a7508d6145c226849a88631b2c322892b15aa2adc3a7875524ad107621c843111c61bb420e849891c7238c3068e4b03623992471c5e9008e1ecc3d881710b9a01bc4a446698cd21a843558d668cd3356434f8d56886344b46e140478822604402391a711ed1076218854f0a7a53a49a4847e808f60440238411083a13ccc1a44318a9e14f423c8e2f08ed1076c088047306a10c4935841c886310742f4841111c6190431f86070cd238bcae88209199a10c437a4ccdb02223de02398348cd3153c29e8669268e11e4373847e91c7107429e854b11c64d3c8f248e386f21cd43d282da8cd30df42a7853d0d0211f43768214883b19a4c08804708220de47489347269e469c2798dd11d3a107426784d126ee0b6a334c047302223dc20891a70cd2169c47148f7b06e36b42098da891c7011cc08866908220de447b8dad0826238c6d448f7808e6044334841106f2106420b8e7911c74d1c9a784f3083a374426784d102ce0f1416d46699b66105c746446d88da469a20ed39d268d011e20880472aea1072310c1b11cb911b62a7853d1c7a603423e4047b0b6011c208846d0c42189c0e681b90cd2465c71b466987aa0fdc3d9854f06fe) (ReplayFast.packedGroup 6 0x140c75e86030d4e05f443d88e511cd05f61e98e89000238b401881690f5a17142db83c910e220a4468936d02fa196c22681e90d263aca353c60305c20bfc3ae8e4b120221fc47243df8f5e2b742c287ad15b2000471685bf0b921dec1ef83431c96299c0d383892d8101f6285800106f212c4011801107a63a2425b8e05022e0b6425a87ad0f5e16fc2e48711158a2b8c03e874b0ef60d0c5358193873a472a03ec00106f20b6471683d507b2140c75e87e924de1b0a027c7ad1b1e2a043888a7c80570f4c74485dd00020de403e804f1afe290416c8193005610446c7402b89b60f4c74480011c5a0f5474c85bf07b200ac437887911ca392c1ef91c30a05064e55587af156616fc2e48aa30ef26102027c07d07a63a240008e2d0bba0f5474c87af06f216fc01180190b920f6426c8193055a0b6408786a70822141c015877910de21d475e887911f61bec027871d1c2e1fa409582ff0d8710fc72581ab1b851a9e6c78a988327064c35385071b1e28e2353c7af149629242df85c90ef261045224193800238b40b483d31d1217741ea8e990f5e17142df83c9004600642e482b51cea360c208850700561de443791a51d7a1b0c43c86030df6013c45c8e1702560bfc1708e4b00a2064c90e821b0d4e1b1c75b4d838f5a363c540871314f901f61e980011c5a006400883d91b06136428a8d8b1b1e28e415a8e750f4a3ab40e2807d1b85363e1ea8e9907a6006400880793065362e0008e2d06f20b643d292ab1d5a07146e14d83800238b41bc85bf003235fc52082d91b030d143d28ead10ee06b47254d7f800238b40118011055a0ae408b8e049acf0f5c1ec8eb91d76154a6b2c57b016611fa6b1c8c3223250ea6b0c3ad2d45356607f94b69aaf29bc53c85c50b6e0f5c1ec8a810d1619747588eb30aa534e61c694a899c316fc2db863c999b60041084ad5a0ee12147d84ac7828a15c42e84ab7850e451a54aca9528ba286a54cc8db12fd2a2e8a8953e942b2a64545866514292a6632e865f141929d61d3921093b7126424e856d0ba124ee00c801f019d24ae6b7891891f304744ed48f78b22154a471c95512ba197c49d48dd81fe0f5c1e99689029e0e4404991731431236e356918e91b310547a948d7883253c22e9c5d3224521cebe794da8fff064478e47cd8032004403c416f9186167a0b6c16d02de1f9a38dc289228d1c362b494292a211b2e3fa86d28d5b169c2d185a51d4a3a9c8994659813a4f2a315d7d9118518862c085830a1e2a622ffc26b228117f641088a5097517e61ce83b88bab006400880768ba74564a8845d18f5e163c89945cf8a925c822d6c60f0dbe49d2266c43d0dda190217cc2f925a1120e2d885bb0d1d032e04180d7019511b68458f2088d7424c26b815a88630e4c32f855b0f790f8e0df837f038641fa1bfd0b50376425a0b1c4370bce235a023d177294215bc0b1404584d64fea015c03107c50006000934f06f200ac753842f2fa900ae753800108621ecc1e987b10bea485475b8001305610c430b8ebd008e00049a782d1008a53bc21791a7089a0dfc9a381e908d63aec75985d300550dfe000982b086218349a3837f273a3a72218c00130564d1c218939d08da3a7430384330f4a469cc0f864088db00049a38431273a38ec0d98e5888630004218837f08da10bc2138e4b086206e41bf446d800238ec2368435037236ca218c0010866545c236437f80024d3c1bf8373268e55349bb8e9c884f01fc6e1441d886a01fa1f0c395227254420f8c8731d59028e02e80ce805b02cc0b0402b9d3623742d640018146616c753802b00023a6420e8dc28057028c0158ea71d6e00b41f081cb2e4900b63d987af0c226162015cea703e200ac21884271b8606e40e683e11c6900ae21884270bf200ac36585d1008e120c46d88711cca567c1f085cf1b5236f401692ff1b1e13346c945cfab3e21c401585d1008e06e471b8e45005a4bfc6e48df1099b0824c11448380561744023862b08d6614475e446b8f0a61243564431884e17e401586cb0ba200040238e791cae36b4218846b10e2236c0dc862b1c721e141ef98491d2911ae023802d1b9608249ae87491d260b3c97f8df68863073473444278002107474c41f19d4e028c20e81f1039636a20f8cea7014617e401586cb0ba2011c0f884270396363c9ae8dbd08d621c446d862b08621e143c383df1b7d11ae02392ff1b26176421285fc884f097430e8e528147000474c402b80023a640b88d3900563aa42f794e92b6a397471f81b1083a36da015c7cd02e2028cada85ef232e109c01540a3886238c40dc841d014510c60d981cb1b3a1076213957487c310948cb416b8f66181c3d786bc827b184c363400180023a9a016c02d307d00be2508535226100ae6dc81cb1cbd00a62418858800304f4000841d1cea06dcb3684311c950006acf8ebb00023af4acf841d008e1e74017802b005237e2015ce7d0bba0f7c71f80510c0a05ac1e6853d0f5a1ebc2a580f9096e4bfc26c886f0d8621e401588e5243a183c26d8eab0efa0b840c986ab0d4e36043868d82805f1e741ef802f1c950f7e3d887af0c2e0c043bd402f831e567c3ce80470a7a152c01484d9005e239426d88e308761472017c87b10e224aa015c7b10f5e1de43bd84db0602239471f40298f3a107402387b10f5e))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c1e9899b0ab647342ce8355073a0e8c1d088c312f625c44bb911905161eec3de86552e4235dcbed45d180fa0f541e986e10922236c498897f0f9a131e0388f450fb23d2203ec5d100fa5bb4008801f098e2b1c8bc80b51429131e26381648f131e2c3c690ff0f12430a3c6c7870f1a432a3c5d0c9220e1e2c87e45d1adda131c702807d0b8a16dc347895d0ba227824aec4c7263d1f662098f548df717142db8dd70d1d131e26387d900fa5bb434b85c50b6e1bec4ed91790ba21a3a37dd73f0b6e172450a89e111f2372439f804f0b3e261c461881f22321bec471895d11b61c44bf2896a8df717142db868d22021c4456986fb143128563d7858f0b4a17142db868d07ae0f4c899847f0ad63ac24aeca192aa6266a37dc95d04fa37ea2b5ca1515a628643308a92898f382cb7687af0ad653ac26345d18b4e37722b5ce0b0fb201f4b7685c50b7e16dc1ea83d30d1a5cfc70786fb13c215ac28985111aae174431c85a71cf5383e1eb83d33011382eb76858f13b705843ecd6ed158e278447c87d90a422b1c4f088f9028a1ebc2bb91330b22147a3ecc7d92dda2b1c4f088f910e11f66b768ac70f5e382c2e285bf0d825bb456389e111f2051403e85b700221f6411e89db031210ec2df85b70c7638361e292f68fb35bb43ec85910afe14dc2e285bf0d822b1c4f088f9028a0ea403e87af0046006400f83c713b6033c21c851b024e38241c0824706320f4c1ec834f021e22fc26c870b15b2156c2cb88c322325f944d24ad995a62864a3e8ad89c1305142df801906ea0cdcb7f407dadda1ebc2e285bf0032007c03e81451c120ea436081dd050e0f1c06783371971382e6c5849a9c135bb403e8e05958e0592438c5bf0b6e0f5400c801107a621c26fed5a7078d37eebf9859e9bf309f436a48818002084a37dc8db0df520b6416888090e318ecadc44c787ae0f4c1ec84c7099621c26fbc35528e92b8e46d899e94d729ac7368ae29be716144fe4df1918644647ca4deb80020df414382129bbf0a1c53a4ddd8b8a16dc1eb83d32e7e11e423d8dd78af21a324e3c9850b0a47342ce8355118624dc4b2958f138d374e14280e49b9f0e24a3a48f98b2a059401180190752526c0938937087a00446e789b711f201dc0378efc9b9f17142df87691a1a0d1c6bb8315047a1b026e5c29f2da9113e227932e9b9315742ab898c9b8b0f541e98dc521a2104c6e3c4171e8137161ea83d3219a235c86d4dbf87ae0f4c37086db2bf536f6b4480ff277136ee2cc8895118d36e61d9930a9b5b10442904d19a3c20ee24cad5391a31261e46d899487c7236c4c3437f87c60dfa6d4c92b10d910f62df85b70032004400f8937019e4c2c4e68dad1b5206844d58269018e3efc7d68191136e33340c58fa52a4e06b403d843d1f8136b62df85b700320044146828b031206844d580c700ee01bc76e83c50dda4bda6d4c6b72a6a095493c97149b2b156c2ac8a929b27160c4e64d91920205826c7d18710d9362e0a2857b226536061a483c6999b0d0cb8a49858aba15644c2495589a6056a49fc901127e007c2e2953903ce16fc2db80190022062414881a100ee33346c08d8b1aee25526c0d567028a1eb41638d809b1705143d680230b920aac6c0c3c10701333600c80112ace54e414880770b7e06842db81891b221e7c831493f92025284ab3857d028a1eb42e285bf0b6e0064008868f1b0233340ad9333041e362c6c78d77034a01dc3cf893e9b1f16fc00c8d8f078e0e940d28d918b7e16dc00c801100ee18ec97b4d8f803216fc2db8023002217241e0838105560bd403b89558c7624fe8248d8f127e09ac4aa4d8f850627a26c5d4a10afa056c10781451b060f0495e4d83ac720f1a666c901294217142db868f1b02559c0aa85b70046172426988cb233e33326c0d567004600449bf83c32d624cf2480c57d07aa006400883d32942559c480815b1b021bac37480770882360a6c0d5670afa24040ad89e11b020f1c1d297150046004426981172cc2274c2ab96669b07008c00884d3254e598408b4d81aace15f4480815b0b6e17244654d7f888a4eea6b2c00126a12b7633e94a0958b1bb424e4ac18cfe1f0a55fd7591577506425e4ab38282205443283b895570cc41dc4aa387ae0f4c3408d6495330f147804a678caa11fa524c57527f129160118011022128e6a0b879286670e7419949018022007cb2397030171239e3cf87a31e6d23961a1933091a315e4a284879853e0eb4b9348759e62105c20c90ac90e315d426c47e98e221fa2199c38328ce0cca414d04d208206c478447e9871244d23aed0d708a23e2a387c29f06860b6a37dc985133625ac495945c8d870e24b3746a7853e0d0c2eec3a5061d12de31b86f8896b45c42cf43df92fe29bc0508a0887930e8c8e6402b805644cc0bec14500fb236c4b2404f91b62632015c3d31d1200043d687af06f216fc01180110b9200ac25884b71c0a045c16c804f00fa1de475e817d0e222b8c3a78abe82fb1ebc2e485bf0ef23af41ea8e990046006455d84e3024e385a03ec0011c5a16fc00c8d80809f00ac258802300220f4c74484b71c0a045c00c804f0a1e362a027c4db00020de401584b1004600441e98e89096e381408b82d91afe12d42ee83d51d321eb42df801907b2013c208850b00fa2b0456c870f07be) (ReplayFast.packedGroup 6 0x16fc2db88e10c762b62470c43107262a9c9f18acc910323840be83d913c223740158d8b00fa0f5c1e9857b0b8a16dc346847f012615fc557859d118e2024438893b04aa16fc00c8011031201dc43b83471102238c47cd4c3134921c612e88712982238a470c8dd02fa0f644f088f90056362c2bf8aaf0b3a230488a89fd12e227a44bb89fc91bb05f446dc49b009d2206440904b20a6071c783488191023ce40de90829103600c0dd8f2890e317142db868d003200441e290c5031201dcc05905a87b30f644388145005615dc899817d13c236542bf8df10b3921c61ec804f02fa240424d43d987b215dc02791772ace11bc4aa43d982fa27842cf88c3223227dc4d2857707ae0f4c1ec855b07265f943de870b0caa564c26c46fb8ab65f92349d3350356071483d45c9839a070c786456ba07e15ac0dd81bf034e41b22b5c5c903525c4a1eac27d0db107b61d487de80f7461c218404f83da01ec2e285b707ae0f4c02786931bba57ec34686fb10e1013e03d804f03da05f44f083d707a6591c21e8a191436156c2c288db12d615ecafd84790caa0f5450b859b298a230c502911910da4804500870b0e220a7c1a1922f1421013e0f6807b02fa27841eb83d3110211e423d91ef0d2615542bd85790caa10f46f9804f0b36230c40f91190ad623744cd43d587aa00641e98637253e1102440c88102fa278403d964707ae0f4c008801f016a57ec32a859f118644644fb855b07261ef2440c07b0022007c05a83d707a657ec0f685c50b6e1a3437d887103d91bee1ea801907a6559c94f879f088107b603d81ed0d26024c37d8a0912921f343ecc17d0b3e27823e6c8c71012530a37dc6fb03da01ec2e285bf0b6e0f5c1e98ddd0af657eca738dc48df701ec0f6869300324a6a349c3d707a611e437d847a8bab0e44b44456b8f7a54441c9896a87bf45bc8ee41ed83da1f341ea83d311b107b60be89e1087a01ecb2383d707a628245428a810b0a156c1c988db12fe57ec32a8e5a817b156c2ce407b817a0f5400c801107a607b41ef90dd21a601ec7a684150ad50f7e0be89e1017a0f7c2e285b70d1e547c3498901130a00442df81890c7e494c3d298051b262592227c1bb20ad0f7e05e817d0b8a16dc01180190022007c2ea86930d1e238414589012a3202e403d92e720ae37141ef844e8bab07b405e83d507a6437486990e5082615ae5378a090022007c05c8f87129107b605e807d0caa15ac37787d903d915ae32a807d0ad61bd405e8ce08ad702f42df85b70c7a00442db818920ae006405e807b130d07b65048a6f0cc229e205ec5b7002202f40c49056817b17142db81ed0d1e02f40f6856a817b00441e9801f294243bc05e875d11023e2a2b5c5c50b6e1a3c2b590ee83db0f5400c801107a656e42ea80110b8a16dc0c49057131a547c008801f017a3e2c0f6909e931b00442db818920ae01f400c86f5087e261a2eac17d00fa17142db83d5003200441e989010d261754220818920ae1bd44c3c28b23763d4c0d5907891c301f437b453d87461aac06388e0805724ecc2b8de70a8a14f43d687af02fa27844c38a9f153a283c2c2855b0b2e230c88c97e50e1600aa4c3c07d090a3ada440c1f314190f8e1be888082fb16942d3807d02ba006400f85a3019e05f489983e3130e3a7c2428dda930f0f54746497b9356031c49b49778d3e1a745124975a0ae5d3c830407d80fa1ab635689e09263158425081011f9100ae0158d668f1706f40d381bf1e31174681e904703623c0a2e4d05f035a4202227cf71035a3e1203ec07d0ba2113c2ac897514b9113e03e86970f16172203ec93100fa0a2c1d3844f1d4e1654a7f85c90b0a174434b8019003e271c06789011b2a5d1c2ce8e09224a37c24b2c5991186207c4d894d112c925d62e486970b0a0e743ea89279ade249a4b8d7e70fa9257608b815a91b3435c46c90de8fb31f346e2478d80ee5aba2e4c07d087a27f2227c07d087a27f422785d100fa1b743c686970f15113e22785d100fa1b743c686e5087a1a5c47285c8889f01f421e89fd089e27c42e8807d0dba1e342c2859d118644643ec94a113ee21b44d847d98d2e17444e3478d9b2a52844c2472da09e188682c81b32089113e03e86dd0ba210f434b844f0c4252844c28e6d133e25745254621876601f437286dd0ba210f434b85b70022365453583891cda292c19884b307720e6c5178a9f0b0616744619119152a07743ec44b39ade21a2227c5d10e5a365422786211469113e03e86e10966113a310c07d0dca10f434b8d770b9326dc4fe84c787424732259c515098d113e2e8872d00fa1b7437085b7004600442e48747022e274c6ca83d507a604047008ff91ffa400c8028e032012104c38c84b315022a4c310844e8e5b01f437286dd29421cb4522878d131a25d44bd81011aee1f0c4bb87a306423fd23c6c5d100fa1b74a508985148a1cb421e83d30f1a292c51e8a410b0a03fc6ac8ff908a240124aec4b529a11e362e8807d0dba52844c2843d29421e3454f899f1496160cab1493180fa10f42e285bf0d8d1f660c582128f1b1614ab145d180fa0f5c1e985d11b7e15ec3c695fb08f21b7c84f90eb037e38bc82b478d8ba201f46df8491098f1f3449b89c107aa0f4c263478ba39a0e744de45d180fa265446d85d100fa10f457185850d2e)) (q (ReplayFast.packedGroup 6 0x3bb24b9cdd72875251e07f810112e501e62d38517001e005c03c8def0b82143420685130b720fcc010811702e605c44a38a371be203fc4b995670f461e7c97b49478b4e145c007801700f2040477585170a1a144c2dc800f07e6005c2e0840d00f2169c0808df100de251a6f8ceeb1ff610547fb4def8a26273a4c0c00f003a5084b2380b892cf259c04f89809bd3003c00e80b52a725bf26eec2850769376e73a91489baf246c43585be9b930c841938a329b2b003c01081451b8a04446e489ad0042005c6ca81251ce605cc0b88dd70566381c1728e189baf37bc1728de89b9326cc6cac37102e6005c01081771b293716007802102ee05c416c82d70e6a044a6dfc1450f5a45226d6c07102813686249847a9b2705146c94d95861e38741884d93874a45226c8c3ab04b50bce14d82f28a7719ac29d87e30a6e45da29dc36f22ee14ec3294d8b941247023b9c773153935d61d581dd04ae05141c082a5054e237405380ad004935ce7b797ab1dba03747b04d6f9ade3bdc80e81351fc535be6b78eeb02663fc26b7c131025e3cd26b3c25713e209426acc0e5296616726abc15716bd02de0098009016d33be14f94468a63159c07f814f07ba208c4108895114a115429884ba99c70794b874ce1826a04cc7f24cdf8d765fb266dc26124092b8e2f2917a95b352cc0724ad394f21f82566c58123b92b1e00d801514692afe3b9876f0b992aee1ce833f2826443c1ec4aaf871250bc1dd4aab870e026cb1697de954f0e0438087c491bb0774128914711ba0842551c58f30312a7eaec80e6953b16443ee4a959576054235ec58f0ade1f8453c87e28207158c0818abe88ef182438285cc82d7163c06a41638d7a058c30385b90b8e486c54a816b02ea05dc00e83810a7e05142a88eb108ee5454a7089c2929f06144a746bd82c6181c2f1921b0d792a56120829507521afa35ec6470c0e1af45ac83af02d64c6c2f18a95153a1e5438f87e10eea151c8a44a9d8f8a14dc29f87e12292280254ac68b0d1a08348ff914914021f8429b965095274a8c3cd95be950b16ec1a2829f0b7a16c44f04a81a68e574c23d4a7daa0635448bb86730b9929e630791770c8e0452539c7692aad29be02f840894d7191c30885cc81bf037c885815294bb0e249f189110d85292e250858109cd29163bf930f0ef1290601f909307ea17c43e44a3d8c920224225401180224c4a51ac0112c0528be00895bc944b0044b2d4a1b8022590250cc01124e509260088248942f0044af3472180221c8250ac011266d1cce00887328eeb00443ba473180221cc2508c0112bc9283e0089324941b0044afb4a098022566a502c01127f92806008928693fb0044aad49f780223a2a4f8c01129e527a600895308cdf004433749e1802255e24edc01129f5274e008956e939b004496449c78022535a4e0c011299126f600894d8936f0044a6349b1802246424d5c011283926960089220933f004490a499b802247a23e3c0110f8d045600881148b9b00442e640258022009226ac6e909a91d9e2c887670fb92656268932c931b13448d749878ab616148e5859b06aa5a324c2c55b0b0a396a4bfc03b247504f63d987af027925ee2b08fc8856f4ca4189819c856b000415a8e251c520adc6f642b59bfe0ad415c8df492ef31541c98bca92e3269c12f89a092d7069c0de8d9c92cb00047188e21035636824a4c94912ca33b434e8cee92cb1aac3508d86929335d4671869f1ae519a63348cdf19b5109e2138ead12920004716807f1b8606f473295171d4d25563d887af0c121de2213c0011c5a071421349499cea0004716807f127f07046e1493b80c20c4a49bc7b106e61ebc1bc8311061e1824c1d491d8b621de20a7c0ff029d2406a75824a91f30ea4b8548e386ea0b5a470c17b03ed237600885ef29e5236e006924e8fd70cf42f0c27f077900c60b485e100621faa449c74f27b5220645288928d5b0a0c36a40298b121eac25085570b2e230488a88ad0fa61f3c27283630051004600886ac90e31c442b0891c8fb30a1436c45f9850a5e42008c595002205922e2c33f0aba55448f083d88b7f0e0c55545b78caa528221ec58f0fb90f661c385f880fb0eb43f1402b8c4a43ea00fc27107464fea00cc2832b8d0046015801100fa006400f80cf08b60f644f489ab2a7627321ecc97b1399008e1d2802287af0d0c8d843d38b0a4b920d2c3a3304105f67e297cd214d013e1d382870c8500ae015804f02fa278421e8df30b3a230488a801100fa006400f80cf08b627f44e693f11355013e008817d13c2365455197e0805705f46c8401182fa00440b0402386864d9a008c1a502fa240446d81a50afa45dc027846f034a00441ec80230afa056c08b966102fa24040a2802b0b7e16dc00c9567127e527c16682d3074e01dc31d83c7233a4bda0d2c1a51f2a246445487d8834b171443883d9009e16fc0118019002215ec248807907a611bc37386eb02b635dc08b98250692069483143d38af60f5c1e9847f012600ac6c5857f02fa27841ec8aaf0b3a231c40488f9126d21c60be89e10b8a0f640278dad0b3e230c88c887109223e52438ca09150229f4a578a728b8b05f44f083d9155e00ac46e8d8b0afe1674463880907ae0f4c2e285b70d1a15ec23f809310e226940be89e107b222042cf88c32232) (q (ReplayFast.packedGroup 6 0x87e12e82211fbe087c83e421d84ba5c3432a94eb12b205d40b88211125a02cc4b6821d145628745168a23071e15943de891911520574aa88a26843b26246c994eb12b205cc0ae869b043a25044ee421d843a088c6ea49418caa263c134894112be0e3c4c24989a9d625640b9815d0d36269c5198a59149e294c1d18988946705cc1cf89c313f226244ee498f82e62b7c5478ac313131564519496d925a269c12e817502e208440598173003a4a2434d8e090782291c725821f1bcd25660ba81770f5e0ea41c0492d925a28ac4c4895904e22b3a496c25d02ea05c410880932e1a1954b1d896d125a2624138898e9443284c52a8a2094b71eb41c04a5584ce09fc49e4a219426288413489449467097411091cc94271dec0b98175002e05c412e8a1314ea488c1084a13942625140b9800f002e01bc03b8a33034e3c72519c1711e19284e3bd825d29a6097450592b52e1a05d40b88211016619541d589f3138626cc36185652c4e218a505c2b5126524e61d7838087c30e741f0477b84ba23fc3bd89388e5b05cc3968a0793fe41a40d690a093ff069c0df907a8ba317440d381bd1e210c7634f819120f9076618e829b03b11b9e4e480c7134d0ad63d68a47056a27fc2e385c102e6005c0108171003a1b9c1e083c3074e0e949f28e1914261a6c35f9289024a281c1108a5f206a04c48034a07874e269a4c0c585003d0ad615a86e707522602501c173002e05c494f96f893ff003c00e89ff016a36fc37383c311fd27fe37382b51c320f0c4c0cdbf02c1259e1e181648ef709fc13a8a068dcf059415ac0170ade0ad46df8967141650844c0815b29421dec1d589ff0d36268443e8d730dce36524d0c3b3051d1dee15a8a0b2c8e15bca10898102b6259c1d98e1d14aa1dec6ff89ff0d360a3c00b887d174d1dee2e085cb0ef627e450189ed1342270c3a8809f1f21280e52a83b3149e280c04f83511efd282e4b382b51b7e387450589e507560ebc52a8285077a218488a89f91c2e2722505c2b514b652844b38e1d1b7e0eb4505856f0b8e17043608a550d360ecc0b98a5f069a0b4c0ad97cb1466269a52fc17320e2431c7e68229134d296e4b38e1d056a36fc1cb89ed067e27944fc8285077a218488a9415139128ce136817c9417559c15a497985a60d324b3c2b502ba26e215ad2b5141625e452d8de912ce0ad45198f7894b7026c04e8a072a72296a519d2b51c3a282c532897912ce298c6f485c10b7218ec14b86252a72296c04e8f8e941737a43d6817502ee38641e18a3e92cf37a43d6800f02ea005c0bb8a0b12ce45e470c97470d361bac1e180771b9a0e02505cde91c4a259e95a89672842281c51985a702e205ec82b4967a8424ad46f4856f02ee05c445f91772c8e19544b38a0b05ae3894503897914b6159ca6d8823112a515452f4e25878a3862505c00f0042044a4b3ca0b12cd2e9e1a88ba69c3f0eac18c4e1db03601e26c8c17302ea364215ac17502e2097470c8211056938660ba8171042223fa70bcf7513c9384695a8a329c1f05cc1e18e4b1c924522705c17302e23832704c17702e20b5a703c81f1186552a52ac33f14a938160b981770eda0c42505c09b013a282a701c17702e20b72081c4a1020538061dc8861222a4f544d94a55864e29526ffc58f293136760d68d9c9beb158438896649b9345bca244973a0320bb4855435f92e60d7ca114ac98ea61e3a546c399136528ee3c79417077928c624986f8935b15f40ad49518772505c3c842b5935a0ad449c827b12a126b64a28a6304fa281a4b8cdc914620cc452648ff91fe26b41a4817702e20b643cf89ad11fe0d2454648ff95920ea44fc85cb15920ea41d285c10ef623fc1d3897114761d444f64a3b82e6419c0c889a691ff26b456483a511fe280a50fc17302e2413cc09908891ff0e941d38a1f04be05dc0b88a3b11fe0f0416c4a3b82e2413a47fc3a50b820e9c50f825f02e605c451d81ad03525be484490a1087e23fa51dc17320d126b656483a7134e26844d683a5136605cc0b8825f032205ec81d42218d2e05f411282211f6d265e4cb8a3a9be71244ad44def935a1c4c4f64ac9948e05cc0b88ac91c96069c7164ac982e62b244b24a8d82e605c42b549978e262a32414c829132e41940d58f2c8e5b05cc0b8872c9bdb174478f81ab20bd36560b9817120912b26007801700ed291e0ba8177147f53ac1c04a37948e2b243898ace94271a24b864997837a069c78d4989801e05d40b8801d051a5404b864947938651d44f242b584f20a14509411182e605d400b801d2f2e033c12d83ab136501e603c85b9001e05d401085cb02ee37bc0ae81110a261d1c4a383c5078636541c082b51359251e2898021001e37bc0ae811102e6005c0b88989147e25044a3899700ee01bc7748ee503523b9a4cbc00f002e0f0403b89969313144c010800f1bde05740888079002e37cc1e08077131203f44cbc17302ea05dc0b88e1f070225944b58dec9313003c00b80770b72172c3a38021022226244968997128e1c6451b4df38042003c088801700ee37d44c489471be537d6007801700ee03f46f9c17302e20cd42e88fe9034e3f9a6f8c4952b8517760b981770bb937be4d68def13710bce3ad82f29bdf24cc198801702e6003c0b8806f00ee3cf43d293349baf0e744fc4a3780de) (ReplayFast.packedGroup 6 0x98c0eb95ff2ad6288a007c3a90af2003a4e1c1b1037a410a4e0cd571a2102460f18090937b0104bba49b983ba096a4dbc36d229520b643488a9017b161405e46cb8d96245a00ec65d00390146028882d243926c64d880fd02022ed24d8cbad01fe343a496c5eb0c920872007c00f12592506007894092bf003c4af496d801e25b24c4c00f131126ae0078d8a934f003c53549a1801e2afa4cdc00f14f1265e0078a7c8d7b003c35e4971801e35d24b3c00f15090046007801092b3003c512494f801e5cca4a3c00f1fd909260078248928b003c50b493f801e2b0a390c00f0e4124ce0078a1491ff003c5474733801e1cca3bac00f0ee91cc6007873091a7003c50447c7801e2b3a3dcc00f14011e3600789fc8cdf003c337472d801e2782373c00f13b51afe00789d28d27003c4e645dd801e271a2e6c00f1381172e00789bc8b8f003c4db45c1801e26c22dcc00f13550ede00788d2863b003c4cd4273801e1f1a08ac00f0229087600785cc804b003c01241bb9c3606220bbc1bd1e3905c60d88f0c801f003c0b888ff03d205dc10e8a0282e706bc0dd8efe82e305c410e827304ea25120b8c00f0e5a287c3d28173001e05c4b7c872d0b8216e421f863e82ef003c70c41258cbe04920bac191202104962ad911a82230c941db40cfad5e41c482a81ab1e7901e60d4907a8043430c83881ad20a900762b28aae802f1a4c99a904503724162007c933022205d400b801d019e27e44e48125071209740ba8dd7077621a44548861222a008403c828b001e005c2c58e330faa277434b8d9100ee01bc19d8e011e7a275c286835082eb008403c817502e61adc1d7825b002e00740674125941627ca03cc079022326e437383c502e6003c00b81710f1901e66dc8078819b197c88d407982e6003c00b817100f2049401083af0f5e26e46f392b480f3282c4a780cd00420c742ee811102ee05c471585c70b8216e42e58de714224ad403c87411c2229a4532871320b905de0668021075626e40b98171208a003c00b807706763c3482a81b906a21e9482c4111929e03340108173001e005c0bb817102221afc83896af224e21f491b8e0912e11afe2e085b902e6003c00b817100ee54143494111804217042dc8173001e005c0b881a9035606b435f83ab0f7201dc349863b0f424a8c03c8e031eb6464c77e82ed02211ee62e085b9002e430c79e863b10fa382403c46bf8356008418e85dd001e005c03b85c70b8216e40b981710d26370431d8a1100f117760b9800f002e2e9c72581ab1b850c7614b80cd8b8216e40078017078a057403b8dc50c76382a010c5dd0b8e17044d380210d7e0334707831d145a064452c431d863a2792373c3c51ce6376a2eec9a70529058e1d1855b304100860b180cd134e2684505825d0bba00840668173001e005c0b88a4d024b0f1471889588043097450589a1134e03340b185dd1372005c01083c512b2383c0928e7305ca38522eec9f3256a2a341c483bb10c644642ee85650ac21b9c3dc8dd1139d1ee61c489468dcf01e46f787b9138619540598e2c8bbb0e241dd886322324ad455791f30caa1c2c71681550166380c03c8a3728ea265a0b1c165134e05cc0b883c5078625642a387e31b2e548c0b19524819b177406681608bbb05142ee8de70dce0f146ed893f174d1b9e06681648bbb259c066c9a7250617746f1815d1372172c2dc85c70b82033449986e713da0cfc7e64de38b8e17042e585b9019a4ad44dc83c31bc61b9c49945dd934e01e41a28e09052a01e41a280170786177470292349bcf05148a449a79266172c2dc85c70b820334007801700ee269c037817302e24cd478e8ee30dc608a47ac4dc59b8a01e24d0c9330b9616e42e385c1019a26841e186e71bc7378c6f391489c6f1b947ec4dc380ee370a4d0c9a1137138d638991f29c67156c1df4ddb8786376a49fc00f002e01dc49f47e9867a1fa24d9c65d0aca0e74557431d82e626cc18e89a69c6301dc6cb4e2d82ea05c410b4e29a83e522c3ee4e258dee191c37c4e21ab1a1954bf4430b86160c141c0400781d2012c00345fb8bf6012270ec2a529091d8e3b182a7062524162ad8713120a21b2234c5e50bc61f2222ec46908ba130c2a9412b801a002409542ff85fe0bd407b4c91872609ec64887bc9c0f381ca68437f86fe415a399c3450e6529561cf8a549be715cc6f94e1b80025b5a0a7c563029d385e1b6977c9bd30c84bbf4dd580024d4a23bc17708ed36fe01a9126958f003456343d7874a0f5a43cc34510f1263e1b7898e947b119c51e4d998cea56526cac0011c35364e0008d989a3300047104ba7800238b256fc32327b92b4e01993ea959f1eb4b244ac38f5a56aa19bc3ab066d0cb61cf832c951f185c7624a75828a528a4f0c3ab13c1298e0a3909894bf0ebcb9a473387561cca52ac2672c2d0dde1bb961094a70db4b554a4f8416587a523c38b2f8928ce19793d29457051495e4a2780025bda511c3932ad928861d18eda943b60ac9c84a138bc64f9a506c0012b49263e1be8a0c931316448e28ce3157d25b62c88abf0fc1257e2c88941875224b249ec2a70e1124b656991d88ef7450c34480b32bbe4e34ab9469b8752526a15ac1dd2f85088e68c859a843b1dec2e385c102e609745098a212e1a53ac4ac821d056a19fc35f893d0d36)))) (q (q (ReplayFast.packedGroup 6 0x158c5d6411f823e1134002850d09d6264c4be885b110a221c45188ef093226648bc8a4d2a72195431183d512d112661e583d11459047e0ae80059376000e27589bf09d6109c24c89c5111a124c364856d0ece1e141e58005000616a42d583cd21be3a9486b88d5305a465c87b902d20f20bb44da955713f60e744598897023e1414276880f13a2118c46f8a650cce43ba446c7670f0a279c31185a707960f3486f90d724f643aa3b3c499138a1d9c28689ee8ecf24d43b3849309d60f344df807121be490c7a94767926a279c4f788b5136a13ac4df83cd079e0c9c038888d1aea27ec4e589d929361d9c1d786971352031c6e9889f091522d65398d7513f52236038811d10b604fc40d888c9107222442d4881a3aa4e24bfe4807880e4fcc45a465987960f44a1d8719241d126644189fb0932258c32c89348bfb276c9c54499900e17f424c888109d614744fa95670bba1e5c45ac6b3087922062c788070bfa13ac28e82eb0b1e526449a89a904da0e6c1c48881076a0c9c4da488189d6219c444885f937e216e1e583cd1a35201e403851313dd214e26984cb147a26b2403c44d0bfa201c24c858f0f0a15c427583cb079a214c21e87e3075a56fc42d88d5219d216e26883f1007e5ff2429c3cb079a1acc20390cf028a1ebc26884c30aa6476c0ad44998932279a403c7850bfa13ac28e45fd8a0a143444184eb07960f341e7880715062b6c558896100e2157c2fe8a65083626745708885150a5282403c8810a0a14342c6949910be214c42d865909d6262c4be896f14ca09b46ab88072842027c4b4485f91021634a4c91ed0a0a143422684eb07960f34240892f116a29ec56b8a57145201c41c48399064e09b420d885f076922d62868505089a2204240892f116a13ac1e583cd067e250c038841b111a206c6d680f92ff9250e53f8a6514e124be4ab894b14ca256a45ac5050ae205143d784eb07960f349c4892f270a22d2497c3cb079a10f427b90ce916b13b486744818ae205142c69567294217ac33589a1087a1acc2e685c723ea28f4225848113592206282850d093213ac1e583d1079a29dc552894312a62204038855f2ace1c2c20d84b91146221242dc85b1325220644089909107220c2898505112f27bc45a89d891070e744418897303613ac4df89d1135e0e0c1988101126a01c4559489793de220c1ce849907960f444f389d1284217f419f855f1346258c1c2956707721c2c44b485390a624ba441c8831b1627d24a1cacb154a299456845358a6a12ea441c50d0f5613ac1e583d1079a0f3c49a89bf13ea27642b280710b12106c44188590b4e3a8a440c5fd1549201e03883cb079a039c20d8887100d21a632a870b2e6d2066229888109711c3619f954710325b9224cc3cb079e12645d389f4893313ac38689630d9211341e689cb126a126455489fb0d7a3644a9794a113523f5406392750c223f3a42fc85f10d11c366e1870d1b8a19642b3894312ae258455d88530a0a25324a1d81b12c234e44a14dc3870e159c1e583cf0e1a375c1cb83af13ea26a42b7826f22ee370c1dd4dd78e1a1af46e2470d87960f3c3864dc58cb2256a6e1c863150b1954542437186e21af26cbc2852c1136461d786bc9aaf26642fe8aac974f0e242b28ba695530e746ab48b5873a22ca42dcaa90bfb0f2c1e885fc90a70f2c1e8894b0bfb158c07f85fd2e0913ae6c889350a16145c42d83d1079a365c4f789fb13b227d419f8a250d7a26d41cb83af023a1d4c4d484eb04da22d44358853076a0d5c5194dc190d61fe4a2b83b49b2f145c4f7885b073a142c4ec88b387a20f342c4874f1166504a6c8c5170a22216c6c5c9d114ca27ba6bac39d1396355ea0a889d159d2e9e32e942928e9216e49a885b174e26ea5dac56907960f4407f85fd2ab92e9e5618ba7072a14444e88bb51a1f5064b444bb58ad22eb61e583d114b12e9e13989f490b7216c4dd89f5158627ec5d3851113a12e9e2b481430f520f441e7955d103a21642c589ca959f162c44cc3cd079e1a74243485b93760f2c8bc865513f6216ca1096471346271404f84571132057441394db12c5216e4e589e722f219541e683cf10b6162c34e89c5090e54e444d89a311d637e242dc7ab0b162b0c0a1885a958705744b1465987960f3cac885670cb12afe32a9736951f0cfc4fc4a8d8296057a542c89108a529f619f83d890b70f441e78567013a216a53cc33f22c929ae142801c94d31974a88470d8cba1c32532c3cb07a21c442b0920f2a7d296607f84ba949b05744c19647132128de0ae898a945b1c442b084b8944b0eb435e4a1f80de0cd40a044bf897e14942604a1797de031c62f4a1582aa595c08b4a0b84062832504d5a3021e5b8410182d694071c2c3c9481780de04fc40b80e68f9b1f342cf4a01ae7a1cecaee49fd853e4e5c16e49f985020ef20dad0c31eaa06d483d49f383ba0a94109871b13db00f4012453d939e149c29e49e583ba0a24b9549e184d256624eec5652aa1276e1e783d110ad275e338821c8a5750ec4bd89190a5622a48ee46d78ade1a663d187c48c8b00ecbc981128bbf189403783410506503436b813f01ca074c0e887930f22191434c804b0bbe61724e9c27d0fea20c4404862500de530c1a0940d03e6074a4e7c3a30d5647324e6c681156d27262ac9550938f) (q (ReplayFast.packedGroup 6 0x31cc2c2888918f2237e5e8981d18e92226444828b160e2f445f5911d18b522d6854945f209d22260b08889116a237a477cf2f2696493437b48df8b0a31dc63c8bd1112e156c1c9859b298a0f444618c1918ce44641a1829f245e1c2c37d48b5b04a2c1c4538bd1180605ec03788b3a09e22c69a18f2e914f2c1c44fc27517a122265838889110a227c3e5877d2156228663b87511831227e444858511ca225e63b8c791806156c6c748899aee2c1c4428beb160e5a0c60c488597a2098c5f5482d8c4a1b623b3c6ed1d991966b8b80248c6b008cbe083d689cb19bc4f944b983220c94133905e88a74c3c1a188d3030257d21efc35306290f461ef93e2879f0d24b4c43cd83ba0ebc35b82892a6a190ca7287050c2e19bc38d43cb87124f44887975686bb0f14b2a416f82f618d40b3c3c520a9047e41696fa800b0a346bb4003823e059c002811f0aba0f441e7800302de1ea40a18885265d000e08f80050aba050c1e883cf06ba000c45086590afe4cba001c35d07960d7408f80050aba050c00183d1079a0f3c99784e51d2e107c290869b0a310f2e1d98005023e16042cf88c31122228c1e584b90ece252a1e5c00508a6047a1aec89f13f505be0028897023e00142ae859b1186207c1e883cf02864cbc1ae9689155a231c44483cb079a256ca9b8d1b152205bc53f41678296059a450c57507961f142678e86913f00142c2811f0aba0f441e787ab02864cba44cc6330df10c762ba831d0f91223639a870e88a703fc22948878f4e18c449e821c90d31c843d386312ee6087242dc3432d311f1e2ba87c48ee712a4af946498f5e537c3e385530c9245da2bbc6af0a7514d604984eb81f226b21afc33106bd126630483690c750f5605480af00490da62f285e32e6d0d9632f8c90823f0f541b28005023e27642c2855b0b36230c463888911460f2c1e689351a3626fc28389d10932143c4f7416f87ca139208fc3d5023e2af4002836502de258a1adc27923c505be0b78a8906b62b7455a435b8b0a167c460889b11322a5a0b7c16f157211342c287ab079652acb308aa10b56290c0808e850a6905be2c287ab09d605bc07c8aa1021e0da4521411f86ca00142c287ab12c627d408f89d1096633c44d789ef0672167c460889b0aee271427580f906b515deb2389e7159e272a08fc58507960f442ab811e88a70f2c1e8855709750da619c835b8ab20f2c1e883cf0b2e23044618859108e22441ad836908a621a415f44b3894615dc283873b2e7a043cad1928b09b10d9600189df110e0d944f74455a942559c335831d0d661dca1b2c4b312c60d942aa888707aa11544fa888d10b50d961ea8963110e11541b289f4912f160c54d43658966258c2be8365111b257c4fd436593760cfc1b288858b06272a259c3d513b111564ec89fb126a164400283cd096627bc4dd83a908aa279ca4c87e1139626a406980c709ee3f4222ac883135e11544e88885093111562ad83cb079e568c049859f1186224488c8455086227146e889a29107156c6d444b393de001419f88830b0612cc1c485912eae0ee41cb87e10eee2942443c3d513f6221c4ec869b1375221e1d9885a89732a1c5508a610b22003a0b7c55907960f441e7816f08a61954b9b870b09722216962859e82df22440b741678006059a275c55907960f3c27589ac8a6b0f2c1e883cf0aae14d21eac3d512c50d961e883cf0b360d94460835d06b62162441c55b07120d9242fc55b1b9221b2272c3cb07a20f3c7438e85265d0f561ea84e50009216e001816490371c2c8a1436587a20f3c111836306ca4cba272c93513a215dc272815b01f2568c4d78819901e167a272c581012613944e280b30f9a268a407c8c50fe3205450f44e587960f3c2ac84e48ccf1d3cbf746598aea25021eac00307aa277a2fec70b2acd16ae2be8a41135a010c26b83f50bda5cda2d4c38302020cc455943d587aa162425884db00060f2c1e685570b5216ac73b8519085617f46d345ab8962136c001851907aa16a42ab8589079a16ac2fec59b07960f441e688c1118622b445184e7025e12ea2d5c41f086a36aa2d4c5570b121eac1e883cf265d13ae04984e59b7611521eac96307aa27d44fd856100060f441e689df0b02196456689af1182230c45688a309ce126408d811d13de21e44da43d5800a155c2c083cb07a2047eab3870b0fe212e2002c9df0007001456183d513f6000c2b18143023e0f2c1e883cf0f5621644508a58823f0f5408f89d90b1227ea1eac4e50009000e00189bb07aa27ec272caa30e9609cc08f89d9158627d40a185690f5213942c389ca89cb0f441e685fc88370a1c47243d5800626ec56183d513de2744678841b0ad227d220dc1430f56047c27583cb07a20f341e789d9137e24d42c4807110ae221420d43d587aa13ac3a7858907a20f3427288b11112217c49a43d593b2047e49a80050a0a047c2d58667150e216c44288a307aa16a2333c5ab000a1414333885b110a224451b876787960f3c04e856708a9199e002850d0cce1d9c453815d07aa266424c89928ecf220c2d5c11f000a14142758a6d14e2199c2d58a7e8ccf157c1e583d1079e45e4a1586550e1620622d5cbb502ba25f22d4c15d1305047e28289d1023e143427583d5114e22242d4885b14f516a608f83d51156206c07f972e87ab) (ReplayFast.packedGroup 6 0x316a008cb070766223c0af83af0b1e1ebc0ee814501660e044a182a713161dd4008498b8d0e085c2fa85a708f500466cc8010928737fc4be89930caa18041c489430772219c3fa8dff13161a5c36a8c7493270ebc3d781dd0593577c05981450592085c2da95c1132301040c5498b8c0205140ee83af0f5e0e04aef858f238a1c14a3882c91ba21954557856118cd223e1d7858f0f5e07741d98a7327464f7c3af87750d0e057c164c1450166577c1c082c9042d18f60f5804b12b618f458383b3111e057c31e8b07131609fc0a28289130631342b28aaf0caa31ec63b8c5b07c6524c71a8c190496300a4c5cb0704fe0a2431e8983160e0e241dd886110ce44544048c4d131615940399157155d262e63d8c5b187a162c3ea86971be1223e4c1897d111d260e1ce8c7a8c7b37fc31e8b06911f0e241dd88632232223c63a463d8b1e18f24bec28518e918f631e8c7492b707ac0258beb160e09b41cd959d10ce20244ad8c5b018e039461e8c770a220cfc8b28c6692b7219c404851718b6376461e40e580e203922efcb07189a24345e840038006177a003c003000d00c600180308fdf000c3f748b9800622e22d7c0030b5d22de00188b692870cfc1938d34913f0e6c5f5488fa8ea313231ecc4d050a0e242b2865d221a2abc34b83970fc507ae025888f12b62e640f58517130507ae31e804b03d625f42498b0710b60a2c44f909e910b4b84093485b85161a040ee896f0dea1be410986b50bd218fa0f5c97d009618f45cc885b1306216c58381eb1316124c14686810dea1be430386c70b6618fa0f5c85b09262c1c55181eb17d6316c61e8bd1110a031c038971083d71d2c14686812e2a1be418d861d25aa07ac481879118ed216e28b885a92830a344a0485b892615b4583885b1286262e5f58c5b18f644745e8494381a60a3434080050dea1be409486070d8e101c0cf807f0c9e16840338d73042602c4055977709e60424012485b8752163c55182eb0f3a250a31ec04b173218f44c5898318ea262c583957d10b655f48ef8aa30d762f4421383a72d5a07744c894eb24712646213877f0e0a28fa42dcbd1050e5d4c4908c7718b631ec4c893e110b5264663b97811805262e583898b18ea55f42888bd118ce0f3cbc58c0293172c1c63a957d17a20a1c47ac07f129918f64be8b071732012c31e898b11ea260e288898291eb252447a498ba3be2a8c307951b24ea19344c5848f2c0e260a4c5d1df0d2e2c1c47acbeb18ee31d461e8c5b04e2031c47a498398ee5104633463d960e18f4069894901aa2faca1e8c5a8c7b477c55185170c1e546c2d980d3160e2fac63a8c3d18b601c4063863d00fe189c76f497d989a25f40258b991306262c6ff828b160e59e440e8827222a246c63b8c7b18b644ec9f08c0310b7216c60c498b989a2c1cb3c8823101202745f582691321260e626897d00962e644c18b072cf2208c44a898b17a257fc62d498bb04a300cb3c8823112a027414585692d5a0774002831b18320a6cba481790426316c32a9454930731345839679013a2074411884f1012260cb3c881d11362fac63d8ce518b5260e8ef8aa30d5e1ee45838beb1306271c62d498395461d2c2c782eb17a2260c4c5499197d6038c62d498b97d63064601839f06420a6ca0149838b1e0bac71483a9160e36041a4962904ba01cc289851719ba34b4b6d96b892fb2c1c5cc8c752eaa31324b7d82505161a040ee89cd2ef21be24b4c1d704c607e24b1c28d2e29258613181d7144514c604e853092b7223c0af48f580e2188c47a488f80960574616487b8cba1594a2a888f112a445448b8df728291fee35080c70ff51ff634080b32c091f3e14482b48c071aa43e78603090d029643d87fd0149255e059965292a7024cad1489d99ca22749f8494d80de0a0c7974125872604921e7c287079d252e221848c927b0f9428f490586722412477d5c11489237e1c793a6912f0a346c0465780de037a025c04b02c918061cc8c188bb709e466b41d1853e501205ec0b3156d012e63980bd112e23bc63c816118f6012c12e828711bd012e0018c75160e086c141806f127a31dc2cf83410c4a231c462880910621fd440a87f301ca074c0e8940d228204fc3c887930096176c300865730b924f61d38d81213e237c6018c5b093607741c785831c4123be44b80bd160e31e42ad8beb18ea31ec13883a911de0f140378943127a31dc1a08f3d269642f24a1cbeb18325a5cb59493d85d615fc62d859d018e2b6246fcc750ab6237c5e8857f0726197c8ec8697223523be5f5827100de23bc63b859f06821894463880910621fd407281d104524502477cbeb1aee5a0460c4897817a24f41458b0718f61adca4c857f00de225cb1f889f11dd225e6bb8ccd112d24f649e8c7892831a048f5493d960e2fac62d80d3018e24f412e806f01ca20244638e32927b2fac62d8935818e24be1348fc4911309a4af140bd98e622240b0892f126a31e40ee82870b0a31d405e88c11186445488c893d06aa0e3c3e98c032d320d241a188a0927b51d47108c4c926b31e42ad8beb034a31d2497c88902c20a3449782b518f2156c1d381dd051a161462689dd1182230c88a9119126a30649e884c718ee1a5cc1295d7180618b41c7940b0de124d61468d7710b6225a497cc790ab62fac4e78c5a9113))) (q (ReplayFast.packedGroup 6 0x27ce4f9802494c301fc0334a598ab6155c5bd4a578f9e034a528c6c70de1031606281b4949b427c06c8f8a948b10cc21c847a8993127423c84c908f9290e03393c7088112f638884bc8cd3035433490f2948304c485e4a3780025aea516c0c71fb1235e86888d71b8e43324aec53909562572514c595093e27d2295c1010a55288e2cf94b301cd27ee2d8874693eb3d4c7ec80d71f1527ce4d291f693df07740a28a15228e08440ad8e1b0a7227bc3b68d0a93df140c28791972742190a4efc9df0439279e01a89ac93cb045c01280a71359277e254870893bb002c08b89ac8ef71f3c3bd49db8a7a31624ddc0a7137527463428744939f0a9452d49b583ba0a2410849838aae1564625432d8ea20cb2177c19105dd250ea0f948b11f124b62ad85830d42165cbf89140916b0be40cb88a78cde37aa3dcc7190e2230220bbc17720891a8e2ca812f02c1176e49383d2825f04bc00885db0afa4fe445342cd85f225f43738252825f004401885db2ace15f40ae8145059a04bc35191772e8e19ac33b87ad0f721d34a66889f947a5ed2429c17b11691ee61a788bf0a3504be01880110bb6591c2be93f9059a5dbcb67812702aa45dc583922d025a1ee4a838f931f3204bc76c47b9878a1bac6b742cd802200c4ab3815d135a0b348df474d91a654d2166c0110062176c16686a3ae8e15f434c45af802a002408b44d78f721acc0f642cd802226b42d780310022559c0ae91bf00221eb401881450bb615f48bb866b27f20f0c16696472a3e1bac1e2956709ae19dc0ae8cf12cc2045cbdc800b11b6079c1c0952d0d7e0c5428c93630881176e58385db050631d22edc01100621a8c2be91770bb626b40ae95b1213d1a8e00885db135a00c40ae857d160e45dc106874d0d4521160978ff48e9b00c4008857d22ee176c4d68e2f041a0f14b30889e8bb700c40ae80110bb646fcab345db8e9a00c42ed83a702aa0574008857d028a33c4b309567108a5ee44298699078d214e38f91770bd64e3467883a70f5a0f144298671126624b4a96919d019d24b635f872d032e03bc18a88db022d227e5e897d71805214e2f58483125a283c07797b6908b0a1c0ee8cba8e9b00c42ed8011160e18f40aa80fb02ba1a8e0c28c7518ee2f442cf89d3118d03ee2be87c5050e077407d463d8afa26d22edc5db01a62c1ca8380112a7221141488fc48bef0a446bb45db81a62c1ca83803102ba126c7ec42cd803603bc9c040fb8afa32ea04ac57d028a1eb48bb95670bd619cc1009121154e0b343a2406b8dce1bd2018c011139e591c0af801102ca273ca108b072942559c32a866b185a227c2ed870b10a609fc4a189d1049217dc4c18c7b17a25554430886310ce44544048c770c7a0e1441a80951122313462d8c03013e162c35180e728a607dc22b944300d603ec3a6803090a71cec13f885293ab065c70f4853989a316c5e88c7718ce027cb2795468bb72c1c0088165139e50846ff85db2a0e034c512858f113e30b4a50866b2ace05143d689d512860d347dc86df0fba24fc42994be93ab2c1c0088165139e37fca8380d3144a163ca50866b2ace1cec2e385ab0d661f7430a8609002205940948b07284237fc2ed89d513b30a3c37b49d5892a1bac7cc8fbb1f823ef420992fc913f30b40b289cf160e09fc00894ab3036528432a9421160e227c4e8c983189a316c5e88c0318ce027c22283310abe1164a2d9554913f559c3858d91303652ac44f4073812601ca4e7cc7502be30b40088165139e3644a508655160e0a1463d944f18b5273e583950701a630b414289ce913f227c53989d118060e0c1da8863108e319c60c810103b1274619383311a01273e14a8fc4939708344d649c78cfe2794560453b8d6e14eca4c85372a6a1d943af89c50b9a5e124e2c7b92fd926fe15281fe937702b401249b593760ebc0a287ad2cc226d4ab394a10e3e1cac2418775141e3434a9682ab2ede26b24dad5671a2624cc38f89b4937735444cb9503136b1dd43b297ec935f1d7c3ba41f9813e19840fc49a98d4248fa4d1c6850ce608724adc583018e1a849ff48039a96352469245db8bb6200a450d15f0555223e6c38d851a6521164228ced04fa3252422c27104c63302401cc9504da329a3f7c5b525dd1c3605b92228c03457c6b545df872a15a432e960d28e916be58380d32a0e3f12299c533108903a62c18c5a818b073440140c3914231ea008c01118f1026603f92f68023177c008895b03d62c1c025860113062f4413c911f10c231ec31e888f18ee0e2413c911f10c644649f18861103e55fc5cc8865102a219c4048835222a275462d8c670b16524c35186a9288630643a689a30cc616bc04c85111879026619f827900e203943868dad01ce031406180e901321fba4d1c38927c6319c90191130e16300c08795a3053e024cab882dc911f2c1c4478c7509262c1c28b8c3d00e2262e03f8f52911f09e44c1911f10c24454447460197a20e2413c860110ce1fd46ff858f27be1a5c63a865f0da918061dd898b14e618024cec56127d9266634b94968bbf00442ef81ea93170ef419f8c7692870cfc1988d168c7b445463d87d50b16316a008cb07009607ac4ad863d0022250c95a48fb8b1648a238ec71d11f622da4bec7b12365250e4c187cf071225f41dd8861222a31d4447cc7b1eea) (q (ReplayFast.packedGroup 6 0x15c8dd4787974e2fc208cd30b0f0e4b3c1468595093606dc03983c3078a456c7ec90f3217a285c5508c0302320d04673478781a64c2c1e2828d0b2a126c4fa8f53217a08240e090568e8317247aa46e1954e268a0dbc0d3036d13d62c193fe85eb41e487581b3213d06de0db930b05ea2d6430384f511ca47b436381e1042913d617a860716b206dc039930b09ea1b843a086c70b6618fc21f97a08edf0f8c6fe474187525c54357896d1a3e17a42f2834f27d2055491344f5a9d6096217ac2f500fe10ec0db84f523da0354985859502c25c0cbde88e500e61be4648867b0c1e1d043c342f589ea47b406a930b0b2a06dc0b083a5078e5ef43b784970dba0f8c60c8cdd19ca1004033861305ea29ea3b7c6f91ae619ec4f889a719ba339403344f5836e53ac039930b0b2a09643b784f51aae058403f80732e0610ec2838c9124661e1e55c90eb21ee1e1c87a4d57836e507cb75476fa61601cc0db94eb04b216543d7859107525c543f086b30d5e25b41a7876f0cde08660c0821902c213bc53a425981aa1ebc1d483c704b20d3c0f08db495c30ea44b644f5a2aa183c27a4abd9186446455e8ae09aa33e947e081ad1f5934e60f095fc9a6b02747c04d33874a25f20dbd30b051a01cc2ca80d509360ea48f6894304b216cc98a907921d60f140db90bc84b30354a8d8258947f033c926802089cb06542728a3e9a5b0e9c143845b1bbe23740ca8cdc92e30a1c6ef819512e11396153819709c9349638a8c6e91ef1ebc47b4d23a97e18ea68fc5e32ec9346e29b925c954b49d45524d178b22598a254c4a908e1342e5f38ab917be4f845fa41c9839207347924d018b3e52cc0704cf5a3561b143e44aa5954a1b0255ecab9157a52246318ced8a7a323a672c12319b925765f98bdd29122fc23bbc5910eee140c011895c99bb0584665c9bb02aa33060908e1c954331940638bf4842b5de410a49ef95425b2c0e389ee997b41a485081ad209d29365268fd8836b415c03cc0791e6a06ac83540798382601a039c073262100860108079036e070c82240c5836a031479e81b920e132ee82b8cbb038606a483a4cbba16a06b483549bd937a07f451b407980f24162616c28703ba504455b4bd1a67e0842514cbd117dd1b4691586d121ca1b3c87646d18d9a1b44873437f828e4682039c50f261601cc514857d2ace5284a9c97030b2a127c3d1879f078e0dbc65d820f06fd28a6287930b00e6598467894a1041a26b4a9c97032f720a1c6168a2880e7143c0394c918dee389436342b5818e3162039d30b00e60a342ca82b5304a225c069836f2f86125c03f97a0856b01fc9858073051a0ad41e3836f2f86165424b974714a3034cbd042b58a124c2c039828d00fe001434d859514a20ad424b8bb580de3d4a528d30b051a2ed434095df2f86255c2ec81e126e616c45284bb581a601fc985828d0b2a125c5da83ef197a32448c1819f0c1a235a570cae117d132f65fd8c3b0a563112648cbb51ae625d4bbb940f0df13066b2e8c191dc603747b24c19acba036c06c8ed293df06bc78b48a1874e116c6ef88a122be4574920899e91430e9c0ee8cb908b60054450487b9e4a3c5c0d98f4a80e74c2c2ca89ef079e01cc43d80b30a1e1274648487ba61627bc1e7869b01aa01cc28485951ad2126c069909f1fb2306450b80d910f501ce98589ef079e3304985825d13de0f3c34d85950936034c2cf88c70a1e32f440480730cd127be98589ef0166577c66581dd050e5ab466bc211192a1762665c9ef1983034c0598cbd8b2a143c03f849d13e930b6bd78cf5022d27be0a2930b0d36165461681dd050e0e9c6bb849b13de3a9c4068381197a427c7a9979f01b653947ec915f1ad9329eb80929e992b08542f78210985b4c2c34d85950936035406990f3185a3f62648d09f2f3e29349668fd898f741e40d88f5298e706945e84ab5832a048c95449efa6161a6c4f786971ad231cc55a49ef874e0a1c0ee845b29ca241c8e989ef142a583a383c54b0e0e0e02639c585239a131c1aa8c1d18264e9c6104c2d942e29c4601c0c7180529c65fa8bf317ba2fbc5388be498332f441388fd52136300e34f8c6497a3317c29e8c8895c32fcc2958bdc90f72fd45f98ae110f62f9a5dac0ad19ea35ca5d6cc71034a31aa5d3c0c718c1203e14d80fd2f751fe6080880f0b310aee080859905761fe4466462b8c5647725cccd231a3e0f7468e4b7b9852031c5f04b798b22526259ec6f70dea18b43374b3b8a72561a05fd251017d2a764d08a9c95cf0e741cc8c2295c331445f281a518ad2b6e1cc839b199525662bc895895af443cace4ad18b0611142444acf8eea2622565c77706292b0e34b93fe957b2ffc606853d17b92ae66308c8d0a7a2fc253bcb3f14ed2ad66388c0d0a56323a53bca7716f104d685e9001026a3d4a4f9c9f301560092558cae715de03f459d4aad89e650c410b4aa98b062c0a552c1e1042924e63d781dd12712a8679a906b036241fa521c0671486067c2d883f495372e045bc852b1679269610a82190082269254bc9a3228d1ee63dc8c6c95230a141368bee9513546c3f14a87824604840124a85855616f443b4a838ea22c3253fcb0528762be253dc145070258dc0ee86c694ef2e0438c8b3c94e3161446f4a6d86ea55da532c29f063119d634386750439) (ReplayFast.packedGroup 6 0xe9c14381dd1bd6084c9c18380843304d40ac930b304a271c01685ad0b2a53fc14383a7078e077422d8ddf19721ad4009801500121b8461685370a8a15fc94483810c024e4c10991630449056698581350b2a53fc14383a7078e07740ac82c909363a9c17c8c7a82b34c2c09a859529fe0a1c1d383c703ba126c0ac8907043228341648a7b0421086698581350b2a53fc3454159a61604d42ca94ff0432126c14383a7078e077422d8ddf0c261a2c506876f2b820b2465c931b22ea084469c921f13d2004c05b85ed25120564220916307d11a2e10c82ab850e0e9c1a783c684330a1c1d383c703ba1a6c1a488a123a64efc10c8c2d140a45748af86470556296c34546e1874e0d2438391c322ea1e7428144e583ba1392334d7d3169e1b82300d195197108661d3828703ba2adc6f5860129c904d6985813504322924146802d0b2a19a447285090eba128c3d7859123b2058453a95a28cd304d410c8a49005a1e243348aa90dc11e2628482188ebb2c3c2ad852116211b862cd88c322320962334c55b161d09665868af929122c3a10cc219261604d4146802d0b2a19a447286e102c25c0c12c46e1a61604d4146859502c2225c1b797c3005a597c52c83970ec2086458891cd0d2e2cf428784968cd316540b0802d026a5c0c52c82192fa608962cd88c322320892290cb0d298a2bea12cca592fa6166c460911515ee2c4484793f115062d0a112ca7f161d086609a930b0b224764028867b07521f848f6828d2e2a1a6c3d7859504320d3a0ced0bd078a427a0c7c59123da38a209ad30b031e54e409a857512be1d7209ac02d031e54e42ca849b026a5b8c112819d23da01ca0ced363290656bc0ce8521001201845214225805a063ca9c930b0d3622d20c7c135031e09649b1850923da141c2ca864100fe089212cd30b26c61654ad78943033e141c3068225893a19a486f8f53082e43aa0c7c02d2616296412c818f23da0e9411283c704ba2aa457b859b1182445458583d3161e2dd44968b82844b03541e283430d2a2a6c59f90a9220a034c57b82251fc1063e985802d04b2296409a948b1286067c5a392330c1a063c3c48b31034a2e0a0c7c135033e18349858943031e1654a7f802d078a0f041a781610dc22bdcad0826b144e59fc8508777838a413a12cc02d26161a6c5be417d93f61e9a09ac59529fe00b49858c19026a05f4a9c82590dc11d7601686e084b30ea412c41b38b2a126c6729079213e10fc0d990ea82fb05f409a850719ad09662c891ed04b21f8a0bec02d026a4c2c3ae83c707520354069817d15ed1d760168a59183204d42ca94ff26161d74967877711ca0964a3d817d16462cc4a628b348eef1d7460c802d137a0d3cbdc91ed2bbe1b823aec13519ae1d7421c8c7a8ebb00b409a930b183233941e0859529fe5ba400b875d144e56840b0475d8d2a2a6c59f90a9039643f21f4c5950a4104d698583c5183204d4283864100fe031209acc19005a4c2c1e283c30b2a53fc2908a3f0416082409a934b086a10ac99f803708f601540b086e121de58843bb875d168104d606283e9087204d204ad5390786528404a89ca983330642878cd699cb165424d8c7a99af165403f849d18f5306698583c507861654a7f8c190a1e01fa60cc3e90a1e1654601c49d02692df652c8072968f2d1c5bf94c516f926f60408ab113792af6409881511462314a258598937b1a5454d8b3f201122d62d680728dc301cc2ac8b008b5b5b8c6788b4e80e72c2c57b81a5162100b6985802d29d60e9cb5685ad03ba01cc2ca86e102c22af41a788b500e64c2c01696ad0b5a0a1c1d394eb03ba1b842ca8161157a26f4060804f0d6a1b9c3378c952ef6024c68094b517a3072c0d8907a957b5ab41d3828703ba54f43b78f2314a31b9ca7289b4937b5ab422d86b5074e0a1c0ee86e11a5a19bc1a78deb2b4d21160e581bd20b11b864be95c1069d16b6985802d2d5a0a1c0ee85950b5a18160b095df0166335a2d6d30b005a0a1c2ca849b074e0b242d697a31ea64894911900100b65e62164c1dd2e020b222d6c02d2616165424d82872f410b260ee8ca717a104663d694a10afa1b82028c6af15c100b606982c9023201442d6843b0b2a00b452645ad80fe0b22266c19f283e183437842c981a6014408c8595005a30620e6c6a11b1901462ca816126160a3408c859500e607342d680d3078a0b2420881450af6577c1e18c971b7e100402b860500421334028460583fa28dc28397b880a303547ec907921e6437cb108a1715421814601869d00a116b608c930b0b2a01cc06983c505920584059946b06822ae21f4c0c5137a033a164c28d0f5e16441d491ed0fc21f8c2d6951b02c20784164421f908a408a0e6d30b051a165424e83c5217a165424e80730c8243ac03f81cd1ea505f610f817c841f0fa422041b79af233dc3558d8c82334c2c08c8a5111ca06dc0698abd2b5e33949a586f5149a427c83c820f29c52af6039930b0232294447281b728f6034c2ca816129d65b0cbd08c190936125c0aa8159157a1bc451e84f10b3e230488a8d0b04d25b7255ec4392f4129462ca8161261606dc08c8a5119ca5c0ca3d80730a0e2af2672c0d30b2a126c7ec909f0506285a63dcc7b213d294603f81190b2a125c5284abd957a167a66ec66f07c529ee912979a92db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x214e4298a090516609415d813511672f2c5808bfd00de09d40bd88b292ef2e4c9f78bfc90a728245bc82bb18ae2824988974712ee42fc429898309660d3a429d31114120aec09a8977217e559c3859747051623945808bcb17fa09d44294977857632644bb9311294219dc32a87ad0b0a1674461883514125d1c0a2828b074e0aec47282cd03aa336c5808bfd071609d40bd81f499b704d415d8bca92ef16142ce93111186446409a82bb179631544bb97e519731c2c66d4c9998a6531460947e799722ff2171c2e30fcd1f0e2f685f10f852d3e13a88e094a359840b042bb8b2a0aec0b2468b97aa199464342bb9932282415d83af0b2204d42ca94990d162d3c5418a5104fa5a846fd4a518b2a04d415d8c99169e28242c894990d161a6c2cf88c70fea2f5c541940c8d172f542cf809f11861a2c40f8c8712be294264cc2bb0b2a059409a859f1186207c88c95ed12be389a5a7c95f02c120b634d8164857720b45a7813505762f6c588809f0f990aee09a82bb0ab216142ce88c7101253f409a85590b0a167446388090576335c2ac85850b3a231c4048135050601bc0738c1919325fd45e64c998caa528454142bb8ab216142ce88c3223220d440f8b0b2bda2bd4713866119e259845828af904ee0aea416c59f169e04d42ac88c3112220b464c8bdb1912027c3308dba993320b4463880929fa32645048135118e202441887f5118a20543f9882d1b5b086c5be4c99826a2d3c463880919ae20b25bec00317ad20b646387f5169e04d45858af5161a19844164a03918a1fcc46387f5281a18941a0865514052d3e2ac8b4f16fa4c4409a8a090b2a231c4048c9902ca1564c128dad295636d6a7e8bdb17862f3c2c287f89b5b53f45ec8bc30a5614245e74c99918644642ca8e272ace05943d1974696fb167c2ca81652622282414588c50fe620544638809118644644488847026a15645be857d22ee559cba386550e160c6c6d68db519322f6c04f8dbba8aa319264cc57d22ee195409a85591932027ca2a8ae29b6b156498888c3108e23143f98a09051644644638809102a2df4ab3870b2e8e0c6c6d6813511ca53f45ed8585026a2f5c5e187930ff218a45e78507179136b609a8af516222c34290879311ca2be4314947915fe04042838b0496fb04d42ac8b7d1c4e16146d68d87193253144648c8a9b5b0e9c6d5cdab06860a7cb7094fd00de2f3c5eb8bd906824eccaf04dab8ab253f46d4cbd717b221b45e14da7875648626c5cae501422bd253dc6b514f5361e5e288c9184135d61938c1e9ad75e944d64d69873a323215dc38b02f60cd40fa83670575280e50197369aaf15f4a5084830b8d34e600084e49a5b0d149ad4743866a1d0a571cae318c9347e0bd8bd6905b09dc4164d0b83ba26d4a758c9500020b32092c6a104ca0492680d3bd10d933de8b8954899eb536c0508fae99af53f45ea44f989f24aa24afc57d12bd28265048cd717c933a61e28fcc925724ac2184cdb8b0a314ca6283d12912304c6258bfd021e1c3a66bca0919ae165424d80d3189228b45804cd794124c2c66b8cda99cb0e4c1e84cdb826a034c6248b011796315c06382630b22476471b8fc499af2824624853d1601333e4c18cf1217d32e6ab28b928d1715643454ba9918644647134a09941204d45d48bc10b3e230c88c906e99332f5ca628bc49833027caf44ba9826a2824985859f1182230c44d9119175216448ec869716de13d40638e26975304d4504859f11864464460911516de4fc45becc8f28ba2f6a5b7cb7d15522dba5becbcd290e318a5b7cb1911922dca5a7c59d168f160c2c28c6496831aac62f4b3f990e51745ea4b3da80a2e8a598cbff0a563162595cc8f181a5e346444b23991a323c4368c0c95c73054a628c6095932ffc631886d18c1290e521844a9537184cb094a838cba19845ec4a7f878a033a53dc62f0ded29465ea94db173928265048559026a4c44a508a510b0a1674463880914f62bdca7e8bc094f715642c2859d118e2024460911527e22964a7e8bcc94b344549f88b0294a3034c2ca89fb1fb2126c3758fc514a22cd413a8c9894a32c441318bda9493098c1388cc6948719441c04a3f97ce1a745fa4a09a616257c2be931093f72a8458849e7808633d20fcc27d03f106ee2f781ba901f0e34407463d8a7618f226bc5bb09ad272e2c1981c83d71ed40f549c786ea28224dec3a52431259e1c2928485e70e841794305860a333a4a1c1350d45108e21192f48f2b1e54571492d8756259a022c3a30089241e1f195a685e7047417948b5865e2b222e2cc531726171462b48a187362fc23c4c39b073a2fd23aec39b17dd171e2e387c48e0f0a04abd46e183be0784225468b91925174332852d27750f6619383d88cd3324c6748873175109861cd8261223d181604f826301c516b61c28cda8aff5f742cf454596de2cac34f8b7485572d943328b18844b0564979418d831a010401e89ac82b300cc4f34087822e021c4d641358b2a4c2c09a815904330a1c1d383c703ba18120acd30b026a0a1c0ee802d02b22de410c800511ca5e9c3344219826a0564985859529fe0a1c1d383c703ba0864a9e8a0d2b82294210cc219026a0aac9854219826a0564985859529fe0a1c1d381dd304a0b2410c91d3277e30b4502824d044a1b6ca078016844b) (ReplayFast.packedGroup 6 0x2f6a070c2bb262204bc2ac80e116220d8c16683cf05760d8c09785810b36231c4048c8915420062166c5590b02166c462881505de1564272857d19e235dc8bb95670e160b32272c5590b02166c461911916550d8e09780050b02166c462881505df08a461141f986560bba070c36305764c440978b1103f215642c0859b118a205446387f5045203846a08d3d1406503432e8d4281c30aec09785810b36231c40485950836038404995a30a350d8e15d9311025e2c440fc85590b02166c4619119164632345018c8883f315640fc828d0b02166c46288150b2a08a46468c230686106c0148bf48453047442941f9ae0616042cd88c322322c8a070c06f01ce0a0c1348cf880530d0413496712f0641fa001d311045203844e488c7101200a42ac800303f259846788db483f30aec09785591392230488a84e5118e20241b1941306aa0d844e488c50fe6205446387f510622024461883519ae07e45be4363a9fa2f5a001c229057604bc07089c9118244549ea80290afa1564001966119e245dcab3870b059a35dc27a42cd850e08344d680f92ffe2eb45f44003825e2724460911527aa23143f98815118e1fd441888091136230c2ac8585000630741b18ae280071eb40978145074a000c0ee828712e2296c69980c1054a0b3445e8697009e01740cb89bb152d0b3600c8c84800713945f7800317e108a615d80e11392230446287f3118e202401485952e0608a4b3094ab059913d65fb849f982e109608097fe859b15646da4229ae06559c385812f222a4f54114974706360b34bc78c1e859b5d1c14583a7294219dcab3857d0f5a051416681e30cd61eb42c9844b299a154a114d4fd0451038615d8559005216142cd812f2ace1c2c46287f31186228c0708b0d0e9e0d043c740e1acc252ac57c97c7160901ce3ad9438805300a403982bb025e15642c2859b118244549ea88c5102a230c88c889b028a16546c383a501c21a4459f81a506c62a0c2128347085e127c14f92410e6650d4ba182d901f228dc0f18a35288e046c0378138893f15642cd88c71012127ca7e8bd8893f232446f8bc2885f2f044648bf2884b43bc24f84390a3610ec212842f21f212c47ab90e321b217ec931984a81c3156415d812f0b0a166c460911527aa01cc0148d87118e202427a83472e8e53f45ec8bc10746423c3ea874b01c22f0c14f802307ae236c03092352da903862cd88c32232038227ac559057604bc2c2859b118244549ea80730052361c1d288c50fe620544638809118644646d54229925a2f5a070c38f04521eea014c073057604bc2ac85850b36230488a93d5005213d440683cf01c2307461088df17ed03861e785590b0a0aec097859b1182226c88a88c3068e0384643836318c503862ac85850b36231c40488c32232230488a80e128ea0d543ea869714e3116c2cbc0c1003103860ee83a7028a0aec2ca8c07071e1ef432a8ab71bd6024c0aa89710702030415280e1274a01a42cb480d80520aec09785590b0a166c460911527aa203460e81a517bd203615d812f00e600a427a85590b0a166c4619119028a0e941a38c7317de2fcc538865d053e1edcb1b96350e161afc56380231cd60f5a27ac5590b0a166c460911527aa230c88c84e509ea203460e8c211ab2307a406d6ad050e07741d3814505921d843a788bd0d2e013c17c83011d791d864a68c8489eb230c88c88c1222a2fbc5f98d5917e113960d296bf190900a603982bb025e15642c2859b118244549ea8595051a00a40028c2109ca0e9c1e78bf7059224c40378c172f7e3d4a272c5850b36230488a8bdf27e23052014c28d025e15642c2859b118244549ea8029074e07742728c210252307cbfc885f117a305c5fb86972b4620340848a0489cb07741d3828d118244540a28d3309ea22f434b804f032e19bc55b8deb014e139227ac41b074e0a3446191191182226c2ac8c8b18120e3c3de8655156e37ac053897109ca0304027869709ea3182014c559025e16142cd88c1222a34b446191190ec22ae41d1874f17e625745f3898700520d0c14f870b245e2fa2039c5590b0a166c46191191c4e0aec09785590b0a166c460911527aa2bec15d8d6b0b0a15645878b0b00e6237c6e2c41b15f135ae09785590b0a166c460911527aa2bec2ac85850b36001446191191182445458682592d7e106c57b4d599ad651d22cbc49b1add08a62cb88c5102a231c418806f04d2287c19a8d59057208a40e74d6b86aa504a470d6bd1181215e1c58277066a05ec42b81f501260d9c6b5485784ee23821b1c7ab088a1a748a79415090e13741b188569a9335243a78d289b871b7ca504d2da7aa2f7cb5f8c1e99371d4c6114ab5823a49943a78c22925b5afc5e04761a39a060ca098c5b0d562faa0c1cbf10d563182090c76d075605141a2892d053e1d846968ab5248208740908733045a060c01282d903c628da528c3850706326a15dc595057605922e2c5c5184d214e037832b027d0aee6e28dc3026a214c15d85950b0a31446678bcb1602607462a8cf114a2312c6e3c7f917f9370e6e18dc5826a214c15d8c5118ae2f2c580859f1186207c88c94bb08622e4c4af8c549b8704d442982bb0b0a4c446288c5317962c04c0e8c551b77280c2cf473b979617541c88151189603e439d870e99b705ec504c275209d)) (q (ReplayFast.packedGroup 6 0xbac1a38d770d5e1acc37186e50a820c543b18869110e4d8c94b899f0a3217c42204605928a056a2e1cd2107f234722ccc9ab0d66298c12485cd12fa4c8c4ee81e68ab3047460744df8ed234348e783450d5e1acc434851888af110430c831508a70c441528126885f485c16f43cd8e5e55041a2829f1ee50d5e38c97c68613205411442f7823a308217ac5770e9a19dc8bb40039b72000a110c2bb002107b61cd822282eb1adc686963e81f7546c360861307ad035e1a1932a800703ec2ca81650ab20b242c08599118a1fcc46388091186224400182bb0b2a035c110817507521ebc24d816105ea3a94ab394a10bd61a3c3258647070207b43cb91bf2e72400417b8a4085eb0ea43d7849b02c23a948169567294204a42f5868f0c96191c1c0830903d905d62bb81612ace528446f870b0bd619540ba95352e8e1d2c18d878f17ae565c63041758caa034c0ba8be72b2e2f020bad4fd17ae2f3445a80c7178a05d47ec42c985761a8a110c0d704421a442ac82bb002216042cc88c32232165424d8b3f150643ba110c2bb0022035c0018221059254d43ce9746859315642c08599118e20242178b6f00de2782110c0d7057600442ac85810b32000c46287f3102a230c88c889104421adca9a828b2e8e1d2c18d82c9199a08a46c342c98ab22b246d4809f28ba532c6458655287e1e42110c2bb002215642c085991182231440a88c71012226c069842f16de031c22286051bca2b446f0932f17ae137c3db40d7800615642ca89430b02166446188c511221fcc06b80d90442126c0b0857d2ace528431e87970d32195406981ed2e2a3f6434b825d1bf6285a110c59501b20ea415d8161101a559ca50831b14560f1424d870b0caa427c8df89ad012654cca659057050606fc3c98d7881b35c0c0b040d780060ea42ca9311028a08841ab80d703ba0a1cb568d7709360b24bd197a10f4a539499c82f481af000c9888145044215644a185810b32230444d85c300060ea41ab89432622051411080d71b020d242ac85810b32231c3fa859504ba126c06990bd1fb2285c32e86d921de082c0e1905681af15642c085991182226c2e185590b0216644638809118644642ca849b01a63f6450b84532f1a035c06c8bff2b322f721abc2bb00064c440a282210ab2250c2c08599118622441d487af0b2a0f341ab81dd2c4a0a1cb569675120e283410886550126281416484572636126cbd083db25611ede037971c86af0f340019311028a08842ac89430b021664460889b0b2a126c1ab85c398c6321c4ad8bf286af15644a185810b32230c88c88c1109e226c2e18935274e19744ad835506ae1edc5f88a330e1609645ef493581a6285c7ec45c38ab2250c2c08599118e1fd462f8c6109cb1974a0643cd80064c440a282bb079a08842ac89430b021664463880911864464460889b0f5e165424d8ac90b86321c27281291842047481644e592e2139453845c38ab2250c2c08599118e1fd446191190b865e3432e940d18110f360a28221128615642c0859911864464460889b159225744ad85c3190d08862ac89430b02166446288151182226c1d4828d079a034c4e48935199a08824e4c0d3051a0ea40028221ad2e27241108a0184522f7a110c0c704424ffa4e4c22918290f361e68938926b0a344a180d30ab216042cc88c322322b2449a895c8b87301ca448c8488a715642c0859911864464448978d0cba51545ff4363853e043c50095a281f7170c07d82bb0b2a0d8c229892d917e4c44b30851a91c7047457d48b7aace1ce4a508145261e23943258d570dbe26aa2e1c0fb26224c2c00181450f5e156415d8595160e114c2be94a10f8a17ac0c688b70936120c34790570b86192c32381ed0f2e1dfc8df9239200242f41598af8916f52842be87c50bd61c2c15d88b711bf52842be87c50bd6135c2ee48b78aee2c1c2c0859b118a1fcc46188a3161a2be445a88b715f62c144d586b30491114e2ac85811752166a0bac6dd135503ee07d845302ea2bf20fcc39f03f123260fe88e282eb000c15d855902ea2c1c0948b0b0b02166c46287f315f604744648b0d0ea60cbca1248c986921f56195902282eb2c1c1d481292c7e05d2229cafd01f6000c22983632622051449c88c9079a1f5458548c9850e18f41a797148fab15642c0859b1186446457c978d161d114e07d800305762c1c1d4812902eb2bdc57d9697023a05d207dcafd01f6000c1a1836312c64c4412c870b08a6598440644538ab216042cd88c322322c2c9db8b0e84b30eb43d7829f028a0e040ef963706865a9c2298a35004601848d841b386821f5207dc0030ab20aec0d9931126160eb41438b071aee16042cd88c322320a1c0a281dd04b203ec08c86bb29c906ce0d9833515f1203615d85950afa5c543e294a1041a46fc4d641b3901a2bf42ca81b3000a0d1c24d90bc8367000c2ac82bb160e16042cd88c32232165412c97030afa1f14a50849b0bd619cc85e89ab078a147c9cc89e90365203615d880c916f1c54be3480d8ab22c1c2c0859b1186207c57293ef15f11f5646287f3118e1fd431285ff2c961e423c4c60f11dd17ee0f18da689eb1e242df44e581822b0a14ec29d116d0d8e15d8b06859b48c4bc3811681c30dfc08b4003a616000c98882bb025e038458885590b021664463880929fa) (q (ReplayFast.packedGroup 6 0x1c863b48d0d0f4e1abc35987208e6f1d2439b41b983723e8a157c38f0f520aba1edc3db14cd22be0bd8bd2914f018c093489197a605ec602487fa6c64bda164d5cd059121a6271813a865b5194135832c82cf2a3c19e81668a6f14dc30b825490bb075c3a78a2090a30e4467a43b7a86611ec1db87e08fcf120c98c47d386860a7cb63863b2d5218241eb436986d248223e3cadf0fa51ede2b1829f26560b6407c870b15291dbe448949113591c9600a80092c790c7618e87c70ce21a0c392877513551cde91e946908fd0c76ac587c7063a1cdc35d89aa8ecb1d943388683159e268439387728ecb15e43e4958b12b21ce435d89888eb3344c49985bb0d76271239dc6710d06234a386c3270e1906362be9463031914de2bb9535293214dc08a470d873a330a342d4bf236d191e2c4874f115e44ba196c69f065912f625084bc8bf30e7454594128b8b18c437345998d6e54d43b295d6865b249441f892310a20cb219bc28d29d607741d38d0b1a661c34a7283370d6a229a088ca5510c204422cbc6310cf61be2088c39b04ce04422aac8d32aad14fe39385cc83db07b420344818b9a45da22ac45509010bd622d94e505e90f4e0ee83a7051a4fe433f8ac10a7e1dbcb9543638ace198405094db27865152199c8d30fc90c26a1591790bd615bc3d683a7050e0774b5694eb14b62a9c0ae82c71ace1c3417ad3bf1859007e00f852327ed0b269c3821685671a142f287c884b30d4c6d3835083db29bc0f6422183ba0eac4e741ed8c22465c12a41678c4a28e204ac1451271012e19291368053528433b97030afa15dc0a287af075a025417a8598800700a400182bb0b2a24b2014c595057607b402540038052047c00182bb0b2a059c097822104b204a4406816511be126c816425984420aec0b38029000616542be812f0f8a04a440694a1237e26b47f29533201a0d3c81182b3065633fa110c2bb02ce04bc0f6c0290006304c85f94491602064e18488c482cf0aec0018c4d0b021f9a04ac5770b8e021e2d8819280534c2c04383432622051408f930f02ce03ec0148363116e0254b8a4029823e021c9888145261e059c07d834300060aec2ca822118a6315462890bf2892230c451911908622f2c12c841b0e162c045f289c7189644c407c88c9005103ee1a187691aee3434bb8864f01f5059e04383432622051408f930f0576165426f89c70a35021e98581672622047c00180870b3e0b246678c5103da2c02164c11f2622059c16480870b3e230c451857d0f8a1c2c0018bfd18a22c04be38c4b19e207b65018c52810f15f417a808682cf0aec00181ed066631445fe8167184d0cce008859506660d1c24d90bd066a2ff20f6c11f00060aec1e98c4d217e160462a83330ed254d45fe8be5184e0e3c19881ec87a74c4408f8003057616541648333068e5d1c32343338f6e2ff20c9c6b31355047e001811f18ad01ce2c283a10eb601cc29291ca823f047c0018db9184d059e19885f91601047e00182bb023e3134001858502ce14940398c1282cf51244708c12823f047c0b381930666000c628855513060f4c2cf45558b0a000ca248b0107a6312c5018c532cc2371a1e9c003118244546788c530e9e453c624433390ba064e08f816700060b2462881930aba2e4a0c9cb93289223044619115103e0f4c4bb8be508361cea08fd0bf0006059c0c983332892314462a88c322321554613839d023e4fb436691cc8aab000ca2488c1222a0f4c5f28c55118644642188bcb27aa304c46388090b0a106c5808bfd071e5fa432a8deb0b2e25c2199c2bb025e064e5dd816700060b245c9944918a2315446088c3222a207c88c93d507a625dc45d8c1317ca2f2c20d81d10b89059e0018c570eb2064c98881672956260a0b3d3110eb2064c15d8003025e15544c18167184e0ccc1b18c532a86203608e8c128667314c1998bfc82cf45dc45f816717fa37a46094167ae060d8ca5e8c5317962ff4459833902f6059a3acc0030326156c62a4073a7aa04740394223ad0a214a0c9c80d26221d640018869044659840c982c8844721a41ce858500065c0c528822290d3000c15d88692cc204bca2488c1222a309c64c8c5306865afcba38be490d3000c15d857d025e51245fe88c52e0637a43f987c518261c2c434866718a51d660018c570eb20e742c2800318aa0e24111c33b0445217615d812e8327064c3a78c528eb31d64406c00318ad1d66988880d00060aec42e812f28922304461911522324f5449a40498942512446188a30976231440a88c1115a445484793f10e961d649b388b9023621fc5258049027124d615d8c2718aa304cc12800517ca2f2c84797e50e961c2c01183d72f821c3a42ed31100060aec09794491182230c88a9119184e315462994130e9e0d5465c8986901b000c15d812f101a2ff4a2488c1222a4f54609885d10d3309c5e58347066a05ec580905500de5d3242ec005184d20360018bfd00060aec09787b798aa217c62943cdacbe0f3214ec7ab0746423c42e87550eb20a723a6c28b11c907461a281d08e5f34346b08a9b10f11b661ca866503ae33d2043d4a10cee15dcb81814507521ebc4d586b314c609242e68d3303ce002c043464787521ebc3b48d0d068e001432392470d5e1acc531886911b6049c08b96cf02b5191e1d487691a1a) (ReplayFast.packedGroup 6 0xb8e2ad94491186446426d81290b2a0b8c5e28c232fca423c385874b0d450b8e2ad9449118222b446187a90b020e7c039811d18e22f6c8978e132046075c1c982e2857726242ad944911864464460884f057624ec0d28c23023a10c45ed8dd11746501414c81f8931330840398c8e92770aec1859449034a2314611881504522c42397c4db0252000c0a888d106920ea46c0825d0e5e30842ad8afb11723052132cc6b08622f3a12fcc1d08622f120a8c0030b2a21e4132815110f216541a1829f2dc205820a8c00310f21654132815110f216540b084db0252000cb238595021e24ec2ad944904be230c1c991190f761ef4385865512a723246f9851e927730846458bd912762c3a331cc1f00e6323215dcc1d00e632220a8c87902a2156ca248953053e230c1a19405117e44644c482bb053e156cad1922f01261c2cbf28bd515ea09c43318bcc92a7136c09489531313000c6e8931092ef047419788fc92a7156ca2488c32232254c642843117ad254e2ad9449118644644a98bd5178a2bd408e832f04e223f24a9c431183a2c2c49dc11d065e098c47e415190f2000c2ca815104cb37440b04151917e321c0a888bf17b20994ad18093161e198c63148fda0320f14811487989b64c5a351c7a70c6e1462072c0e50d451f5664594c518411a9631686e30dd24dac10e45ff99122f6c0928c648a8f151c35586a11911151e43c8c6487932c3457a8b051552339215dc547173905465878bd902a22e82072d30b077e039415d83c887b71bd437b862d0b950aee2ca81610bfe1f5415d88d102c616142cd88c32232423c3a58135028a15ec1ed81fb0d360d2425997e50e161a923eac69b026a2f6c5888263057623440b187d490832c443eac8b918c917fe09a82bb11a21a6c5878c8f17b2318c1d186ab10810f2615d88d10d36058c45181350bfe06945a083c88bff32244958bda82c7142418540e5a6160efc07281628367172c2d040e5877e0aecb2381b30fbe03945868c8d0a7a3182072c13509660e4c2ad8b470b362304463911510120f443ea850701ca2c0c61c8263297201c45ca8953144503969f88b1113f6311c13180e489672bd45e6853d17b506ce09a82bb2c8e16541d491ed0b221f848ad874b0d2e0144259830b04be06cc5868c6104c622e212fcaf5179a09a445c41b384be06ca259c5730e7a0fac8be810f02c1097e1c9855b0682097c9e28b05117231620d9cb0f18c622646104163a62212cc09a81b30bfe2f545ec816317b5228e64381a5191d17fe2ca80d501a617fc283849d1fb243cc4fd86ab10f31a7c62f41b3826a0ea42c8887917aa2f5c0d9859e90f316443d784b3028a0aec2ff84a32b46043c47e8465088e1cf457045ff8bfe21e44958c5e90f30e4c2c18125190a0f4463545ff990e322c63185ff18dd12ce4af84b31146155c43c48a398d6176c63848798966257c5a3859b1182445443c8c5f034a319243cd3f1191232342ff8c708abb156c2ae8ba08fbf318c6768b0e8fab2c144ed8c708eaf2f6404d8b0e8a8f2e1c2188ba08617156c2ab8c6e81f721e41758d6101f6151c185471d8eae1c723b6c3ad0d821f7a315c62503a512eeb238002877f2f7414ec29d077e4c2a1edc3a5053e143c3b6816d084e13c401143bf80060efc468859517e6156c3ea8bf50b0a0f6c5c4862b0b350f6e4688bf30ab60d240a281fb0af624ec5f5944900e6230c5ef88a3074a0a7c002943702da34dcb6a8bc117d203e41c984a109760f6c4c2493b828a16142ad83490a1204d45f48bc123ba230c88c86fb0e1624ec1d2829f0eda46c49b382d91baa1e9a49dc13506922f7c1d091cb0e961a963d386a50a1e18b49aa8d8100fe067c53f47d586921a6c26f8beb17be04a4397c11d0fa90efe3978bf5000623445f9855b12762e2431583bf17cd18ae2c2862b17d2230c0e8850917d601cc5ef493b8b0a23445f98bef06920514c0e8bc112863744aef80b300e62fa407c810517be5ffc1d2829f0e1658d416c96370002386c9b08a370d7e269449d92e88e5f000c468869b17e62fac2ad9449118a205457b872f1401137e8f684de853b25dc2ca8bf100060584b238bf313122f044a18dd12bbe2fa407c829c93130e4c57b8be70b060f445f48987ab46260e04987cc92ef000c988897717e2260c4a18dd12bbe16044c380f90b36230c4518bf3097a2fa24c3c55b0aae33aa4c1cbf317de24ac5e042b7856e1a9a4bbcaf70b3e230c40f8977171252eca9c8bc092ef2fc45f78dbb15ed080e102820308f5064e0c983be92bb09944d4421f99c2087a4adc56b2686418a49ed019212a138c855493580ae0082496cefd1e7a04c47774923819e4ec406245ff8d42160c8ee88c70fea17fa470c6a104ca37ea464c549119113a608e875309d123262b9893d09b11236063848c91330e7c420484389222262420c26303ae160c063923f1086210429388a9077d22e603787549007352440148b78ea62d323aac0c715b20efa38bc32f2ddd1a963d393552f2901261d1855b239a1a9484787550e161c5ca1a80f90091198e06394b4896b1d3c3ad8b48853b1c44bff416d8a9e586a0a8c4b5297503ae1d187ab03ae0e442ae81432a96473484789851182230c46686a50eb6198c42a881f02da0a740758150839b07346bd41df83be47da459c74f2395)))) (q (q (ReplayFast.packedGroup 6 0x305ca578bc4820b0174b2382ad00920a2cc128c8b17b22c3c0828b79199a31e40948c2104ea25da082c05d2c8e0ab4024982519160a2c4728c8f0afe308202ec0030b2a059498881fb020a017415680490212321c5ea8b0b0ab6048463a94491182230c46288ad223220540a88229183904861c9855b16160ab4024869b0a1204846448c6b183a16148ee89850742231c46291cb106220540b182e905da1f34037827503e6073a0b1c121183a214c5854109a62207ec082805d055a0124084855b02c604bca2488c1118623144569119102a10c457a8151043708a412f41518b020e9c1a48145053e50dc920815104c9058e2ad82ad00921a6c090892b17b62f14263869d179904260fd82ad00922c3c0848c790b02167c46088c5115a20540b182291841058e63c83a70692051414f9437248231bc0a8c7330e1e0b64563863503c600943a59673288d042615680490d3604840b18c8f1842131c34e8c62820b000c468805d80ba000a074c3911f5e5f7a065c58101d102a646d96d480bb032c15680490b2a05940b094ff074e568c08781fb00ba0f1447989c706f20a7c15180a9020a04241b5807f11d20f9412d934b087e1aec01088ef2a32086a084c23d14bd02a62ca81610196568c0fd810f02ca0ab4024805d078a23cc14f89c7015204a42ca8165078a0e9c10f92d911d2096c8ae931d268a0082054c5950a0e1a8a02ec59502c207ec06595a30152059447282ad009253fc08781510f5e04140948109004a04bc1d383c711ca53fc28f83e5049a017496c934b0b9e523426c405d874e0f1c472872f0eee28340c482c3048e56fc02e424dada22a4c9b285e30437346c3f041518b2a059447280cb02c2568c05481fb02a204bc3be8129021200941568049074e0f1c08795a3043653941ba824d00bb1294472917500ba4b6449e88970e7a0b742f48840849b086c156804904aa23a41fd421ba63a45740c485cf25b21dda0a8c5950a0e127403f8641213e43ac0e58f52820b15cc251859111ee1194223873d0e5226843ba88f88197165428d82ad0092086c2ca816501960ebc8ad823d02c207ec1e2876506d601a42c883e904ba05449a580211502024c51181048437165428d8595055a0124065816502c20ebc1e383e9049a15eca7f85910fc2086c27788f7213e15ec9b2843b08c25c1c3bb424d92be146a10dc1050506066613a8bd482a359ac21c84332b0a178cac0410587922c3a065c59502ca4c5c156804902a20e9c2ca80cb053e0d0c0b08d370af607ec0ad810503320c3c27d83d6833308ec0ca865881974c440fd8145055a01240a883a7019608ec11a88e906d6283453f40cba6220ab4024971703f6054410d83c5049a08f496c917503320b1c2cf83e90822230c88c821f02aa032c1a0832b194234ec2188d3e858f018418291932da9066611981fb028a0e9c3d68199143109360a883c5049a59dc1f4859f118a2054034846f01f20b1a237c43b09bd0b1e0a082bb86820cac60f424d82a20f1498881fb06d506661d3823d0466066415d41518b2a0ab402483a702c207ec47283c702a20b1c474857b07d20fec8dc95cb049a01742d885bb29ca466c34695ea87f71cbc9b28c7a858f0ab402483a702a216540b081fb11d215eca7f83c70f5a475c3e282d3058e26b41c0846f237231ea15dd5c119c60aea185ca450c8105461568049074e0f1c472862127b209541ba81e50b2a05840fd92d9055a012445181fb0af60fec0a896a926aa179c2f182dd02aa4d9423d41518eee0b3c0c4815b0b62024c8e196dd0b3e230446188c7222a4464404830b02a22534a618cc68617161418587d50a42097c9e8876087f748cc16883fb2d221dda451c1fb0af6475c3e285c728ee0fec0cc8c970eed18861568049074e0f1c2ca94ff11ca18841239693141a4c743bb46218b2a05840fd931d22ba06242e7ccbd0b9e188244bd3d904aa06644c742d9853e369c00082d888cf118423386ee8b9f27fc65e44d1a68e134416f44d98ae60b0c16781bb268e173c26c455da70e157229cc539285921164c795d681973cf47e690b301963dfa420c84103963d6c7a484e31df9210687f90e109c640c23bbc777108a5b7a3bbd0a10eee3cba3c1c0372b751cbeb748bd1193a428210fc21f1259032e06590c68d4701fc601455d80860b72035c49114f6172c421806a89bf40b4a3690bc86d703149aa80ce85c7286c69b42bb92b21a0c10e415196fe09dc58f40fb8d3a37ea075c8d500cd0126001930b077e03940a888d10692136c2ca80eb053e03ec02486a31aee09740b0943703f60c2cb6a86350e96423c42040498b2a03ec14f800311a20d2426d8049111a50dc31a855d0e965124451908f167a230a024c59501f60a7c1d2800311a20d2426d830b2892228c46088c3280a445402482bb174659f45ce42bb853e0d24b1a83a5028a577cb1b86bf0c690126a2488c3223209940248c8908622f6a024d4491186446446091152cfa278c5ea80492fc903ee3d784df01f503ae001930b077e03940a888d10692136c2ca81290e5e262415d86a305c61e0c1b58b8d178a03ac611436b8ab6512445488c30f520e7c039811d17b62e8c70981d70726501414c836a8f071cd41a495a3021e242c16f836d05460f1c9a295d10b621e0c3d346a3851a225c1b797c302c1) (q (ReplayFast.packedGroup 6 0x9c435080e3091a1b5404984430caa590c2a94019809205d400c83bf15f2302c603855b04e201bc3aa8bfe8033000c2ca8019026a004409281930ab60baca2488c5102a0584268d5df01f2287a175c9310ab6381c0018ae5160a577c19a80f92892231440a814100ea145457f4193826a00447038b0f1742577c19a806f0b3e03e48e44125803204d40088581000605d42ca81250ab60e3c49882eb0326217ca2480b309a2230444d97e90caa31b45f8878718c25eb4350894a85d704d41758010824b04d40088e0700062c3c2cf88c5102a2e8464595df00f703e4b97401982ea0e7c34d80110b0200642ad8931024a5124461911909ae01ec1328bc104e22f045e687630a2a2f2226bc17518d616540698a172d3a3f62092cb0b15ea2bdc0928b028033135c5878bf30b3e231c40487c30031135e0ba8c86873f05d41cf84d111062f5c4e58c6089a33214a448919115238cc62f439f82ea321c5878c8b0b3e231c4e98bd88327381c42f8b9e82eb0ea42ca9311073e135c34d819302ea001406981292d2e000c4a085410a31064e1cf83a909ae064ca9a86b705165164ba385990ebe1e6c0f2821d0de219e40014193a6220e7c34d812f0752237c02e8595000615ec3a084ff2d2e064c1df8af918162ffc134855b117107e608e900c832713440c9800303f21d845e244d195ee17c42688afa89ff170427f439f89760e7c988813512c60a342ca80032bbe1a044ab93730e621be23b4c05d15f11cc6248851e873f01741cf9747069e0e7c5bc8003051654d42ca877100d6147a1cfc05d01a60e7c1df80030e6247b4a3d869715f22ffc5e1889917ed1cc657c8bff018e1cc21cfd31107521da48f6947b0b221a5c3f0874b0faa1fa43d4838f120a2fc46308c1f073e2f5a3f4d3110ed20ea42c887e10e961f5464587e90fe31f0c5f947e9a3da01740698339069e3f323eacb0f120a2c323b4c0d3025e000c17587690faa1cc639884911fb11f565f9885f0f0d1da600187690faa2e9c7ec47d590be3f643e1c0c718c51da624887318b2a147a175cb0f10be2c3203cc3471a1a1da46bb82eb0e6208f43d3851500fe2b1403c477399ee5d623b2c3311b811d8e03887548ec309d43a4c17b00de1d2454c807f0922415a3a4c17b066a01bc7818747a696415a3a0c749276a056a39ec8b7170514ce3558b02873f0a6c1cf85328e6f1fc441047339fae3e742718fce856b0ad45f442eb85d6150c39b85152ebd1c8602a81268e3b3f4c0e18fc68be305ec57a4223818e22220c9cbf317ce2f7c2ad819283f30a6c08e822303f1170668683471aee1b8c390454183be2504aef85c1080e298227fc3a909ae1a6c68682eb068e1da46bb86af0dca1b7c3718541110e17c4a19851909fe584c97595b3129d1aee3018c588a67031c0eb82630a6620f2321c2890c8505f620393f30b7a05f2354c17b170d196e32d8d530ea634aa2f8d3670ec61d1c2e585f11a351a9635986f68d4716048ee85570e2a4b14be345478a8e137c5f7446f8ac211ba2c1c6310d4912362c1848c8d1b1f2c40142c9a7120b22331c3ab280d12f62b084bc8cb7136c6a4445595ba115232cc5632de1192633c884286af00049b042218ac20d5a043c5bb010d051e0a3822089af16c426b4049855a0122072c2ad01c9077e05581de8c030dd43004621942a0202301c5570ff117fe2ab8abc8233051408c45fb8ac21fa22ebc6490fb917262c586028b8f1ec45534537961e131c504452195ee52e45c444fb82f6345226fc547147d0fb6b2387c307d91366610975118c513460c89044898f05ec60544c19ac62b32252cc0b27c63022251cc0717fe272c605446f8e3250ec90684c088cb17fc5fa4461991210c4647443b873a319221cc5450d561a7459743fb84fa1a7436a43e98e9e326a1e8d3cf07935d4463040cd872603321b5cb1129722e8a0b6c55102d90ba64d682e92d9e488a182c57d294219ac2e342e98d6e14dcbf642d99832543c5e542c7858e1d0479e42c7858e5d2c82a42c78382172482c424da2f657c20e7c05b2e35072685884e32175058e0a485fa82a3133c268412191fe078c477410f8392425c0e38f4a80bb16540b2805d055a0124084c0030b2a0862082d6cf1359017602e800281970eac0ca8a6480bb4c2c02e82ad00920a2c472931100ba0ab4024828b304a0424ad180930242032c5eb8c8d161a2de4b8a812f0636499413a881681974c44084810f2b4607ec082855b00ba0ab4024828b074e60940a886b716f25c5406597ed29ca0c6c2cd874b2b7e0dd446281890fe6582c16e4151824204249888bdb130e2c42090c109096204142ad805d055a0124c1285850b36230c88c812117ae27ac60f83932fca0e844c28c61239a472c2eb865b0d521c72090c1050ab616142cd88c71012230c88c88c1222a4c4402e82ad009260942908109021e16549e78bc507265f944c2870b0caa254cad180930a0e52c46084109a622041402e82ad009260940848121191a2f6c1c98c71168e0f42090cb7910f204ba084d3110af604142ad805d055a0124c1287cb0b0a14842cd88c11186231488a9119102a04243318bd718ee307c1c997e50742261438591cd2396195434b874b0ee60484621807102a203e44c1815a82a345840a0412185160e9c24886f30c6618bc4224109a79e) (ReplayFast.packedGroup 6 0x161430141ef979a2f3c5eb941502020ce438a835528ad06960b7930b03d60174007811f000604bc6f4829d03e607bc13e81a5093e305c60a8c210e16155c55f97f4834b05bc98581eb0006003c08f805d0b0a4c5c0d282ef8c0631ba14ec12f00ba003c08f8003190e31ac60e81a50d4632120d2c3470af624cc8bb8d130b7a16ec3b58197034a1cb20f7c1eb0b0a180c5e7416fa61607ac007811f000605bc1c789850caa02f42c2855b0b36230c88c8af508622c2a0b7c16f03de33c458741ef853a05bc0f5805d0b2a2c3c5858af516062c340c6859f0d3a230446391150fea22f40978507093a2bfc82b86232d9a07bc369416fa61607ac007811f00060bbc295838f16ee261432a865f017a05ba177c29d03d61614007811f0af62c145878b0b15ea47748bb88c30caa20d44238856853b4c2c02e800f023e07cc001424980de05ec78642458d320c5210dc24512f907ae007811f0af6017400182490a560a743e7930b0516086c17781eb063a1d04284800f197e13ec504431d801e156c5a38d8f19190bbe2ad885f2892231440a831d001e0bba18ec0030516003c6bb8c8c853b09242ad87b5001e4c2c14e8943168e0c742ce429d871e156c00785812892230c88c87bd0caa0a74c0e8c88853b000c007811f017a0a7218ec8c32232118414ec00f17b50926124800f0976323a124c21b2616003c14e8c8f001e092467895670e16308c6388321020217fcb96429d853a003c647429d80ba003c08f80030212063414e812f049224cc1a381970a1e01fc067429d80060e9c007811f0af6017426d824919e224cc1a391770b7a065c3b58311034b0a940d24249801e32242cf800f1406323210dc00f162107ce0ee95df01660a1c1088c951321069618a83ab0afa1eb40a2800f0b2a236c25782cd113e26b2084c0b30ef61a2455b40498c860124a728195032e002c4da8c951ac903960ee83ab12fa1b9c024c28903ba0eac4be8643032e34e43378212800b4fc462c4003801e000c1df8bf515ee16140028b891c0e250ca5c8bc0800b000c0078bf502122fcc1df82b517e214ac5f4811f053a03942cf88cd10d613d45f080050a1204ba002caf71bd22f7c0028d7717820974654874880074c440d281f30a7a01241248003025e086c5ff82b50a12318215ac55b0b0a363a10dc0491661000e0d280e503e6086c00180490a7a003c15a930b09662ffc6548760856b07cc12481a5009214f45ff84c118b109260728003001e591c3ef421b874614f44a1821b0ab622cc4a1859500e630540b2800518c1086e29e84bb18c507ce0d2800f009230340848c8f0ab614ac63881f317b6098c10d812f18ca1d8c2838c468437003c2958c710ab6217c6468515188e1d8c63241f3801e14ac638811f01ca16544a18a570ffa059463289fb188e0a3403883f912ae3b8caba8fd0834b003c58883a3034a2c3c2ad853323990696007811f15ba0392084c0032c8e0396007821b145204244a180e50b0a07cc0d28bc1303a2fca0d2c00f034a156c3ef41f381ca16140848943000609242b9821b03e60ad42908bc0856b5e244c041f38212250c10d800f09be07cc5e0827d0b6e37ea0f9c5db01cb04244a1800f17b607cc0728465191d07ce0078b4706d503960078bf50212250c10d8a4917b603940c680d313f6035426f94b51f5607cc6fd41098492000c10d85810212176c1df8e071712167c4628815056a2fccc0e84d117810ad6007859f118244546788bf10a8e22f2084c00f021201746064109801e2fd412480030436381c5d1859f1186231488c8815021211842688bda8213167c46387f51012230444d800f1c0e2e8c0a2827109b616543d6859302123192124c21b0492161415a42498492039410d800f18e2303408088188493017410d82490b020ad62ed83bf0c062fa2124c581001e31c460684c10ee6323c5d185fd0849086e00797d316162bdc588892725c9086615a8b04826b2b9409a8b8883271fc4587417584f20a145ea416f8a562c6a092cb7b15f904262ba859501c61a840928093091a0f944d68443099101e62ac8030801f4c2c007810900f2003c0ba8595032605bc31e816082df01740b7419380ba01e4988821912be559c097870b0006064c2cf88c50fe6302445a8bf6843301e402e817502df128c5e14079801e05d400180792622257cab394a10eb254e4097870b0ce205bc0c9812904322f5c6429265183e09f419088fc8433167c46287f3001e0ce445a878f093e1d2c66f824882df000c03c931112be04bcab3870b001e1d6458686a30b3e2c14462831d0fe622d457d40798006003c2ca821900060ab400781750b2a4c442bd839f0d3600443a0816f0b3e230c4629119102a0d74295826500f2086a1aec2ad17b2131c1ae853682df0e7c34d8011055a4c44001857b0e8205d4585816f0ab65124461911908622bd20b7cb1d066a05ba17ac9d319150bae08e88fc8327257c007863d0b2a0c7428d401983ba0a1c17a400f801e0efc00c817500060174a9c91d70caa301c5ff88e11785003e00c80030af21f14385800f0b2254e40ba8595032633c40b0812f0bee04a424f8321023a1a6481141938032000ca9c82ad0b2a05840c6801923ae1a0c33885790f8a54e40ba8d4d05225c541a7873b0eda26ac2de89e90b9d04d60638b94824b))) (q (ReplayFast.packedGroup 6 0x14ec5bc91bf05d106160c28b0a8d970a248c646bbad52013a356cd8d1b0a34ea351d1030d3743c4366909c8d33047460a468d8b6a2472345c2ef141d1a0e19a8460834f365468c81b11b2505debc08bfa82e305dcb7c81a702e119c60f4867115d6026c5d9467198322baa32dc69501022ac4326ca772011190e34a8081156229dc7f94603850a340a2ffd0af2162105479a45fd8f8a45dc2e389d082ef05dc83445f78d06275a268c10109a117c636595108b831a1c2e041b983723b7c7d981ab1f5106e60dc8ed7035a3b520dcc1c50371176e326847c8b830f9c92245b7a0ae3ccc64f8f168b3f4a9498a851727911676215924287bf29941ef459b85ba0a7c1a8459986a24c3c1a9459588661902199c3ad06650ace2b782b28b270cec1a0832b1a5116464068c4c8b0b0cfc6ba45818cba35fc534457f99ce1a7467d457d8b1e0dbc0ee81e115124e8a2bcc40727e6184421e4575867e15ce3a7839d1251156e6cd89bc8aaf1a7c3508d308a831a3432d8d4a8a7b477c9568aa28a6f606ca5581168a6b03f439b91228a670cfc467436187320c9c6ee40a9874a0d1c14f863501524d9a117c361045d14ae252828b0a430614212451f817602847c6451b823e109227fc5b12c6513ee81490b502623ffa0d2c227034913d65418bcb0cbe315226fc68b18a1136608e8c1c85af0de400082d689af3e9c1e28fa489a30c8414d87190f7d0d9e3ad86ab14420d9c3eb44c9851a5912260c5e70bda1be221bc65d0ba500e621b803907e5000e00188ae8977000c4e044b58006428a259c0031a4d12960018bec8947000c634449f800630fa24ec003173512360018c4e88cb000c60d446180063012218c00318fd10960018b0887f7000c5e943e5800631721e8c00319010efe0018c828747000c5af439f800634421b5c00319690d76031805508810d6e0ee97b1228d095e373898f04ad0c762b3809d01bd0bd62f192da85df1ec43d9821c85730e1c961970484cf09ac1338b5484cb099414e42b58ade265a14ec3af274509964d7949684bf17a431d40bd817a31c2113c22718021c4460542278e2634920f9c661184d07be001889083d71b6c10a41a58f72322a0c2c003030905f62b097f682df57fcab5924882b7101c305817c80f715f40a29567294252fc51e807a82af54fc90684bc823f000c0ab40fb8646089a03dd1f50b9901ce2c4889280bb12d439e402d894225ea007c1d71441000e988859502ca000c007811f034a1f3c02e802d178612ec605855b01f607ac039812f00f61424604407b805a01740078c0d0b0a166c4628815118e202408f857b02de01ec0ad416f8126530a039c003001e047c0d287cf00ba00b45e184bb181630342c2855b0b36230c88c86fb0e160e4c4c28655051603ec2ca84db00e62fdc6bb816f0a3d03ee0f58003001e047c0d287cf005a017407d8c0d18022f0c2c2839d0aae0e141ad40fb83d6000c007811f034a1f3c016805d17f230346008bc309760a2c2c291dd1816230c1c99119130a129432a91eb00fe03ea0d2c5952d0e07bc016805d001e047c00181a50b0a301c5fc981d03e62f0a0f7c25f005a01740f58c0b005a01746788c0903de167a12fc02d00ba06940f58c0b0b0a01740168c0123ba003c08f800302120174016800f023e15ec46387f522ee19545e18c0707f62ffa0f7c05d005a280c60341eb805a1da20d2c02d00ba003c60640bd98d63dd462c402d9b72097c0f7812f0a12000c007811f005a4c2c05e81eb056a0a2c3e7857b00ba06920f7c25f03de07ac05e82b5000600b4007811f0f9e15ec02e8de915f6307c5e2851505dd097e05e852b2616000c016828b001e047c3e7857b00ba2c145e7874119b507be05e81eb056a4c2c001802d0516003c08f87cf0af601746bb81a597ae2c343a08d1f141105be6f996051226232207dc06f04ea3cba05ed30b000600b414584bb001e047c3e7857b00ba2f643a08536805b03ec1c7852b0ab605bc98581eb0b0a003c08f80030b36261446088c3118e195488a91190fea02f40f7829d025e099412f8509005a069214ec1ef0006003c08f930b01f60e3c0f589850caa02f42c2855b0b36230c88c8de904bd07be98581eb02de03ec15a8003001e047c1c789850caa02f40f7855b0b0a166c46191190af6017414e851505720bbe3a0807f04910ae6001800f023e4c2c07d81eb0b0a156c2cd88c322320e3c4c28655017a05bc15a81ef068e1eec46288150af601745e480710e8201fc19a8a1f05723c0a14ec52b04c907be2c28bd7303a32120d2c57f190903ee001800f023e4c2c07d805d03e6321c5ea81a502dd00b601683d1182a2f1460f869d282a09f4b6685072a8903ee0b780fb03de4c2c6788003001e047c02e81f317b232a42638747049107be001800f023e4c2c0b7859f118a1fcc40a88c70fea20c440481eb00ba07cc6d682f5000607ac985859f118e202441887f5118a20543f9800f023e01740f98dad034b167c46288150f9a14d450f40fb82de07ac2c280fb0c0631aa07dc1eb0b3e230446391150fea03ec26c816f03d61614007811f0af645dc32a86bb0d3a1ab207dc16f034a00b40f5858503de0bbc98581eb0b0a003c08f857b22ee35dc32a825d01f61aea0f7c16f0b3e230c42388c1222a07ac0f7859f118e0a744e98c6c853b) (q (ReplayFast.packedGroup 6 0xd14621866b09750d161a28f3c86530ecc1948b91028a0e24213839d07761b0c22b8b26865313e460883d92d0e0ecc27c8c1110c244549ea803106520f2e2868c4286530e241ce968707660ca41e591652542162401885051aa913e657f839d2d0e0ecc29485bf053e19c46218a7d10c2218c88a881f2232504ca6e91232a2220ac018809301f21954385850505ba13e42798da08ce316fc1c48427073a0ecc0e888630776240459345bf88d62fea298c681146114a62948c43071211441ce968716c20cf42fd88cf0a6114a62358451180e0e241ce81d110c62d841dd446b8662311457f846b17c61aec61c446ba56e2e441af8c3b08a231041ce85bf10c64464b4387cf186e159443683b98a26310a198c331070a1144620968728422f22198c45118825a1ca10846b06620e74621833f0772219c4048aff186e53f45e4446bac8e1144620445784963042228c45108ae11ac58b867108ae0a041c4911116b5115e22b8c45071214a222bc4512a721b241d9829711e9114622b8c3715fe5a1cac188670fea2024037807f0ae20a04364839d014a039c1988093188619044d68625281a279c2288f428ce354e45b1466b871215d225dc2ad09760e7419f9165076600c42828c3a8c3f0cbc3a8871728de240c29197088a571e1429581290efa4bf481c45dd92e641a22e6c6611bf114c66ae85051ab513e6ac88c3688af4adc5c8433189f20e7422b838306620ee443091151eea30e227cc0f31881122eab38797087911ae4b38b5a88af606c5fd43cd82ba26c21cfc0ff2e3e5a221b5cc1102520cac77a432785b2362c58040f38f6a1b2407980d90dae0c9c3da86c901e6169c06c43278f6a1b2407980d90a26145c1f680f30f6a1b2406c85172842606c30f87ad064e591c0af81452ace06343cf86f7051e0e7ca96836a873f0a3c0c681450f5a26b4bb7939306d7467404c43278f6a1b2407980d90a26145c2869421303645e4a15964728d21e7c0ae807f064e235c8948098864f020405d812925fa26c41938f6685f30cd41958cfc820b065c99982f881e718f433e867f01e6187c33b866b0d7e0dac1e685dd0c5a0e7c4d6976f020a559c0ae850d0f46169c0938456873f0f3431e867f01e619dc335836b0bba18b4082815d0d7e187c1cf850d0b4e48d422bc6f7062a0e8e0cb828e873f18f407986772ace1c7c46540f386d6144c1e680810c7a19dc335836b074619f433f85130d7e0f3422b94ed0176145c28695cd00fe0e7c6bb83c30b4e03cc46b832713623da2079d363062a0c4403180f3024d115e245828b02bd0e8e31e866b0cfe19f4a8f848a873f00c4ae687a70e160204a34807f073e2ac4777807517222ce40818b5c873f01fc1cf80bb00de02644738ec7225221d4193439f86760cd46828bab1a0e14c4684436b82c218f40b283470cee19ac35f8d770dd21e9c38f85cd0f820f3433f94690dd60f0c678867d0c3e11ac0828c9708ae143c27c861911ae0e8c1b58249073d13e627c861a88af115c28c463da2ee15bcb79461f8c3e5bcc3da86c90c3e036436f8d7702c9187e30f86db0f3e4c3230fd42b0c3e1b7c8bc461f8c3e1c7c39587a32842606c712899f12b5187e36e87b50d92187c8bc80d88c3f1b74a5086e5091735dc0af43278ce22e92118c7b503b6163ca4c850d14e64bf41c48c11064e0e6457f8be304da0ed4432881510a505f65398c11064e0e642868513025e0474118848b0d86219440a813b01f2577c61d817d1791122e11886c914e63044286812f023a0c9c1d98129188a18f436b953922d20a4c80942318a1a29cc2c7812925fa310457f949909262f8c61c80d3018e3e720edca7318220e646228c41186e29ac57f40a5988a007461b406d818e567443387f51012218444d883b04da0e6c53587fb0d42374c118861f0916202c03681db014a53da35dcad727e115d62c4857485e330442138389187a2bfc142870710c6207c41a911905e22f24abf865f17224fb42b08c3b055e2f8c1d5848917f6291c6218a73188e14a6bce8c388913051414f95db2b450abe88c865f27da158461d8529106a0e241cd81d728c20abc04995a317f50bc638388632232373c61b8865102a219c3fa881f10c2445457f82850d762f8cb3e8c4714e6310c1788c3882ef0cfc1cd828517f605dc71a87131722149c2918a3b2bbe03e461c8869018e122235dcaff084e0ecc19d806f2a1a092c5fd975d17221606aef80f9028114ee5398c4287df14141f7452b8a5650046af452b8e9e1d4c6974323850e5dec98d85e30d750bc63509140856f0a7c1d282b681f71d441d087ab06460a6c88a884f01f621543e882f1094a14ac0ea948e893b017c98343d38ad216021c5c4a5018e0f92176c2ed1f35036606c8164857f023c1c0410599e22b742d7810481b30f4428d80d8830b45b440740d9830a03641fd846508c206142129647057e0ba604f848c857f463c1c58321030a1094b2387ad093a0514a5095670caa19ac15f976f27260ba4252932103ae098c4b4838110660f041e18e4d1ca24f32174c49d294219540a29647091a0e2c14d87ad074e0ba41c083bf03aa1eac1d083d3106620e442a888b0a5251541f243d3893a528432a8b4e857f1274ab3870b294219541c58321053626b407c82bf109620dc5a742e982c2559c14583d32c8e) (ReplayFast.packedGroup 6 0x5742b784690f5a0f6421f83dd019d0d8655a8ef4819f18ec3f396a9297e0b54067420184fe0d82067c171019e0a54100825887bb528433f86e90c5e0c149d8874306a63cf484481bd20a90f661dc85ab0b4e0f36025807f11b10ee6ab394a10b461eb426984cb147a5ff21c6c04b0e860d4c03f85fe86e310e42a286a116690dae3c38b0c86c30a0c1348cd8839b15fc34f81cc8663186430681da865b17fc0254329a0fe1b3c85c43218ade146a179c46d00950bc61fc804a85b70f8cbd48212858313041fa42af80ba2c1a118c6790462172a130ca7b231108c617797c8845b12a42e540dd81ba3dea03ac075009508ae26083f28443018c983421b84f2233a0edc44111ae012a0bec701043505de1ee804a829b16243a7946e8273130c59d413787421f1a071c7112ac102961d0861e8097012c24f80e3014a2e4409b8c452eba2fec89180f92aba30ec2898c430272311c55191df0c1e0ea43d794dd072a2bfca9b809b186e2f240a6829f06861dc41168a2f00fe0d040378da2829b2a8c0a685130a0a497a0a6caa323be183c1d487af0e520a8c16e82db25aa0f1429894eb302904e63e580e3014a2e4409b8c452aba30ecbae8bfb29ba127c09c8c4115fe026c5e4828d0a0a23942954139826e311407180a517225d745fd94dd012604e45f183a715fe55f45e482872d5a077455b94eb144e084209ccaff04e204e41968c10827304dc62280a51722038cbae8bfb224603e414f834301ae50140bc882f068201bc315413781c602945c8813717f622fc61d80ff0baa2f24a9c8c372d1e2bfa09bc0e3014a2e441c693ef01fa159c0a68c372a72076c5e440e381c62fec24f81370ade208440a80a51722514445f8c43187603fc0bb4137988a127c09c8505026e310c24f8827123605f461c80e317f602945c895110caa2a8c3a588210fe608846ff8be306821e4430e85a70df20f140698aff00fe031c7ed4221893e2a8c8ef860f075202945c88c4111762f242be88ef0b4e3a920bec49f027214140718c4517f6209c48d80a5172220ac38581371886208440a852b0e1e03e40bbd72f15fd04e609b8c43014a2e446229441187504de0718bfb093e04dc41088a5102a02945c88c45072a05dc289822b0692088461d84a1014a2e4407f8aff00fe01bc0be8139053e1c3c3db811b0e4a53d400086a7233a0ada115cc3b09420d240528b9104422bfc03f806f02fa0e9414f870f0f6e53d41ab422191ca30441148afe83b7026c57f417d89b64bec1b54177814a2e44385873503b504de008850d093d038e110817d02ee038c413891b103a213c88a80a5172231146208c3d026e311c179967d117630445f18bc9068e5ab209bc17d093e20840bb8c3d014a2e4407e881514e6304497d8aff064201bc09b422182fa05dc41088a5093e02945c8942b19e21c2c61e81db8cb230ea0bec177093e2084621817d188a09cc62387f328561c2c3338c3c82fb209c48d80a522762e420bbc2ad02ee127c1e68821102a287c57f41778a0a127a071c177093e0ee40528b912ec2038a0bbc17701c61ed400880e3104222941108c3a82ef127c28680a51722038c413891b2276310a071c49f014a2e441c6882110923114a15942101e61c2c621833901fa0b040bd8bc88097012c61240a5809630940ae849e80db0e6c130956912b9012e1948c47256a0bc407186c92d0e012c0ed968702fa012e621814b05e208c41cd80e3009645a419f83bd10c2218c432889b223220540528aff045631141578dd117f605dc436852700da30e2157c0e3188a0abc5e442f181c6012c8b496870ade0bc42dc91771822195495a83310d2e44243fb886685e30ecc0af968701c6012c36483b305260bc40be968701c6012c8b486bd06621f6c85583ad18225284ab385eb06e215bc3d783b31886481c3a9908900620d344bc97fd0e4e28f44f884f10bb90cc6b4395670e161af41d6858f0766122c3ee8c430e96481c51d42f1a942559c2f586bd075a15bc2c7868f090633142eb848b0fba13bcb9c423180962f8a071c04b17c65a1c0718c410096034c2498aff145a30e2115cc450bf630ea071cc410462310c1788b9115fe0cfc0258be3186e0e6c136822b188a15948b295471c6a30ec4338bfb2b46202404980e3187108ae0258be304da5a1ca1094a1179219541c281d7013e08ac2d642f195fe08c46218c372b22207c43187ea84634ad41b0968702fa0d8462080f3188a08c4b43404b8652311c02596871bfe310413d83af0f5e0e1457f82f1188a197c486957d186e2e44198817d10c2218c62188ad106a4464523953f0f7a2fec61d85230a4a12242828c1109d230f2178cd912d0d012e5e48aff2d0e0d846ff83af0d7a012c5c8809505325a1c6208c45050a0e241988863108e44646e78c3702fa577c0598c4301f20cfca9f8c3b2b465132025c04b18865a1c1b08aff1bfe31041428a8f10ce1fd44cc914080970d84b4383af0d7a2bfc6ff8c41050a3114baa8c3707b215a41d9949d04ca0bc40c08687073255cc049804a87b331142b495c917f50d861948c4686635a1c1b083bd18220cfc29d432986622bfc1948bc92d0e1144620890d186e124c1e5c07f17690cc61988c4486530cc4622846b17f60ca4430911507b230449ea9687076600c425d83ca87b301fc57f833b00de))))) (q (q (q (ReplayFast.packedGroup 6 0x2746384153800a30ac58284a30676007c13f8dff0432340a088c4a3003e163c03e8c170fba1d2c6ff8be9000a30ac0258c6f07120864088413f80d2021c625804b18de007c5828005185609fc4869583179e219c1448809017b2fa4acc8c58813b23ec62c4087800a30ac58284a300de007c249804b18de09fc0438c71073a5bec4309115013a31b4a098c670a16262a04ec08718e20014615804b18de0e24582827f0946027400f850d18ce1c3460b839d067601bc2498517156601fc07c83452bbe300463e8249179d021e0028c2b160a128c04e833b00de012c6378389003e09fc6ff8be907360ed44328815028204fc07c811b010e31b453982e7182e08a463340879bfe577c147858f028a124c2b6878503465b741a8835300fe493414f83ad2aae021c3248e2502da115a04ec00502bd012e00f804b2c8e312a025c4a3003e50845e78b05013e001461580f318da0cf403784de803f007c0028c2b160a560c43091150179007e00f8bcf0096001425181451856163c04e86bd0b7236441b78c171c522fa414a84b90b3211b41a5409d800a30ac582804b067601bc00f8bcf18d631bc1c4958310c6219488c881528ea1604625404b803e2f3c6358b05000a30ac13f84a3172e148c1c38c71064a01bc1588c4b2a7231bc2b495832b92218c4338c01103e446441881532a22024c32a95731a0605e40c0821903a609943128c6c803f00146158b0503d20a5c63584a3129a560c03f8867003e145c636401f93a62c12002c4a302ba012c637800518da2c14037801f179e09d4a75809d18d60d045cb809b02f64acc7ee417b929a57e47bc409d894650ac8bc85eb0caa15bc5e78b052c8e05746258327172e21442b3839101be07540eb80c117d20e9c14585c71acd012e582801f179e01bc00284a3009631ac04e8c6702f631c40ae8dff172e0864bb4417b89461ed46368b0502ba2e5cb0e957f034a207488a96bf27aa2fa43a68c16813b128c582801f179e09d40028c6d068201bc285807f1e7a0f14797404b803e2f3c582852b0945007e0bd8c6b160a128c0ae8b97009631bc13991792a7231c432a8c4b0612027400f8be88097001463684a302ba2e5cbc08c01000a31b40bd8c6b0c4a2c1414183410946064460b804b0a16319c09482ea83230d0c3e990c282f72c1403784a328420a34637815d172e0e540bd91df1546258c6ff86af258e3164069821917d2088c1348c171db20c742aa807f0c92312a0bdc4a302ba2e5ca108c6f051a2c14037800518da31c4bc08c0111ca305c3a8817b04d22fa4ba98c5912424f820bdcf2f215601fc285877c800b128c58285270caa45e4637817b182e00145e7865f0cca31ac625849300de145c4c54005894605745cb8a7318e20d1c32a917918de5ab45f480051242207c0e8975d180105ee582817b069206745e783cf17d20644170806f2cb106760bd82e10946149c32a917918de197c63598250a1a034c10c8c67025204747d0417b85c2128c293865522f231bc600819d179e05ec32f866518d6312c249850d18fa319c09481f8833b300418f852709462c1416d852918d60a0c025848f0339012e582806f05c2012c03f894d1eaa0a1c9e387ff17d114a61708b050946124c286894118ce04a4038807f023a3bda16dcc59063e0b84251865522f231bc5828c4b0aca1974635828d29d60b6c5f480d3099a088a16dc28d094605741d381dd05b62e5a293c4a3160a149c63780f304e631ac63882830a5e14a460b452f88da3004251834702ba02045cb80fd066a3fd2293c4a30a4e305c539834702ba31c45cb9511121e44542978bcf2d5a00145f4452faa162c12293c4a3160a149c63891df05ce319c62c851700e24bb4178807f1e9114ae0ae957d172d149e251852709465444487911527aa14346334529ae823162293c15d172d0c962518325067a305c5398c6c8a470e1c2518527284231ac582979d18b10eee2948c6f0ad20e241ce8b0515560eec5578bcf10c2218c32a9115103e53742918c588a5331ac6378529050a2c12294c38922223162293cc6f07120e743e58569160a09fc1dd8aaf10c2218c32a9115103e316405e97190a474fc4049871b17d113e61c8948089eb1ba49a4847a89e34d8c9e395af03b513be26781da89d30e541c98b8688b30284332845889bf178413f8a9e89a71e243f142678402099c59244118b1215ca1fec41107f9012e313804a883310640254417882e012a20ac4150095104e209804a899718a402544bb8c46012a254c3830ec911ae144846a86530ca485a421b870a086a15bc343056d127e371859e89170b9c2bc426784d2099a17ac6db05e9097e306825e8073179c01c4489a856146a190c3210f9111b6c0d851a88d70eac69c436d86da1802234ca7f02e1115e177894688a30bbc50842ed806209cc00842e78a1a20b2172c45105ce3e7c1728fca85cf0b9c17644519f2e3ed2220d409235910e68bb8010826f17a4af740fb826e148c29787bb01f6243a1fcc1dd074e0e021b8c37116150f76521855280e301c402543d98eb6003a1aac871097a1c442b08355114a24543dd43b989ea137a182c6f30da22c2a06ed07f01ba3cd2067c1db27421bda03dc56f08d2168cab3879f0772033c214860b0c720c1403d84290c165ff42d79198819f0ee4ab3879f2942) (q (ReplayFast.packedGroup 6 0xea4088828d04ba038c096c6af0f5e15b4a89815111aa0e040ed934725ee0c1ca0f4111813202840078425051a0a2c5ba815d23be2a8c24f86df0d5e04445b884cb025a47b4469813502a6147209acaed16322d94155851e825b003c050828b084a02645ba91df093e04445b884cb0d2e2d0c1e290c08223109455183a914e65a5c5a1807f00ea1e74b5240e980fe01d47a786df1e99026604c80a1001e1094146828b01d22bdc5818b0f0d5645e407986df0dd21bac58684cb21cd03a657b8b0304ba038e2128b0115ea11140eb80c702ba2b92063c6650aca13e4ab5845881331f2c050800f084a0a34145815d078a01fc57b8b0300ea02643558f588183057457940a1801e1094146828b04ba03040ae80a122f2195457a8af703ae2c044288ae481430a2c007842501a60f140ae80c10a220a3412e850b084a2c1c28b80a1018e2c6c5b38aef0db22cb2050c0bb17022da458e8af103260284b9140c795ca03fcaae8821114a12f458640c1801e109428896470a16145c0ae8b07161a2c3c57280e3160902f646d969f1109003e001815d001d02a608e80a90d31003e00780e900060a2c2499647051a0f141e180bd0dd2031c06095f91c5e21fc0ed40c1826a1fc40608493109a05b4088807f201e076c163834111aa31f416587a706d504462888517000a51041b540c78dd24d1c20e82c6817b0a2c14680e90006031c3e5800f078a02641e180c10222124c2b686ef02f6179c05e847d0a72111caea816d08ee10cc03f900f06560d041b5862d0b061e7c44382a317ed02f6001828b051a03a406387cb0132124c37780bd025905ee14680e90006124c14580c70f96026437780bd08f604b6afc969f237611a205ed34709e90266249849f0dbe02649a380bd08f502662b6812d08fa11ec22386c70c264bdc21a8098825b57e4b4f912b25ed031e00780e90006124c2b69647051a0a2c3f889fb00de1ebc0ae83a923be2a8c09a84e9093e1b7c35986af2a2605441c08705043a054c0028dbd06560d041b58a73182a02a60638bde801f000c0ae811101d2000c249856d2c8e0a34145825d01a6003c3d783a923be2a8c1e2849f0dbe1acc3579513015205441c08705043a054c002812d17421d5c2b183910cad054e24985050a220fac03f880703b504b60968b8b17124c3cb4b8b8d065658aa0a8d5d5264211f2096d7112afe03fc03888210a2e142c452817b097a0042054cbd917862e1c03796c901260edc23e847b02da4d1c0a882a1085d003e07480032c8e0a34145825d001e00442868505000a02a45ec8bd728822e1a054c1831742158c48f400f81d20a2c06981112c8e0a3412e84db025a054c6058c8f18c62fcc5ec800f0e961d6c0548c2082a704440ce819102a62e2a0c8c19d05160a34074964701a604b426d825d06920644b4f81ad056e068a0d6c12911b648d46e5419185160a34074964701a604b40ce84db04ba06440d1c15317122e545d183d91719067614684e9051603a4b2380d3025a136c088825d17862f045e68b8717b601bc2b480df012606445e2832b06cd06460748003092615b4146828b074a0a7c054816d0f1a11f2096c25d025a05ec1a08ce88307054c5c48b95223a2e8a0bdcbd7173e054e0379768827f4d1c9808e2f1099044614680e9000604440ae813f09260ab463e9056827f14d4354412d97e62f646458c8f10ba318a088c0e9051a000c24982ad18fa591c145825d17b20cd426380d30326135a001c111051a000c146811102c203a42bd83c5055a1d04145806f066a3c0c967838b1f4d044628d846081d30444146813f025a306405d806f01d2169c76540e9851a03a49a38111027e04b460c80bb26864eb401b807f267e4b6424a835d078a1a9c28b82bb1ef503a6074828d027e04b460c80bb022201bc760807f092a415a088c12d02c103a6146813f025a306405d828b02a601bc074817b032201fc0888ecd0dca06b40698ed11d863afc0c1848526c63b220c8c13f051a04b405d8c1902a612547c5418381d20a2c5f3417b80de0a3409f812d183202ec14586ed0dd21b8c8bc81111da64b3c21686691f123d842428f82822301fc76540e980de0a3409f812d183202ec1e280e900fe3b1c76581c30ecd03a6145813f025a0a3405d8c1902a601bc1e280e91d8e070c1a08ecd0dd21b8c31b91791da2477c0c1811081d3306496780e91ebe070c0d48f6312da3d72074cc19018e2e5412e8567179a075c07486550cca45e46314153851a047c0f7412d851a057428d81ef02ba0a3428d83c507f60ba4341806f2fa23db40968f02827f04fc0ae848c827f0a3416c8c490516034c037828d017604fc063825d078a3d7c1a08b9318a65b240798c54827f0a2c5f241119746323ca6e8823106e25845ed40bdb01a00f498084490169027623284a500ea5a92043c07f03b5012e20681da803f1ac42284005960a007c0438c7118b2001461584a31bfe2fa41cd8325009631bc1c4827f076a219c40495ce810f021c34b804b18de0014615838906760272043c00518562c140258c6f010e312c0888c7104fe24345e7806f017a007c797828917d21aec62c40bd82a604fc034804b18de2c140028c2b04fe128c0888c7107765bec5cb88670ae2202464b805700a6095405e415380d20014615804b18de0e2434b833b02a6) (ReplayFast.packedGroup 6 0x1bc2908003099a5b64252409d82ca01fc29080032e8e133404e412d82ca01bc2908003096a04a4096814300fe3bf20a1c019096d04b609484b5025e148436480d90caa050c28a812c828701bc08f807f0a3252f4778852102ca000c0378ef3023e1a0c0df81911df104b608f8461294e001207dc465023e118421883bf0a421b2406c80fb02c9040e478822f1bf103fe0a883f881e304749328c2318420d5460b40ef80be466a050c0a10935023601d8117059a48c407880ef061e61541868553233a07fc3289320810b02340429180819304b457a8277161502fe0e681b6812f17dc190404d809a10941ca80bf012e032457d8751065e4f14282800481932bec58387cb0efa0abc08e81292071025e05f8b0c809b0134585800f11ca02fc5868af92276246441280c9012e2bda064c00f11ca2be4586913b14b2243a04bc14b1602025c332832515e9025e0a585d32bda03f46e2404d96022c0c1ca9475122e1fd444a890f1136445432e87a90ace050c222869d0b160f4c8a785c927e24ffca1388590da6121c04b841309ba0134064880107f902fe07f818516162c0405f8cf105c203e407e888d15f102fe05f8afa81ff03fc0a58ab1084a06145858b0105c250ac385832b160e00140818af88657143421240ff830a2c2c580846d000a03fc1704185817e003c0c288e515f506160c280f3017e052c5808ab1066e0cac5a28b37169605dc38c84bf1156209cbae432b801e35da0c2c513084902fe2128513000a052c0c280ff017d0b8621b8b0e817f0b84212832b017e04742868b06817f0d242588b01066e5b4c0bb80be866f145c21240bf9fde02fc80d4185866e1094580856728561c2c0c28af8867b169c0ed433795f22c042b381850e322c3a19acc19196e026c5db4325866e5ab218fc2d90f0d0c762b78480862315dc08a42f98aba0fd20ebd12903ad0bae11483dc85d33dd434e915285cf4b6401042e586760be2133c26705b70a0458542bd857a42320d3c1a721ad0b663f88b7b0597459400242bfa446466c23f42bd9e4a105484842b18e263402156c17721ad0aae25d83bd10ca1fcc3c9870b28550a862b083648537166c1a94299ab8a2992146d0d71ea61064875428ba15e3cd420c90b484ff323ca228c8a84cb471c8c28310849f08f4491424da7e64bb49d7914c84934bb49f987e483e72f1c0f98c2e84530afc2a94223890645da060c0c1111d086685b8f7a83df134c3f041ed81fe04045c541d78d4e14041eb40fb8ea21c4c1c780fa83a309bc22041a79ea6105486f418d834e25ac4b240e183ba0eac12580e082df0a1c1d381dd08b65394a7593bf228e0844506940e8143125c00cc49502c2125428d842503a202840eb816f031a0e9c0ee80190dba2adc653967a831b074424a80a103ae07b20b7c495092210940eb81d10a3602840c683fb091a0f940f7816e831b146c1e881ef031a413a0fcc8b103de413a0f4c0190dba07a20f6c42507165932024c3ab03ba01220ebc1d1092a075c28d842503da074c00cc3a70031075e24a81d70d6e07b421241d7892a10940eb81ed84d212920f4cab707c6077405683f90426062c1b685b51ad9075e24a81d109221a5c36e81d704ba35dc0b0851b074e0f1c18d94a108c20efc232829b0fae143c00841d782c2146c1d3825d078e0c6ca5094eb0862075c1f181dd07f2084c14c817908c212341e88565071e0af20ebc42503a709d41fd41d1892a059206dcf5101b642720d7c3ab03ba5c020d1d53d01c9007e0d7801f034605920d7c165003e145c1a885932179007e03f801f019f01c47a9401f8b4e125c0b2819d19a60974067807f0926007c1a580dd030702cc0af401f89260974298981f0c0e007c31f83511425007e12e8493303e14c4303807f0306165c00f41918f4a3bd200fd50d22ce093c00f40cf83a609fc2c984b300fe0974038850d00620644249818314de033c29881af06565d6c2e18f14819f01fc25981d30322124c0c1859303a20c6c12e8b1503ae033c2da82a32be1033e1ed85c5019d075e3cf8723019d0646100859309661434018807104fe01fc12e819103da0bc42d38f4683a7164c259850d0062074418d85132da601c413f807f035e0cac5cc8f1322ea170c79f41d184fe0be2067c0cf0dee130437341a3892a067613f8283185d06461418d4483070974bd0417b8a7e12220b6c5550d5e01f20a9d12903b5054601980372b6d04d6382877881831ab4060874f1a7904b613f828304ea32aa088c03f03b503a60aa962e81c700241f940c78d1a0932060c7530d590266260915c801f003c212828d0516028404c80c701822c4c59a91df0d2e1b9407180e91651038e007842501320a2c06380c1166a477c37286df093e2a8c1d480a1051a01fc1e2812c818f02840078425051a0a2c063827323be2a8c24f86e500fe034c0c988d50269031e04c80a1001e10941458b8522f203cc37486eb1706034c4fd84cb1fa50306060800f084a1b8c8ef80991621030608880990142003c212828d051609740718b1f01822dac24980d313f6031c03f81db268e0f1473140c780fe4d8c21281b9000231f409f85512baa2354c1683c5137a0b945a640c183ae109422280c7018104d60ed93471cc64b1c0dc40e98cca03a2071c0a1001e109403f828b078a477c37286df1546))) (q (ReplayFast.packedGroup 6 0xa09fc13f000505b60b6800280f701ec001437f909a000a1bcd30100050db62aa800286d314c400142ed85da000a1b3c57900050d9624f80028697122c00143498a6e000a1a3c5c100050d162be8002867b28c400143378a7a000a14ec29d00050cae35e800286130c240014321887a000a186c80700050bfe512800285eb364400142e59102000a170c45500050b369d18002859337fc00142b59546000a0b5c16b000509cea158002849b609c0014245affa000a117d5570005085ea108002842b16e40014213a4be000a0ffd245000507e6139800283d3477c00141bba302000a0b0c58d00050576285800282a7163c0014119891e000a086c5a50005041e2b8800281db15bc00140e18ada000a01bd4eb0b9e1cbc01b940f053e06ea056c5a30005016e00186130ada27c42ed821c80974afc8c28254808743547a8841921d100360018571028a077408f804700b6325c00697fd2bbe5cec4dd804307560a941c0854b05fe39d43a180030a2e109a021c00310ee16c42d3833107e214441fa400d8006047c006816080831d0c85e400d800615c402d8c97001a011c0ee80410a2e010c3d281528083000c023811f01da0b940cb83ab001a016c91a8571192e07742898517008601041bc804b062501060018047001a44a41d5857100b6325c0ee814501c20dfc0568041020e085c2d3952903b503b6001857100b6325c006804703ba144c28b80432252043407688770b4e0cc2086ce691b4a105473340ed80060eac2b8805b192e011c0ee814506fe03844dd81070082085c2d395290515016e001805b0b5e047c0238065002a03b44c68511023103b6001805b0a2616ba02dc04700ae018408f81950696087a006c003008e047c2b8800d2ffa577cb9d805b0a1614342d383ef0719016e8ba806519950036001800d0a0a16ba006c003001a011c08f8571028a325c4dd8107051208e4286800303ba0d4c0768a85032e141408b91af0082085c98c87430a16016a083c1dd02ba043431040ed86a607741c087431ce900360018047028a003400a84ab020e03b40fc850b03d107e6001858d0c2e186428141e990ee109c07041538b4e054a0acc03102b2029a0f0cc270cba30ba023c0030b4e011a0e6ca772191064634a812914ee238c80f40438006145c28981cd008602cc5564047823e011c172834b217906168129027082640a20b2c1e1000505663be812902b240848438559050a13620acc1290a82030455a82852025051e19e80028233169c1c640a780ba238c810405b8b4e0a2a023c00303ba0eac0538109008e52ac15a85ab00b605649df825b0c0e184419e405b8006011c05382b50ed652aca508147075607742b8853713ca5ff4106825100b60912023c003014e051c1d5814503ba296c08f811902ca5ff44dd805b1c2e0834023416580060eac0a281dd014e04640a394210ae205941b4825b274a14142fe41658232029c08f874306a607741d58165000636fc2d389950a220a2a0b2c0030ae205142fe41198006029c1d581dd0ae2051408c973b021a17f208cc003014e508408f8353062a12640ee83ab0ae20464474899b04b504660018571028a169ca1581190bfa185427740a78006059408f81910e860d4cbfe80a70ae25cec0a2818503d22a1c56541e980060594bfe8145023e15c4b9d80a703220d4c3a181850006051449c82a50b1e1ebc0ee83ab12fa047c2d3949714ea12bc28884c304920e320c2c1dd075625f473a907107020a940f48185224e4e9479e8e17041206ac82a418587560c5410f877911d206120f4c003150e087c0f0c50b00fd0646001850d000629cc0b295df2ffa024c0ee83ab023e06440f0977b04ba0a240f48b0116162bf458789b3162107a603780e7100a202488c88672b0630cc5fc8c272f1a30ba0f0c4d505ea094a0e9c5170005064600181910a2e01fa0c8c1652bbe07740c881cd8006144c28b82c88323000c0b297fd0b4e000c0ed85170322017c1264191875607740a289bb054a109c1c0417384a612741284165800605940b98009006a010c0c881b70f4a169c28b840903b506de28680028323000c02180350322143446d419180120c54954876b0097000c2d387990a2e012a0b9c3ab028a06440db81728323000c0a281cd032205920e6c00302ca0eac289837924621e7418c41c78a26000a0dbc0030a2605920d4cd931b3a36da0c8c51301c10616307825a82e703849188379061d0596001811f02c30d4c3a185a7217905760ee9411228d0546288800282971414001412d8b4e000a08fc15d0007000c21240fb86a2422206cc0fb209e03646f640fb8ba2071c0b940d98352070478740a18ad65dac831409d9c5e574437c404986be0012001c16500de012408f85210006074c0fc4049814214840b28003013a0584a7f8049071624bc2524049874a01240ee89710d6a25f466e40a182ca02740b083a529fe047c290800314ae034c9df80a10092077461686b512fa23a4911866f0dce017cbbd82130bea076a04ec52102ca047c04e834f12c603ea04ec161025a148404e86810caa142429086c901b2047c2328461091a00141c7856509a1050e37b89a703b5027609681650a42047c001814300fe02740a5862d0c621e6c3d0821506ea07844ef414b82ca53fc08f852100061be40f4816508ca) (q (ReplayFast.packedGroup 6 0x4b44c5419f960604b461481e7044a067c097815d079508965818c29073a079c19f8145025a2b74ab385ab00f61c2c0a6812f02ba01c404382251ea508a65bd8fd883df006463241e7805e31820dccb6d14f22dca0cfc33f08220e246314193802647420c8c6cb299e02e4122418f805e30c20c0c181194609b4649418184f2098c66a410b8566348c8a140fbac6204ac817900b038a3bea050c02f0e860544bdc815f135a00bc34a81a52191022665994f90ef1006601780df01f60d4c07d80890592054c00c810b0dbe1acc36d80a1031e4614909819f03b617b40b6410b81be0b240858193051d042e0a9807d064203ec01780df0e86054400c86f70c5e057408582ed0322007c844414f890a3f1a085c0ed062103ee06f8089005e053c07d8193030238bca3b810b048903ee16481530cf21a040b6828f162a164c07d41818032053c083814502ba037c0448151059200bc0c9828f030204c403d86a48303054c3d794f924b232cc0c0877f075a01f414f8a630691064e00c82c901be02240a98151005e085c33d816d0b260d440db80d31f8e0dac0c9800516f60c7c52e839b17bd060611782cd06a25e520a7c0df02bd04ee9328c7681bf003c06f8ccd03d21acc357808929d60ad41d482c902a61ebc017815d021a07bc3bf83750e0608a4175868103cd037e08f81510072054408f8081005e07e404482b5070e02a60d290088113054c0c0863302da00bc044831b0572164a044c153030218cc0b6815d025200bc00c80a901120d4480e40898152054c0c0863302da057409482c9278e05443d7802f003207a41d481f9056a047c10986af0f2a1c140698703021a10fc214806729d6154c06f8093011208640a7813b01f22ac40dc89ed05b908660378ef6829f204c40f8005029e2b9206fc18102a6006421987af08f60baa054c15d02a60604319816d02a20b2401782ed0432024c154835103f2047c471811d015230840028bdf171a15840378269072a037a154c2ed02a60604319816d02a20b2401782a90573003cb8a42a991c604742ac9265003e00145ef839b057245945c694a11841086616480d305da054c0c0863302da00bc00c821906a2003c471843f1ae508660a981810c6605b4317802f0032086494c900f11c5086623d8219101906061548019030242f2154c0190df200bc19d800f068230c20dcc5b5095a0aa41b693d68303060400c86f9005e0b2400787af06a20a3c117925505f9060618d80190df20574007815302a20b243d7802f06a60d44147863d02da08bc1808347030258543a5837b0dc206e4ba29473080906e606981b9071b0dac0c98125069737d40024349a8e60baa187cafd161a17e4582421b82ee34d20ebc02f2c8e02120e3d1651af906de0028b0f15fa0e34586417b8efa183c3bc8705061d04c60bd863c81c7052c00240cf825e2c0c0678c63042e2f34630833f0435033e1c4857518c1010e19f82a0805f04b401787a503a606dc0e38043080e43ac7a9841901c6435a021c02f03a604b43d283ea805f04b40e9807f005d00e60f68004805f06dc0e9802f2fd600e40d3402f83ae00e406781d3036e071c1f781db051644a4018982d07ca04c4099811d1ade10249f9834b002a0024b1780e900860c543d3834906fe00142708c2318421c2c22187ab0ac236bc01743ef836e16740e98039010d075e09681d6855b136463a41d78826075c0e981b707de00e40e393f322520c542c882ad0009104e1f781d33059101e0db859c83af074c0db83ef0072075c2ce812d07c90fbe0e98039025a101c0d343eb80fe0f6a01cc407007204b41f581d307b500e60e3926b00720fbc10f440d895e11ca1f5c1b7038e074c07140cf83a606dc0e3841301c6103420383eb025a074c06783e483af06dc0e997ea819f101c1f5812d038e033c2368d6f02b7047c04040cf880e04b40db81d30022056c06788e282b7074c0db8413038e075c0ad4413880e04b40e981a703a6071c279840707d604b46b786c5023e0204b349216881b06dc0e997eb080e0fac09681d3034e49ac10f440783a601fa1f5c1b703a647c40db812d07de074c09483a507d6069a1f7c1b711b6074c0e396c507dd1016086855287fb111c224821d080a00921fdc36b017e3f7a1fcc0d3079f0fe41d394eb050e0774a728607079e5dec0f5950903a64c6a1e7c1dd050e0e9c1e796ad2636241a1fcc0d3277e30b414381dd042200041d395ad2d590fd609488e3055e0dc481942078c82054419182072a725d9c0d285472209028e96980a31ae50fbe09683ee87e73cd4858841721690fc614b89b905290cf6007833c87df0fbcc1692cb07b50fbec16808687d7229c09482a528fd0f9677b9029083240921f1d64727f202ea1eec00f0ded0f6609683d887b743ac86f84171ea50f660a880751315010616f804087a30dcc4aa83ba87870f9c0ff4139807e4be4b62813908e501365888b0f009a2b921dfc12d21dd038e20484070b62038a1ddc35314ca0d4214cc35305320d4208ac0ed022903d62a6854b01e90a76190829d273103d626280f4876f017482489c30f163c2a137c28504de2bda1daca1716150526070814922890e3e5cf8c530bbe31821c6ca5d15f50e2e7ba8b02870f17ac8bd4085a4664a72001c08500050c7618e800285670acc00142ab8556) (ReplayFast.packedGroup 6 0x524a9c8011006611ec1a3869300425a5487b80830e6500ce148814900660b9a041c36b0e9e27ea013c02f04c5001e017862f0c660552001c07f02ba44fcba28721028201fc0bf844d087e10d4001805725b24cfc94f887d004e415c0b4871d09f6070c7f88f7b203a42bc041800710de4f02001c1a500060a1c0bf807f087e05040c58a8100410696001807f087e00bcba28721028205fc01581a500664a7c96c8199833200c416481a90dde09040bd83150b2606be0e4901c83530b242e586df0c3626dca23877c834b01fc21a817f08f6057c001952100fe10fc0a080e1126a325a0ccc183052d050600183c50281062e08f95f8828300bc1a8800324aa062c0cb8140831700bc1a98351053e0eac03f815d086a05fc0c582970592172c3bc8ad308f5062e89286752e510506001807f086a16c40c5814102924eaa0c5c02f02b3062c1a94141805e0d442dd85b106da0d4c14f83ab00fe057401883d90636097403488e9224e27543a5860f02be0fc456e873f053603e401bc1411022205488a8865006e30c413f96fb191900de0a08811222a0f6401b8053800a30cc1aa8c34806f0f64017834b04fd000e20e807f000601fc01b806b00a605641d381dd08b65c0494f88dc82b305e40cc8b0a80a705fc84f403780fe05fc926815d005e00dc23d929f06ba01ac02981af0192427a029c3510b2641fc018801f11c6407201bd24d034a00dc029933f0b9d00de92681a5005e05641a883ab006d05660d2825500fe05fc926815d005e15acae985ef267e06bc340877506ba164c3be8158834b038402b8c9702bd062e0fd815e82ff046403f40f782a6074cb3540038006445a074c2550756094c1ba81e3227a2752015c0e9023200ac0bf842b01ed05fe21480e882f30a0c13b8af482ab038410e81b30c75046eb4f8155053503de0ae91850b6d00f60f881a8805700ac20f80e8805703a40e581a503ce16c41ff8403007a38bc0dd84490bb2186430a86110232071c000817907ee0384017842b0056517c63e82c30c0a03dc139816124e103de01781bb0a86054432a94eb0b620c6c08c83510666034401496470dee0974147801104b227542c381d5023603dc0bf8b87094e062c0f788cf07c233220f7ccbf00de0e7a0c5ccb1194a32b43238cae82ff05fc0fb8cf303ea026c1c98bb082ff20cc41c88ad104a139c29284a1295a2ef45d79559177d03de57a80f7106620d4456886309ce0ef42508b5281ef33cc0fa8ae9072a2d5a068c48909fd00ae71781bb08921524a75811902924cec344802b06a60d440bf8a2705f64ae4012402b856a013c00880d12a5635cc4fd83b506d60dc43a7802a807b176408c81ff06f22cec01e89f70892062c0c480250586282c07b82fb0251079e0748119038e072c0d28001043a17bc1bc8551005e10ac0ae9189257e079c8c281ef0406377c12c41ef8bde07fc08c835d02ba00bc63e969f023e0d44065868d00320a5c39741e781d204640e581c7043a17bc0ff815d257e4624215936303ce5a7c08f828f0e5d079e08c85ef038e05241b4952b0d821b441da41c781c2071a0e5c11901c2182c21085e9043a071e22385a11c5e0dfa0dfc3611e750696074842b02ba46140624149841608240ff40e981d2072c0a491972aea03120a4c149078a06fa0b0c12d07b905260e580e9034a465caba8149005e2354c1683150b2604b41454149805e098c0b081cb00020d441a981c709fa05240af81fb150d071e0e580e906a255d40a5919711aa071c09681e700ea21ea0f3ca4f051d072e074919700fe005a0e3c3ab077506fe03f80e9232e1cba074c60b037e17a409680e8837f00bc31f40e9834a468c00480152fd64dbc8cb81bf26d20de423d802f07fa19042f2800f029623540748299008106fe205919702e106960d281bf0846465c00b41bf87b213ca0dcc20104cd06960179280833f067c782904f0382070c793419f833e3c0c82781cb20a1067e0cf8f37037e3c7a0cfc1bd2ed904e61568138830b488c1fc969e8303474c9df811282db0d6c55241398efa030477d40df8c1218ec1b281e90d19033e0d28828817f02fc4a487530e9e03042ab8cd08053033c63283d90052003c0f38785025a037c0f482b50a3a014446a807189820f32014cc290052067c164801903ce0cfc0af8add01a604e446a830d045e0c840a58adb25be06e403882d91dc504e60cf801900fe067c164812d02be00640a987af02da0c841ed8145025a2d640d3926b027209120b6c19f059204b40af802915ba079c19f801902a61d2c0c2861d034e1e4493585e71212577c0b6886b15b60ef44a881811a9d0616096801907b500a6581812d030a00a40a883ca830b04b40678d4716a20b2406982288053057c0f3878500520064164851d05c247b456d81b900e20892014c1e7067e057c0678d710876071c06781ef2ace04b40a281e70f0a067c01482e1061a01ec094812f0a3a1a642678184833f3194067c7cb03ce1e140cf821b18b61d3c55d8c29001e033c631978117fe2394094877d0d3240e2067c1e7033e086c62d8abb1852003c58180cf025a03b410b964707c62f3419a82751eed086e581819f019e079c096814b02ba0014a208c6301da591c1f183ed04363122131c3d90a39067e5ca80cf823e079c3c28c29033e052c067422582ba)))) (q (q (ReplayFast.packedGroup 6 0x439740218042057c01995df268d00ce001802f0002020c04680330eed0086017808d0106008401983e70bb2000c00087768107000400180b10b6e000405e86f7017a02c40008082817b02341f380010dce27c402d86f903060a3a058c08d07ce4d1c05880bd0306016a05ec0012c3102c6000800302be577c2ec80c4810700bc00186ef01060d44163408d8002000c01583da8107003c34083a30b9500b62c9835107e500060178003000200b40968007011a003c041927f012f18344ba408d805a001c1ec81d7025a000401780832d8a49ac0ac8040810700b4003802b000604b40d3402d805e190408c8595005a00cc01083510002000c0468097263a020c0b080b106020cc498c86a2816300bc0198119000625d204bc02f0c821654016802106a20eb407b85e301b20c04117408d805e19040ae802d006200cc01081190002000c015808320ae25d40de926f202a138c8484083805e190408c80031ea500b6017864102ba04642ca800107b2000c07080830fa6084c15a931d005a25d419884f1237a4c648db809714a6073c21c82dd01f203c40468219055d023635181611df5020e041802f0c820f643428273005a04642ca80010006047c040846906624c6405f81852f420f640178b0b14ee2ac40bc8fea8107020c15a802f040d020e01783d90c82057408c85950002000c304815526321de42d980bf03d2047ca8d9303064611a4b4f80bd24f2087a016c02f0c820574001802d0426182406f87d30ef20a1c0f483c5049d00b61e2802f0c8205741ec802d02321654a75800301c2020c1d280b1062a0c5c05f8d1b011a087a058c02d005e0f643428273056a02c498c820709fd02c6016802f0c82057408f82b5017e081c05e4083805e0f6401686850c8205740018273056a0f640178129010601bc023408380220abc53b88e3206d00b601782b50c82057408c87d3005a2c1c1578129009f238c815402d878a00bc320815d00de1f4c15a8001000600b4023c129005e004415d81be805b18f418b8468800300bc00185e901821654320863b02ba00049a48149017e0624af784ff04e6236ca2f821e800302c41df85e9005e030431d86090c82482412f8595016238bc06482050d1204640ae94eb000200bc0018083005a011c0dc402d80220f64017811f056a013c0698d7307ea2c2c4de826b15622c84599802d165903262f4802f018218ec304864102ba097c0588003030e062404180c902f20ad43e98161025604e2060c3d9000600ac096800709e6069a058c3d90caa02c49a480bf025a001cb7a40bf805e0c2a058c6550bd200bc00180d10b2a190431d825f241203040ff811902ba182405897772ba21a6c06c82b50fa6013c15780bf1e5503462f4802f025a4d7c003c12d0866001a060c5e9005e000c2ca86410c76097c90481ff0232057430480d92eee574415a87d3009e030406981611616036c77040b18bd21b24366864104be482408c8f4f036241da041c0e902c203a4a7586c9021e02c404183be816300bc00190630c8204644f740838bde00bc001802b0106061c9a3945f0216034498c40838bde0f640178003040a05a498d8641254605740b580b1009e01bc58380d306e23f0c04190a4816317bc2ec835106a602c4513416b83d216620b4c0030056042c1269096821f000c30e872e81d30f6400180e909e610cc39740e98056000c08580e9025a001c15e410b83b6046417940e9805e190408c8f2481b353ac02381b9023211ec015800303b600cca75802106a60d440b885e92ba2176450580b185f65b72023c1190066000c010835306a20eac0c6829f224a00ac0ed804708f657440b8404780420d440018033023200ac0ed85e326364c6495180e8806700841a88353053e04640018295052e0eac058950d25ae00cc2a7837f041a0de2019c29507560a7c96b859500790086001803300420a5414b80b1008e0f9c0858d9b01b1042e14a83ab052e18ec30491b1001a057a06cd2f7007a092c9a740478066008414a8297016205fc001802b02a204640ed94eb126e092c0238743021601bc32140b18756046411e823b032e06546cc81df0cea08741e183e7016253ac1bc80250a9e26fa010c17f00660464001802b004205a406c8197032a53ac087816a82d30464001802b02d2184c0ca94eb02d605a4087c25f021e06f482b416b83b628740cf410fa09e070483f40d98756418c06c866304a617a4304898e8043000c08c89ef0066046408796a902d61d0c010416b853e5b1a087c13d02fe000c08c8161021e0ca209ec0030056054408c8169254a05ac0ae912b027a482402d801503b6367c206417f82fe046400180330e86062c14a82971b6636c4125418b93de043c792825f089d05fe0018f3c82d3418c9ca80d882c301bc58540338b26046485e4021837241fa001c16500420504001974500fe00cc0bf83d9086a02b42578161242605a400783690c924eac2e7416982fe058490992cf003200bc070815f028a2b74a6a86c70b6205a41b493ab162a15ac6a8831b01060e320b4c28f0dbe02cc0ff416182c258644ec4141ac8e0042019c17f301e001a010c021000605fc019800300424b3c0bf8b0b076a3efc1348bee8067427c141826b15ed0086001816500fe493421a80ad2e8a1c84967802f02fe00ac14a8291078a) (q (ReplayFast.packedGroup 6 0xbc0ae801f032a001c009805d0d62112c0968a7b05920f64033805b07bd019e003800900be0064017815d003e065400a8013028a04b4390835d0c6603949aa817080bf04b4160401f8062006416483510b2604a43be80a7003e421c55a901280bb00640968a7b0012004c0ae8031005e001c16486f52a9e0174a52805f06a2164c3be80a72bae005c06e81dd0f01017e0ca825306ea079418c805b815a016a02ed84311b6073c91a819080b7041c0a2868d08ad010600c82c9017d001e00c87cf19a604b484f80ad000d005e09683510b260242003c05b015e0f64017801900ba5c5c0a2812d002e08f496c823904660104374926d2bf6153c12c80830852001c04895c10e8501060838145025a1bbc233925b0662076c118840e802f016c09680af005e017400c87cf028a005c03f843500ee4bac926930502ba010436f8237048257ec2a78259070206641518c7d19750106982924d00b602bc03b812d020e4a3c1ec802f00ba2b7400c87cf028a1bbc23386792a32421402f401780b60104033805d005204b400b86e30852415c7a981ab15aa41ca033d3450b6a0002020c12d00b602bc017805d00321f3c0209355268e0a32020c027251e02bc1ec80192e2e2b743e7812d00ce0f54660835100820b8c34a406787b204b4033804124d202141464067804e00641a88353150e03ac065405b805e006402e971704ba2b743e7805b005a091407c80a106360d4416782c5032a028c065874b006e057427b8a60806f0064164803100ce01a401b4067804e019c2148016818b04b44fa40a380320d440ca926102464c2418180270002005c38484330dd2590a050c3d900320b2403e85930756065467791b1053e048c063407d825a42f202dc3d9005e04b41a9874300fa016c807407d805e1a540e6407180320c6ca23859280bf04b408d82df01450176017805d0032090c9df87cf020e04b41ec805f00e24d54b6281d7057e11ec08d897f008101c609686ee80bf0174121812d0dde04b40178019046a08ec89f93bf0f9e05149aa862f0c660bbc12c81b480bb006411d823f277e1ba4a8c80ad227e04b402e815d00f90176096802f0cf219b489f8107028a009cc21805d03b6118c00092f70b7a115c1dd405d81de017c20f922308f1016e050807e80a3322c4868c52805b041c3024019810600bc00c805101a604b47ec815d13f60dac01891672ab2049200cc0512a1a46d406987af003200bc01391ed005a2354276832125ba064c028812d0032034c017802723da00b446a83210d66164c1a8807f00ba016c145405d8032034c028812d236a054c017802723da00b446a832125ba0024166836f0d661ebca8684ed07b208b4279822b23b64d02016c59306a2006403f812d005a024419686b324fd0146096800f00ba00640f482b511aa009c038805080bb017405ec15d0105017608f800f01a600bc1ec802700ba02f4007812d2f42293421f95f906d2506a05ec0110cb62394062405d821a047c00780d3025a0f8c05e8d73160e01741e383a5018b04a4047c8e3008d017631e94eb0cee09ccb238217004e04341ec80ad005e0f04a2f805d069e1d148fa808f12f90176583863d0cee09cc017800f025a04c447287270c5e1df402e88e301f6050a05ec00f0c7a53ac33b82732c8e085c3d68027021a0f64056802f023e04b4ba2843f2db64eac64885bd297e12bc6c18553017a023e04794a481830d442c9877d025206fc03780a6817f00145878b1115fa17e4586409d825a02741228137308e57ba05ec0f30f5a09cc1e094eb23f21d12019c3910e1600ca05ad77714165742058c2d10911028e3a18091805242c40a790b8811b00bc960408380fe04b403ec0751ea5016e00085b50c7d011e096902c807b054c03e403b80765f8c05a40339a1e1962015c12d010d009637e8212804309cc00840038a9a1c22000c003005600040a3812d0002000c0108033008e0094706803d268e4d3c0fe83430ab500960108047074a00cc04683e702ba00040178003004a614cc2a8307060207a4469805b0c9e4d147118380804b008402383a5006602341f38003000200ac1078083047608cc0cb8195047a253c22386532a3a11d40488025054a1a2a041c021056a011c019800f011a000c000802b041e0a4406a8d99129e066c94680d3001e0a441d28001000627cc1528357078a0b1a023c0210066003c046815d005e000c10982b501060a1ca9c80d500220fd403783c5008d020e010802f011a057410982b50252020c58388e300ba40aa041c021010600cc0078291268e00bc046815d04260ad400083d90006038403780ad078a388c02387ad0c7a09cc8ce846306ee5eca041c021005e02340ae8213056a00cc0078003000200ac0418287268e4acc97b4083852203546cc861b129d00ce010808d07ce057400083d9005e000c0198019028201ac1ee964706d2034c9fa833d0e7e4d1c23a89f11ae6033c1eb83b68067000c0008e4f011a0084015820f0066020c1ec80b10fda0384056811f2ec6499c23884731772028c18240b191ca056a041c00300021ddc0108003005e0f64000808d02ba393c1f39347269e54e4008873f0e1e084c15a8083058602c41d394eb224902c601780d5176a0fd2041c02f02ba084c15a95390022000c02396ad00de04f41fa40338006) (ReplayFast.packedGroup 6 0x1d2c43387dd0fea45fa021cb1100062c2c3838861222a0e2a019c177025a435a015c0030539007e01c934c800f2c0c019801f00c2001c17a83af00c62bd4015800316162c3c0218004800f000c585803300c62bd413d8061003e017c19f832b05560eb40034063803e54e401980610f5e00bc1d9805f075e2c0c587802b000a06dca20835f15ca018c57c402b8006018400f802f00562c2a031c145049500ae0a5802b160d017e0018b0b00be12ec0018b0b16062c3c57b86a103a1017e0a88af70736017c587401f805e2c34001801f161612ec0198b0316220a04174401f805e2c34017803302ba2c1c0318af502a20ecc00f8b11061e0cfc587881b0299018e0018b0b04f60e145868533162100ce0198afc8057000c05687af02a212ec320824905e200ac747845d21b500ce0178b0d00ca2c1c0318151023e00145729441161e54e4139803315e901960ae8063825a000c58584bb005e00fc875400782ba001a030c02f1619006e00d8b0c802f136c00b405f867e0b2a02ec0ed044500de1d58036801700bc005405b8006067202cc0031525014608382d4804b00bc012404f805e084a014c02918bd012e0018296808354e4184403f8006190201cc003052900de37e817c805b00bc19b401f95fa0e74588401b80a230c200cd5891b9d005e02382ad0b2204744718b8d2eaa308200ac0031911004e16984888023000c628400f805e1472005c77d025a43da004c129008d001e094808f160d000e09680190592001c00783a7001600241b489cd03ba5ab44b7981f10b60f3c0558251099207ac035815d08d60b4416180b50efa000a004c0bd002a0064017800b2c8e0b24096801102521df400482af009d0026003800f0026047c09695f90011004e003800f002a00641ec811f025a004c01d9747273e007c0c08d72802700540178017069e001c007801905921df4005802700d6006ca2f8013003f00bc00c82c90efa001c00781290016591c00882af11c6405c77d81bd2015004e003800f023e04b4009969f24465e8200dc2a3001604b416e87090a9204fa00bc0192e8e001a00ac02f000e003c47283d9023e00e4003800f11ca0f6400596470d2a047c04080a8801700540058007023e0f64017800f002e23940408ab100361a54326401b87b20064003800f002e239401783a70f5a03b431e82730cee1d14a7587010dfe02b41754017802a002c00c8007023e0b240269747000e0064017800f025a0d3c09880b10d6a29ec37b807f012d005600c8007074e047c00780bb016e0774b56832502de2ee491182508027001c007812d2f45002e003800f025a5e8c003800f025a002689f8a4c800f057c041801b001200bc00b8353002600641a8800b0512001c164806308061004b6780cb0062568c95795670029006e017801706a20d4c14f801900160a240048007020e05748c4918b13aa01044534013820e004a00bc009005e005c0ae80190756461400d9843044226dc132401ba30a00641d582c907be48dc30a8134802f0024017801905924c140ae80c10061004e02c8c968017002400c800b0026002401780190592018c20180650802012c00f83ab02f60f7a009c009005e001c00c835106a60eac009840300b20194200817300620774b6781312b460052009c0090032002e096815d04c100260178007020e051400c815d0026002400b801b005a0d4c64b800b244600fc02d81a2801704b453d81070c0a568c005816300be00dc177403f805e00b41a9801b013a00640ae8013028a005c14f9241020e002464b812d14f6001c911805b128a112c05c829b007e076c056863323ea095a02dc12d14f60b24a67816305de026401bc63303b500b600c812d003629ec017815d0026002401b80190026005c016805d001a00c40038107192e016c18983d9054e0c7400a405d828a4d9c91a81ad05ae4e3a01bc019025a006c53d802f02ba005c164868d255e04d41778037120257c201bc02f00320b240ae812d003629ec9579567026a1de400b80130012001c0a2800d01121bd401b9237048e25f201bc10700b5006e017815d002e004c0048019059204b4144803700360d4c3a180910dc608f4016868d02f6061c46d807725ed00b622983de8037006414480170026001c08382c9025a325c00d802d00b7049c020d2352abd00b614f8145003204b41ef8ea72339006e0a2868d0036251401689fd01724b8c088401b8016006c0904037805e057400b80130012001c0a28019059204b49df91d3227e08d411d984324460f7c122868d006e0d4c16292932b460b4c17c83d103b500deb7383d9022d005e0188019059204b41a88593025200da009c145003204b41b78373075609642c9801f047e0904048400987b2004c00c805b051209740ae8031005e0b240968041002e00241a88593006f1df40d7400980ae44fc00396cf00120064164824507be03e4bdc874b0d1a0a7c0c48071006d005e02b913f000e006414496cf2ace26b46e19295136e511c00b4041800e05740178145025a010403d85ab03b50106018801580320b240968bb5017d004e003801900b60a24b67801502ba00c401798430e420f640098dc3018a0102009c0072d9e041c00a83d9015a01843909843002600c40a28019025a096c4db837d03ca0bac22580f52ace27d4020405b8032))) (q (ReplayFast.packedGroup 6 0xd1c01895df01f2001400b805b00a655640ab8c8e802f00f400b864f06d9006e000807700e2297403c40198096016c00c400d922227e2004c005003a057c00680092942559c32a870b003e00cc01c8ae70036308c03c8061289e305200dc001067e559c385801b000200543a8946f0b1600a200dc01b000100e60008c27186a157c607832f0ea20e84052871728de03e4481852d0edd00ceab38727294217ac0a287ad1b4e010c02e898e803f0074004801f184e2f8461a80ab1851007e000800d02be559c393870b2942007400481450f5a0cfc05683bd10ca1fcc3c9861d0066010402889a3003e0dbc01c90890422413c0828a068083019400c4033aace52840a287ad0762007c03280bb2112192c8fc401f945601f200ec00102be0034004956705fe0bd4a50870b003e0cfc0568a3b0e960c8405f8019003a01f200fc001294201c46078be1065e017c03e801900ca00761068013135900360af8001000a0024006833f003e0074019839d00e616a4097815d00e900ce00080050e2a040462b80150abe00cc03084a9115647ec015c15d025d007e017806b17fe27e443091151eea303417f834d00f90076000802f001a0cfc17f82f5069a02b401c9088801b00bc004800d2ace5284a5f937d014e268c04f802a801b00040028bf90e2a040419c8009186a2fe40388c271852012434e800d178e034c04480630196514c4764009803a007c020953905ea0cac0388bc700c654bc092800880830004a9c8bc700e2528432a8c3518521a7406888eb222a22f405e812e807f0d04000401f803a2a345c7401d803a54e417a80650182006200ec0012a722a3406080bd006255645d180150037559c3858166803304b484f4017828a4c3a004c2f52a7201940968fbe800301041d9815f002e00bc0268041000231840048c8d2a720bd45eb836b00da2fc2004c06122223dd44b38359124a2f5c41f810901362fc2000c02f008200040268061191632341c480dc800301041d98001006247b4017800917ae005caef80b30082322c63083b3000200c43d78145009a018460f858507321b0c43088631076446400d8019000a267432a8993003e29b41b58bf107021a84b5b401b809a00bc00b80411ba20034283836b00ea0322004c04d005e322c02083b3000200c403080090b0a0a8407140099a2e1a5c066856101c5000626d8017005e04b400095df00360514017804102a2031400c930f0011006e26d808d06ce00fc0434001809a00bc00b8c8b17ae197c09690ef0162000200bc01b005e010402680610766314c60f809d07322e7c057801719162f5c2c2910910c6211c00e834d18124224ab3870b2942076410684ea803b01040268061003600bc60f8c53013a2e7c88488670fea218488a8399015e322c00b8bd7003a0f24646401d805e010402680612ace1ce431e86550ce61b5434b8a9d001304ec004401b805e010402680610766036414f8c53013a2e7c0508c8b003600745eb88a1012a35a2050c02f18a602745cf80d9028a01043d682ff1ad2323400b8bd704962fc40558c60813b00bc02680410152027405040d981b200bc020804d00c2314c604838301b6322c10a8c8d01bb444463040db805e01040268061003a0274450800d173d0366017804118a62f5c04c80170143322c1cb832b1ad1005e026804100c25fec330808910c6219c41a88090fea07dc04281c50141000e0018016800f27d400340d58006078202ec00300b9034e00181f281a337e400340cf89ca001a02dc05b000d032e2e680068193180c00340c780060ee2062c003068900b6001802c8183000c0ba8006817f000c66240bb8006355a05cc0030eb902de5268006816b403c00340b180061fba057ca6b000d02b60018a91000d02ae44e80068153365c00340a780064e6a051d72f000d02863ec8006813f02b449f409daeaa001a04dd495000d02664868006812f000ca8d40919b9a001a047c0ad23e9022604f8006810b039c003407b80061a42037c06f000d01e60018c1c80ef000c6434071800630ba035c003180d01a60018bd480cf000c5ce406580060a4a031c27d000d0186142800680bf09c4003404d805e000c6424041800601040178c848083010408f818e8093000c0038c3517c21a7c0698b7b2d6900ce1728032808b04a403c80468083057c003802f18c22e7c0208bd72afa0e4413e809b191607e431e8c8d0caa1a740814041800e00bc630804503f254e40208c8d18a622745f84045805e012402280d306d604b47ec4049800600bc0248007005e3234645838f18c22e7c143975312425d448a78c1f0e96106c604978b01fa0014b11870b264e0002024c0d301aa0fea022c0032d5a0d1415a87af29d624e491c8705017a013a021c14500bd006660480491915001e00c8afd000e047c02187cb009a2b94001863d0caa010c0038b0116162c0c2c5836315ea01040228af680872c44056800300c6018402191d90d2e047c0fc800716022c2c5b98aed0cba18942f84063805e2dc4030c0ad0006010c8ec8697056a183c08f81f9000e2c045858b0f15ca0e5443983d3221a2bd4049825d02d9010e57e801980c2000c0038b011616010c00c405f84960032021c00305b5006600c80ad0006010c95a833f16162c3c1959567075a0ebc38594a115f609bc32a8a3b2212) (q (ReplayFast.packedGroup 5 0x347fa800f078a0022007c005001e2394004400b8012002c4728005001f0034037800300023bba005c03f0012002c1e28005001a000c0968ff0801b002408f81ec801700bc01f8009074a000c000870f06860a7c16b800b2466362418983d72c2601bc6d1919c80170024001870f01ae17cc1a182d7053e047c000863d0e4e082c005800f137a0034b009730801f00044fb800d825a02d2005c02f074a022ca7593a88007000c00583d90101002e08f80088007002408f80bd004e054405e800d05a6008400982cf00120d0c013962f2352002c15a805924f2000c00081190b6d003605e802700120544b179235001a003c01d400d805e02f4013800d023200240a8962f246a000400880150d4e18d447282b730aa1ae411d8090802b00bc00582b5009e56fc01287052be10046b179235001e0022006c009017a009c0a8962f246a003c01780bd004e054432280092c5e48d400681f9002209ca007d6ad056e003a008c05d00164abc31a400d80020c9c063807b1ed63b3c0998f7c800301fc0a88009002201fc00a8017056a0004387815d001500060008009002209cc002811f001a089c9268018802f00040028009002209cc08f800d249a005c11380198002189487e4017805e00540b2801100121c3c005804f2e7256fc0f485bd0e0a5a443c182dd11d206246ef8096802b5d1400a8008802301fc0ae8010802b00d408f8112802301fc0a8802f0012005401283a50dfa004400b86a70686614c0f49297078d005e00480150022009402a9309267e035a008c02f297e004200ac16523ce00bc00a8009056a059400583a500464df434a94bf01da1eb431e85eb043a0a9c1898319078a4b6402b81a115a653ac07f8037011e029c22f80b6802b054403f4011805e1a549be8114801f00b4005c00b000200bc1f480c2801b0004033944100ed00261ec8001151a0024002800d001e005c00c806700ee004400d814514f2026414f839d017201a449c80148033000419f806113f2218c4339119101254fc5d0801901f20914049806f01090066000833f13f2219440a80a2802f00040068005001230cc613807101aa1c44b4589170fea033a007c001001a00140048a8d044e005c6198b8f17f2309c080846f126200ac0bb400d800a0024546800d001e2e2c5d0835f171d003e0008009001a089c002800f002f005c03b835f00d5005e0b38000801f0004004800d000a30cc5fc80710ac224c419c82b1025e057425d400d800200140048a8d007e003c5d08b8f00ce0034a9f400f80020064aef80f9000a002405e8031001e0114094815705ee011a007c001003202cc00480bd001e) (ReplayFast.packedGroup 1 0x96800500060004041815d02525e6a002c3d900120e94001811f0016003c002834301ae49f40068001025a001a006c2092d3d00160028003007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39211 : (runProg 6 (evenMask 217) (s39211,get4 s39211 0) p39211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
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
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h20 h40 h64 h72 h76 h79 h80 h84 h94 h103 h108 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39211 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3385,(R (R (R Z7271 u40 40) u64 64) u128 128),(R u1 Z6 1)⟩,⟨Z1125,Z4320,Z1125,Z1125⟩,⟨Z1800,(R (R Z5240 u15 15) u79 79),Z1800,Z1800⟩,⟨(R u49 Z2588 49),(R (R Z6229 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3651,Z7637,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u20 Z1219 20),Z4584,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1976,(R (R Z5305 u15 15) u79 79),Z1976,Z1976⟩,⟨Z2776,Z6560,Z2776,Z2776⟩⟩,⟨⟨(R u12 Z475 12),Z3856,(R (R Z7847 u64 64) u128 128),(R u12 Z475 12)⟩,⟨Z1395,(R (R (R Z4775 u15 15) u72 72) u79 79),Z1395,Z1395⟩,⟨Z2235,Z5592,Z2235,Z2235⟩,⟨(R u113 Z2928 113),Z6794,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z927,Z4154,Z927,Z927⟩,⟨(R (R u93 Z1499 93) u94 94),(R Z4901 u72 72),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u45 Z2383 45),Z5851,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3050,(R Z6993 u40 40),Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,Z7351,(R u65 Z31 65)⟩,⟨Z1155,Z4378,Z1155,Z1155⟩,⟨Z1847,(R (R Z5256 u15 15) u79 79),Z1847,Z1847⟩,⟨(R u20 Z2644 20),Z6356,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z267,Z3707,(R (R Z7677 u64 64) u128 128),Z267⟩,⟨(R u93 Z1286 93),Z4651,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),Z5451,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2797,(R Z6620 u40 40),Z2797,Z2797⟩⟩,⟨⟨Z554,Z3882,Z554,Z554⟩,⟨(R u12 Z1416 12),(R Z4813 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5655 u103 103),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z2975,Z6819,Z2975,Z2975⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4194 u15 15) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1566 29),(R (R Z5071 u15 15) u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z5984,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3093,(R (R Z7067 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3542,Z7498,(R u65 Z69 65)⟩,⟨Z1183,Z4444,Z1183,Z1183⟩,⟨Z1867,(R (R Z5273 u15 15) u79 79),Z1867,Z1867⟩,⟨(R Z2679 u84 84),Z6432,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z300,Z3758,Z7719,Z300⟩,⟨Z1333,Z4700,Z1333,Z1333⟩,⟨(R Z2162 u44 44),Z5495,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2836 u103 103),Z6717,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z3998 u72 72),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u20 (R u12 Z1433 12) 20),(R Z4840 u72 72),(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R u109 Z2318 109),Z5706,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2994,(R Z6840 u40 40),Z2994,Z2994⟩⟩,⟨⟨(R u20 Z1003 20),(R (R Z4216 u15 15) u79 79),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u80 Z1638 80),(R (R Z5208 u15 15) u79 79),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2514 113),(R (R Z6026 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3201,Z7112,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R Z7570 u40 40),(R u65 Z128 65)⟩,⟨Z1203,Z4527,Z1203,Z1203⟩,⟨Z1954,(R (R (R Z5289 u15 15) u79 79) u103 103),Z1954,Z1954⟩,⟨Z2750,Z6484,Z2750,Z2750⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3813,(R (R Z7786 u64 64) u128 128),(R (R Z375 u16 16) u40 40)⟩,⟨Z1360,Z4731,Z1360,Z1360⟩,⟨Z2208,Z5550,Z2208,Z2208⟩,⟨Z2872,Z6746,Z2872,Z2872⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4047 u72 72),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1474 29),(R Z4864 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2335 45),Z5779,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3028,(R Z6893 u40 40),Z3028,Z3028⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4236 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1735,(R (R Z5224 u15 15) u79 79),Z1735,Z1735⟩,⟨(R u49 Z2532 49),(R (R Z6165 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3260 u128 128),(R (R Z7171 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R (R Z7291 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1133,Z4332,Z1133,Z1133⟩,⟨(R Z1813 u103 103),(R (R Z5244 u15 15) u79 79),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2603 113),Z6244,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3656,(R (R Z7642 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1231,Z4599,Z1231,Z1231⟩,⟨(R Z1999 u40 40),(R (R Z5309 u15 15) u79 79),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2780,(R (R Z6568 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z495,Z3864,Z495,Z495⟩,⟨Z1402,(R (R (R Z4779 u15 15) u72 72) u79 79),Z1402,Z1402⟩,⟨(R u108 Z2271 108),Z5601,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2942,Z6803,Z2942,Z2942⟩⟩,⟨⟨(R Z932 u84 84),Z4162,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1504 29),(R (R Z5059 u15 15) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2394 45),Z5864,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3056,(R Z7012 u40 40),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R Z7371 u40 40),(R u1 Z36 1)⟩,⟨Z1167,Z4411,Z1167,Z1167⟩,⟨(R u108 Z1852 108),(R (R (R Z5260 u15 15) u79 79) u103 103),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u20 Z2648 20),Z6392,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨Z282,Z3713,(R (R Z7686 u64 64) u128 128),Z282⟩,⟨(R u93 Z1299 93),Z4663,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),Z5459,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2804,Z6656,Z2804,Z2804⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3886,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1420,(R Z4817 u72 72),Z1420,Z1420⟩,⟨(R u45 Z2301 45),Z5660,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2982,Z6824,Z2982,Z2982⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z4199 u15 15) u79 79),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1583 93),(R Z5107 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2493 49),Z5992,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7089,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3566,Z7506,(R u1 Z92 1)⟩,⟨Z1190,Z4460,Z1190,Z1190⟩,⟨(R u109 Z1906 109),(R (R (R Z5277 u15 15) u79 79) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z321 u15 15),Z3762,(R (R Z7731 u64 64) u128 128),(R Z321 u15 15)⟩,⟨Z1341,Z4710,Z1341,Z1341⟩,⟨Z2171,Z5506,Z2171,Z2171⟩,⟨Z2840,Z6722,Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4012 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1452,(R Z4846 u72 72),Z1452,Z1452⟩,⟨(R u109 Z2322 109),Z5740,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2998,(R (R Z6855 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u20 Z1007 20),(R (R (R Z4222 u15 15) u79 79) u103 103),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1659,(R (R Z5212 u15 15) u79 79),Z1659,Z1659⟩,⟨(R u113 Z2518 113),Z6052,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3209 u94 94),Z7122,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨Z141,Z3618,(R (R Z7577 u64 64) u128 128),Z141⟩,⟨(R u20 Z1207 20),Z4546,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1961,(R (R Z5293 u15 15) u79 79),Z1961,Z1961⟩,⟨Z2757,Z6500,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z408 1),Z3823,(R Z7806 u40 40),(R u1 Z408 1)⟩,⟨Z1370,(R Z4757 u72 72),Z1370,Z1370⟩,⟨(R Z2212 u44 44),(R Z5564 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2879,Z6753,Z2879,Z2879⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4131,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1478 29),(R Z4874 u72 72),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2339 45),Z5800,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3032,(R (R Z6916 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨Z1095,(R (R Z4240 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1751,(R (R Z5228 u15 15) u79 79),Z1751,Z1751⟩,⟨(R u113 Z2552 113),Z6170,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3318,Z7227,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,(R (R Z7331 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z1142 u94 94),Z4344,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1818,(R (R Z5248 u15 15) u79 79),Z1818,Z1818⟩,⟨(R u113 Z2613 113),Z6284,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z244,Z3672,(R Z7652 u40 40),Z244⟩,⟨(R (R Z1250 u72 72) u84 84),Z4615,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2068,Z5420,Z2068,Z2068⟩,⟨Z2784,Z6580,Z2784,Z2784⟩⟩,⟨⟨(R Z506 u76 76),Z3874,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1408,(R (R (R Z4783 u15 15) u72 72) u79 79),Z1408,Z1408⟩,⟨(R u108 Z2279 108),Z5612,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2958,Z6807,Z2958,Z2958⟩⟩,⟨⟨(R u20 Z941 20),Z4175,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1508 29),(R (R Z5063 u15 15) u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2420 109),Z5960,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z7036 u64 64) u128 128),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3512,(R (R Z7387 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1172,Z4422,Z1172,Z1172⟩,⟨Z1856,(R (R Z5265 u15 15) u79 79),Z1856,Z1856⟩,⟨Z2665,Z6404,Z2665,Z2665⟩⟩,⟨⟨Z292,Z3721,(R Z7697 u40 40),Z292⟩,⟨Z1317,Z4671,Z1317,Z1317⟩,⟨Z2136,Z5463,Z2136,Z2136⟩,⟨Z2817,(R (R Z6686 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R u12 Z568 12),(R Z3980 u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u12 Z1425 12),(R Z4823 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2306 45),(R Z5686 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2986,Z6829,Z2986,Z2986⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z4204 u15 15) u79 79),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1604 u79 79),Z5146,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2506 113),(R Z5998 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7099 u40 40),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,Z7516,(R u1 Z104 1)⟩,⟨Z1195,(R Z4483 u103 103),Z1195,Z1195⟩,⟨Z1943,(R (R Z5281 u15 15) u79 79),Z1943,Z1943⟩,⟨(R u113 Z2726 113),Z6451,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3767,(R Z7742 u40 40),(R (R Z349 u72 72) u103 103)⟩,⟨Z1348,Z4715,Z1348,Z1348⟩,⟨(R u108 Z2177 108),Z5531,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2853,Z6727,Z2853,Z2853⟩⟩,⟨⟨(R Z694 u16 16),(R Z4034 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z4851 u72 72) u103 103),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2326 109),Z5745,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3006,(R Z6861 u40 40),Z3006,Z3006⟩⟩,⟨⟨(R u20 Z1014 20),(R (R Z4227 u15 15) u79 79),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5216 u15 15) u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z6098 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3233 u64 64),(R (R Z7144 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3633,(R (R Z7587 u64 64) u128 128),(R u12 Z159 12)⟩,⟨Z1211,Z4563,Z1211,Z1211⟩,⟨Z1967,(R (R Z5297 u15 15) u79 79),Z1967,Z1967⟩,⟨Z2768,Z6524,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z441 65),Z3829,(R Z7813 u40 40),(R u65 Z441 65)⟩,⟨Z1382,(R Z4766 u72 72),Z1382,Z1382⟩,⟨(R u108 Z2219 108),Z5577,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2888 u128 128),Z6765,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4136,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1491 93),(R (R Z4880 u72 72) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),(R Z5822 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3038,(R Z6963 u40 40),Z3038,Z3038⟩⟩,⟨⟨Z1111,(R (R Z4244 u15 15) u79 79),Z1111,Z1111⟩,⟨Z1761,(R (R Z5232 u15 15) u79 79),Z1761,Z1761⟩,⟨(R u113 Z2556 113),Z6184,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3331,(R Z7240 u40 40),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3437,(R (R Z7342 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z1147 u94 94),Z4364,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1834,(R (R Z5252 u15 15) u79 79),Z1834,Z1834⟩,⟨(R u113 Z2617 113),Z6350,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z259,Z3679,(R Z7662 u40 40),Z259⟩,⟨Z1254,(R Z4628 u103 103),Z1254,Z1254⟩,⟨(R (R Z2079 u72 72) u103 103),Z5430,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2792,(R (R Z6600 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R Z511 u76 76),Z3878,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1412,(R (R Z4805 u72 72) u103 103),Z1412,Z1412⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5643,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z2965,Z6812,Z2965,Z2965⟩⟩,⟨⟨Z981,Z4183,Z981,Z981⟩,⟨(R u29 Z1554 29),(R (R Z5067 u15 15) u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z5976,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨(R u108 Z3086 108),Z7056,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3533,(R (R Z7397 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1179,Z4432,Z1179,Z1179⟩,⟨(R u108 Z1861 108),(R (R (R Z5269 u15 15) u79 79) u103 103),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2675,Z6416,Z2675,Z2675⟩⟩,⟨⟨(R Z296 u72 72),Z3735,(R Z7708 u40 40),(R Z296 u72 72)⟩,⟨Z1327,Z4683,Z1327,Z1327⟩,⟨(R Z2157 u44 44),Z5476,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2828,(R (R Z6706 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z3990 u72 72),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u12 Z1429 12),(R Z4828 u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2314 109),Z5701,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2990,Z6834,Z2990,Z2990⟩⟩,⟨⟨(R u20 Z999 20),(R (R Z4210 u15 15) u79 79),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5160,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z6012,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3180 u64 64),Z7107,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3594,(R (R Z7556 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1199,Z4510,Z1199,Z1199⟩,⟨(R Z1948 u40 40),(R (R (R Z5285 u15 15) u79 79) u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2742,(R Z6464 u40 40),Z2742,Z2742⟩⟩,⟨⟨Z356,Z3793,(R (R Z7762 u64 64) u128 128),Z356⟩,⟨(R Z1355 u94 94),Z4724,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2187,Z5538,Z2187,Z2187⟩,⟨(R (R Z2866 u40 40) u64 64),Z6736,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4042 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1470 29),(R Z4859 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),(R Z5767 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3016,(R (R Z6880 u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z4231 u15 15) u79 79),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5220 u15 15) u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6138 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3254,(R (R (R Z7151 u40 40) u64 64) u128 128),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3642,(R (R (R Z7611 u40 40) u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨Z1215,Z4576,Z1215,Z1215⟩,⟨Z1972,(R (R Z5301 u15 15) u79 79),Z1972,Z1972⟩,⟨Z2772,Z6536,Z2772,Z2772⟩⟩,⟨⟨Z459,Z3843,(R (R Z7836 u64 64) u128 128),Z459⟩,⟨Z1391,(R (R (R Z4771 u15 15) u72 72) u79 79),Z1391,Z1391⟩,⟨(R u108 Z2224 108),Z5583,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z2892 u128 128),Z6773,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z883,Z4146,Z883,Z883⟩,⟨(R u93 Z1495 93),(R Z4886 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2363 109),(R Z5832 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3046,(R (R Z6981 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨Z1119,(R (R Z4250 u15 15) u79 79),Z1119,Z1119⟩,⟨Z1770,(R (R Z5236 u15 15) u79 79),Z1770,Z1770⟩,⟨(R u49 Z2576 49),Z6212,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3339,(R (R Z7256 u64 64) u128 128),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3392,(R (R Z7282 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z1127,Z4322,Z1127,Z1127⟩,⟨Z1801,(R (R Z5241 u15 15) u79 79),Z1801,Z1801⟩,⟨(R u49 Z2589 49),(R (R Z6231 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3652,Z7638,(R u1 Z195 1)⟩,⟨(R u20 Z1220 20),Z4587,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1989,(R (R Z5306 u15 15) u79 79),Z1989,Z1989⟩,⟨Z2777,Z6564,Z2777,Z2777⟩⟩,⟨⟨Z478,Z3859,(R (R Z7848 u64 64) u128 128),Z478⟩,⟨Z1396,(R (R (R (R Z4776 u15 15) u72 72) u79 79) u103 103),Z1396,Z1396⟩,⟨Z2241,Z5593,Z2241,Z2241⟩,⟨(R u113 Z2933 113),Z6795,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z929,Z4155,Z929,Z929⟩,⟨(R u29 Z1501 29),(R Z4902 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2384 45),Z5852,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3051,(R Z7001 u40 40),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,(R (R Z7352 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1156,Z4386,Z1156,Z1156⟩,⟨Z1848,(R (R Z5257 u15 15) u79 79),Z1848,Z1848⟩,⟨Z2645,Z6358,Z2645,Z2645⟩⟩,⟨⟨Z270,Z3708,(R (R Z7681 u64 64) u128 128),Z270⟩,⟨(R u93 Z1287 93),Z4652,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),(R Z5456 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2801,(R (R (R Z6625 u40 40) u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨Z558,Z3883,Z558,Z558⟩,⟨Z1417,(R Z4814 u72 72),Z1417,Z1417⟩,⟨(R u45 Z2297 45),Z5656,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2976,Z6820,Z2976,Z2976⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4195 u15 15) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1568 29),(R (R Z5072 u15 15) u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5986,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R u108 Z3094 108),Z7082,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3543,Z7499,(R u65 Z70 65)⟩,⟨Z1184,Z4447,Z1184,Z1184⟩,⟨Z1871,(R (R Z5274 u15 15) u79 79),Z1871,Z1871⟩,⟨(R Z2680 u84 84),Z6436,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z304,Z3759,(R (R Z7722 u64 64) u128 128),Z304⟩,⟨Z1335,Z4702,Z1335,Z1335⟩,⟨(R u108 Z2164 108),Z5499,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2837 u103 103),Z6718,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z3999 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1440,(R (R Z4841 u72 72) u103 103),Z1440,Z1440⟩,⟨(R u109 Z2319 109),Z5707,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2995,Z6842,Z2995,Z2995⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z4218 u15 15) u79 79),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u80 Z1640 80),(R (R Z5209 u15 15) u79 79),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2515 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7114,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,Z7572,(R u65 Z129 65)⟩,⟨Z1204,Z4538,Z1204,Z1204⟩,⟨Z1956,(R (R (R Z5290 u15 15) u79 79) u103 103),Z1956,Z1956⟩,⟨Z2752,(R (R Z6489 u64 64) u128 128),Z2752,Z2752⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3814,(R (R Z7790 u64 64) u128 128),(R (R Z377 u16 16) u40 40)⟩,⟨Z1364,Z4732,Z1364,Z1364⟩,⟨Z2209,(R Z5560 u103 103),Z2209,Z2209⟩,⟨Z2873,(R (R Z6747 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R Z4123 u15 15) u79 79),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1475 29),(R Z4866 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2336 45),Z5783,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3029,Z6895,Z3029,Z3029⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4237 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1736,(R (R Z5225 u15 15) u79 79),Z1736,Z1736⟩,⟨(R u113 Z2549 113),(R (R Z6166 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3261 u128 128),(R Z7180 u40 40),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3397,Z7318,(R u65 Z20 65)⟩,⟨Z1134,Z4334,Z1134,Z1134⟩,⟨(R Z1814 u103 103),(R (R Z5245 u15 15) u79 79),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2604 113),Z6256,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3658,Z7643,(R u65 Z232 65)⟩,⟨Z1236,Z4608,Z1236,Z1236⟩,⟨(R Z2000 u40 40),(R (R Z5310 u15 15) u79 79),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2781,(R Z6570 u40 40),Z2781,Z2781⟩⟩,⟨⟨Z502,Z3866,Z502,Z502⟩,⟨Z1403,(R (R (R Z4780 u15 15) u72 72) u79 79),Z1403,Z1403⟩,⟨(R u108 Z2273 108),Z5603,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2946,Z6804,Z2946,Z2946⟩⟩,⟨⟨(R Z933 u84 84),Z4163,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1505 29),(R (R Z5060 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2396 45),Z5869,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3061,(R (R (R Z7015 u40 40) u64 64) u128 128),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,(R Z7375 u40 40),(R u1 Z39 1)⟩,⟨Z1169,Z4414,Z1169,Z1169⟩,⟨(R u108 Z1853 108),(R (R Z5261 u15 15) u79 79),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2649,(R (R Z6398 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨Z283,Z3715,(R (R Z7687 u64 64) u128 128),Z283⟩,⟨Z1304,Z4664,Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z5460,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2807,Z6660,Z2807,Z2807⟩⟩,⟨⟨(R Z562 u76 76),Z3958,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R (R Z4818 u72 72) u103 103),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u45 Z2302 45),Z5662,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2983,Z6825,Z2983,Z2983⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z4200 u15 15) u79 79),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u93 Z1590 93),Z5116,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2500 49),Z5993,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7091,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3568,Z7507,(R u1 Z99 1)⟩,⟨Z1192,Z4468,Z1192,Z1192⟩,⟨(R Z1920 u103 103),(R (R Z5278 u15 15) u79 79),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2714 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z323,Z3763,(R (R Z7732 u64 64) u128 128),Z323⟩,⟨Z1342,Z4711,Z1342,Z1342⟩,⟨(R u108 Z2174 108),(R Z5524 u103 103),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2841,(R Z6723 u40 40),Z2841,Z2841⟩⟩,⟨⟨Z671,(R Z4023 u72 72),Z671,Z671⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z4847 u72 72),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2323 109),Z5742,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2999,(R Z6857 u40 40),Z2999,Z2999⟩⟩,⟨⟨(R u20 Z1008 20),(R (R (R Z4223 u15 15) u79 79) u103 103),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5213 u15 15) u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6068,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3211,Z7126,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3619,(R Z7580 u40 40),(R u12 Z146 12)⟩,⟨(R u20 Z1208 20),Z4548,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1962,(R (R Z5294 u15 15) u79 79),Z1962,Z1962⟩,⟨Z2762,Z6510,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z414 1),Z3826,(R (R (R Z7807 u40 40) u64 64) u128 128),(R u1 Z414 1)⟩,⟨Z1375,(R Z4758 u72 72),Z1375,Z1375⟩,⟨(R Z2213 u44 44),Z5570,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2882,(R Z6756 u40 40),Z2882,Z2882⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4132,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1483 29),(R Z4875 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2356 109),Z5807,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3034,Z6927,Z3034,Z3034⟩⟩,⟨⟨Z1105,(R (R Z4241 u15 15) u79 79),Z1105,Z1105⟩,⟨Z1755,(R (R Z5229 u15 15) u79 79),Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z6172,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3325,Z7235,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3433,Z7332,(R u65 Z24 65)⟩,⟨(R Z1143 u94 94),Z4354,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1821,(R (R Z5249 u15 15) u79 79),Z1821,Z1821⟩,⟨(R u113 Z2614 113),(R (R Z6289 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z3674,Z7654,Z247⟩,⟨(R Z1251 u72 72),Z4616,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2070,(R Z5423 u103 103),Z2070,Z2070⟩,⟨Z2785,Z6592,Z2785,Z2785⟩⟩,⟨⟨(R Z507 u76 76),Z3875,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1409,(R Z4799 u72 72),Z1409,Z1409⟩,⟨(R u108 Z2280 108),(R Z5627 u103 103),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2959,Z6808,Z2959,Z2959⟩⟩,⟨⟨Z962,Z4179,Z962,Z962⟩,⟨(R u29 Z1509 29),(R (R Z5064 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z5964,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨(R (R Z3078 u44 44) u64 64),Z7041,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3527,Z7393,(R u65 Z62 65)⟩,⟨Z1175,Z4426,Z1175,Z1175⟩,⟨(R u108 Z1858 108),(R (R Z5266 u15 15) u79 79),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2666,Z6406,Z2666,Z2666⟩⟩,⟨⟨Z293,Z3722,(R (R Z7704 u64 64) u128 128),Z293⟩,⟨Z1321,Z4672,Z1321,Z1321⟩,⟨Z2144,Z5464,Z2144,Z2144⟩,⟨Z2818,(R (R Z6688 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u12 Z573 12),(R (R (R Z3982 u15 15) u72 72) u79 79),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1426,(R Z4824 u72 72),Z1426,Z1426⟩,⟨(R u45 Z2310 45),Z5694,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2987,Z6830,Z2987,Z2987⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z4206 u15 15) u79 79),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1606,Z5148,Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R Z6000 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7101,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,Z7517,(R u65 Z115 65)⟩,⟨Z1196,Z4494,Z1196,Z1196⟩,⟨(R Z1945 u40 40),(R (R Z5282 u15 15) u79 79),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2731,Z6452,Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3771,(R Z7743 u40 40),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1349,Z4716,Z1349,Z1349⟩,⟨(R u108 Z2178 108),Z5532,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z6730 u64 64) u128 128),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4035 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z4852 u72 72),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2328 109),Z5751,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3009,(R (R (R Z6862 u40 40) u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R u20 Z1015 20),(R (R Z4228 u15 15) u79 79),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5217 u15 15) u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z6100 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3234 u64 64),(R Z7146 u40 40),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3635,(R (R Z7604 u64 64) u128 128),(R u20 Z160 20)⟩,⟨(R u20 Z1212 20),Z4564,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1968,(R (R Z5298 u15 15) u79 79),Z1968,Z1968⟩,⟨Z2769,(R (R Z6530 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z446 65),Z3830,(R (R (R Z7814 u40 40) u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1383,(R Z4767 u72 72),Z1383,Z1383⟩,⟨(R u108 Z2220 108),Z5578,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2889,Z6767,Z2889,Z2889⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4138,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1492 93),(R (R Z4881 u72 72) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2360 109),(R Z5824 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3042,Z6966,Z3042,Z3042⟩⟩,⟨⟨Z1114,(R (R Z4246 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1762,(R (R Z5233 u15 15) u79 79),Z1762,Z1762⟩,⟨(R u113 Z2557 113),Z6188,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3333,Z7245,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3439,Z7343,(R u65 Z28 65)⟩,⟨Z1148,Z4368,Z1148,Z1148⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5253 u15 15) u79 79),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2626,Z6352,Z2626,Z2626⟩⟩,⟨⟨Z261,Z3680,(R Z7663 u40 40),Z261⟩,⟨(R u29 Z1255 29),(R Z4643 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5434,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2794,(R Z6606 u40 40),Z2794,Z2794⟩⟩,⟨⟨Z512,Z3879,Z512,Z512⟩,⟨Z1413,(R Z4806 u72 72),Z1413,Z1413⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5644,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z2967,Z6815,Z2967,Z2967⟩⟩,⟨⟨Z982,Z4184,Z982,Z982⟩,⟨(R u29 Z1555 29),(R (R Z5068 u15 15) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5978,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3087,Z7057,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,Z7489,(R u65 Z66 65)⟩,⟨Z1180,Z4434,Z1180,Z1180⟩,⟨(R u108 Z1862 108),(R (R Z5270 u15 15) u79 79),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2676 u84 84),(R Z6420 u40 40),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R Z297 u72 72),Z3737,(R Z7710 u40 40),(R Z297 u72 72)⟩,⟨Z1328,Z4684,Z1328,Z1328⟩,⟨(R Z2158 u44 44),(R Z5483 u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2831,(R (R Z6708 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z3992 u72 72),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u20 (R u12 Z1430 12) 20),(R Z4831 u72 72),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u109 Z2315 109),Z5702,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2991,Z6837,Z2991,Z2991⟩⟩,⟨⟨(R u20 Z1000 20),(R (R Z4211 u15 15) u79 79),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5163,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z6016,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3181 u64 64),Z7108,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,(R (R Z7560 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1200,Z4518,Z1200,Z1200⟩,⟨(R Z1950 u40 40),(R (R (R Z5286 u15 15) u79 79) u103 103),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2743,Z6470,Z2743,Z2743⟩⟩,⟨⟨Z359,Z3794,(R Z7770 u40 40),Z359⟩,⟨(R Z1356 u94 94),Z4727,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2189,(R Z5543 u103 103),Z2189,Z2189⟩,⟨Z2867,Z6737,Z2867,Z2867⟩⟩,⟨⟨(R Z722 u94 94),(R Z4043 u72 72),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u29 Z1471 29),(R (R Z4860 u72 72) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2332 45),Z5770,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3018,(R (R Z6883 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4232 u15 15) u79 79),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1712,(R (R Z5221 u15 15) u79 79),Z1712,Z1712⟩,⟨(R u49 Z2529 49),(R Z6140 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3255,(R (R Z7162 u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3644,(R (R Z7622 u64 64) u128 128),(R (R Z190 u72 72) u84 84)⟩,⟨Z1216,Z4579,Z1216,Z1216⟩,⟨Z1973,(R (R Z5302 u15 15) u79 79),Z1973,Z1973⟩,⟨Z2773,(R Z6538 u40 40),Z2773,Z2773⟩⟩,⟨⟨(R u12 Z462 12),Z3847,Z7838,(R u12 Z462 12)⟩,⟨Z1392,(R (R (R Z4772 u15 15) u72 72) u79 79),Z1392,Z1392⟩,⟨(R u108 Z2225 108),Z5585,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u49 Z2895 49),Z6777,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u20 Z894 20),Z4148,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1496 93),(R Z4887 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2364 109),(R Z5836 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3047,(R Z6984 u40 40),Z3047,Z3047⟩⟩,⟨⟨Z1121,(R (R Z4251 u15 15) u79 79),Z1121,Z1121⟩,⟨Z1788,(R (R Z5237 u15 15) u79 79),Z1788,Z1788⟩,⟨(R u49 Z2578 49),Z6216,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3341,(R Z7257 u40 40),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3393,(R (R Z7286 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z1128,Z4324,Z1128,Z1128⟩,⟨Z1811,(R (R Z5242 u15 15) u79 79),Z1811,Z1811⟩,⟨(R u49 Z2591 49),(R (R Z6232 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3653,Z7639,(R u65 Z221 65)⟩,⟨Z1221,Z4588,Z1221,Z1221⟩,⟨Z1996,(R (R Z5307 u15 15) u79 79),Z1996,Z1996⟩,⟨Z2778,(R (R Z6565 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z491,Z3860,(R (R Z7850 u64 64) u128 128),Z491⟩,⟨Z1400,(R (R (R Z4777 u15 15) u72 72) u79 79),Z1400,Z1400⟩,⟨(R u108 Z2269 108),Z5598,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u113 Z2934 113),Z6800,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z930 u84 84),Z4156,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1502 29),(R Z4903 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),Z5857,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3052,(R Z7010 u40 40),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,(R Z7354 u40 40),(R u65 Z34 65)⟩,⟨Z1158,(R Z4392 u103 103),Z1158,Z1158⟩,⟨(R u108 Z1849 108),(R (R Z5258 u15 15) u79 79),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u20 Z2646 20),Z6360,(R u20 Z2646 20),(R u20 Z2646 20)⟩⟩,⟨⟨Z272,Z3710,Z7683,Z272⟩,⟨(R u93 Z1292 93),Z4659,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),Z5457,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2802,(R (R (R Z6626 u40 40) u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3884,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u20 Z1418 20),(R Z4815 u72 72),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2298 45),Z5657,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2978,(R Z6821 u40 40),Z2978,Z2978⟩⟩,⟨⟨Z988,(R (R Z4196 u15 15) u79 79),Z988,Z988⟩,⟨(R u93 Z1580 93),Z5092,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5988,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R u108 Z3098 108),Z7083,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3559,(R (R Z7500 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1186,Z4448,Z1186,Z1186⟩,⟨(R u45 Z1873 45),(R (R Z5275 u15 15) u79 79),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2682 49),Z6440,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z307,Z3760,(R (R Z7726 u64 64) u128 128),Z307⟩,⟨Z1336,Z4704,Z1336,Z1336⟩,⟨(R u108 Z2165 108),Z5501,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2838 u103 103),Z6719,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4006 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1443,(R Z4842 u72 72),Z1443,Z1443⟩,⟨(R u109 Z2320 109),(R Z5728 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2996,(R (R Z6847 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u20 Z1005 20),(R (R Z4219 u15 15) u79 79),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u80 Z1649 80),(R (R Z5210 u15 15) u79 79),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2516 113),Z6032,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z7117 u64 64) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,Z7575,(R u65 Z130 65)⟩,⟨Z1205,Z4542,Z1205,Z1205⟩,⟨Z1957,(R (R (R Z5291 u15 15) u79 79) u103 103),Z1957,Z1957⟩,⟨Z2754,(R (R Z6492 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3816,(R Z7803 u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1368,(R (R (R Z4751 u15 15) u72 72) u79 79),Z1368,Z1368⟩,⟨(R Z2210 u44 44),(R Z5561 u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2876,Z6750,Z2876,Z2876⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R Z4124 u15 15) u79 79),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1476 29),(R (R Z4868 u72 72) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2337 45),Z5784,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3030,(R (R Z6900 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4238 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1749,(R (R Z5226 u15 15) u79 79),Z1749,Z1749⟩,⟨(R u113 Z2550 113),(R (R Z6167 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3263,(R (R Z7187 u64 64) u128 128),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,(R (R Z7319 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1137,Z4336,Z1137,Z1137⟩,⟨Z1815,(R (R Z5246 u15 15) u79 79),Z1815,Z1815⟩,⟨(R u113 Z2605 113),Z6272,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3660,(R Z7644 u40 40),(R u65 Z233 65)⟩,⟨Z1242,Z4610,Z1242,Z1242⟩,⟨(R Z2001 u40 40),(R (R Z5311 u15 15) u79 79),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2782,(R Z6572 u40 40),Z2782,Z2782⟩⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,⟨Z1404,(R (R (R Z4781 u15 15) u72 72) u79 79),Z1404,Z1404⟩,⟨(R u108 Z2274 108),Z5605,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2947,(R (R Z6805 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z934,Z4164,Z934,Z934⟩,⟨(R u29 Z1506 29),(R (R Z5061 u15 15) u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),Z5870,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3067,Z7022,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R (R (R Z7376 u40 40) u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1170,Z4418,Z1170,Z1170⟩,⟨Z1854,(R (R Z5262 u15 15) u79 79),Z1854,Z1854⟩,⟨Z2659,(R (R Z6400 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨Z290,Z3716,Z7688,Z290⟩,⟨Z1307,Z4667,Z1307,Z1307⟩,⟨(R u109 Z2128 109),Z5461,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2809,(R (R Z6672 u64 64) u128 128),Z2809,Z2809⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z3978 u72 72),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u20 Z1422 20),(R Z4819 u72 72),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u45 Z2303 45),Z5666,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2984,Z6826,Z2984,Z2984⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z4202 u15 15) u79 79),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u93 Z1592 93),Z5117,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2502 49),Z5996,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7095,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3570,Z7509,(R u1 Z101 1)⟩,⟨Z1193,Z4470,Z1193,Z1193⟩,⟨Z1924,(R (R Z5279 u15 15) u79 79),Z1924,Z1924⟩,⟨(R u113 Z2719 113),Z6449,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3764,(R Z7733 u40 40),(R (R Z347 u72 72) u79 79)⟩,⟨Z1343,Z4712,Z1343,Z1343⟩,⟨(R u108 Z2175 108),Z5526,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2844,Z6725,Z2844,Z2844⟩⟩,⟨⟨(R Z692 u16 16),(R Z4027 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1462 u76 76),(R Z4848 u72 72),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2324 109),Z5743,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3000,(R Z6858 u40 40),Z3000,Z3000⟩⟩,⟨⟨(R u20 Z1009 20),(R (R (R Z4224 u15 15) u79 79) u103 103),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5214 u15 15) u79 79) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6070 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3228,(R (R Z7127 u64 64) u128 128),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3620,Z7582,(R u12 Z152 12)⟩,⟨Z1209,Z4555,Z1209,Z1209⟩,⟨Z1963,(R (R Z5295 u15 15) u79 79),Z1963,Z1963⟩,⟨Z2763,Z6512,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z434 65),Z3827,(R Z7808 u40 40),(R u65 Z434 65)⟩,⟨Z1380,(R (R Z4760 u72 72) u103 103),Z1380,Z1380⟩,⟨(R u108 Z2217 108),Z5573,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2885,Z6761,Z2885,Z2885⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4134,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1489 93),(R (R Z4876 u72 72) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),Z5808,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3035,Z6948,Z3035,Z3035⟩⟩,⟨⟨Z1107,(R (R Z4242 u15 15) u79 79),Z1107,Z1107⟩,⟨Z1759,(R (R Z5230 u15 15) u79 79),Z1759,Z1759⟩,⟨(R u113 Z2554 113),Z6180,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3326,(R (R Z7237 u64 64) u128 128),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R Z7335 u40 40),(R u65 Z25 65)⟩,⟨(R Z1145 u94 94),Z4356,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1822,(R (R (R Z5250 u15 15) u79 79) u103 103),Z1822,Z1822⟩,⟨(R u113 Z2615 113),(R (R Z6290 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z250,Z3675,(R (R Z7659 u64 64) u128 128),Z250⟩,⟨(R (R Z1252 u72 72) u84 84),Z4620,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2073,Z5425,Z2073,Z2073⟩,⟨Z2786,Z6596,Z2786,Z2786⟩⟩,⟨⟨(R Z508 u76 76),Z3876,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1410,(R Z4802 u72 72),Z1410,Z1410⟩,⟨(R u108 Z2282 108),Z5637,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2962,Z6809,Z2962,Z2962⟩⟩,⟨⟨Z979,Z4180,Z979,Z979⟩,⟨(R u29 Z1510 29),(R (R (R Z5065 u15 15) u79 79) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2435,Z5968,Z2435,Z2435⟩,⟨Z3080,(R Z7045 u40 40),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,(R (R Z7394 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1177,Z4428,Z1177,Z1177⟩,⟨(R u108 Z1859 108),(R (R Z5267 u15 15) u79 79),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2668,Z6408,Z2668,Z2668⟩⟩,⟨⟨(R Z294 u72 72),Z3724,(R Z7706 u40 40),(R Z294 u72 72)⟩,⟨Z1322,Z4679,Z1322,Z1322⟩,⟨Z2153,Z5468,Z2153,Z2153⟩,⟨Z2820,Z6692,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z579 12),(R (R (R Z3983 u15 15) u72 72) u79 79),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R Z4825 u72 72),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u45 Z2312 45),Z5695,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2988,(R Z6831 u40 40),Z2988,Z2988⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z4207 u15 15) u79 79),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1627 u16 16),Z5150,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2508 113),Z6006,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3158,Z7105,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R (R Z7521 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1197,Z4502,Z1197,Z1197⟩,⟨(R Z1946 u40 40),(R (R Z5283 u15 15) u79 79),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2734,Z6456,Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3773,(R Z7746 u40 40),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1353,Z4720,Z1353,Z1353⟩,⟨Z2180,(R Z5534 u103 103),Z2180,Z2180⟩,⟨(R (R Z2864 u40 40) u64 64),Z6734,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4036 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1468 29),(R Z4855 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,(R Z5761 u103 103),Z2329,Z2329⟩,⟨Z3011,(R (R Z6873 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨Z1042,(R (R Z4229 u15 15) u79 79),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5218 u15 15) u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),Z6120,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3235 u64 64),(R Z7148 u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3637,(R Z7606 u40 40),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u20 Z1213 20),Z4573,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1969,(R (R Z5299 u15 15) u79 79),Z1969,Z1969⟩,⟨Z2770,(R (R Z6532 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z447 65),Z3832,(R (R (R Z7816 u40 40) u64 64) u128 128),(R u65 Z447 65)⟩,⟨Z1388,(R (R (R Z4769 u15 15) u72 72) u79 79),Z1388,Z1388⟩,⟨(R u108 Z2222 108),Z5580,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z2890 u128 128),Z6768,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4140,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1493 93),(R (R Z4882 u72 72) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),(R Z5827 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3043,Z6971,Z3043,Z3043⟩⟩,⟨⟨Z1117,(R (R Z4247 u15 15) u79 79),Z1117,Z1117⟩,⟨Z1763,(R (R Z5234 u15 15) u79 79),Z1763,Z1763⟩,⟨(R u113 Z2558 113),Z6192,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3335,(R (R Z7247 u64 64) u128 128),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3451,(R Z7345 u40 40),(R u65 Z29 65)⟩,⟨Z1153,Z4370,Z1153,Z1153⟩,⟨Z1845,(R (R Z5254 u15 15) u79 79),Z1845,Z1845⟩,⟨Z2628,Z6353,Z2628,Z2628⟩⟩,⟨⟨Z262,Z3684,(R Z7665 u40 40),Z262⟩,⟨Z1278,(R Z4644 u103 103),Z1278,Z1278⟩,⟨(R (R Z2081 u72 72) u103 103),Z5438,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2795,(R Z6608 u40 40),Z2795,Z2795⟩⟩,⟨⟨(R u12 Z522 12),Z3880,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1414,(R Z4811 u72 72),Z1414,Z1414⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5653,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z2970,(R (R Z6817 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R Z983 u84 84),Z4187,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1557 29),(R (R Z5069 u15 15) u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5980,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u108 Z3088 108),(R Z7060 u40 40),(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3538,Z7490,(R u65 Z67 65)⟩,⟨Z1181,Z4436,Z1181,Z1181⟩,⟨Z1863,(R (R Z5271 u15 15) u79 79),Z1863,Z1863⟩,⟨(R Z2677 u84 84),Z6426,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z298,Z3738,(R (R (R Z7711 u40 40) u64 64) u128 128),Z298⟩,⟨Z1329,Z4687,Z1329,Z1329⟩,⟨(R Z2159 u44 44),Z5489,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2834 u103 103),(R (R Z6712 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R Z3994 u72 72),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨(R u20 Z1431 20),(R Z4835 u72 72),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u109 Z2316 109),Z5704,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2992,(R (R Z6838 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u20 Z1001 20),(R (R Z4212 u15 15) u79 79),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5175,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z6020,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3182 u64 64),Z7109,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,(R (R Z7565 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1201,Z4520,Z1201,Z1201⟩,⟨Z1951,(R (R (R Z5287 u15 15) u79 79) u103 103),Z1951,Z1951⟩,⟨Z2748,Z6472,Z2748,Z2748⟩⟩,⟨⟨Z365,Z3795,(R Z7771 u40 40),Z365⟩,⟨(R Z1358 u94 94),Z4728,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2203,Z5545,Z2203,Z2203⟩,⟨Z2869,(R Z6740 u40 40),Z2869,Z2869⟩⟩,⟨⟨(R u80 Z819 80),(R Z4044 u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1472 29),(R Z4861 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2333 45),Z5775,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3023,Z6888,Z3023,Z3023⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4234 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1723,(R (R Z5222 u15 15) u79 79),Z1723,Z1723⟩,⟨(R u49 Z2530 49),Z6152,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3258 u128 128),(R (R Z7166 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3645,(R (R Z7629 u64 64) u128 128),(R (R Z191 u76 76) u84 84)⟩,⟨Z1217,Z4580,Z1217,Z1217⟩,⟨Z1974,(R (R Z5303 u15 15) u79 79),Z1974,Z1974⟩,⟨Z2774,Z6548,Z2774,Z2774⟩⟩,⟨⟨(R u12 Z471 12),Z3848,(R (R Z7841 u64 64) u128 128),(R u12 Z471 12)⟩,⟨Z1393,(R (R (R Z4773 u15 15) u72 72) u79 79),Z1393,Z1393⟩,⟨Z2230,Z5587,Z2230,Z2230⟩,⟨(R u113 Z2921 113),(R (R Z6778 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z908,Z4151,Z908,Z908⟩,⟨(R u93 Z1497 93),(R Z4898 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2365 109),(R Z5837 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3048,Z6987,Z3048,Z3048⟩⟩,⟨⟨Z1122,(R (R Z4252 u15 15) u79 79),Z1122,Z1122⟩,⟨Z1789,(R (R Z5238 u15 15) u79 79),Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z6220,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3373,(R (R Z7264 u64 64) u128 128),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3394,(R (R Z7289 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1131,Z4326,Z1131,Z1131⟩,⟨(R Z1812 u103 103),(R (R Z5243 u15 15) u79 79),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2602 113),Z6238,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3654,Z7641,(R u65 Z226 65)⟩,⟨Z1229,Z4595,Z1229,Z1229⟩,⟨(R Z1998 u40 40),(R (R Z5308 u15 15) u79 79),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2779,(R (R Z6567 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z492,Z3861,(R (R Z7852 u64 64) u128 128),Z492⟩,⟨Z1401,(R (R (R Z4778 u15 15) u72 72) u79 79),Z1401,Z1401⟩,⟨(R u108 Z2270 108),Z5599,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u113 Z2939 113),Z6801,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4160 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1503 29),(R (R Z5058 u15 15) u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2393 45),Z5859,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3054,(R Z7011 u40 40),Z3054,Z3054⟩⟩⟩,⟨⟨⟨Z35,Z3458,(R Z7362 u40 40),Z35⟩,⟨Z1161,Z4402,Z1161,Z1161⟩,⟨Z1851,(R (R Z5259 u15 15) u79 79),Z1851,Z1851⟩,⟨(R u20 Z2647 20),Z6378,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z281,Z3712,(R (R Z7684 u64 64) u128 128),Z281⟩,⟨(R u93 Z1293 93),Z4660,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),Z5458,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2803,(R (R (R Z6628 u40 40) u64 64) u128 128),Z2803,Z2803⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3885,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u12 Z1419 12),(R Z4816 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2299 45),Z5658,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2979,Z6823,Z2979,Z2979⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4198 u15 15) u79 79),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1581 93),Z5097,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5989,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R Z3100 u128 128),Z7084,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3564,Z7501,Z88⟩,⟨Z1187,Z4454,Z1187,Z1187⟩,⟨(R u109 Z1905 109),(R (R Z5276 u15 15) u79 79),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z6444,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z310,Z3761,(R (R Z7729 u64 64) u128 128),Z310⟩,⟨Z1337,Z4709,Z1337,Z1337⟩,⟨(R u108 Z2166 108),Z5505,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2839 u103 103),Z6720,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4010 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1446,(R Z4845 u72 72),Z1446,Z1446⟩,⟨(R u109 Z2321 109),(R Z5731 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2997,(R Z6848 u40 40),Z2997,Z2997⟩⟩,⟨⟨(R u20 Z1006 20),(R (R Z4220 u15 15) u79 79),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5211 u15 15) u79 79),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u113 Z2517 113),Z6040,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7120 u40 40),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3617,Z7576,Z139⟩,⟨(R u20 Z1206 20),Z4544,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1960,(R (R Z5292 u15 15) u79 79),Z1960,Z1960⟩,⟨Z2755,Z6496,Z2755,Z2755⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3818,(R Z7804 u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1369,(R Z4755 u72 72),Z1369,Z1369⟩,⟨(R Z2211 u44 44),(R Z5563 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2878,Z6751,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4130,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1477 29),(R Z4869 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),Z5785,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3031,Z6901,Z3031,Z3031⟩⟩,⟨⟨Z1091,(R (R Z4239 u15 15) u79 79),Z1091,Z1091⟩,⟨Z1750,(R (R (R Z5227 u15 15) u79 79) u103 103),Z1750,Z1750⟩,⟨(R u113 Z2551 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3317,Z7216,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3424,Z7321,(R u65 Z22 65)⟩,⟨Z1140,(R Z4340 u103 103),Z1140,Z1140⟩,⟨(R Z1817 u103 103),(R (R Z5247 u15 15) u79 79),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),Z6276,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3671,Z7646,(R u65 Z239 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4614,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2067,(R (R Z5312 u15 15) u79 79),Z2067,Z2067⟩,⟨Z2783,Z6578,Z2783,Z2783⟩⟩,⟨⟨Z504,Z3873,Z504,Z504⟩,⟨Z1407,(R (R (R Z4782 u15 15) u72 72) u79 79),Z1407,Z1407⟩,⟨(R u108 Z2276 108),Z5610,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2952,Z6806,Z2952,Z2952⟩⟩,⟨⟨Z936,Z4174,Z936,Z936⟩,⟨(R u29 Z1507 29),(R (R Z5062 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2411 109),Z5956,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7026 u64 64) u128 128),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3509,Z7386,(R u1 Z44 1)⟩,⟨Z1171,Z4420,Z1171,Z1171⟩,⟨(R u108 Z1855 108),(R (R Z5264 u15 15) u79 79),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2660,Z6402,Z2660,Z2660⟩⟩,⟨⟨Z291,Z3718,(R Z7689 u40 40),Z291⟩,⟨Z1316,Z4668,Z1316,Z1316⟩,⟨Z2133,Z5462,Z2133,Z2133⟩,⟨Z2815,Z6680,Z2815,Z2815⟩⟩,⟨⟨(R u12 Z567 12),(R Z3979 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1423 12),(R Z4822 u72 72),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2305 45),Z5671,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2985,(R (R Z6828 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z4203 u15 15) u79 79),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u93 Z1594 93),Z5141,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2505 49),(R Z5997 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7096,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3572,(R (R Z7511 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1194,Z4478,Z1194,Z1194⟩,⟨Z1930,(R (R Z5280 u15 15) u79 79),Z1930,Z1930⟩,⟨(R u113 Z2720 113),Z6450,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3765,(R (R Z7740 u64 64) u128 128),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1347,Z4714,Z1347,Z1347⟩,⟨(R u108 Z2176 108),Z5527,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2847,Z6726,Z2847,Z2847⟩⟩,⟨⟨(R Z693 u16 16),(R Z4030 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z4849 u72 72),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2325 109),Z5744,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3005,(R Z6859 u40 40),Z3005,Z3005⟩⟩,⟨⟨(R u20 Z1010 20),(R (R Z4226 u15 15) u79 79),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5215 u15 15) u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z6080,Z2522,Z2522⟩,⟨(R Z3232 u64 64),(R Z7137 u40 40),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3632,Z7583,(R u20 (R u12 Z158 12) 20)⟩,⟨Z1210,Z4556,Z1210,Z1210⟩,⟨Z1966,(R (R Z5296 u15 15) u79 79),Z1966,Z1966⟩,⟨Z2764,Z6516,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z440 65),Z3828,(R (R (R Z7811 u40 40) u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1381,(R Z4761 u72 72),Z1381,Z1381⟩,⟨(R u108 Z2218 108),Z5576,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z2887 u128 128),(R (R Z6763 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4135,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1490 93),(R (R Z4879 u72 72) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z5809,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3037,Z6959,Z3037,Z3037⟩⟩,⟨⟨Z1108,(R (R Z4243 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1760,(R (R Z5231 u15 15) u79 79),Z1760,Z1760⟩,⟨(R u113 Z2555 113),Z6182,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3327,Z7238,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3436,Z7341,(R u65 Z26 65)⟩,⟨(R Z1146 u94 94),Z4360,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1828,(R (R Z5251 u15 15) u79 79),Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z256,Z3677,(R Z7661 u40 40),Z256⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4627 u103 103),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5426,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2787,(R (R Z6599 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R Z509 u76 76),Z3877,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1411,(R Z4803 u72 72),Z1411,Z1411⟩,⟨(R u108 Z2285 108),Z5640,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z2963,(R Z6810 u40 40),Z2963,Z2963⟩⟩,⟨⟨Z980,Z4182,Z980,Z980⟩,⟨Z1553,(R (R Z5066 u15 15) u79 79),Z1553,Z1553⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z5974,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨(R u108 Z3081 108),Z7055,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,Z7395,(R u65 Z64 65)⟩,⟨Z1178,Z4430,Z1178,Z1178⟩,⟨Z1860,(R (R Z5268 u15 15) u79 79),Z1860,Z1860⟩,⟨Z2671,Z6412,Z2671,Z2671⟩⟩,⟨⟨(R Z295 u72 72),Z3733,(R Z7707 u40 40),(R Z295 u72 72)⟩,⟨Z1323,Z4680,Z1323,Z1323⟩,⟨Z2156,(R Z5473 u103 103),Z2156,Z2156⟩,⟨Z2822,(R (R Z6700 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R (R Z3984 u15 15) u72 72) u79 79),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u20 Z1428 20),(R Z4826 u72 72),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u109 Z2313 109),Z5699,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2989,Z6833,Z2989,Z2989⟩⟩,⟨⟨(R u20 Z998 20),(R (R Z4208 u15 15) u79 79),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1628 u64 64),(R Z5157 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2509 113),Z6008,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3179 u64 64),(R (R Z7106 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R (R (R Z7545 u40 40) u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1198,Z4503,Z1198,Z1198⟩,⟨(R Z1947 u40 40),(R (R Z5284 u15 15) u79 79),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2736,Z6460,Z2736,Z2736⟩⟩,⟨⟨Z354,Z3774,(R (R (R Z7747 u40 40) u64 64) u128 128),Z354⟩,⟨(R Z1354 u94 94),Z4723,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2182,Z5536,Z2182,Z2182⟩,⟨(R (R Z2865 u40 40) u64 64),Z6735,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4039 u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1469 29),(R Z4857 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),(R Z5764 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3012,(R (R Z6877 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4230 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5219 u15 15) u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2527 49),Z6132,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3237,(R Z7150 u40 40),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3639,(R Z7608 u40 40),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u20 Z1214 20),Z4575,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1971,(R (R Z5300 u15 15) u79 79),Z1971,Z1971⟩,⟨Z2771,Z6533,Z2771,Z2771⟩⟩,⟨⟨Z455,Z3842,(R (R (R Z7817 u40 40) u64 64) u128 128),Z455⟩,⟨Z1390,(R (R (R Z4770 u15 15) u72 72) u79 79),Z1390,Z1390⟩,⟨(R u108 Z2223 108),Z5581,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2891 u128 128),(R Z6771 u40 40),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4144,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1494 93),(R Z4885 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2362 109),(R Z5828 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3044,(R Z6974 u40 40),Z3044,Z3044⟩⟩,⟨⟨Z1118,(R (R Z4248 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1765,(R (R Z5235 u15 15) u79 79),Z1765,Z1765⟩,⟨Z2575,Z6200,Z2575,Z2575⟩,⟨Z3337,(R Z7249 u40 40),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3452,Z7350,(R u65 Z30 65)⟩,⟨Z1154,Z4374,Z1154,Z1154⟩,⟨(R u108 Z1846 108),(R (R Z5255 u15 15) u79 79),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2633,Z6354,Z2633,Z2633⟩⟩,⟨⟨Z263,Z3688,(R (R (R Z7666 u40 40) u64 64) u128 128),Z263⟩,⟨(R u93 Z1281 93),(R Z4648 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2082 u72 72),Z5449,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2796,(R Z6616 u40 40),Z2796,Z2796⟩⟩,⟨⟨(R Z538 u15 15),Z3881,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u20 Z1415 20),(R Z4812 u72 72),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5654,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z2973,Z6818,Z2973,Z2973⟩⟩,⟨⟨(R Z984 u84 84),Z4188,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1564 29),(R (R Z5070 u15 15) u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z5982,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨(R u108 Z3092 108),Z7066,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3540,Z7495,(R u65 Z68 65)⟩,⟨Z1182,Z4442,Z1182,Z1182⟩,⟨(R u108 Z1864 108),(R (R Z5272 u15 15) u79 79),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2678 u84 84),Z6428,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z299 u72 72),Z3756,Z7718,(R Z299 u72 72)⟩,⟨Z1330,Z4688,Z1330,Z1330⟩,⟨(R Z2160 u44 44),Z5493,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2835,Z6713,Z2835,Z2835⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z3996 u72 72),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u12 Z1432 12),(R Z4836 u72 72),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2317 109),Z5705,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2993,Z6839,Z2993,Z2993⟩⟩,⟨⟨(R u20 Z1002 20),(R (R Z4215 u15 15) u79 79),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5177,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),Z6024,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3183,(R Z7110 u40 40),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,Z7567,(R u65 Z127 65)⟩,⟨(R u20 Z1202 20),(R Z4522 u103 103),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1953,(R (R (R Z5288 u15 15) u79 79) u103 103),Z1953,Z1953⟩,⟨Z2749,Z6476,Z2749,Z2749⟩⟩,⟨⟨(R Z374 u16 16),Z3811,(R (R (R Z7775 u40 40) u64 64) u128 128),(R Z374 u16 16)⟩,⟨(R Z1359 u94 94),Z4730,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2204,Z5547,Z2204,Z2204⟩,⟨Z2870,Z6742,Z2870,Z2870⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4046 u72 72),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1473 29),(R Z4863 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),Z5778,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3026,Z6890,Z3026,Z3026⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4235 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1733,(R (R Z5223 u15 15) u79 79),Z1733,Z1733⟩,⟨(R u49 Z2531 49),Z6160,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3259 u128 128),(R (R Z7169 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3649,(R Z7635 u40 40),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u20 Z1218 20),Z4583,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1975,(R (R Z5304 u15 15) u79 79),Z1975,Z1975⟩,⟨Z2775,Z6552,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z472 12),Z3854,(R (R Z7842 u64 64) u128 128),(R u12 Z472 12)⟩,⟨Z1394,(R (R (R Z4774 u15 15) u72 72) u79 79),Z1394,Z1394⟩,⟨Z2233,Z5589,Z2233,Z2233⟩,⟨(R u113 Z2927 113),Z6793,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z926,Z4152,Z926,Z926⟩,⟨(R u93 Z1498 93),(R Z4900 u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2382,Z5847,Z2382,Z2382⟩,⟨Z3049,(R (R Z6991 u64 64) u128 128),Z3049,Z3049⟩⟩,⟨⟨Z1124,Z4314,Z1124,Z1124⟩,⟨Z1799,(R (R (R Z5239 u15 15) u79 79) u103 103),Z1799,Z1799⟩,⟨(R u49 Z2587 49),Z6224,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3375,(R Z7266 u40 40),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39211 ok39211)
