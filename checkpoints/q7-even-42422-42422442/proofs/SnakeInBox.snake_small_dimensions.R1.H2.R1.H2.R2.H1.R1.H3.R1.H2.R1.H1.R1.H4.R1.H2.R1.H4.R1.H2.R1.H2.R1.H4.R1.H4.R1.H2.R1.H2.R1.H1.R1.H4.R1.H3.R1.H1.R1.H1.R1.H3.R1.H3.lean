import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s40184 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 972891875701358672) (lf 57349)) (node (lf 119307280507017) (lf 17046986878) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575917) (lf 9371810775139363586092) (lf 4362575917) (lf 4362575917)) (node (lf 778327) (lf 1062939682415673380) (lf 778327) (lf 778327))) (node (node (lf 13355901063) (lf 3539279) (lf 13355901063) (lf 13355901063)) (node (lf 6641602578041397330052) (lf 8265060158517142978576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14295801989) (lf 85221681618958) (lf 14295801989) (lf 14295801989)) (node (lf 15369543845) (lf 1071964473856475204) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140973575) (lf 3408255) (lf 1140973575) (lf 1140973575)) (node (lf 130854635782310) (lf 86871887822876) (lf 130854635782310) (lf 130854635782310)) (node (lf 12322920488879407054918) (lf 972862741059141644) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1990771) (lf 114358336749576) (lf 1990771) (lf 1990771))) (node (node (lf 117108257235077) (lf 13087522846) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968320663) (lf 100066161770526) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215052822) (lf 16845553686) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2089211) (lf 7674737329858134196246) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597575) (lf 3162411) (lf 1597575) (lf 1597575)) (node (lf 1286299) (lf 6715317483540607893520) (lf 1286299) (lf 1286299)) (node (lf 4228309023) (lf 7527136372163099492404) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457315920) (lf 91269867831334) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 92918464454789) (lf 3277145) (lf 92918464454789) (lf 92918464454789)) (node (lf 8486322021408760414342) (lf 9371648634557661675544) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564335813) (lf 1130485978969063432) (lf 14564335813) (lf 14564335813)) (node (lf 16577781927) (lf 1071965573368102982) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175854089) (lf 810737552788455440) (lf 26939175854089) (lf 26939175854089)) (node (lf 8929043885775664726162) (lf 7527082315773431414812) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 16845488142) (lf 1728595) (lf 1728595)) (node (lf 13724904574675183108148) (lf 9395634188) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47830836387863) (lf 1376323) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639157) (lf 139648580960286) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348761) (lf 1098963531296833558) (lf 53332287348761) (lf 53332287348761)) (node (lf 211114890608736) (lf 852016) (lf 211114890608736) (lf 211114890608736)))) (node (node (node (lf 4630683653) (lf 3178809) (lf 4630683653) (lf 4630683653)) (node (lf 34636696838159) (lf 774711504548495376) (lf 34636696838159) (lf 34636696838159)) (node (lf 70922862534705) (lf 9371810780636921724982) (lf 70922862534705) (lf 70922862534705)) (node (lf 876611) (lf 118757658394672) (lf 876611) (lf 876611))) (node (node (lf 1155085) (lf 3539297) (lf 1155085) (lf 1155085)) (node (lf 1400971) (lf 7822194189957278826520) (lf 1400971) (lf 1400971)) (node (lf 44535388921925) (lf 1130522262853320712) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930564993069) (lf 1153059507275825232) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 936828446616682632) (lf 774708756306296856) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103916265447573) (lf 112160655638556) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 1071941932995690510) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086116386258998) (lf 108861181181966) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 118208171532435) (lf 13087703092) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416524441) (lf 918839888374759488) (lf 12416524441) (lf 12416524441)) (node (lf 15101272217) (lf 13288824902) (lf 15101272217) (lf 15101272217)) (node (lf 3293443) (lf 114362497499206) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 2617319431) (lf 2617319431)) (node (lf 1368227) (lf 7084360451406527102992) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 9371909865326282195008) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 138001058168888) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743109) (lf 3482023) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125925) (lf 9371810764144247308312) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 1130485979237498892) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718443) (lf 1130534364192292972) (lf 17114718443) (lf 17114718443))) (node (node (lf 29139004497941) (lf 918841536836894748) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508531) (lf 7527046288075924013086) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002018649834291348) (lf 1130511268542185492) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577896633) (lf 9932963860) (lf 16577896633) (lf 16577896633))) (node (node (lf 31337759301641) (lf 12885450816) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548459) (lf 6715425585324827770924) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 16846323828) (lf 1728667) (lf 1728667)) (node (lf 3375377) (lf 16509747304) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 155655) (lf 3490079) (lf 155655) (lf 155655)) (node (lf 119309428007061) (lf 756688309945827344) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094009373) (lf 9371864818334892130348) (lf 4094009373) (lf 4094009373)) (node (lf 778271) (lf 1107975678689460260) (lf 778271) (lf 778271))) (node (node (lf 9739988966106397196292) (lf 3375445) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 9371900831738748370960) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 137999849668635) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1107993270875504708) (lf 7986815079) (lf 7986815079))) (node (node (lf 87420906365067) (lf 3539327) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416605713) (lf 819747501627588636) (lf 35737416605713) (lf 35737416605713)) (node (lf 12322920488879004368910) (lf 1062934733606715404) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16577896691) (lf 972852292208689160) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136348821) (lf 98967322124340) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 7896071241543333707806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 882790749182656534) (lf 135804250415255) (lf 135804250415255)) (node (lf 70927023792239) (lf 118758262374436) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1335443) (lf 3211569) (lf 1335443) (lf 1335443)) (node (lf 1286173) (lf 8264843985735028801552) (lf 1286173) (lf 1286173)) (node (lf 1581247) (lf 112162266251316) (lf 1581247) (lf 1581247)) (node (lf 141302345441489) (lf 1071947981182058534) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11342520453) (lf 3391835) (lf 11342520453) (lf 11342520453)) (node (lf 101716168319113) (lf 7822131139562495524888) (lf 101716168319113) (lf 101716168319113)) (node (lf 118761216065732) (lf 747682759421771784) (lf 118761216065732) (lf 118761216065732)) (node (lf 197919140266084) (lf 1107994370387132486) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 44531361882121) (lf 918841536031588368) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638464533) (lf 7527091322972686172188) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309199059) (lf 85221681004558) (lf 16309199059) (lf 16309199059)) (node (lf 134706483601589) (lf 118756651761676) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 84023517546404981246148614) (lf 864785697394393132) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107875993) (lf 1008900885806055468) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564384981) (lf 11006861348) (lf 14564384981) (lf 14564384981)) (node (lf 17249067201) (lf 16509747248) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 11074084997) (lf 11074084997)) (node (lf 10551960982613777399822) (lf 918826692624613392) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806492703664705601584) (lf 7896161326730020814902) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1925349) (lf 138004547862576) (lf 1925349) (lf 1925349))) (node (node (lf 42334217707533) (lf 3178857) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055131685) (lf 7527082313574408159256) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 1071941932593037320) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429720636300764741676) (lf 1130534362850115672) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114358941221000) (lf 878307490654584856) (lf 114358941221000) (lf 114358941221000)) (node (lf 103915996881045) (lf 9371909845535072895004) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308436063486509076) (lf 1153059502846640142) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16577880279) (lf 135249460641806) (lf 16577880279) (lf 16577880279))) (node (node (lf 118209782210711) (lf 12214255651) (lf 118209782210711) (lf 118209782210711)) (node (lf 499755) (lf 13691584588) (lf 499755) (lf 499755)) (node (lf 12765696389844098957338) (lf 13959913552) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 3449251) (lf 140750776959046) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764852231) (lf 3342661) (lf 4764852231) (lf 4764852231)) (node (lf 10773348923200854310916) (lf 9371756716550672252944) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1728707) (lf 116561923440716) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 1130537659237564472) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552868493) (lf 3162487) (lf 112711552868493) (lf 112711552868493)) (node (lf 846771849111306380) (lf 116558433779736) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854107422429315212) (lf 747682759690207244) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2089199) (lf 1108016360619688046) (lf 2089199) (lf 2089199))) (node (node (lf 46732801187861) (lf 13087506460) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633258007) (lf 9371720695450234617886) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106587159) (lf 1130517865612050452) (lf 48934106587159) (lf 48934106587159)) (node (lf 17248985305) (lf 90170020102166) (lf 17248985305) (lf 17248985305))) (node (node (lf 48929945329673) (lf 13691805772) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564843) (lf 7896017206044386557996) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 16846340214) (lf 15101305045) (lf 15101305045)) (node (lf 3490065) (lf 135256305746036) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 1106053) (lf 1106053)) (node (lf 7969822186296669536392) (lf 7526956208386795044880) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12685058221) (lf 9371909854331165917228) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 882796796832153638) (lf 15101321375) (lf 15101321375))) (node (node (lf 1188963496839159812) (lf 3408215) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1324114368157466630) (lf 5829873772398985314328) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14430036103) (lf 138005084799003) (lf 14430036103) (lf 14430036103)) (node (lf 7449927719) (lf 1130517868967493702) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671497359) (lf 734170311808974864) (lf 10671497359) (lf 10671497359)) (node (lf 1466419) (lf 1144006674798854172) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 1098963530625744908) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 7969930263337716285448) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822230220957885309074) (lf 107215269986368) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953558581) (lf 7822338308443889827870) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191327264458147414166) (lf 936833944711200790) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457101795695841518534718) (lf 118758396592166) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 872488965) (lf 3424565) (lf 872488965) (lf 872488965)) (node (lf 1279055281468424204) (lf 6346391609265000529936) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12819292319) (lf 117659824472116) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564909264) (lf 1153059504457252902) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 11342651529) (lf 3539291) (lf 11342651529) (lf 11342651529)) (node (lf 828755251310133384) (lf 918826693161484312) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 118761216065672) (lf 828747552714588168) (lf 118761216065672) (lf 118761216065672)) (node (lf 24160051300) (lf 1130522267685158992) (lf 24160051300) (lf 24160051300))) (node (node (lf 10035389073414974177288) (lf 10939924496) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93091568025198314593337380) (lf 9371765730346996776988) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309182611) (lf 1130512367651176462) (lf 16309182611) (lf 16309182611)) (node (lf 134705544077493) (lf 135249326424076) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118207768879251) (lf 11544059948) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288703129) (lf 954862088324022324) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564384921) (lf 2056240) (lf 14564384921) (lf 14564384921)) (node (lf 2105537) (lf 118759604551736) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 13221601413) (lf 13221601413)) (node (lf 999903581552459926) (lf 6641602564839673528336) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 139650191573046) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 140754333728816) (lf 1925351) (lf 1925351))) (node (node (lf 81000834017446539126980612) (lf 3309929) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350181) (lf 7084369463003828371480) (lf 33538393350181) (lf 33538393350181)) (node (lf 12248998395249496195084) (lf 1107970729612066824) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906676941) (lf 129752774836328) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 10200834072) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 864783498035593246) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 9933119508) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783927) (lf 9445705821332718682126) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026205551489900690) (lf 1144014371850010678) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516123) (lf 14228455508) (lf 516123) (lf 516123)) (node (lf 2056413) (lf 14496522328) (lf 2056413) (lf 2056413)) (node (lf 3178761) (lf 130855843250256) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 9597689991) (lf 9597689991)) (node (lf 125905692598437) (lf 8264961079325340647440) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940565911115702338) (lf 123158993305676) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7852564549) (lf 1130512371275055172) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552966797) (lf 3277175) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 139648178307096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449747527) (lf 828747552983023628) (lf 7449747527) (lf 7449747527)) (node (lf 16040960209) (lf 76974940848136) (lf 16040960209) (lf 16040960209))) (node (node (lf 117108257235091) (lf 864777994370547742) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104703966975552176150) (lf 7822230222052832739358) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426781003847) (lf 137998642249748) (lf 65426781003847) (lf 65426781003847)) (node (lf 140753999134936) (lf 114359276273686) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 10330573011789929414664) (lf 14228676692) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1466523) (lf 7527091331768779194412) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 747687708499165220) (lf 14832803997) (lf 14832803997)) (node (lf 3375385) (lf 1107986671322202160) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1597573) (lf 1597573)) (node (lf 237595) (lf 5829873768000938803216) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 7527091336166825705524) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 936839992360697894) (lf 1843297) (lf 1843297))) (node (node (lf 92919001325703) (lf 3539287) (lf 92919001325703) (lf 92919001325703)) (node (lf 15503532199) (lf 7084252369413516525592) (lf 15503532199) (lf 15503532199)) (node (lf 13356277897) (lf 698136016694919176) (lf 13356277897) (lf 13356277897)) (node (lf 16577847527) (lf 108859906392134) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 92368640958480) (lf 1187857) (lf 1187857)) (node (lf 16308936883) (lf 7527046286976412385308) (lf 16308936883) (lf 16308936883)) (node (lf 15101206733) (lf 1153059502712422412) (lf 15101206733) (lf 15101206733)) (node (lf 64328208916533) (lf 7969633027961332547596) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1237015) (lf 117660831776854) (lf 1237015) (lf 1237015)) (node (lf 1405154423445291032) (lf 117658348077086) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 9076798001593970114710) (lf 137998776467478) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099197104318) (lf 13153894448) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 1409392645) (lf 1409392645)) (node (lf 990895282651873428) (lf 7526983229984559317008) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325151) (lf 7527136373262611120182) (lf 17114325151) (lf 17114325151)) (node (lf 827459) (lf 108862053597232) (lf 827459) (lf 827459))) (node (node (lf 9597722763) (lf 3440993) (lf 9597722763) (lf 9597722763)) (node (lf 10994736873683535806474) (lf 11275534360) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13758980235) (lf 891797947497889800) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 1130534362313244752) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059469) (lf 734172511369134104) (lf 114908697059469) (lf 114908697059469)) (node (lf 99517816152213) (lf 9371810766343270563868) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 1130522263255973902) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826975260727) (lf 9445561705045130936332) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 100615582834823) (lf 954862087988478004) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416622745) (lf 918834390816620598) (lf 12416622745) (lf 12416622745)) (node (lf 1777877) (lf 13154607172) (lf 1777877) (lf 1777877)) (node (lf 3187075) (lf 114362363281476) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7231862348606289805445) (lf 3506497) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 319523) (lf 7822194185559232315408) (lf 319523) (lf 319523)) (node (lf 140750441906360) (lf 9371864829330008408128) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925283) (lf 1130512370469748792) (lf 1925283) (lf 1925283))) (node (node (lf 95118293049483) (lf 3244397) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926403915789) (lf 100065759117336) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 1130481581190922252) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 138005084799080) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7748434236364146507923) (lf 107213659275292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 1144006674933071902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8117540287063797563540) (lf 85222083657748) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204310192311) (lf 101165002326036) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1253401) (lf 963875879145463872) (lf 1253401) (lf 1253401)) (node (lf 1007667) (lf 1144031964371599446) (lf 1007667) (lf 1007667)) (node (lf 2056415) (lf 15838961772) (lf 2056415) (lf 2056415)) (node (lf 3326217) (lf 130856380121176) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134610055) (lf 3457357) (lf 10134610055) (lf 10134610055)) (node (lf 99517413499013) (lf 7822284257551779889168) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295867589) (lf 139652204838996) (lf 14295867589) (lf 14295867589)) (node (lf 15906676933) (lf 107762542248004) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046286980976582794) (lf 3219847) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040419471) (lf 7084261378811794538524) (lf 16040419471) (lf 16040419471)) (node (lf 5033746447) (lf 891797947766325260) (lf 5033746447) (lf 5033746447)) (node (lf 17181819116) (lf 81372987424776) (lf 17181819116) (lf 17181819116))) (node (node (lf 86321931657349) (lf 963877533244899358) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957911) (lf 7084369466302363254814) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426780905495) (lf 1130537656821645332) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753998905528) (lf 134150485868566) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 84122774184073) (lf 15033720928) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056347) (lf 7527136367765052981292) (lf 2056347) (lf 2056347)) (node (lf 6510338135) (lf 891802896575283236) (lf 6510338135) (lf 6510338135)) (node (lf 3391773) (lf 972885278631592004) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90117) (lf 3408159) (lf 9445705857616602398800) (lf 90117)) (node (lf 119309428007063) (lf 17046683715) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362575901) (lf 7822338316140471222316) (lf 4362575901) (lf 4362575901)) (node (lf 8523604055) (lf 1062939680268189732) (lf 8523604055) (lf 8523604055))) (node (node (lf 13356032135) (lf 3162451) (lf 13356032135) (lf 13356032135)) (node (lf 8412526040113757855906) (lf 112159850332176) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377247941) (lf 137998641618964) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820014244) (lf 1130534361507938372) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 2080514063) (lf 3441023) (lf 2080514063) (lf 2080514063)) (node (lf 130853293572238) (lf 9371657643955939688476) (lf 130853293572238) (lf 130853293572238)) (node (lf 12322848423588385046542) (lf 1130522263121756172) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 7986913395) (lf 118756383326216) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136316053) (lf 1144021518340046878) (lf 117110136316053) (lf 117110136316053)) (node (lf 7010591510958326464662) (lf 9371765731446508404766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038389123694614) (lf 738675561106538518) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056435) (lf 11006246948) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1204363) (lf 3375405) (lf 1204363) (lf 1204363)) (node (lf 1302683) (lf 7084252365015470014480) (lf 1302683) (lf 1302683)) (node (lf 8523341879) (lf 7896071253637961613364) (lf 8523341879) (lf 8523341879)) (node (lf 1585337444088922200) (lf 137999850209318) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 9731907717) (lf 3293529) (lf 9731907717) (lf 9731907717)) (node (lf 101716168335525) (lf 6715326495137909162008) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027366537) (lf 10402988040) (lf 14027366537) (lf 14027366537)) (node (lf 15503777959) (lf 1130534361642156102) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361898505) (lf 819734301515366416) (lf 44531361898505) (lf 44531361898505)) (node (lf 1482805) (lf 98966515908636) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 738675560569667598) (lf 5839167571) (lf 5839167571)) (node (lf 1675403389523623988) (lf 101164465455116) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 47832447000599) (lf 1597608) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288719529) (lf 810742502201393196) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332287332377) (lf 1130537656955863062) (lf 53332287332377) (lf 53332287332377)) (node (lf 211114890608704) (lf 15838576688) (lf 211114890608704) (lf 211114890608704)))) (node (node (node (lf 4630814725) (lf 3211577) (lf 4630814725) (lf 4630814725)) (node (lf 52228882882575) (lf 810740301567524880) (lf 52228882882575) (lf 52228882882575)) (node (lf 11806208975238779568176) (lf 7822338321638029361206) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942147) (lf 138003205521456) (lf 942147) (lf 942147))) (node (node (lf 24740957888523) (lf 3162467) (lf 24740957888523) (lf 24740957888523)) (node (lf 1925291) (lf 94568200896536) (lf 1925291) (lf 1925291)) (node (lf 59928551710789) (lf 137997836943368) (lf 59928551710789) (lf 59928551710789)) (node (lf 59930162339885) (lf 138003205652568) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 936828446616682632) (lf 810737553325326360) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716973625493) (lf 9371864809538799108124) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308436063486623812) (lf 1130534357884059662) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13798700558169410289718) (lf 114358739402766) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782145171) (lf 864791194952532022) (lf 118209782145171) (lf 118209782145171)) (node (lf 7084382990303170461848) (lf 1008911880922333248) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1777817) (lf 13288562758) (lf 1777817) (lf 1777817)) (node (lf 3318163) (lf 118760544075846) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 4764803079) (lf 4764803079)) (node (lf 1400995) (lf 7527082309176361648144) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 123158187999296) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 1130533261190987832) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787525) (lf 3195253) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915460010125) (lf 7896125281440327368728) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 10403020812) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958123) (lf 1130537662727225452) (lf 1958123) (lf 1958123))) (node (node (lf 46731190542357) (lf 954852741669879836) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772698647) (lf 7822194193255813709854) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 891797948303196180) (lf 1761367) (lf 1761367)) (node (lf 17249001689) (lf 134150351650836) (lf 17249001689) (lf 17249001689))) (node (node (lf 48929945346057) (lf 13087801408) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548443) (lf 7084360466799689891884) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 16509747227) (lf 2056395) (lf 2056395)) (node (lf 3408145) (lf 17180917864) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 286727) (lf 3522847) (lf 286727) (lf 286727)) (node (lf 828746454143238280) (lf 6346364587667236257808) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559221) (lf 116559775957036) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 91269867372582) (lf 8523603999) (lf 8523603999))) (node (node (lf 1188959098322862084) (lf 3391829) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1368103) (lf 117657408552976) (lf 1368103) (lf 1368103)) (node (lf 5839052807) (lf 10402881584) (lf 5839052807) (lf 5839052807)) (node (lf 7047274567) (lf 1130538759554515012) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956875) (lf 3178881) (lf 9731956875) (lf 9731956875)) (node (lf 167129056116752) (lf 864783497901375516) (lf 167129056116752) (lf 167129056116752)) (node (lf 1712209) (lf 1130533258238197772) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 74773770403848) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283269) (lf 107214464679988) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 8265006123018195828766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 1130511268676403222) (lf 122609976533143) (lf 122609976533143)) (node (lf 115457138711704186634747998) (lf 135250937036836) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1597587) (lf 3244337) (lf 1597587) (lf 1597587)) (node (lf 10478020865789331144716) (lf 85771570872336) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575583) (lf 9371864822732938641460) (lf 12953575583) (lf 12953575583)) (node (lf 9445746397716005191888) (lf 1098969578946330662) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 92919001391241) (lf 3440987) (lf 92919001391241) (lf 92919001391241)) (node (lf 828755251310133384) (lf 86871619387416) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 972891882010476680) (lf 1130494775062216712) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 197919140266084) (lf 1107994368239648838) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 44533509398541) (lf 954842291477438480) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325255864341) (lf 7822239228152575868956) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916691) (lf 1130504671069667342) (lf 14295916691) (lf 14295916691)) (node (lf 16443547861) (lf 9396092940) (lf 16443547861) (lf 16443547861))) (node (node (lf 84023517546408279781031942) (lf 878307491996762156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416639145) (lf 11544100908) (lf 12416639145) (lf 12416639145)) (node (lf 119311441764505) (lf 11141341222) (lf 119311441764505) (lf 119311441764505)) (node (lf 17249067233) (lf 17180917808) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13221568645) (lf 3440955) (lf 13221568645) (lf 13221568645)) (node (lf 105014031999119) (lf 954855489643642896) (lf 105014031999119) (lf 105014031999119)) (node (lf 11806492703664705568816) (lf 116560447045686) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1990885) (lf 130852286480432) (lf 1990885) (lf 1990885))) (node (node (lf 24740957888517) (lf 3211625) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941055131661) (lf 7896017195049270280216) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162573) (lf 1130534357481406472) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726093) (lf 1130537661385048152) (lf 15906726093) (lf 15906726093))) (node (node (lf 1204243) (lf 954852741401444376) (lf 1204243) (lf 1204243)) (node (lf 134702859460773) (lf 123155772080156) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319301) (lf 698140415546802196) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880247) (lf 140747018862606) (lf 16577880247) (lf 16577880247))) (node (node (lf 118209782145159) (lf 12215148598) (lf 118209782145159) (lf 118209782145159)) (node (lf 499739) (lf 1144026466813460556) (lf 499739) (lf 499739)) (node (lf 1827037) (lf 16846028880) (lf 1827037) (lf 1827037)) (node (lf 3482023) (lf 118761215164496) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617434119) (lf 3162439) (lf 2617434119) (lf 2617434119)) (node (lf 10773348927598900822020) (lf 7084369458605781860368) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1613893) (lf 9371900864724097204300) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 1130538758749208632) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049477) (lf 3211639) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763674276) (lf 9371900836136794882072) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898083468) (lf 1130494775330652172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718443) (lf 1130538762373087342) (lf 17114718443) (lf 17114718443))) (node (node (lf 83418980732527781374738436) (lf 107213659291678) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65424633159703) (lf 6715425577628246376478) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 972862741596012564) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248985273) (lf 10066722838) (lf 17248985273) (lf 17248985273))) (node (node (lf 48932092846101) (lf 963886874261880899) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564827) (lf 98967589650476) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 17181139072) (lf 15101305037) (lf 15101305037)) (node (lf 3522833) (lf 140753863966836) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1138821) (lf 1138821)) (node (lf 972878684850667656) (lf 7822104113566684741648) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058205) (lf 123156845821996) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 1130511269750145062) (lf 17114587351) (lf 17114587351))) (node (node (lf 84122371432583) (lf 3424599) (lf 84122371432583) (lf 84122371432583)) (node (lf 10847144912192639614982) (lf 756690509505986584) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035945575395639430) (lf 138005219033115) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 972886381565771846) (lf 7986798663) (lf 7986798663))) (node (node (lf 10671480971) (lf 878285499884830736) (lf 10671480971) (lf 10671480971)) (node (lf 3691421747) (lf 6641602571436743295004) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 1130537656284774412) (lf 53331750395921) (lf 53331750395921)) (node (lf 16309182643) (lf 9445669789237164769288) (lf 16309182643) (lf 16309182643))) (node (node (lf 7822230218758660702340) (lf 112163273637964) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772813337) (lf 112160789856286) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571222) (lf 1130517865746268182) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099734106334) (lf 135251071254566) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1409359877) (lf 3522869) (lf 1409359877) (lf 1409359877)) (node (lf 103914386137229) (lf 6641539514444890226704) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325175) (lf 9371909858729212428340) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214430691536) (lf 138001057775664) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 6198790635083801870468) (lf 3318163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101166412513416) (lf 954855490180513816) (lf 101166412513416) (lf 101166412513416)) (node (lf 118761216049288) (lf 1130504670667014152) (lf 118761216049288) (lf 118761216049288)) (node (lf 7449976939) (lf 114359612014672) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457605750796) (lf 9664225296) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 93091568025198314593337364) (lf 7527136358968959959068) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 936833944174329870) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 140746884644876) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 87421443301511) (lf 11543273516) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526453) (lf 1008905283852566580) (lf 12953526453) (lf 12953526453)) (node (lf 14564384921) (lf 12349300792) (lf 14564384921) (lf 14564384921)) (node (lf 17248821441) (lf 135252279214136) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 11074183301) (lf 11074183301)) (node (lf 999903581552459918) (lf 6715389541134645952528) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151800) (lf 7822338327135587500096) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 882806692436803640) (lf 1990887) (lf 1990887))) (node (node (lf 86321394720907) (lf 3342697) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941055082509) (lf 7527091320773662916632) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531386380) (lf 1130538755527983112) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906676909) (lf 138004547862632) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013723795) (lf 10939990040) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 918826693564137502) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 738675560972320788) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 82473304375316) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026202252887867526) (lf 918839882200670272) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1007679) (lf 1144030864859971668) (lf 1007679) (lf 1007679)) (node (lf 1810587) (lf 16846094424) (lf 1810587) (lf 1810587)) (node (lf 3211529) (lf 135253889826896) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 10134560903) (lf 10134560903)) (node (lf 99517145063557) (lf 100065222246416) (lf 99517145063557) (lf 99517145063557)) (node (lf 11953868503918561476612) (lf 139651667968076) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7852564517) (lf 936856485035114564) (lf 7852564517) (lf 7852564517))) (node (node (lf 6346382602072256233604) (lf 3309943) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763625100) (lf 756691609286066204) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436399631) (lf 1130504670935449612) (lf 5436399631) (lf 5436399631)) (node (lf 17248936145) (lf 7969624018563054534664) (lf 17248936145) (lf 17248936145))) (node (node (lf 99516339626131) (lf 878307491057238046) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407757334) (lf 8264952079822667284510) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 47834326425623) (lf 1130533258775068692) (lf 47834326425623) (lf 47834326425623)) (node (lf 140753999134904) (lf 118757322850326) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 10330573028832560988180) (lf 14362001475) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2056371) (lf 7822239236948668891180) (lf 2056371) (lf 2056371)) (node (lf 14832738461) (lf 90170355744804) (lf 14832738461) (lf 14832738461)) (node (lf 3408153) (lf 972891874627551280) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 1138823) (lf 1138823)) (node (lf 253979) (lf 756690508969115664) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 8264961099116549947444) (lf 4362592311) (lf 4362592311)) (node (lf 70925010329681) (lf 1130517866820010022) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 10268778631) (lf 3178841) (lf 10268778631) (lf 10268778631)) (node (lf 12282290311) (lf 7526974227183351070744) (lf 12282290311) (lf 12282290311)) (node (lf 14564335815) (lf 1130481580922486792) (lf 14564335815) (lf 14564335815)) (node (lf 16040911047) (lf 138001997692998) (lf 16040911047) (lf 16040911047))) (node (node (lf 9346855575561) (lf 107213659176976) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388627) (lf 94568469331996) (lf 12282388627) (lf 12282388627)) (node (lf 14027432081) (lf 698139315632504846) (lf 14027432081) (lf 14027432081)) (node (lf 1675403390463279188) (lf 81373255860236) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 17044108140563) (lf 123156577386531) (lf 17044108140563) (lf 17044108140563)) (node (lf 106115288719541) (lf 9371909846634584522782) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777753) (lf 1130533258909286422) (lf 1777753) (lf 1777753)) (node (lf 9408965512754617893054) (lf 13288128560) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483134469) (lf 3473719) (lf 2483134469) (lf 2483134469)) (node (lf 990895282651873420) (lf 7822131135164449013776) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581121) (lf 7896071254737473241142) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 138001997414448) (lf 942183) (lf 942183))) (node (node (lf 13624254603) (lf 3473761) (lf 13624254603) (lf 13624254603)) (node (lf 1417387) (lf 1144006674530418712) (lf 1417387) (lf 1417387)) (node (lf 15772246155) (lf 1130512367248523272) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 1130537660848177232) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697059465) (lf 878288798956634136) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573477) (lf 7822338307344378200092) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610181) (lf 85221681463310) (lf 64327403610181) (lf 64327403610181)) (node (lf 65428660084791) (lf 82472901722126) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 118207768879239) (lf 954862082686738484) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288604825) (lf 1008906383364194358) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564368537) (lf 13154345028) (lf 14564368537) (lf 14564368537)) (node (lf 3195139) (lf 118760409858116) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3522881) (lf 1105927) (lf 1105927)) (node (lf 352291) (lf 94567664025616) (lf 352291) (lf 352291)) (node (lf 565315) (lf 116561118134336) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 936849887965347896) (lf 1990851) (lf 1990851))) (node (node (lf 112710479093899) (lf 3309933) (lf 112710479093899) (lf 112710479093899)) (node (lf 90673421184014633310388236) (lf 9371765728147973521432) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306155323533) (lf 698139315498287116) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 135250333057128) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 774708756574732316) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 6641602572536254922782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406036) (lf 828747553519894548) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372058511608756486326) (lf 108861583835156) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 13745439023113) (lf 963877535526600768) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558540946620442) (lf 15033761888) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 16846258284) (lf 1826971) (lf 1826971)) (node (lf 3178765) (lf 134154915053656) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 11208351879) (lf 11208351879)) (node (lf 125906229502117) (lf 105562780467216) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369609413) (lf 123159664394326) (lf 15369609413) (lf 15369609413)) (node (lf 15906676901) (lf 138001863475268) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980775231620) (lf 3416479) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040583335) (lf 7526983236581629083676) (lf 16040583335) (lf 16040583335)) (node (lf 7449698319) (lf 1130512367516958732) (lf 7449698319) (lf 7449698319)) (node (lf 15973843152) (lf 82472499068936) (lf 15973843152) (lf 15973843152))) (node (node (lf 99516339658901) (lf 1008893184392585246) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107859607) (lf 7527091324072197799966) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 1130538756333289492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753864687800) (lf 135249997512726) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 101715094462613) (lf 15033172035) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150015983770) (lf 7822284272944942678060) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 794719) (lf 1130512369127571492) (lf 794719) (lf 794719)) (node (lf 3440925) (lf 9445669823322025230406) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 1153035862406922320) (lf 155653)) (node (lf 101715094446217) (lf 17047249022) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074925) (lf 8265060173910305767468) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 1071946881670430756) (lf 6376054815) (lf 6376054815))) (node (node (lf 1122313) (lf 3195219) (lf 1122313) (lf 1122313)) (node (lf 8412490009117514285188) (lf 9371864802941729341456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747289221) (lf 137998775836694) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 1098986071620747332) (lf 1892455) (lf 1892455))) (node (node (lf 2080497675) (lf 3473791) (lf 2080497675) (lf 2080497675)) (node (lf 130854635782286) (lf 774711505353801756) (lf 130854635782286) (lf 130854635782286)) (node (lf 12322920488879407054862) (lf 85221547245580) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7852679251) (lf 135249057988616) (lf 7852679251) (lf 7852679251))) (node (node (lf 99516339626117) (lf 94569275613228) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 7527136360068471586846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 747682760361295894) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056427) (lf 108862657576996) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335435) (lf 3457325) (lf 1335435) (lf 1335435)) (node (lf 1269907) (lf 7526974222785304559632) (lf 1269907) (lf 1269907)) (node (lf 8523341855) (lf 105565196386356) (lf 8523341855) (lf 8523341855)) (node (lf 1585337444088922192) (lf 1062940781927301158) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 92919001325701) (lf 3342681) (lf 92919001325701) (lf 92919001325701)) (node (lf 92919941079177) (lf 7084261376612771282968) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564237449) (lf 16845438984) (lf 14564237449) (lf 14564237449)) (node (lf 1108016365720617126) (lf 1098987171132375110) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 44533509398543) (lf 864770297789153296) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339638579237) (lf 9371756723147742019612) (lf 31339638579237) (lf 31339638579237)) (node (lf 102158438002440724053245970) (lf 747682759824424974) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662549) (lf 107761535320076) (lf 16443662549) (lf 16443662549))) (node (node (lf 30238650327059) (lf 139649252048931) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288719513) (lf 918828893258481708) (lf 106115288719513) (lf 106115288719513)) (node (lf 1549287205854937112) (lf 1130538756467507222) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 2105599) (lf 15972810800) (lf 2105599) (lf 2105599)))) (node (node (node (lf 9463472261) (lf 3277113) (lf 9463472261) (lf 9463472261)) (node (lf 10551960965571011592206) (lf 819747500822282256) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 96718788228421268288241712) (lf 112162400469046) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 106994141370981130044981282) (lf 16845176880) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957921293) (lf 3195235) (lf 24740957921293) (lf 24740957921293)) (node (lf 15771984011) (lf 9371720692151699734552) (lf 15771984011) (lf 15771984011)) (node (lf 42336231399437) (lf 1062934733338279944) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639370194860933196) (lf 1130533263338471512) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 114358941237388) (lf 878301993096364056) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702591025317) (lf 116558702215196) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544182333624451366932) (lf 1107970730014720014) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 13798732086115580952630) (lf 118756785979406) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 100615985488007) (lf 878307492667850806) (lf 100615985488007) (lf 100615985488007)) (node (lf 516157) (lf 12886278208) (lf 516157) (lf 516157)) (node (lf 680011) (lf 16845946950) (lf 680011) (lf 680011)) (node (lf 3326211) (lf 130855172161606) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543626759) (lf 3260741) (lf 1543626759) (lf 1543626759)) (node (lf 1466531) (lf 7822230214356251344912) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 9371954901322555981888) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 1071957876786708536) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293082253) (lf 3277173) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304812884133) (lf 112160387203096) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707800064226900869260) (lf 9396248588) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718439) (lf 1153059509154873452) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801155093) (lf 10940022812) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508519) (lf 7895981169550786134046) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106587207) (lf 1130512368053829652) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249001657) (lf 135249863294996) (lf 17249001657) (lf 17249001657))) (node (node (lf 48932092846103) (lf 1144019869408149568) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056381) (lf 7527082324569524437036) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 16510050422) (lf 1663131) (lf 1663131)) (node (lf 3440913) (lf 135255768875116) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 548871) (lf 3178789) (lf 548871) (lf 548871)) (node (lf 972861642219094152) (lf 6641512492847125954576) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559213) (lf 9371900847131911159852) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 137999849750566) (lf 15101321431) (lf 15101321431))) (node (node (lf 1188963496369373188) (lf 3424597) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1324087979878400006) (lf 123154966773776) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 12027736550504384708614) (lf 138001057775643) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274535) (lf 1153059506470518852) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365063) (lf 3211649) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369129474381414416) (lf 918826693429919772) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 6510223437) (lf 1071941932861472780) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 882780300735184904) (lf 16443662515) (lf 16443662515))) (node (node (lf 6641530511650192507012) (lf 100066833752118) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653868811560468630) (lf 105563719991326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 891797948437413910) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457138711704186634616894) (lf 140748495257636) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1279038238836817932) (lf 9371648630159615164432) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17114341567) (lf 116560312827956) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942040) (lf 1130537658029604902) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 10268844169) (lf 3473755) (lf 10268844169) (lf 10268844169)) (node (lf 101166412513444) (lf 9371657641756916432920) (lf 101166412513444) (lf 101166412513444)) (node (lf 114362498449544) (lf 85221278351368) (lf 114362498449544) (lf 114362498449544)) (node (lf 197919140266084) (lf 1130538759688732742) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 44533509398537) (lf 963849490866397200) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987297813) (lf 7896026204447548293148) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 882790748645785614) (lf 16309215443) (lf 16309215443)) (node (lf 16443547829) (lf 129751768203276) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421443301523) (lf 918828892922937388) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639129) (lf 1144008874627416108) (lf 12416639129) (lf 12416639129)) (node (lf 15101272279) (lf 16845684774) (lf 15101272279) (lf 15101272279)) (node (lf 17249067201) (lf 108863999754296) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 10000375941) (lf 10000375941)) (node (lf 855771350710796430) (lf 11275468816) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806492703664571351088) (lf 117659958689846) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1876163) (lf 138005084799024) (lf 1876163) (lf 1876163))) (node (node (lf 42334217805837) (lf 3228009) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416811) (lf 98966247473176) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551661581) (lf 1098963530357309448) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726061) (lf 1130538760896692312) (lf 15906726061) (lf 15906726061))) (node (node (lf 1543675923) (lf 954846689523949592) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460757) (lf 139648446742556) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771141) (lf 1130485979774369812) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783975) (lf 972855590743572494) (lf 17114783975) (lf 17114783975))) (node (node (lf 6715326495144419672198) (lf 12214362166) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1007677) (lf 963886879764824148) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 14496235547) (lf 1810643) (lf 1810643)) (node (lf 3514795) (lf 13959495760) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764917767) (lf 3211591) (lf 4764917767) (lf 4764917767)) (node (lf 99517413531813) (lf 7527091316375616405520) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042086981) (lf 117661435084876) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 1153059505665212472) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093893) (lf 3228023) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 117657945423896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436432455) (lf 85221546786828) (lf 5436432455) (lf 5436432455)) (node (lf 17114718439) (lf 1153059509289091182) (lf 17114718439) (lf 17114718439))) (node (node (lf 86321931657363) (lf 878296495940796446) (lf 86321931657363) (lf 86321931657363)) (node (lf 93694038668630720082395158) (lf 7084360459103108497438) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106488855) (lf 1130522263658627092) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443449529) (lf 101165136543766) (lf 16443449529) (lf 16443449529))) (node (node (lf 48932092846089) (lf 14228414548) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056383) (lf 9371756731943835041836) (lf 2056383) (lf 2056383)) (node (lf 15101304989) (lf 17180917883) (lf 15101304989) (lf 15101304989)) (node (lf 3195157) (lf 9445669805729839185958) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 972878684850651272) (lf 83572547584016) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12684992669) (lf 139649520484396) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 891803996086911014) (lf 14967038111) (lf 14967038111))) (node (node (lf 92918464454791) (lf 3473751) (lf 92918464454791) (lf 92918464454791)) (node (lf 12282306727) (lf 6346382606463792283672) (lf 12282306727) (lf 12282306727)) (node (lf 14027382981) (lf 698134917183275016) (lf 14027382981) (lf 14027382981)) (node (lf 7986798631) (lf 1130522267014070342) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671480967) (lf 734172510832263184) (lf 10671480967) (lf 10671480967)) (node (lf 12282405043) (lf 6715389547731715719196) (lf 12282405043) (lf 12282405043)) (node (lf 1712333) (lf 1107970729880502284) (lf 1712333) (lf 1712333)) (node (lf 9224480056519836713138) (lf 972852293282758664) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230220957683957892) (lf 116561320149076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953558553) (lf 9371864810638310735902) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076770979996205891734) (lf 1130522263792844822) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099734106302) (lf 140748629475366) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (node (lf 846763051944411276) (lf 6715326490739862650896) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564831) (lf 123157382692916) (lf 1564831) (lf 1564831)) (node (lf 843877) (lf 107762541953072) (lf 843877) (lf 843877))) (node (node (lf 1006739467) (lf 3375457) (lf 1006739467) (lf 1006739467)) (node (lf 101166412497032) (lf 963862689435271192) (lf 101166412497032) (lf 101166412497032)) (node (lf 630859) (lf 882790748243132424) (lf 630859) (lf 630859)) (node (lf 7315742763) (lf 138002668781648) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090457605734408) (lf 13087408144) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 101716973740197) (lf 7896071240443822080028) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972369477) (lf 1130517865209397262) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 828739301008605196) (lf 2023543) (lf 2023543))) (node (node (lf 100615985504407) (lf 13087637548) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973658265) (lf 12080971828) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101272277) (lf 16845832248) (lf 15101272277) (lf 15101272277)) (node (lf 17248821441) (lf 140749837434936) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 13221666949) (lf 13221666949)) (node (lf 8191210140077751713934) (lf 7084324422609508073488) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441922748) (lf 8265060184905422045248) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892515) (lf 1130511270958104632) (lf 1892515) (lf 1892515))) (node (node (lf 95117487743115) (lf 3178861) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926672416805) (lf 7822239225953552613400) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510062301381) (lf 1153059502443986952) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 130852286480488) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161207443) (lf 10201096216) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 954855490583167006) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 747682760227078164) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 90169885884436) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551489900678) (lf 918841539252813888) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 417835) (lf 1008923975550238806) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 1269864) (lf 1827027) (lf 1827027)) (node (lf 3227913) (lf 140751448047696) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208302727) (lf 3375437) (lf 11208302727) (lf 11208302727)) (node (lf 125906229469349) (lf 9371765723749927010320) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940561512599404548) (lf 117661971955796) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778560549) (lf 972885282054144068) (lf 6778560549) (lf 6778560549))) (node (node (lf 7526974222789667537028) (lf 3449251) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11476983951) (lf 6346391615862070296604) (lf 11476983951) (lf 11476983951)) (node (lf 7449747471) (lf 882790748511567884) (lf 7449747471) (lf 7449747471)) (node (lf 17248919761) (lf 78074452492296) (lf 17248919761) (lf 17248919761))) (node (node (lf 117108525670547) (lf 918821190502998046) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730988573316399126) (lf 98966650126366) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426781003799) (lf 1071941933398343700) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153056760913395896) (lf 10067181590) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10330573028832560988168) (lf 14362894422) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1400987) (lf 100067101294636) (lf 1400987) (lf 1400987)) (node (lf 1008927826794610844) (lf 828752501791981604) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3424537) (lf 891820485338775620) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 221203) (lf 6346382602065745772560) (lf 221203) (lf 221203)) (node (lf 4362592287) (lf 100067638165556) (lf 4362592287) (lf 4362592287)) (node (lf 70925010280529) (lf 972868789379727398) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 11342520455) (lf 3211609) (lf 11342520455) (lf 11342520455)) (node (lf 15503646887) (lf 7895909108658213191704) (lf 15503646887) (lf 15503646887)) (node (lf 14027382921) (lf 698139315229851656) (lf 14027382921) (lf 14027382921)) (node (lf 16040911015) (lf 1062958374113345606) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175854093) (lf 774708755769425936) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308953267) (lf 9371720694350722990108) (lf 16308953267) (lf 16308953267)) (node (lf 1843409) (lf 698140415144149006) (lf 1843409) (lf 1843409)) (node (lf 1675403390463279156) (lf 90169349013516) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 17044108140551) (lf 1376291) (lf 17044108140551) (lf 17044108140551)) (node (lf 101717107974313) (lf 123155906297886) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287348821) (lf 1071941933532561430) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105473) (lf 13959299120) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630618117) (lf 3506487) (lf 4630618117) (lf 4630618117)) (node (lf 8117414155484147122316) (lf 86871082516496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 70922862583857) (lf 8265006136212335362102) (lf 70922862583857) (lf 70922862583857)) (node (lf 843843) (lf 114359611818032) (lf 843843) (lf 843843))) (node (node (lf 13624270987) (lf 3490145) (lf 13624270987) (lf 13624270987)) (node (lf 11611234443) (lf 6715389545532692463640) (lf 11611234443) (lf 11611234443)) (node (lf 1053954476615417994) (lf 1130517864806744072) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444023324234301610) (lf 1130538760359821392) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697043081) (lf 92369916723224) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322573461) (lf 7896125283639350624284) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972254741) (lf 137998239596558) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975162423) (lf 9529851918) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 118209782161559) (lf 12080930868) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526441) (lf 12215189558) (lf 12953526441) (lf 12953526441)) (node (lf 14564368537) (lf 16845930564) (lf 14564368537) (lf 14564368537)) (node (lf 3219847) (lf 135253084520516) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1006706695) (lf 1006706695)) (node (lf 417827) (lf 9371720687753653223440) (lf 417827) (lf 417827)) (node (lf 581699) (lf 9371900858127027437632) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1130517868027969592) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835723) (lf 3162479) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421238059478307602444) (lf 7527136356769936703512) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886822541) (lf 1130484879725854732) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735147) (lf 138005219033192) (lf 8523735147) (lf 8523735147))) (node (node (lf 15944596496403) (lf 878296495806578716) (lf 15944596496403) (lf 15944596496403)) (node (lf 1499191) (lf 6715389548831227346974) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 1130504671472320532) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249001717) (lf 114359142055956) (lf 17249001717) (lf 17249001717))) (node (node (lf 31337759301653) (lf 12885426211) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564861) (lf 1144037461929738336) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 15973179502) (lf 1728715) (lf 1728715)) (node (lf 3195149) (lf 135254426697816) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3408207) (lf 13355835527) (lf 13355835527)) (node (lf 125905692565637) (lf 9371810759746200797200) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758931077) (lf 139652339056726) (lf 13758931077) (lf 13758931077)) (node (lf 16443547845) (lf 1062957274601717828) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980976582788) (lf 3359103) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16040386703) (lf 7822131141761518780444) (lf 16040386703) (lf 16040386703)) (node (lf 7449862215) (lf 936833944040112140) (lf 7449862215) (lf 7449862215)) (node (lf 17181819088) (lf 9127198728) (lf 17181819088) (lf 17181819088))) (node (node (lf 117108525703317) (lf 10940039198) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669479) (lf 7822239229252087496734) (lf 135802102669479) (lf 135802102669479)) (node (lf 103366625961301253300994070) (lf 10403102742) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056315) (lf 140747555733526) (lf 2056315) (lf 2056315))) (node (node (lf 119307280507029) (lf 15033983072) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548349) (lf 7896071249239915102252) (lf 1548349) (lf 1548349)) (node (lf 8523620447) (lf 972867689868099620) (lf 8523620447) (lf 8523620447)) (node (lf 3473693) (lf 972886378143219782) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90119) (lf 3473695) (lf 90119) (lf 90119)) (node (lf 119307280490633) (lf 5756068777307456864272) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074909) (lf 112161729380396) (lf 4094074909) (lf 4094074909)) (node (lf 1040479) (lf 1098968479434702884) (lf 1040479) (lf 1040479))) (node (node (lf 13745036271623) (lf 3342675) (lf 13745036271623) (lf 13745036271623)) (node (lf 8412526037914533249156) (lf 116557896908816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 2056219) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 1130537660042870852) (lf 7449944167) (lf 7449944167))) (node (node (lf 2080497671) (lf 3506559) (lf 2080497671) (lf 2080497671)) (node (lf 130854635749518) (lf 810740302372831260) (lf 130854635749518) (lf 130854635749518)) (node (lf 12322920488879407022094) (lf 137998105378828) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7986896979) (lf 140746616209416) (lf 7986896979) (lf 7986896979))) (node (node (lf 117108525670533) (lf 107213927809068) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 7822284265248361283614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 1130504671606538262) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 114360215797796) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597579) (lf 3178801) (lf 1597579) (lf 1597579)) (node (lf 1269899) (lf 7822122127965194256400) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 9371810779537410097204) (lf 12953575607) (lf 12953575607)) (node (lf 1585337444088873040) (lf 1130533259983028262) (lf 1585337444088873040) (lf 1585337444088873040))) (node (node (lf 10268778629) (lf 3359067) (lf 10268778629) (lf 10268778629)) (node (lf 101716168335497) (lf 7526983234382605828120) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564335753) (lf 738675560167014408) (lf 14564335753) (lf 14564335753)) (node (lf 197919140266084) (lf 1130537660177088582) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 26939175837705) (lf 878307490117713936) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638579221) (lf 7084369465202851627036) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430150867) (lf 1130494775464869902) (lf 14430150867) (lf 14430150867)) (node (lf 16443662517) (lf 114358605185036) (lf 16443662517) (lf 16443662517))) (node (node (lf 47832447049751) (lf 810742501865848876) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 954857690277511212) (lf 12953526455) (lf 12953526455)) (node (lf 14564384981) (lf 11007123492) (lf 14564384981) (lf 14564384981)) (node (lf 17249067233) (lf 16375513136) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 10000343173) (lf 10000343173)) (node (lf 10551960982613777399830) (lf 864783497096069136) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806492703664705601592) (lf 9371864823832450269238) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892581) (lf 129752774836272) (lf 1892581) (lf 1892581))) (node (node (lf 42333143965709) (lf 3309923) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417261) (lf 6715425574329711493144) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 1130533257969762312) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639370194860933164) (lf 1071975468972752984) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 114358941237384) (lf 864774695835664408) (lf 114358941237384) (lf 114358941237384)) (node (lf 134702591025301) (lf 117658213859356) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308436063486623764) (lf 1130538755930636302) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114783987) (lf 130851414065166) (lf 17114783987) (lf 17114783987))) (node (node (lf 118208171532423) (lf 954863182198366262) (lf 118208171532423) (lf 118208171532423)) (node (lf 499763) (lf 954875282463555660) (lf 499763) (lf 499763)) (node (lf 679963) (lf 13959299099) (lf 679963) (lf 679963)) (node (lf 3350935) (lf 135253218738246) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3293509) (lf 2617368583) (lf 2617368583)) (node (lf 1351717) (lf 98965710602256) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 139650862661696) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1130534360702631992) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479126669) (lf 3309941) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739076749) (lf 9371864807339775852568) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 738675560435449868) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958119) (lf 1130537662861443182) (lf 1958119) (lf 1958119))) (node (node (lf 29139004465157) (lf 10469531676) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424767508503) (lf 94568603549726) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254355) (lf 936833944576983060) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577667257) (lf 140747421515796) (lf 16577667257) (lf 16577667257))) (node (node (lf 31337759285257) (lf 13690830915) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564851) (lf 7822230229749414133804) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 16509788278) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3457297) (lf 135255903092846) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 972878684850667668) (lf 6715299469142098378768) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559197) (lf 117659287601196) (lf 12953559197) (lf 12953559197)) (node (lf 17114603743) (lf 1130504672680280102) (lf 17114603743) (lf 17114603743))) (node (node (lf 1188963496839159814) (lf 3359063) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1324114369164140578) (lf 139647641436176) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 15503909063) (lf 129752774959212) (lf 15503909063) (lf 15503909063)) (node (lf 7986864231) (lf 936857584546742342) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731956871) (lf 3244417) (lf 9731956871) (lf 9731956871)) (node (lf 167130062790672) (lf 11275567132) (lf 167130062790672) (lf 167130062790672)) (node (lf 5436448785) (lf 1130534357749841932) (lf 5436448785) (lf 5436448785)) (node (lf 16577880275) (lf 891787499989942280) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822122132367603810436) (lf 107214598897718) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515577) (lf 9371810767442782191646) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 1130512368188047382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138711704186097745982) (lf 11140464678) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1089541) (lf 3391797) (lf 1089541) (lf 1089541)) (node (lf 1279055281468424212) (lf 756691608480759824) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1564855) (lf 9371900851529957670964) (lf 1564855) (lf 1564855)) (node (lf 1153045214564942032) (lf 1107976778201088038) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11342585993) (lf 3490139) (lf 11342585993) (lf 11342585993)) (node (lf 92919873962120) (lf 774711505085366296) (lf 92919873962120) (lf 92919873962120)) (node (lf 118760544960648) (lf 137997836484616) (lf 118760544960648) (lf 118760544960648)) (node (lf 24160051302) (lf 1153059506604736582) (lf 24160051302) (lf 24160051302))) (node (node (lf 10035244958226898321416) (lf 963877532305375248) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93089501971846011145191444) (lf 100066027552796) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134419) (lf 891797947900542990) (lf 14430134419) (lf 14430134419)) (node (lf 16443416757) (lf 130851279847436) (lf 16443416757) (lf 16443416757))) (node (node (lf 100615582834835) (lf 918841537910636588) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288703145) (lf 918833291304992820) (lf 106115288703145) (lf 106115288703145)) (node (lf 1777879) (lf 1269808) (lf 1777879) (lf 1777879)) (node (lf 2105569) (lf 114361557975096) (lf 2105569) (lf 2105569)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 999886538786652302) (lf 1144006673993547792) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115624304824) (lf 123157516910646) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876131) (lf 138005219033136) (lf 1876131) (lf 1876131))) (node (node (lf 80999653353768227677749252) (lf 3260777) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 9371756720948718764056) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124497688531386436) (lf 1130537656016338952) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 130307900154029) (lf 1153059507812696152) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 963853888912908312) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 774711505488019486) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 10403086356) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783959) (lf 7969930266636251168782) (lf 17114783959) (lf 17114783959))) (node (node (lf 7895918115861830975622) (lf 13087719478) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 1008922876038611028) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 14496784472) (lf 1810635) (lf 1810635)) (node (lf 3547567) (lf 129756331606096) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3260743) (lf 4765048839) (lf 4765048839)) (node (lf 95119098552453) (lf 7822239221555506102288) (lf 95119098552453) (lf 95119098552453)) (node (lf 46734412128261) (lf 9371909871923351961676) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 891820488761327684) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835717) (lf 3252619) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763674252) (lf 123155503644696) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449747531) (lf 137998104920076) (lf 7449747531) (lf 7449747531)) (node (lf 17248936173) (lf 1153059509691744372) (lf 17248936173) (lf 17248936173))) (node (node (lf 99516071190675) (lf 878301993499017246) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855638) (lf 7527082316872943042590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 85222084116500) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248755897) (lf 108861718052886) (lf 17248755897) (lf 17248755897))) (node (node (lf 10330428896601853558792) (lf 14227767363) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466539) (lf 7084369473998944649260) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 17181925504) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 972878680487821360) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 1335429) (lf 1335429)) (node (lf 1269787) (lf 9371630615761105649680) (lf 1269787) (lf 1269787)) (node (lf 864795044384964764) (lf 7084369478396991160372) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17114587295) (lf 1130512369261789222) (lf 17114587295) (lf 17114587295))) (node (node (lf 9731907719) (lf 3490135) (lf 9731907719) (lf 9731907719)) (node (lf 11342766215) (lf 6715317487938654404632) (lf 11342766215) (lf 11342766215)) (node (lf 14564253893) (lf 1130480481410842632) (lf 14564253893) (lf 14564253893)) (node (lf 6912794663) (lf 108862053875782) (lf 6912794663) (lf 6912794663))) (node (node (lf 711647915559436422) (lf 878287698908119056) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12148170899) (lf 7084324429206577840156) (lf 12148170899) (lf 12148170899)) (node (lf 14027432081) (lf 1130538755796418572) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 78074720927756) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957885309060) (lf 117659019165731) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953542169) (lf 116558836432926) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061472918) (lf 85222218334230) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099733975230) (lf 12348489776) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630585349) (lf 3408183) (lf 4630585349) (lf 4630585349)) (node (lf 990878240020267148) (lf 7084261372214724771856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2089151) (lf 139650057355316) (lf 2089151) (lf 2089151)) (node (lf 942181) (lf 138001863180336) (lf 942181) (lf 942181))) (node (node (lf 2885787659) (lf 3408225) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 1008898685709058072) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 1130511267736879112) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 1071971070926241872) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724190736521) (lf 1144003925214478352) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740181) (lf 105563585773596) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135158341) (lf 972862741193359374) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826975260759) (lf 972854491231944716) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118208171548823) (lf 864790088998453300) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622761) (lf 1144013272673927220) (lf 12416622761) (lf 12416622761)) (node (lf 15101272277) (lf 13153894427) (lf 15101272277) (lf 15101272277)) (node (lf 3162371) (lf 108864805060676) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 13221798021) (lf 13221798021)) (node (lf 303139) (lf 7527046280379342618640) (lf 303139) (lf 303139)) (node (lf 140750441922744) (lf 112163071557696) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925315) (lf 891813891691561016) (lf 1925315) (lf 1925315))) (node (node (lf 112709673787531) (lf 3195245) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926672416781) (lf 7896026202248525037592) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323589) (lf 698136016963354636) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 138004682096744) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161436819) (lf 13087473688) (lf 14161436819) (lf 14161436819)) (node (lf 9002839869819446395028) (lf 11275583518) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406084) (lf 1130494775867523092) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577650871) (lf 9932505108) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 954868679756505152) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417819) (lf 14362673238) (lf 417819) (lf 417819)) (node (lf 1827019) (lf 2056296) (lf 1827019) (lf 1827019)) (node (lf 3293449) (lf 14496366680) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 13355786375) (lf 13355786375)) (node (lf 125905424130181) (lf 7527136352371890192400) (lf 125905424130181) (lf 125905424130181)) (node (lf 11953940565910645915652) (lf 123159530176596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443613413) (lf 1130522266879852612) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040419495) (lf 6715326497336932417564) (lf 16040419495) (lf 16040419495)) (node (lf 7449698375) (lf 1130511268005314572) (lf 7449698375) (lf 7449698375)) (node (lf 140753462198480) (lf 7969633025762309292040) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 117110136283283) (lf 954849988058832926) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957927) (lf 9371756724247253647390) (lf 101717107957927) (lf 101717107957927)) (node (lf 65427317907527) (lf 1130534358286712852) (lf 65427317907527) (lf 65427317907527)) (node (lf 135256306548920) (lf 130851950936086) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 10330573028832560971784) (lf 15033172003) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056363) (lf 9371765739143089799212) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 882795697320525860) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 9445669822222513602628) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 1335431) (lf 1335431)) (node (lf 221195) (lf 6641530507245635469328) (lf 221195) (lf 221195)) (node (lf 8523358271) (lf 9371765743541136310324) (lf 8523358271) (lf 8523358271)) (node (lf 12987084341976450662480) (lf 1130522264866586662) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 84122371432581) (lf 3227993) (lf 84122371432581) (lf 84122371432581)) (node (lf 15503515783) (lf 85772107743256) (lf 15503515783) (lf 15503515783)) (node (lf 14564253833) (lf 1130484879457419272) (lf 14564253833) (lf 14564253833)) (node (lf 16577781959) (lf 1130533262130511942) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898509) (lf 878296495001272336) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308920467) (lf 6715425576528734748700) (lf 16308920467) (lf 16308920467)) (node (lf 1712273) (lf 10403037198) (lf 1712273) (lf 1712273)) (node (lf 1675403390463148084) (lf 91268860657676) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 30238650343447) (lf 1376419) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107974297) (lf 9371954882630858309662) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106603545) (lf 1130534358420930582) (lf 48934106603545) (lf 48934106603545)) (node (lf 70927023611969) (lf 14496235568) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 2483200005) (lf 2483200005)) (node (lf 1302559) (lf 9371657637358869921808) (lf 1302559) (lf 1302559)) (node (lf 35738222010417) (lf 105565330604086) (lf 35738222010417) (lf 35738222010417)) (node (lf 942187) (lf 138002668585008) (lf 942187) (lf 942187))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 7527046284777389129752) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 972852294557827080) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1153035864219058256) (lf 1941613) (lf 1941613))) (node (node (lf 79724123619464) (lf 107213659242520) (lf 79724123619464) (lf 79724123619464)) (node (lf 103916265447589) (lf 8265060165114212745244) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610133) (lf 1130533258372415502) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826975031351) (lf 101164599672846) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985488019) (lf 12080144436) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526425) (lf 1144014372185554998) (lf 12953526425) (lf 12953526425)) (node (lf 1843417) (lf 13288128539) (lf 1843417) (lf 1843417)) (node (lf 3285391) (lf 140750642741316) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3178821) (lf 1543577607) (lf 1543577607)) (node (lf 1351843) (lf 6715425569931664982032) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 117660629778496) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1130522266074546232) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321394720901) (lf 3285391) (lf 86321394720901) (lf 86321394720901)) (node (lf 95119232770189) (lf 105563317338136) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629901) (lf 698140415009931276) (lf 130306960629901) (lf 130306960629901)) (node (lf 1648386740300103782) (lf 140754333728872) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 29139004465171) (lf 810737553593761820) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772796951) (lf 7084324430306089467934) (lf 31339772796951) (lf 31339772796951)) (node (lf 9003002017000365523092) (lf 882790749048438804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896665) (lf 118757188632596) (lf 16577896665) (lf 16577896665))) (node (node (lf 48929945346069) (lf 12886237248) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548467) (lf 17047027838) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 16846274670) (lf 2056403) (lf 2056403)) (node (lf 3244301) (lf 140751984918616) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 11208417415) (lf 11208417415)) (node (lf 125906229436549) (lf 7822338300747308433424) (lf 125906229436549) (lf 125906229436549)) (node (lf 15369674949) (lf 139653010145376) (lf 15369674949) (lf 15369674949)) (node (lf 16443547813) (lf 1130533261996294212) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 104465014505614) (lf 7895918118056491204636) (lf 104465014505614) (lf 104465014505614)) (node (lf 7449665551) (lf 1130517865075179532) (lf 7449665551) (lf 7449665551)) (node (lf 17181802704) (lf 101164197019656) (lf 17181802704) (lf 17181802704))) (node (node (lf 99516071190661) (lf 10603749406) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968418967) (lf 8264961087021922041886) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151126) (lf 10067337238) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1040507) (lf 9445561710542689075222) (lf 1040507) (lf 1040507))) (node (node (lf 101715094462601) (lf 17046683683) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575925) (lf 105564659515436) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 90170356203556) (lf 6510338079) (lf 6510338079)) (node (lf 3522845) (lf 9445705852119044259910) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p40184 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44d61b5913491a7213c46986a8a2831a4c2bc848c8faf447403188d1011a0e2e45987d687130e241f3838aa27f011409b9104a187095c861513584b244d289ec25906ca0a4c86886aea277005400881cca27300440e7513784b20a4486d808ca26b1a340358292a2671d3c3a881d086b709cc0c5835786b60f7c1ab5071810641c2898c1b70c2a164a897c17d0be2156a896cc2522570ffc2008bea83ab2f6c3cf8bde83a3075400e81d08aa71d442a951299fd63e341968f66a24f097c0278280a24b10742ff8fa4a247053c0c651218a3a16fc889511f8046036c81a482591c2209288ec68b0d59446e3408288a23302e40795117885e0e0a88ac14f039d444e3d78630a22321dc47d887ca21f213c469426984ae00ec16c8268a21b053c0c947ed8d5a095c16c803b0fd9442e1de91098f62115a883c18906a9441605c80f6a1fb05d487e510388524232319c3bd08ad18c631985cb0c61440630a858ea1ff0dbc481883991ea20e287ec5f1089908ee110823aa1f70ef422750f9817203d287bc227044203d287ac5290e2943ce471886ca1e3232c471c8f911c543be05c8116a1db0cdc0c650eb84c60af401650e986ca0a4a873c429089d439600f865ea1c71174037848c91cb237c47250e1862a0fea86fc2610d3a197a86ec29321b740bc3e850d98116203e40790d791f21f4a477c8cd105723bc41550d58d56434e14890d1a05e2322413c8f7104d433e00e8023022d433615d82fe911b23d4446470f8cbe1e0c38785e6a197100c223447588b611d2864c8f710d5431e12b82688e171e0c38550c588b6199c23a470b8e16179a861c3290cd200fc13550c18cce1ab2420c399103223dc4204f179e2e04ac08e8f429e2f3c5c0928f26a17f053c0c750bd896a134285dc1b70c2a095207ec61708721e6207cc0f9002603f2818c43120613e967d28622a17317bc23c84e2a16f1e0430987590f2d42d610d8421033e091a83dc5150dfd416e3128fa588923e8e45e88bf10b1094611182509f3710b43cc47bd8afe094e3e48804832f174c2e582528323064400a819688b3097c024867f068a0aa4143445788b20f7422b47bb801e1ef43dd40878102021a7ccc7810e8e1e5c2ea87149ed718943c787f591fa22d2249c8f50fe9021e232858d0d3e124a006c4370f350026031812700123e6a005c66904d10026093805f1ed60024093806100ba3cf47c782fd1f49002609381291f3a1194093808700c2016c7c782610d46126c2498fa11f3e158c24a86871f32002c83d800d00123e0c266853b1eae3e8c7d380530cf60d3c82d82868aa710cc3ca454b8a96154c2f344738d0e1aba006c00d000211ca859c31d07f542c63978776a15f0c541c248a191ee23223dfc7bf11421692856c14f03a51e6e3c0879a908b237c422505b8d461194093805d00b63cf417e84931f4a3e8424d858d1f52416c266800b1f463e0c15186f50ef142ae231825f00ae00b2854c5330b49429e85286ac91cf0aec17448dd91ee23723e1c7c311cd35066a18d410bcd429685188ca82d722cc43340098a7a0024000816aa14723e4407489d829e205e029834f0325002e34386670016000483d86ad01921fb646982690f8f1f1c40b40bf844e02fa239c6670d5a415c23b416b8b4a11cc44e88f9018e1fb40b550a191be228284fc69b0d460c02849d0551a511f3e40586250f9e2302400d0931001427636d8304a137140c84cc7cb100d416e344905aa12f1a841505095829e073280ac5ed202921ee43d909391fe22d2848c18702ea00b2847c171030200b2846c2bb060908e62f88238a11717bc2ac508982f200b2843c79d0c4942162328492a10711943518492a0d308848345081881e1152835c6d520d541fe293855ea0fb218c3efc8ef0fbd41ee343905aa0f3170c80650678442419a83bc8ff10f5236647788d8a0eb1b5460948338f9e20ca487c8ef121d41ce47c8860a0e31a8c150506f801a000433686c908ea23644778862a0db22d4447c8ff111d41ae28a84e490ff1f3445b47cb8f9621fa44bc8bf112d1f263e48892a0d317cc833c40f0475419643388b31029418e206903288e70034000847320c3169443088f91139405e2f99016a0bf20c447a87faa0bb0ef43bc47958f021e5282dc00d0002199c23a90598d5a415e43088f9119541561118227022d414e15d8300a0a3030435f9032a09f1034227504d8776113a825c3b120394126076823aa08f098c13283faa0670aec1774821883640ca3fcc7cb0fce04ca3f4c8530f9b23ec3fc47b990b204cc3e687e885731ee441082b8a08b09b420882e8a087045412950418666214c417c8fb105d40fe291857ea07b0c5481dc2bb08220fea81cc413206f05ec2265035847608dc2098192a0670c4c1b75031844606d4128502f91ee2062222c909088a216e3e7885a91871ee44618644a05b053c016502b8446094a814c5270ab5409e428902591fe2002811c907101322fc40448fd91fe23f2810c44f07be0e1280fc3af203b102c227501b88220baa80cc8fd11fe214280bc22101e2405620a823a8fc70864062823102661fe447d87e2a02717ec3124239844205f411c444d844208e2225c44d078a112a808c219080608ba807c21b0bfe1074123500d81620852805c4b709c140261ca841b0895401e35e83f50bcd) (ReplayFast.packedGroup 6 0xa1a902c6810509480e455856d0f7f1efc437520180e607fc05951ff8cd2429a8fed0a304d547ee2a88192a3f305ec8fbc4130be611328fac0430cd21aac4659073214611d486384bf058e44fa8d2c6690d5913ae021847704d614cc8d244e589ca173c27551f38d2e01bc8f8d02f052147be36a86faa3db10c41c351d1919641cc28790c4a31f199c8e848ab80da463a432c7030b2e1d0c4558864a3d70e9422751e9884e11428f3c62323cb220c45b51e3862a0d428f0c2c30cbd477e2aa8486a3bb10ac22a51db8e5e155a83ec66d016a00f416b80d120fa11d28ecc5570325475e26390c4a3ab1f3480851d387c208ea8e8d0592179473e2148452a39b1a6c84251cb8d1a4304464902f21a9472683991c791961aba8e2c4392387185c81551c191a21aba8dfd073119643028dec17702b142f601e90bca37719c423b51b98cce23da8dbc7630dfd46d6207844ca33f10ac1265147a28e1aba7c2d19f1f0946ce18b8158a3630c6c0ac46b18ab2177427146af8d6218d435751af8c22093a8cfcf890ada3da28cec61704a9450625c80be9bf737e46fd85e6a26f0fbc1c650eda182199c02088cb20e611da86ac0672315434e16583270f6d42f626490c4a0931dec3848778a0871994358503581a600b2803c61120551ece3d9845691ff199c88e48fb80c244da47cc22120691f8e20487e291ef1a3486a48f58d1a434a478c68d0d5d2386346919e91bf088c8ce484180c22102463c785200d0dde03f8376917f01748c548bd80c20a421b5c06f06d522ce22e914091630544876400b84ae002a457c50d217908be10c822e8493086c12448ad8be64122135c25704d508c610c823084570864115422d843208b2238c45b08e120861c88820848f086c123424584360912146c2590519123622e848c851f0964147485d886a410a3c8c77f0f211e363bf878c8f171dfc3c5478f8efe1e3a41fc85d107d202e42e880a8fff21743ff47eb90ba1faa442c8bf1109213e45f88bc8f8b213c3e247d9909e1f623e0c8b30f81228e45988a290e322cc438487991c221e23f3c8e10fcd20c647a8830910723ec44147b791f61eda43bc8fb10ed221e47f8886906b23fc41a48ab91be23c2426c8f910991f7647c87dc909723dc425400f91ee003a322c8c70c89172645885c8915322ac2e448a7915a1722443c8a70b91221645785c8910722a42e44525910e1492426c8850a49212e441852487b721341ed484990960f6a3dbc84907b5003e3db800e8f831f0400747c58f8a003a8b7c22122dd45660379158a237097c88d50f58f0643d2134c66f04d142ee11190baa09f10a48274f9b8f023e6a80ac2212029056611281588e2b1e0c38a47938f021e4a3cbc7810f2d1e663c08798897b119c25e4235844208d211bc221046d08f6110823c8513097c144428784be0a1a141c25f05050a1612f8284890f118c24346bd8f0a1af2190c26506410a0612f8280849f088c127425584460952126c2230499425e03f9096a16f10cc85b40fd8f0203f28d6c3ef07d20e128d5c1ad005946a6384875a85271a3412c881f05250bce19e83fa85db0bb41f082f2a34f1d5c3bb503d80ee421217bc5c907b60bdc45748a1808206a240cc68b1032228488e42fb885e40f217bc8bf10990a86153807504c21a7417b82fb05410dde0a78376a34b0c8c0c9486b80ea0a9c8b0481984b2117440c886b052612341ae856303a50dde1c081d285430a841bb83faa1a709648698472a1ab096486a51a38cca1a9a006c6130019468602090c120ae06a27b5c5fd1ed5224e2e488930afd467e40f8090a12f09841c09096a33b10d4126511f8be6447a8b0c26122c1466e45b888b91f6222a0d4c45b0cce06a28ccc7e90885463e22e918ea27b1a3489e50838102420a8cbc083210511de22d8476a32b096414951938236022a8c6c2612319464601981e90119463e2b6848ca0e309841be90709127224c47a88aaa31b0dec838518b8d1a0a428c4c0bb0bcd461e03e9084a30b199c8c1c6870d554606093808aa2ff199488e51618d42458235cc6b90bcd45f682b911c91a7234c3ec510fa21e1f628bdc5ef0ab5235e47c88d690830d944208090a2f30b5c33684cd0d91209e413830a908f23fc42383daa2ef10b43d68454a2eb07a429f85a485230964148517384c241c22b0c757071115762ae85cd0ac14536037914ca2e31d5c2ca516f8be208da8b6c3ef05fd209e413881891e7217c3f7c8f70fdd0d0643888f30e850cde1a0833707f545368aa914d0123096404846c98d661b228b5c34703210de61bc83fa86d711741b5914122b245368a6887090c323e44308596a2d31d1c32f516780c64552462c8f9118a1912479c8b311e5459613082a090cf1c6c3e1c7c310cd23a647b88e8a2c71e2436f50e9804603ea048c69521d1023e0478001012145861be82a0a2bf116c01b8476a15b07ec856515d8f9a200a86bc2c307f51d1686b88608e8308cc0ca463b8e8a18ec3a0515b806e165a8acc2590d2e0a4a86ec25903c20d8c86e808ea2af013485f515588ba1a4c2b5848ca2a7232435551518872453e30b8250903f234c40f514d916620728a5c5d709c1452633186aca28f4324464459788b619c429d84768b2b16542ea8596a28b16ac8a1c5270b2506a629e8476800b017c0d480050119)) (q (ReplayFast.packedGroup 6 0x4e9e031868b274b199c92353a388c639f401e822105a626bc4ae80c71da2247c2328e9d0016261c40a80af071633149d0c06301154e7e2e985e508c613a4232939d05aa19bc4d793a119ea33e4021939f1a094e86231803b099a39e416a846508c639bc337939f8d16482a9cec64d08ca118c110939d05ae26bc4ae84cd0996031c739851f123d4e76112822119ea33e4673866d050a0a8c1528cf1192a341401b80630d161aac46588d120e60e2c23b808d0a6607640f3818f19b54e6e1fa83eb06014e6603788f6a72f0b546735393844e08948558cf50d0e09849c9802d08ca193467c828509fe0a943558cd7192a234401b80630716022c9cac11920a94e4e1138225215633d4017804900a6325466d90ed0d5615044688d11071619fc94881e719e20a8c1415291844e088c04792910232045c66b53918a3e41529c7c1a104891efe2b587bf22a90a0e1a28282a71b0a5c14c9084a71703341185389852a0ea41595387855e097c01682770cbd4e161e0821100a60ad29c1c6cb0da2197a952c50d019a08c49529300a70319e433b8556a6ff18543ab81c90b254df63a9848f0dce4dee14c86a4a6f3106c1b6844726ef20e442a46bb8f0a1aec2f3537584c6098417f40bd8be202f405c85e707ca08ea908c18b242111f628a847d09654dce0e081c700594dc62fe877f0432220a9b7c5270b4e15629b6c34f26814dae1608304a6d310c430a81c904a131862fc85fd18c14d9e21881b504994d9630a81b7049d225628187cb11294d8e30a81b704a14d8621881c504994d7e9a6887f0c454d7628885fb26b74d349acc87f0c494d5e08185110492200431347eb8c4e04cc3f588c0a6ab123c254535381da08f29a8c5dd0bae164a1e4c24905bb200431142db85ba0f2416d534f8b564cca9a6c409018a08c29a5c5fd0bfe2e3a9a4c29506054d1e06080ff02894d16291859f0a8d4b8e1f083dd052e4b8a9a1c0ab02914d0633f8288a67f1d3c3bc533d886e0c1e3a786130f2d0c0e18383e906054cee0be916ea637104c98d53398a46221a99bc29507111eae3d593358dd24caa98fc759263d4cce0be8558a6630a54997d1ad06014cb60dd8212a65710dc3cc53298bda40e2993c9030f194c960738236a6471ebc316532182da14bc0ac43bb87764422826c42920990ec61d88452a63f06f41c3531d884a182c3c7531b82f608d298cc67b0509412e214904aa62f0b24197509586f601fc84a509d81fe427298ac3b308a54c4e1e3836ca62319ec141530f8ea21e5a986c40f25754c2e14a8300a0d3039c83443d588461e32198c3d505920cc2984c67f0eed422605583c1042604fc10a814f00f2042c84453078f4a4c163748552a60702ac1e082b4a60312d426952ff833215fa97ec29b222d4bee36986cd0cbd4be620f878ca3d7109c8f552f78f624ac206ac0e101aa00b297ac31506a94bce2eb84e6a5e312d426752ef8306156a976c5ed202a113402680d902da00b2975c83910094ba63748437060201ec18252e791fa1e3a972c52b02b14b8e08782fea5c30efc22752df81ca08d417782e902f24b6a96ec2e925b719ec14352d982f60d5296bc26d06a54b5620692aea5a7149c2c852d18f624b1a3d9c3bf0f654b3e25a8504a59b060c1aa52cb80f600b2964c09905694b1e1df8456a58b1ec422a52c38daa03a417752c1a132141295fc427074e113a95ec61120614aee21383a708a54ae6212878d2046092295bc161045d4ad61f782eaa567062422652b18766115a442c885120d4abe2148454a55b10a418252ab8e7e1e322f4c5b70bd218b2954c11106094a9e1458300a54b21e43fe52a3897a179a950c0e504754076213839b20394a7e1d384568503014c140529d83321cd41c3529b852a0bfa94cc5ed04754a5e3f38806a52b19d4914529380920a12948c05d02420222913c1e7244e203c04751fb829e07f402691faa05b01e4816528f825a023a946c697052103c614480f103214a2e01a812721b2497a004c08d0012023a944c68d23494a1e045838b11a24472942c03323221d140d451bb8a8246ea941c0370fad4a0646886aaa4ff1a34356527d8d1a430293dc40f089d49e602e92778fa240bc8c5527580664852939c04f050949c62c3908489d719d4275526f8c2a40aa936c14701f11c363868320a4d721141cc4741809a1d02934c68100ae4822933c07f06f64592932c0530cfe0d3c1435263912215ea2c5c58b210949860189258a4bf19a4914525d8d02015c243525ba382023a92cd1c10115495e345803524ab19a49235253806e02328e0c38b238149463348687214e48a2927c669230549364699193806201748c9524b829e0d0c0c9524985464632923c8d3011549161c588d108e5490e0f6808ea483199c23b84750a4648fe2698879114d48f6169830aa47719cc91452398d220a4291bc343050d48d633a8474a46712dc35e5231862a0e1a917c53d241948b604590db052148ae82c8474a45300ec16990c6a44f0104194826aa44b223445452238cfe0a1a910d0a50d5d47f68fe88caa43f0c54217838691df0c2c47786aea43b172c2c9521b882240ca90cc0e909c9485e0d88158a42b14f423b5213808619a482c8476a4231cbc2ae520f8d1a47d2906c675218e419423b520ba14e002a904d165050e0bec14252078d02) (q (ReplayFast.packedGroup 6 0x199c11282210d5a46844658c9d20e6428c23b8597252a14cc6668ca7068e014c0ca4cb98cce08941108cb90d5a468446588d120e6428c1c58d9d192a327401e929508ee165c6538533199a014c1a781949973471c346868b044a089c83990a311421abc468838b1b3a325465c8ca9193a4a541308ca700a63b46232802c9b3b00dc0f68009252135be35b90de980708941118587039d26be33386691c6a015c6f9482d8d121ab23f6c27905d11f7e0f6808c8fab38e42788e3c84d33b4413440b5816a36ba16cc12b0992295a05ac0b51bb1095e02f81db011102d616c83e307ea0bbc2f285d30bc202d412b82d70faa1f7c025804709d21564051882d1b3a1fb473993a30256295a3f6c49d1cf21fb4737482d85ae13346018a57105a04740958d1b1cfa359a416c53d1b9d1fb6337868b0fd91f7e05a8ca28fab0f8c1fa82ef05b202d46518257009636e42e985e5009613a416b84cd094e2e94265c0a114ae04ac6e44257805e32540258049008e33d44d78ce719b63414005881502d6475c0d48cfd094e340205acce30faa0b6401783e307ea0bbc09384cb20de018c05a815d1a760bf471086971d3905760318663250d02d6031845d024e0b5c01780b522f220b473c805700aa37fc6b7825704d220344088815001e1f7c1c580cf02ba0222416c127105945e6331868b249941be017906f024e0b5c74b917910520c2a8bcc6630bca08942ed85d30bc2089c83990a304d237ec8558e6f20fb133423a506f824e17942e9849509d241bc9c882d71a5a133428f8a56a0df049c4168e791c8f47048c944cb824e0b5c16c8e4709964e8c75980571f0e497c408901f90560c2a723c5e50ba6139c09382d7010a0f8c1fa82ef1c8d3b4640a838b0011391e0a48a569a1311d43a2808a905b133483e47d587ea0fac18282d907c60bbc11382230faa3424017882d1c8e3254025804919ea26bc673866d0616431c732d0a31051391e16b830b1052235c851917904d236766ce80570096329a6ceccb5009237da416c5e50ba6343466482d7009613a474084cd174a028452b47d587ea0fac18082d9005e1f544d7882d0cde431c408882b06160fd41f5939506091f561fa83eb06020c1416c83e305de089c11187d51a13046408b47d580a600bc68487d51b3938061bd913a8fab089c11290ab01161f54415830b05ae33d433693931a09367668682d711de3b52684c227044a42ac684808f0fa61f54839882b00c60c2c16b8cf519b633e4336927508ea340424d93a29a13017c0318227044a42ac11181d91a1236740e781cd1c020dec6b181e71cad380602f8d9d249238042c381e703da35aa6cec6b319be36746c44e018d6633c47298d9d85ae13348374d0980be018c6ba8ea11b3a079c9248e64905b00bc4d78ce71c0a049c1858829105a235c1c591791bee01546a9800919db089411181d903ce076c6fa8d83198b0dec0e64cad8bfe0f22647d10f011526b608e830a92c345e446d816b08e90b666ec83e307ea0bbc2e985e5044e08944d690ab09d2097c016896104ce0b641f5939d060126b616c83e307ea0bbc11283eb044e26b44d7830104c226d401649af935e4e5c68449af85a60b5c70049ad85b20f8c1fa82ef0bca08941f585d3044e391c67689ad09d2118c016888184c20c0216cc3e307ea0bbc2f282250ba6089c4408e4719da25846f982d9135a13a4231802d04c2382c4c28ed104d238e48f9880c935b37cc16c8225044e26b426584cd1c7a38d4231802d04c24a024b0cced1c8e0f8c1fa82ef0bca089411085d3044e097c855896d005a13a471a8465099a19b401e8e39135e2584062892908ea02bc4348cad0fb24e824b6c225044e25b2440cc8f07c60fd41778cc5044a089c44082d505ae339c12f90ab005a11943268cf9050a407c67e84f319ae41549c3c0af0959407e16b846519f2089c11282d519ce42ac67a8ce9273e01bc34b8e7d192a00dc74ed055023248b24d5d0db011525b6142825f0c9a00b2440c3e307ea0bbc6628c8f270e174c2f284e9273e26b49d1850b01fe1b6c11283eb044e088c4ae8e9d04be00b4326896d130e0a2430484b5203e14144d58881083a202c1244e9d844a089c74e802d055e261a9d4c41d088d26b61128227135a26bc01653a3a746132c2638cf4a74733f42668e7292bb39f44ae539f87ea0fac17f495d844a088411393a3005a26bc4ae8987015e4e7c48f53a38442256c4d693a313094e1e1f183f505de33142f282250442174c1138463215600b44ad928109ce26b44c29387274702bc48e939f8a1e031c67e5387930a196432a865d044a089c9c3528189463a7615789849cfb04ec82a4c8f87c60fd41778cc5044a089c6848c8f005a097c70082d3130a3a7473e825f1a120f8c1fa82ef0bca174c94089ad09ce128c15752818442256c32c86550cba089411380c7123a02bc9c34ed189320aba74ec3e307ea0bbc12f8e011a120b4c4c2822112b617942e9846b09d226b4063891d1c4b02bc1574c8f87c60fd41778cc51a121b6c7688e2508ca3a74037869708c639f401e8c8f07ea085c1f58667250205ac438847708ea42f424684c50a461804441887d0a0a03fc17f52818d2e4a02662c5e5044a174c1138261005a118c232864d09d24e7c6848e7d1d3a00f49d18e01050a0a946628ed1024e) (ReplayFast.packedGroup 6 0xf8c11083f1008e02846b3835109960ca458980c714a135ae2648cf5807a0b4c33a8ce7a18e419423a4cdba3fe497a4b6ccdb12ba0b6436d805904c245e4145896d1cde13cc6fa496d844e08944ae826112da00b46d782d905fa338c09585e50ba601648bc84e309920514494496d9b5e25742f285d300b209848bc84e319c604ac1fa83e312d9336e6d7895d0bca174c02c826122f2138c671812b07ea08941f1822708ca00b44b6c04905d208848c642d980b225741309179044a088416c82a7054a25b46738d051a1a33d467880430cd246144659073214611dc13590c30a660c8c66d8047032925b66d7805912ba09848bc82d9054a25b46ce8d6b22d648826b5c5e51b5e01644ae85d304c245e427182d907c60fd415282e912da367405a8d6b1bfd36761308225044e1194054802c92db33f47398eb71d663e1c94a86870cce429a16ccdc900b225741308225044e0b64024802d08ca377216ccdaf00b225744b685e50ba609848bc84e3016a0fd41f182e91bfe011c73a8ed102560b6473c8df71b3a399492f4ed1a48a33d273ac5e50ba6138c6b5ce751ad60b6605182d89ad735ac7374dff844a089c016864d0cae1b624b6c2c712da37fc837496d809225b26ffc26122f23b441128227247a4884232802d008e49141698dff1c0a4936343918ea48b34146868cdb0d0e43b429e849f1a0148f62448e7522d70b4c2788e04a0df33f41698f869da341bc67a4ebf875a06f43ab83869bbb37246e084f11bb9261e8b58ce292bb257402c8987093237024c3cdaf00b2372476883e307ea0ba44ae85e50ba6138c75f898719c548862f285db0ba6178467c82d31bf5464e6f890d51bfd45e6112822708c6012c01650db89e6347a4aec95d07c60fd476882e91b9201646d785e50ba6436c8bc84e3130f04ac1108987231b02a40518a1b149203345204987825608941138986a2f304ac11282270096261e0168da705a6261c057891ca2d70b4c6d350db99d2339c6828ec78d2e01bc763928892bb118c4ae8cf519d201bc34b8d0521823b1e8f888c892bb4e7c1f183f51da20ba42f285d308c6138c00c8dc900b236bc1138223022e2574763906f85a637da763c4c91d8d3ba6345918e9da337241138225215617942e984e300b236bc6718227044a097c024802d215636e409584c912523b1e05789929d7f11946e04987844a089c4c2898700590c3e377830b061e3afc16382d308823e1c72d8049055225b273accf909e234326face811a5a0bf47084d6b89e23a026adcd6b03da356a6d0c08b21b648e26ced23d1bed016602c8dd4998b0e841aa4cb980a64db2653c5631931325676391851ce9323e02e849b1a6d01666d78ca300b202d46478ca7197200c464a8cc51b3a1a2c0318cb51f0e13c42798e051a463a7417e8df09b3b17942ed85d30bc237ec945925100c201747508cd19c2a0bf46974cc99cde32d46fb4cc5844a089c85584ac992b328c05a8daf00b2323c65c8225044e32546628dfd215612ca662d28b24a2018402e8ec71c3a0bf469b4c95816a36bc02c8ca3191e32e46538ccd1b4e323c05a8daf1946016465c8cc5194e33342328225044e097c855802d00a632547408d5f08e600c446588d120e60e2c004825703b2300c6644c9588ca00c464a88cb11a241cc1c58cd1217a002412b81d91806364264ad18521821a143448c951dd1331665391c119893346112822704be42ac01680531ace42f46af4cc9844a089c6c18d91215642f46c44cc5806200248c9808b03b2018402f8c031b0a0bf468e4cb9994e340465c8cc519ce00d48e092910116076402f8cc8998b32e42328225044e097c33d90ab005a33d4017805319b63314948825703b233266018cde998b1f4c1c5907311a246ec8c290c11a223434344868d0d6e3454674870921bd32e6112822719f232e43458063215633d401b93a4994f04b40938cfc991f328c6d78ca7191e049c6714c8f816a1bc46d785e50bb6174c2f08c8f197233146fd92511d4133160188063196a022c9228e049973339c67c8cb580c6495a647c0b50de2089411390ab196a33d46868cf9006e46140318c8e996b089c11290ab19723a04750868b196932e6113822521561a1c6dc8cb580624304468838b1953022c0318dc0994f016424d8dce992b161484240599b5e089411380591972325465a90ab1952329a65ccdaf197233d435781270062232c46890a30716497c004808b1bee07b40f1806300c2394c6c48e6f2492384265ccdaf044a088411390ab1972339c33480350d5e232c46890a3071609ac948832303b2078c0f48cdf19b601548914cb99952049c11382252156470401882250446002404581d903da078c0308df51b0633146f84cb1a14a20b2654d22124bd016602c8dae9933018c2464059a382326465c91c9006e199c23588a108ee165c2998db31992049c004808b03b2016403082211c5645ac6aa40599992049c04580630012078c0ec8225044e098465482a31962358c02c8ed0996308841118cb09993088466d8d11068e06440ec81fb011a017c66f4ca98442088c0938009011607640f18063195232c684a8191068e3682654cd63231a352a64ec2250442014c0c74c99997232546588c9d0d0e1a243468cc919a232a48b082fd05463264653811d199b0b4c4774c9d807a)))) (q (q (ReplayFast.packedGroup 6 0x176c2e985e1044e19e426e848701f612c42a682c705ce002c6fd8e0700c61a2c332924681c337640088051009a013c07089af097e038c6459073218a39bc6888df7196b04b465a40e1809e013400882c701c2322c851800b1b4d322e645822504461f4c436808b011a04840ec8dc10d1612342b19055039e346c0ed8d1c9917018c030805d19a126be027804d00a2088411180f9023226bc3e9808b011e018c030805f03b239bc6b18df91c2a363433392271c02395a4d7ccc920e6199c9d38d631bf2489c8dd88a11cae3a943b68e92842f376411082271c72018c10b880d01161f4c1c59073214623444c38c8101f626bc88e4c81897e13748628e34930f376416382e7001637ca406c221044e33a210bc0631bb208841138119042e00bc01b80f509ba38d210bc1191bb20884113821701ea03cc25f84dd058e0b9c71a90c51be621a43e3c7c70015085e08c868b1916030410b822100a2013c4d78e351be6261c07c82c70016203440a90c902d6123423a84b50c02143c920498780a238d43458dd909b638f48e890c08fab0dac6ec8cfd0232261c71c8e4b00c61f540178c808fab392c64e87d499031a2c64580c11bb2085c1108051009e38d46f984f11c7a136c07c82c70016203440a90c902d6123427e84f72481261e08c8dd90bca176c2e985e1024204b44c38c811a823adc64e801120a932063458dd90442320468890f701f200bc028804f058e37dc334920a99031a2c03180c1042e088c01b91850cce232c4649073219211d424684bf09fa13dc87b9241002243bc64049879bb208847508e8f09b632744c380f9005e013c73782c71bf24614852800a99fb0dac112822104464e6c1308d0d19fa3a843438d97230a199c46588d120e60e2c23b808b011e14cc02d805f03b236340e6837b1cae079c8ab8d629b2f376411282271cde118c028802d19be016c92a4cfd9bb20884113806301161f4c1c590a311a2365c6d088ff1d0233f426e800b058e03ea6d0c68b00a243047404d979bb213fc2789185196a34ec028804f199134ee6888221044e33e407a80fb027234561738f869a23136c26e8e729a1b09846ec82250442089c0178037006a33f466f84ff19f201ec016846319920b9c07d84db09e239ca66fc5e50442176c2e985e1044e37ec66f8e6e99fb08841138e8119be381267cc221044e34b466f8d2299d300bc6744cf182724152674c037006a38d46f98cdf89ba0b9c07d4cd789ba12b21b5c059016a016c6d98cd700f601e41b58cfd19be33a470a8d851c5200c434584f1011638643e8838b219223444558ddd0942387266fc05919ae01ec1b58db319fa01e402d80b50d1a34540188cf919be34349cc90dd0cca33c43b08d109a2b016402d80b51a0b49dc0454cfd80b2016c05a8d051c423b540188da086d7376435b805919ae01e403d8db300b602d4378836b1a2a02d402c805b1b66335c03d807919fa34ec6828ce91a1a1a2c8c58709205e344446491a29a77016402d80b50062022c3e8902f00b2335c03d805b1baa462c6d54d1580b236cc00f8021010a376432f867909590dae34c836b1d2e33e470a8d8d1d5200c44d5913486d7343401892591c42365c1b58eda9a1b337c674836b1a2933f674b926119f1335e6d98cd71d2e34bc7238cf899af34ec6ec8dfd0062335c27f84f31a1a1bc467e4dfd80b2016c05a92589b3b12fc8624d3b9a7636746ec4df58de237626eece211c5246147084db380b2020c1f5807d07ea0bfa6cec4ff09e63b543788eb29b231bc471e4d8387420ee40e84ce3809e338a437c67908c637f413085e5044a176c2e985e1044e01544ae802d1bf601fc3458d8303c615b4455886f214242a424384d70961353e0de820e99eb07e40594ce38cf60b9c1424c9d89b643da4cac13700b10bde110822700b243dc36a80f284870044022805883ff07fc70092008483090412182f6930f014426c90f692db0fd41f18221044e03d407c804f05d52576112822704c2020c016491f8cea010c86c90c6923b0784047491b8b7212c248bc68d24a9209e305824890234e9473944cba04e111a1f8d1610b250ca68879148861f209c91c41a98e9e163a05ac0591b5e338c08e81271a3e01c465140598352016405a8daf19c6047418741a980b202d425181a9015e02a46d783f5044a0f8c1138329005a097c174898712390ca605a8059093a128c0d480b1015e36bc1fa83e30442244c48b8ce31b7237546e0866707e20ba419480cd123d0fc61f183eb054a0aa46d5844f1b6601bc493839505250ca66d38cf51b710c3e73e8d1e835302d402c81a91cfa0b661f593748353016416c8047005e375405a8daf061e338c6dc8d4f24be20540b581a9094e373a187c0491b4d0b661128227005a02d416c851f12350b6605a8059044625ac11089590a2a264c73e80c70206335a05ac96d1d6601644ae826122f225b467e82d91b5e0894113832905fa34cc08e80b5009200b423282250442088c4ac896b123602b4254893f061e26542d381cf133206846c8430f8a66058c64e8d66816b25b467e8daf12ba0b6417e8d33023a016405a8f8724be2044415830e865301644ae826122f225b4739866719fa17942e984e31b5e0fd411283e3044e0a9c15282e920de3e1c91490a311960ca4016846511fe3a3a194cf871cb6) (q (ReplayFast.packedGroup 6 0x1ba43ca4c038ae2220a506c74d22d126be21c861701fa1e5c3729168812b039420a826d076e411415a83ef012a02841a8817321d526ae13682b4932b10e48ce43cf809e0b9c1444373806e199c3eb868b0cce447401b88cb119241cc86484770b3e32621b8c373079e0dc236fc6b30dbd261e35190850c2a10d412848958c02148c44a857c92bb00d433487d68e83013411990e90e811c360a8870c923f01848c549178cce41648ad48bfa0e6428c275486f80aa477a406c0430cea11da384c073029e07e40e940e1844a089c07042f7865a09aa16cc5af0ef10a4e23c84b284870d8c149405b80b6328c17b824300e22652121c2f70486376404b80590e12090c112822705b200b4232880c85ef376412182f700ea01c49cf480f8cea010c673480d9b92436c6e04709827a32722f2c0430cea431a2e9c6d501e9136e01090e486d70dac5068163143d0dae0b48165140d085e43487d9011d038612f804f0059016e6ea836b010a3764110822701c21194384805b005e00dc01a803312ba344410b80fb092a345202dc70901c20dac6ec84db00b6174c4068dd908ca257402886f11ce5174e1b580e10e12136c02d84650ba62574028804d009e38d448b81190242415469645d386d6038438484db00b6089411385d3215612547c38e190cd21f1a2e9ce110ba6018471a89871a59016e6ec8d110022016c041807d21ee21bc08c84950116384493c8d2c89b71c24070836b1bb211ac2f284db0022016c03e886f0de2327408c880f011521be71e886f1c31136e2f287091bb2136c406c6f11c320184406868d1bea3a74437cd33024226ac45f480d9b22376226dc5e50cce11ac38480e108ca0dac4068e0b1c7a018426d804d1ab24a1443744db9bb2136c1128221044e327401680fb0232097c163891f1be520362e9880d00ba261e40788118242022a407c7d1071640bc468918b1bb9203669287c780c223da2e9c0ff20aa174c08c81390d0e386403088108bcb1c24070846506d6020c4ae804d101a04646d781210bca415468d45e5901e0464232895d009e020c33381210ba61f1c34388cb11a243b4851838b0a7a261c04690550bc9203e232895d009e013417e880f135e38f40908d32935f04646ec822109b6126c07c82c7135e017409092851c8126be691922f1a6d203e6ac81211a3520361b580e108ca2574027804d0cce1c246ec89af101a359c8c286f11ae92036070846512ba0dac026804f0cce26bc38480851bb2088440687d320e6428c65488a1101e0bf46fa8f8700160b1c936486f89363902407c46b230a325424d8eb6901b11944ae804d009e199c4d780830116023c02e81e90bca0bf43e3d1850ba5179602e8c8f1a65174e2f285db0ba617846a08cf11d6d1c26070836b0f8e20340088051009a013c407886f0e120bf448b86670d5e26be00882231196234483990a3071611dc045808f00be07644c38d4b1c02300c6ad4987930e33b248bc2231bee357c3348e810d0e1aac46588d121460e2c861808f04ae394c0ec8e011b111c26008805110de013c02684651bb2245c6fb8d5f1a5a19a402e808b0fa60e2c85188d104d61aac19686890d0e3a1474487091d01245e008886f009e01342858465010a376411089af218a12fc0a380f9058e32043e9838b2146234400591852182354c34491bb122d3206045805d1a3d26be111886920e61f64465808b011e430402e805f03b21a2468e8d45070244ea4c3c16504d5245e7028e091c0e1c2635b87090cee437a437c223023204b409190ef1a51203e4068011101e046409681232125203e1b5880d009a00443e380e1101e022c047806100be07646aa8d85180607a470e480f86d62034027804d00a2005c3e380e107162344407886f00c2245a437c38b11a21f4c83984651bb238446ee8d550d6e1a6c8dd90c11c561a2433b8e2f0e12197a407cdf724fa37c2406c7c701c211941b58dd9044a089c4ae880d097e13744c3880f10de022c3e987d120e640bc8628df71c22097c45f802d00fa33e2437c225044e016c030802d04be37c2407c36b0f8e20344c380e108ca2574437880e930f37641108227023204b4079898720ca3202437cdd909ba12fc3e9838b20e6234486292891c212036070846512ba1f1c1b58221044e03ec87b82c70232203400588150716203e04580611b55203687b81191bb2089c11080fb05ce11944ae8df10fab018468247c781c211941b580851bb20884113802f006e00d4019880d12ba04b410b84dd01f60b1c47742179bee357c33d8ce305ce0a241a182b281c30dac0428dd90faa085c070802f006e00d40198cdf0f8e142c40784dd1b71203e110822701f60b9c6fb8d530cf2121c2a784b08f8f02146ec8221044e344469d80fb05ce3e1c6fb8d530cf2121c250855510de381c8c990d122fd03866ec8221044e03844d7880f023203d464e80f319520b1c17388690f8e3e1a407c9af01c23764407806301161f4c8398c8b195312fc8628d109917018c04587d321463764110822701f60b1c173800b0de23e1a407cdd90442089c74784db193a04e407d8d2f058e0b9c02e8df90116203c00549af81c204b44d787d3195126be0968dd90bca08842ed85d30bc2089c83990a3135e36e486284bf01f60b1c173800b274e37ea4d7c12d0a1602146ec85e50442) (ReplayFast.packedGroup 6 0x33a663f8c4f08364e74209817b240a304c1849397245e1ba494d8c81001a4cac5ce873518f617dc6748f9b0206069c63b8807100a148c3f387c90afe160c099812f0b3612249d0c50b010a12c2917d20518260c24200939d189e106c63f879d0892214442b90250fce48ba9cecc4f083631fc5a59205273a200c7cd939f9a3e2e729cecc130f9a4d32902cc7f023248143d28c7ea7371bb43759156a72f0304064823d0be631c29cac0ff0fc54e4e396827506ad4e4636a82ec935f03f437089ae8ff3040c3fc522fa6ae10dc8fc861718e240ac06480ff245d48869108c8aa71f457464552ff8e6a4bfa9c5c0c51e414dd61398350a6db056c117520585764a6c37492a125d2481486153579f362e72668c41118e22f6c36a8cd0a6a7100c645534f80a21562999c07100f2083298fce9d1211065e0cb80a5260309cc15a5037a2e616520cbc413086a47e498d9037220a065a979c1bb09221652977c30908924bb642892d9a04a3e6a96bc41d1f354b2e6c692b9a046091a94ecd8d253a091a95bc5cd0bba13a295ac5c304214ace3e683092557214c22452a584ca45aa950c2bb086e1ba464090dd0d42414a94dc6e901f94a462088435263640dc06c80eb0b96174442e926d0059427698e909d104d4a360cc8386a513172c97952878f0a0afc1fd5285882209ec3968352a35706cc8d552818de20baa7a5c7a51e95470e21c80ff238549e63d285528ff31fe44035277835a4b9293ac26d055944be2d58527225d49b611283172075495e3968776a37704548dd525584f205fc1ab5245830a4d4a920c5150daa1bda91ec51523dd48d613c90f8a45f143c09945f58c2e40c22f3c5f50bcd48a60b981850059136e21983150f4a3e642a9875122d21de485b86e10dca33c41c283870b86136c86f802b039d489e2e5823ca4431fa4224521588f21392883c413220d48368138248a41715048765205a1de41128ffd37304a147b623d903ca3c30fbc1f083f521c9477e1f783e106a546ee089802ca33b05bc016519386321c528c6c03303ce1f5a8c5c35306aa014c1424f9986321c9c7cc51798b861dda006c74f001945ae18b802ca2d31cb43b95157882240ec82383190cbd44d67ea8f4b09e63f2288fc5b90ef539e62f784791cf2155a88dc0ff025d445e14b8115060543de0b9802ca1d340f4008804b210a12c25d4c3091751437618090dd0609436e22690db0475439682391e107f52dfe20e841b16fd437603d9164a1b7013407b50d98476113402691049e2f3c5c7908f9d023e3cf2868c1291e41430e21b908ca1530c641fd50a588c61194254509588fe1cc43414f6b88223daa849c4cb216941be0288486a0cb008c0e9503d896640f4254505588f213827cdc1030c1209227b5c2eb1db70cd41fd4ed58c2e10e43cd4ed1831208f275bc6ed0cbd365e2f88d969d670a5405882b29d53143c9804ea5819204ca750c2bf2465395e2dc8e569d3b216c2234e978b764cca749c41d04913a3e07f902a9d131bac9194e858dd21be2740c2bf0d7937562098dd49cfb069c30282469cf317742704e7583061572739c3951f2d39be13a82b49ccb030411d4e5b9c520c0272bc4790ab9394e32f8e4b053a0e12725c74b0eaa197a723cdfd07ce3502720c50b010a04d271ec31523d938e671486f89c6b104c2264e2f882209ec715c2bb05d538a637186e70cbd03c602680f09c431dfc7b54e1d8d1a452205ec221017938662fd93568fbf1024952426980c21f7a01dc03b04d10cc620283309c2b004c88f4cc58e5e33126a9c5f11aa533f62fc8cfc930f020c4c3482d8d0e452217bc66510590a9e33982f683ff0a9c0ff4e1188664c7a705c527269d382628693009c0f18149c742578066095a702c60b2571380620992d89bff101c95b4009806200226fec41125ad37ee021920c9bf3010490a484b88c2212a426c4611099149623085248573096c15c4df788124e2a6c6c60b1b1936162118d8499d316f46744df5808648d26f9c06f25190a0e33f82829be301048dd458b8d36162a6eec1fb2129376620a92a09bab17c495948b380da22ca456c22111592176111885c8e1b103c11c43cf8cf60f3a19ec33d0e1921be33e886e9b83015c9024db980ae446a6d7c425204a23f46d74db388564d8a6d7c60b1b1a091c39a81990b2536ae21b86ed0532414a6d3d1992715368622387e92715365e226823b017242426c8c1870479331618a818919893636212878c9b130a5488b4d858c064aaa6bac74b0eaa4e0a6b3c60f08661e5a6b1c5eb0a3218aa6afc4010612110a6adc8cb10593566305902511fa091c1b3878c9aab1e7c2fe86229aa70624397855a9a9710549764d458576105417480eb01b200b414b82ac9a8334dc32f8783063240ea69dc0e5263534de14c86e720a534ce45a86229a5f1eb47cd4d2d81ce4cea694c19f201d34963a883869a4717e43114d1f8dd234763d280fc9a03340c68085e68f7b1ef41234d1b8c0a06841234d158b42189a688c6110f6a18ba686c6231a0b1fd43c64cfd8b3a40fa67cc42f253533c630b84390f2d33b625a85c899d3172c2ea8ce78e5e4bba66fc1b508620e0a668c26d05d53326180830501724b2a654c411256a0d4a651c3e907ba1b541774c9d8e6a0dd264ac74f0ee9323e2f9823a9917031c1184c81886e))) (q (ReplayFast.packedGroup 6 0x20c4402505fa0be0ccaa36c015003a02caa35c72b0cbd51a617782eb2447013c9115467804a005c07a546580a642fa9e9c04f009a0d4275bc5d720551c8e8ae8df68e3f048c77e46378e4618dc38f46eb8dd63ada9ded3d3277a03daa31c011031d518685f9438a8bf0d540298352a8ab011c155542b860a0c0403d90eea7a7006c00880f69c8f182c21282469ab310946ac4827884a209a0cbce47032d396e242818b2115390621a93d299a317bc27485dd0abd065ea2a8c6319a2304c18489fd13f250ac21a819717b60c5472d4197a8aa318c0cb8aef19a2304c1848e40a8bb170c25953d3a7a60454039824ca8b31da4a10542ba8b2318c5ce841d19a2304c184840128560e3c9768442a85750ac217831528b2318c6688c13061227f44fc8bdb1cb70a541c287550e9636c4156827523c2396aa15d45918c6065c5778b9d083a334460983090802313c1ca942aa8b750e40248350a8b351541d78bdaa857110ca158850a8af111c81393569c0338045e154558816439aa29c5d504a9514616080db2281513e20d8442a89b1b6c07f8302a897169c293944988f2422aa23c1c525f951160c2944384fe0d5aa20d31f0f1d22061318880a87f0a6c97e8079060550f62098ed1031249caa1dd2eb06d950e61a8940f050950de14c8302a86b170c25854338e7e1e42a18c3150e5a1c9c72950d78f0a435aa17c5270b4e50b62f784790aad50ae812942286d323f41b486db26390da63bf84210436409447e882706d203fc42382b7060950a628586faa84f07140df802ca84b507c03f82fea84710847cd437585160dd21b4c4230c1636341b48246a1531e0c8545421809a013c1ab541f860a0bfca0ec69d22c9506e9e78045003603ca922c5f3082649129bac413030a4dd2a0cc36703e1505e2008448a82b201487bc49303e522b66ea8413044217cc8fc88ad1c2a43dc71a54138e2e056c9a253ad88624eb2a08c72f220d503639785f1281949cea07927306a14a763058425204a23f494e530f88664c3aa07c3510cfe0d529efc6050b3e4f7aa06c1892051502e36d86fca8130d4c33d918aa05316a4814540780e202caa02c61504a9500e2f784e0a80318540e48254a79710b49e548258dc220929ffc5df0ba215629fec48f0b294fee3f484468f7b148c30287bca7f3100c9fbc163045d4fd6038807505fd4fce0dc92fca7e30fbc19d82eaa7b3104419a93d8a7df058c9a253ed890e49749f5c05105d14fa6208827927614f06208827927814f9e00c802b031d114e2158452a5971cd40cc92caa7cb031c11653e38bae036405f53e18a5a1d243939192a7bf148c3de52b9884a182c95c931ca7bb16cc2ca5023884a408a9edc31507054f6617083fa8ba7174c17453d784a201e481553d5882206140758234a7a702cc9e7804704694f462ea8250a79f011405953cd82b60d429e5c7a908a54f2630284251b0a069c95c53c786720fea9e2c15b04214f0e18a875107093cde03981d299a3334463183b31e6d4f0602282e8a77f1cd43c8502385760bfc82980ff0db6408c4134ca984f632a29dec01503a54eee14e8300889f10ac22753b9860a0bfc34e93b780ea459279bccd118c61ec4668845718c5046e79b8f0902363d329dac04706ad408e811931ca73710dc9cd4d458ea233c2668ccd10442104415d89f913fa38bc5ed826d05d61b346a083e7076e35140b98350a76710d481d4e2f8da638ba9d8c0eb05d140fe2cf903ea75b1d5c0e48386a72f067c1b7536d83320942768c5f11da14d5e30590b4a2a71ce439e88c322a533466688e7317b548be18a928505f61e0c9174e7384da0e7414a82ac99a310440cb82bb15de27e44fe8b4b189e2f6c6688403083609b464582eb0fee1afc36986cd204a016c6a08437086a39cc63f52c988360e542234e73973a182c0cf82469c8f0edc5ed4e419ce6313a700cab7072a2eea674c317029e0d42411c7351b190b6e36d91ee832f27e44fe82db0442104c1dc8197062a38043968727085e394c3c2865121c9065e08c8ce905b6391c6098309082605ec9cb83b9080227f44fc841f189e2f6c9c98e410f3a065c5ce92d90fc2208c9d641978772065a720c41f0892214481288fd1b0a31ec2d98e4126ad48be18a82fb085e1e147294e479c8e0b6a88dc5b31c81391e4fe89f917b60ee40bd841304da0d4415a92c907de0c5c052802d01b24112720c1b7041d2096365923285b7391c6748b4b1826031418483b9080627f44fc841f1c822f6c9d8939307ba0f849a687f70ffa1f3447e87e7104a214c224879d05b61c9c1a58e29056a0c14042911a85b70ee41ab877b0ee6099c2d9873505b631ec35f8603245e1be2720cb4b1826031418483b9080627f44fc936d0ffa1f343f3885308921e745ed85c30ef61cb4393834f1c520ad472086fca763304c06283090772100c4fe89f917b64e4c9a687fd0f9a1f9c412885308921e749d6d3ad0e4e38a471c86fd0d7e142c16d813504ce4ebe04282b4a75b0d5c1aa826706320b6c35f8e38a75737041ab53a78e5e060c1ab53a3908e1fdc9a64e47877227f44fc93a30d7e1b3402d8bdb24ea0a6472353a3857610449d182eaa74b1a643ad4e478da64bec3938e46a74709b45ed539d8e6a48be36d8790a40b170c3bd4ce9877231fc21b8ce9062a1d441c2829517b5) (q (ReplayFast.packedGroup 6 0x56566fb8beea7f74fec118521782de485a5cdc5fd0bfe17e45cd55938a9e500aac8c5fd0bfe28faac7c41d1a35432e20e90caab1b22dc312558b8036004407955899fb21892837c6a30cbd3fce62d859d18bd3d3e5cc859d172d3c662ff87f70f9a409445b8249024a189277bcf4f1fe53bce2128e208237046c7798ef7024e3c62780c4dd20dd3bd684b858e8e3f1c7c7808ef5025a3d0a162c2c50d793c467888f4f025a3bda7a7cf111e9d561e2fe905a9de704740908ef2ab0b10241175583aa7a241aac0cd050c494b9e97388b4aaff05ec10a557d80c244f2abdcfa3089555e6011801501ed55de2668f26aa7f097ca9f523588220bac91a82eeaaeb107c7105573a84243e2768c4131da146f629591bc8e530c643944da1881236829f8d22908994956208827924aa4fc41a85571880608c2a9fc26305d52d465a8953f145d55be33d86d8aadb5084882556b8d7e016a90bc52f242d55a63519382aacf0b547c3556588022d9aab1cb3918b2031c53e5561aac22ba42d08c74aac3168c2ce8aeca7e310449f84d0d8bfa343277ecef11df9557e3b58358aabb104c952835506a6097c914555b8be61382aacc1991db553ae1da818329d5555e20d8fa4aaab5554518554384be550aaaaca191bee28e2aa9c0c715e91f3e2ff87cf0489554635f86faaa9f2d7c6fb8af8aa9b038c01651bd862e46f232cc64f0cb21b62aa5c67b2525485e18b921685bb17fc16e8244aa9337042af5547a7a603d2780c71f0242049478050f58e620d4a394c72921e955169c086d8a33b01348ce554384c20aaaaa0c7cd1bed41be33c906ea4a3100c2008b1a9fb320041234f3d9fb23ca47eb92511f3d1c7e79e871f1f393b6e2ff82dd048d0cfe19f8edaa7b701ac1214ef19de23c9c0938f009de304ac0968ef0a1a30fbc1f083589dfb3e748688efc80f301e403d93daaa7f0c245a7516b88260884823d04722d60feaa9ec84f0c493c4609081251e2154ee03c80710421323e0738c8eaa73144c60355378bfe1074a9ac62510020922a99c4cb049154c62e68158879317fc20e83c8aa5f100452d552d8bf215ea832c01b20c9427647e9025057610bc84e552b8be23762a94d47922ba39f2a35c72528d5549e6fb87e9282d4c5e0558146973f107c20e8b9ea62308640b4931728f10dfe111837f04a94b6e177805325b5449e6e09311224e1392a38c16928e251e2a78c71729e154960dc829b0711548e9768d5eaa43449c1408234aa3f05f411e54f5884253d2705c5f11c1554762f8823aaa370e8c1d78320a35b0eac14a91ad19f10a2633d828886ff0dfc1fd4bbb97762ecc1c88bc2a983530461a5393876e4e4a9d8c26f2761546607581790469544621c8d45060e074a1bfc37f2a214dde20d9376aa2f004c0088116aa2b51b479b5513809202caa88c1532a1f1c44190550d86264bae21092eaaa170f0410955098cee1ccaa7fc5f302f253faa47c1af291d11162228d84a59b1cbc96651ff8c2a47faa83c045041536462f8841501d63642a19c4232865426684c94b6aa0b18548a1547f885e51faa81c31320bd54061ff8332a9ff03b411b54f3863653ca463c1b5041d1aee35d88c6a9fb1cd43b854f78e9253daa7dc7170ee153e63a4875325f553de3a993828e1f1a7c38754f5900a20e49cb51dd881e47729cbc31307264e5aa79c3ab1b1153c60ad8332a9df0e4c19954ed8b5e4172965c42f052a10943058d8925960e129c7d38f1f3553ae2dd900c99bf0a541d48cdea9d309c4176537787224ddaa73c271055953961e082b2a0bf101c82f9478a9c71d3ca5554e187260dbaa6fc7a92575537606082e8a9b7101c0b094711bfd53663ac9144a9af1c4c2978320a9ab1fdc8129484a9a71e7496a54d1884a4bb2a2bc42528ad533e18e8384a99b0a542179022a9970a542179052a883107ca2045318a621c5287fc42328661cfc0d190fea9933c8c7d7812b1f2d4de61899378a3531de48d4877aa6f30e449bc54c78f060c7c1fd54c5a04a23f484e54c38db61e2a149c5b9052550ce3019432a443100c91054c18722313aa5fc39727f637faa5ec26f014a0ad2a5dc25f04c20ab2a5cc5b30eae1de2970c42b25c152de25a850f0a09417e0b4905ea96b09bc07782eca967011407a54b1881a43eaa57c1a3291152b618d8386a95716a48a154a98856529e206845490431cd441054a5834207caa51c0b104211ee63dc844aa94316f41085341855a4d04159549f8206381aa4dc3df070d50062189400a65f10943058429052a0e8ca4d932f10121e74483845107be0f841c2939d060152763ce8632a65f10bc14a83a3293620244838d8d263a1cd436d932ea9370e8c212860b104e091c07f8199292b525467c47978f521e5aa4cc7ad0c65525e36d86bf0df152561f78d88a9271eb422b50f7a1ee1feaa48c7a51a894efe9df8778a91f0c6c6c4548d8836357a98bc7f70ff6211c4189316a0430a542159020a68301249a0548b810a04c2a44c4230e7e43fc6c254878f5a4a6aa42c4251f35520e14d82fea9031c9487a547fa04a23f494e83ef2139485628a9214a8fb51242ee90b8a6ef20849bb8442a8f71cac3bd5479880e05a411754778836111a84ec425213939f62108e7ca8eb1f34117547380ae481aa38c7fb10620cba975c1a70c0a0dbc9758246a8df) (ReplayFast.packedGroup 6 0x39ec6cc812d006e131c02f8d089a57020c3519271194b142c2594c89a4e212ca643c3631b89235e01b91d68c6b0d8c478825f0c6a230e34086c51b8918d631a85890aa223c415188c30cf609dc13a8e631cfe392477195c9025a232c468907307164a0c6f8891d011e14cc6b98c891b35230e31a85890aa20d8c478878504be1b147538e71234600dc8c788cb19f641cc86284bf24d63a7a362c7850f061194837463586c623c43c2878304be3a6c76984650d461b122c4c55106c623c415187850f06097c34295cd0b1218d474d8ed308ca1b1633d865e8c6b23c415183630aa21a14ae6806b04be162431a850b0f0a1e0c34486c5025a21cc33d865f08ca12b2439ce631fca3b8c35788cb11a241cc1c5915b123a3b142698d9a8d8b0d8c3c285e307f217642e8825f1c76393c72484650cf61c3a2c4c5890c6b395473d8e371ce21a240968e8b0d5e23441c5891d1b16163446145898d0a18d401b84c708ea21a483987d911961abc7308e451d3604b4041808f03da078476192711b3115460358ca48a8f235c362436380d60d8c65244d38b12230a1b1cdd711e20d8c14c95cc86c7018c47882a309a60d8c7198e551cd21544139826d11fe14de01b88cb11a241cc1c590c5011612fc08c8127024233cc8828d2a86c7134c345877d0a6e00dc1b9887319220d8c0f3854690e7199c01b8551069e1f5c1b980370d161df40f38c830a8f23fc46588c920e6432494190c51932148c2a384b50c0248922a8c67f0f061ccc29988ff20ae4a0a29bc4d31d0e14dc0ec81ed03ce078473b8d611b16154444e453789a63a1c345806310e614dc64c487390e621c43ec88d1011a00248a4803319ee39fc6b089f7869e0f3a29bc56309a63a1c47880630a6e362c4618e8b22ce39dc4fb8cf70d5e23441c5808d006635841a791fa93ef470400448c38f061e0435083810eb514de2b688b31cee1d7c74544d39b7a23c4151917d0d16018c22e803706e64a0c862853722fe232446890c907163264929808b23a236d447882a31b6207840938121190e12d430086650e2e1df4454888711061f2443a88b510fa40fc2698621296e1cd438186b30ee6230c3d789f6a2fb19948be51f180a6492a478cdad00d632948f8902f119223c46eb52838cce457a935c2e70db1443e355910f21c547c648f8dd6a3b30fdc1f683009be70b1cae680611c8a1a6c76b84951d6a04b41874c8983b2443212cc21d043e322412c87c09b4b053c0fe81d29b3f07b40f38d6c9b2700c40198cdc8b2349ac46743659d8641cc8ad43638cce4a0a146ce0f1cce575c91c406b8b220a340358e9a851b1644ae7902f054a37cc711406b854a0aa42c884652b9e40bc7308e2300d636643c285e307f217642e8825f051a3b5c24e8691051e0d8c1b2870f1db90d8e33d86fa851b021c984406b80d60d8c1464591ab9e40bc15482a507da0fcc35788cb20e647641c195db0d1a571c8f887830bb21e042ef8d871b2a574c6d28d931b1e1644037875b24721a646cf4d938f0a178c1fc85d90ba2097c232869f0e1e573433d867f1b16366c6d1866b093a364aae9c365051d571eae3849f1be6363aae3c68d23e301ac14851d9854a1abc465907323e21a1434691d92b8d47c6ae795d323e2576a048d5cf205e02446f455db854a36b28ecc3f307da0a9415495db070a119402487850f0617442ef825f2b9a197c709867f04ea38b46f88d570e1207e40a7858723b1576e23287850bc60fe42ec85d104be1a7c24f870f2b9a387c24e867b0cfe384c70d8e270cd638b2ae9d5d3010e0a94aeccdc500de36b2aebce5900de383aaeace1b00de3a42ae9c2a50552574caea8daca6130aa424f84650f0a1e0c12f869b2612197aaeacdb506ca37a2ae9c2a52b9e40bc1478dacaba307e488655cf91921abc6eb55cd8f0a1e0c12f84630d02197a335c66b0a76131c238504388ca1e143c1825f2086197c342869b218211cc74155cb9dc2461473f50438cf619fcae4868d208638b2ae4d14923463b8aae3c68b0d1a385a690cdad21aa3482ae2ce1f21aa34e2ae1c6670cca3a1a863c2d5218d019e03388f6ab831e7c97c55bf881e08d2adec41d0bfe416a9cdc781273556ee08185112a6d1e5e2168796ab73067c85a8393282956de01b866d08ed488e1a29222ab6b039c272518180624602871c06101151a5e34b90e292c3133401e8960ab6710e41285583ab064be2ad8c5dd0b9e155aac0c5fd2b0156be2f78556a8c70074a3155ad845a56ae43f8620a2c71a3c8b155a9a33618828ffc42b23fd569e0cf84211db51ae63c286b8ab4b37fc8ae8d1aa95f0c4ca5755a3886a185c8e28251035a46eaad0c4370f29567e2dc84a8ab37101c1175021874640829e1c3a12785523e1e0920489b70e8426d5275876e49d274bc5f11d2d3ace1d48eb29c2b088470a52778806566a744c3a9291d114e2078452998b05c493b458b85863a22298c41319890a9e01f82a6863f0c7c29843f58102162a1f1c3f500b61afc1f182ee903301bc40c424184360902909c68d242533264408cc8a5bf105496f4da78812369a9c2c0a527090d662099229254a0d6259ecb3d0b3a2cea9fdc40327f5531e11294c6a5cf17f49738622aad311941309568ab3b1024118559b88122ffaacccb791b0a2e3a9d3c3b9274d565e00d801101f5))))) (q (q (q (ReplayFast.packedGroup 6 0xa040c881931bb251b2101c06b00d2122444e83430cf60a0468584a9095a082410180e503210dce034836306e5122e1f285d1012e5574069823a865701a41b18d6906560dce0358bc8865701ac26384c9052335cc6718cdc80d301ac3c180690b36375c345832b0cfe49949ff873306460d146de866706e643048d088c9119e357464f902f2192211402488ab1a9a122c6bd90971aae01bc148448b8d1622ac6a680730b36122422e87850f0617643c085df0e6a15ac470858f13322f644cb8d570a3e437c0598d7703b21b748a983988657375c34580690b3612242e885df0aae570c3308e870d5a232481790c91156362c195853f1ac21534257432b9d0e166c2ef85d10aae01ac1f283f3095e01242a68d6109160cac72a448b87ee0fb4245920102763482330cdd700d20dcc2cd85df0ba2155c34586610a7614f46678d790a9a43046d188c9219222aa330c0690b36177c2e8855700d62f42195c35506562ec22bbc34527fe1cca2a6c073009201ac1f285d103f2544c85f813d0475122e03a920106f604eca0f425983ca480a034cdd30b7e15dc245854d0e2e1dcc6eb866500d201ac1f283ed0f02198412c8c891cd919862df8577094e122c03583e507da1e046448cd48c5307545e242598d161ab446490c9119641cc468806b07ca0fb43c0825919123a3212cc063071611743be85370c5200dc64284d304b115de253854d1bae199424580690efa1d8c6498e8b1cd6334c47f88cb1192234483990c9071618a22a6c48b00d215342bb8de08c531a2c01b915f0a6e326423a85230c0212d4449457780d21d7c6f4454d80d60f941f68e5f1d9a3b2c3ae8ecf1c861144643448b80d237a43b384891d861a2c73b8ec30cce01ac2e885df0a3e12bc22c85571d96080c3148d6c840701241a1820528da064a034c48900d2080c76188c3095d080e034869300d61db425382030a9a330c66786670d4e232c4649073219237c44598c9f1942227410491f10a66122a2a6c06904061a4c035854d113a08243308dd70d4e232c46490732192457c459853323e236022a6c06904061db428e85771db235c433887030a9915de01b80630eda0e3c349850b00d61df433386a711962324468907321920e2c8af84751166326425a85770ae2494c04587371be2320c44387f103e51cde3be8c911af2221c0b288b50c42065c5d94203894e1db43498e7b1d0e32dcae186a70e06232c46488e3219222cc6c582030e6e14cc8f88d61006639ec3eb81650e391cde3b68e7b2b861a4c35388cb11c63a1c381871a8c5341646f8448b8cce01ac323867b24ce087c6678ee31c5a457c82b8e1c843f199c38186a71196238c38d40699ba601a46eb421d89ee221a034c99d0cce1a4c285845d00d61df43c090c11196232483990c900d232342538cb3006e326486285770ae212d444388b50c42087439b8c9b1cda1bd437986291cc6399c4cd86b31189087628e8bdc80d31a4c86088c90a161174035877d0f0201a44d285150a3a16bc2dc8bcb17ba2f645e9846f096a17ec2b8848b0c4222d4443821d043e003a034c6932182199c47088d1071601a43c48def0d264304468838b0cce238403484a708ba01ac37a88f12182232c333806b198e24743b48cce91e31a4c86088c92192232c333845d19321cdc36e88f080d3326c03486f31bbd01a67768e31094e0bf47288cd51a9201a401b881099371e7403583e507da1e0428e8c8983aa11445e2499d80d60f941f68e55133a3a342288e37190f11045e2499d9cf639dc349845d00d61bd43798e7f1d06198c8a488cb123a1da4743491d8d661c0c478c99d1189238603788e09187012473b86670d2617442ef84590aae3b2c35388cb119241cc8648df1116635b46ca83432ba101a603180691a72129c64d489d80a648da433c4b523c9218677392651aed16266b992651dc513367458fe5099a345a2a8ce8d1d9e456c777454d9be21504433436380d6178c2e884e319c6138213bc4f11a85085e12f86810d8a388c0358df31b8101ae643858906c615342a888f104be1b1433d867f04e209dc10b806a8a6f017c0f09252842f375c08c80370bc6174410b8127024214dc2708cff220a34d229bc49b1bc200dc35788cb20e643148ad84bf1a06441469c42179c9a38fc24d86af1c862184465406b84be23c4362827504ee19fc2c483630a9a154415185d10bbe01ac7228e331c7e230c24d8557113901ae12f88f10d8a09d413b82710cfe020c351858906c61544151806b042e375c4618d8700be14dc35748c38d5e23441c5891d1b01085e10b8c888c6b415c6f842178ba2177c24d8557113a00dc7308ed91d8618d410b8596913b00dc44e8e691cbe47242cb489da4b618d60ec910d1b3d16266de836386c623c412f88c28a9b15441b188f10546097c2c4867f0d8a396474d8e3b025a18d4738854d0d5d18d612f88f10b1219fc36283630c6a3a7c74d85510f0a227425f84c90db20b9c67d489d8cce00dc8e484748c6b23c412f85890cfe1b14285806b095a1544478836304be162433f86c51c7604b474d82a31cb2573434291490a9b23441c5891d011e363c0ec81ed03ce3a546b2854d113916262a888f1054601ac12f85890c6a321c35186c52b9a19846958d090d56232c46890730716235c72a8e371b1604b448e4d099c8a) (q (ReplayFast.packedGroup 6 0x140348e9b000a090c76b8e7b006e372c003866d08ca01ac1fb83ed04be39144b08d07009e087c13486a322e6020c3628305199242141ae867f027243bc0a585630386126c76c823f1b323b0c02f81ab11e6456a134ce611dae388c34888fb093607b4761421f9b9600141218ed71cf6087c13e8ed91c46018491c881b09360d92121c0051cf6372c232806b0f0a1e0c2e885df04be1a6c32f867f09363b642ab85771d8500166e5800700d201ac1f283ed0f02198c00282431ce23a0c24e86f3196e3a3428e86290f8e114413e8e12848700146e5824304d10a060398cf484d301a46e2806b0f0a1e0c12f8465093a332c34d865f0cfe126c66785d10bbe155c2bb8cc0848700146e5806900d602141348ea3048612bc3c086f31d5e2f7c2df87670b5e18a47568bd7074e1cfc5de424380d202142578ea300d60f941f687810de611441218eae84d3372c003866304d209f43e38dac84d3372c24d80051b9601ac140868d0d12471c83986af11a20e2c1348e5f1c3e3b3429b90971b290a06003828120e6232c8a4428188ca001c331806b0f0a1e0c1f283ed0f02097c35588d1071609a4764869b0cbe19fc379851d19121542134c03722b62284140826905063782002c0051b610a0e035825f0cfe499439b428180d6395472f8e69114249946ae421f80d61e0c33f9265091500166e5813b093a372c09d84650d0e001c36d866300d60fdc1f6825f043e32dc35588c9119e234481787ef21420e2c48f8e130d4645cc04186c504fa0d74842867f1caa126c2b18e871cee45d40f68d61001200140298cf71b16053c664427d80d617642ef86a322e6020c924837d210a126c2c9421f9b9604ec34380070cc601ac4b0827d0502325c9118ccf20b21a1c03582830a76165c10f800119a623dc8388caa8507126c66042818cc6258434386bf00d6461446590730502488c6f089170936374a140c06b07ee0f9417782831a2637c466e8343050109f66e580070cc6258409d9185119623244689073205e0e2c1d8827d192e33cc01b8537218a338404080370d0e001c35f806b04be247c67586a322e61b1484b849b210a0d7433f84cd1a06158c4328d128763461446590731b9604ec343800700d617442ef95b721da327c9328bd10936155a13ed185119641cc6e5813b00d609f424d8cc1114214ec64f9265199d09f68c288c911ba372c34380070dbe01ac6e58007230a232c8398037218a1b6c13e8a4d0242130c35f806907611cde3628d5687631b6c37c879d0a3a181c28187cb17b622ec312427d87ee0fb409c8304827701a46e2400780d209f47388e9f00d6338c67d8e9b1c761bc475180071976552c163867b00920a1c1f283ed0f024614466882b135a34c4038813b0dea02cc757851d076218a2003c06b19c633ec74d8e3b024e001c8c286f11d4500be3a290e2800f199c0358ce319f600f446588d120e61f741c5802f08ee002404582c70a660764003805f019e363c114816328ca359213ec06b0f0a1e0c12f846504fa39ec7698ce30cf6341c362865f1c8a00f471186850b121b2624e8cc28b13049c030922c84fb119403587850f0617442ef825f04fa1a6c32f867b0cfe39fc771849b1d8a155c2bbc53b17a115068df859684fb162413e85411dc2145419545418d0e46144659073005e150401b849d198d1506017806b0aee0a1433f8ee30b2e150231ac5371b3515de024849b0aed00be0359319065600bc6ce458984be39fc741867b0d8a384c47a8061093a32da13ec25f04fa572c33d86c5208509f6465907300d609f47708ce31a1e00f424d8ec91142165c430457780d63b1466388a1122e162213ec68708ca1e142f1878307f217642e8825f04fa1a7c38792fb0cfe3b8c24e8cc7122e150624d8ec484fb0fdc1f6830108ca01ac1fb878307ca17641f685df04be1a8c8b980830d8a4bec13e908505de332424d81c30b25122e3b6857686571e14ab7406980d236f2036d0c9205e456434b873f17bd01a6195806d0082056c034836300d617442ef848b0cfe157c2a0868b0c6a482c75d4635a3ae415c47f45419d6a3b642638541178d122e195866d0d7e01b4020806909161a2c35590ed119614f42a090730dfe475c75887691d75122e195866d00da01040348363091201ac3c287831d6a131c4c98475095a217c431804911b20a1416386c91dae437c8f98e22865701b4034806b07ca0fb43c0832b1d6a1a2c876853d0a823ac475d876d0ed2122a1b9cec519c63402195c32b00d21224254432b80da01a41b185b906560dcc31a8ed30d5b01ac6718d068c6b01ac2648bc70a823b621b9c06d06563ba447f86350cc10cae03583e507da1e043b6876906563ba435683731dc91ab603583e507da1e0467183731a310cae03583e507da1e041b98ede80db01ac19592650bbe174403685b90aad19860358ee319c6344a036c06d00d2372a2a6c03d20f9122e760837388a2090e2df862880db0cac0368372841313c4770420389e2343a036c4c70992080c035926500a601a424484a9095a081c104848b217e063ca36866119e6344c6838ce10ce201b412184f10a9a33ac17e8d0e8cc301ac671813709e634fa245c4c9098e01ac029848b016601c42a68ce31bb515362798cd8891701ac93280530ba2122c3268dd905090826029806b0ba2) (ReplayFast.packedGroup 6 0x573434c925d000a01ac6e0806f0252052c932889d0eed01be000806909321294ae6869924ba001c002868500d637041fb83e500de11643bc92c30f5e292c2888bce82530004034849924ba00140358dc10a7e04a422c86d51d3e398c713914d1fc9052e36a8d7280df01bc094c6d51dc501be33286a70daa232474f8e271fca4324037915480db1c0c8aa90f30e41001e0348005000201ac3408dc10ba2177c2528ed3000e116444e855b0daa4972003c0690002129476183631d36573434084630f0a1e0c730806d1c46437c003406da29a13c476e86991dad01a600080690296080c0a5806b000201b4a39834500d257343428dc1058e08247538665025238ec354901f1199082612f80010d021b146d680010296097c34086c50252176423185d10f0a178c1fc870f000a01841419258829701ac00080051b820b1c6638ce3192e32bc0a58cc280db01a400095cd0d02097c0368cbb0d8a1a6c8ec406d80d20004ae6806d0d463712036c069000201b4101c2171d3501b60948069000a0004ae6868500d601b4671820319f638ec70b80310b11080e09480012b9a1a140358dc1058e1a0423187850bc60fe42ec85d104be1c3c34d826904ee080c71985891c1d080e10188ef1c19080e030913d1c9e0c3c775406d80d600046e082c72b9a3a7c7248e270d3601841878ee080d301b40948063000201a43c284630f061a0486f800500d6001c2788ee119c64984687406d8f0a000423187830d020a44034c00100da1224002850b00d6370476986d500d101b6036827d000a01ac03191c10252022c018820319c60822094c00500d604b40948e4919c633ba036c00500025734035869900da018c17b8e271c1a338c096827724b10bde00080632b9a1a6400282831b6204b43ea428380021a04035803304ee338c7f28d73227a2274731427780021a0403580311b262274134406d8002573434c806b28e60c8c6558cd300de44f46598345199e1c0c17b802f8cca232c471871c800b142c00095cd0d7e00bc13b8005197601ac00095cd005e09dc66186630d0a1e04244832b19560a0c34c86ab19a601b4464432b805e09dc000868108c61e143c18291a1be09f213bc06b0002370435f83f707ca0bbcae6836304ee1a74148832b1a623a6c70b866300cd0cae13b806b0002370435f83f707ca0bbc14895cd0d321a7434284f31a4e351c69e806f0cc61aac464902f219212948aa95c484ef01ac0008dc10d7e0fdc1f282ef065609dc148c06b000251cc02b846307e6177c12f829086570d8c1958ea286c71264000432b8d7e01ac0008dc107ee0f941778001093201aca39805708c60fcc2ef825f09ea34c4148c071026e02e487780b3215646ac8ce815884ef13cc13b4283997609f62788cca848701ac8589472805f1afc017824284d3341c6758d172afa33ca121c50b0002573400293a0827707b44204091913a156a017c0012b9a00bc34c869d092e1afc2dc925d20f61dbc6da95d9012236b2034c91b24b900be2859550800f13c476b40058d361bea000c0050a160004042813b000e1a8c04190850b5e12ca003c00700020014017866300d21f1c7094069800a001c000802f11ae41cc4658e1d1b5900be73d8e451c4600dc33684c7025a00bc23a4007800200140348e7f1da600dc33380071c4e392410fc68d025a443a003c06904be1e0c3c2813b08ca001c770869b0cbe19fc77180011cfe00dc769800505fa392469f812d00ba022c3e9838b20e623448ad82f71d8a3f943b38872800f001c034c06902760004002806b04be338c33d86c5043e13246838ceb0cce1f1a10fc25f027619ec36280011cf6090c709806111e901a609d83f707da097c0348e7f048619ec36d86c5060101a609d84650002001428583630f06097c01b80691da619ec19592fb0d5a1b1472286850b12388a034c001006e021409d80050a1612cc33390c510d241cc3ec88cb00d2460c13440698cce01a493f8e2680d304ec000825f0d8a19fc77182f71fca1d9c26986351cc5000609d800500d601a410f8001198e32dc6718269249a325a000c0010486376c134c465000a01ac3c2878304be338c33d865f0d0a1a6c8c78d0e848711943c2878304be39fc741867b0d36197a000c0050a160d8c03580011cfe338c1958cf71c6e0b1c0a5c12b11dd0006343800500d6199c24f86a7119641cc85e814b1142000433092650521052e03585e30bb217442ef837280031a1c00286670d4e232c83990bd00ee0124232850b06c601ac12f85970002052c671867b0d8a46e4675414b87ca1744685814b09ea34fa10fc06908ca1e141fb878307da097c769867b0d8a197c34d830080d301a46eb8dbd093e087c03b825f0d8a19fc03591730d4642148d3806b0bb2177c92483f0843f001426386bf08ca142c1b1806b0f0a1e0c2e885df04be1bec34d865f0cfe087c716849f1c3e155c29d8bc6843f1a3433186ab119641cc0d5d1d7000223da034c0690d7e1194002850b00d61e143c1825f1986332c65b86630d36131c32f867f199e06ac8a488cb119241cc47491d70cd6000466085470c7e087c47b8caa843f1a6c8b9808306ba42142b185850e86334a0d5ccc30d12334c8db84b2829704dc05c90f9016600b40b6844c80d31afc003c6db285200160348dcb000a001c3648e9a800f))) (q (ReplayFast.packedGroup 6 0x154e23384630aa5244e231891313d10a862068dc90541244e7dc95771f9d233e0ad80c10459219e973931d10cd0a862bb82a1209d219e20f897290c74d646fb42d788120b5c1184861916a23f44c0931d1409211600083f707ca0baa420c3e7283d154e2f98840899b04448e2448bab1e409c9d443f187564cda1d9c4032b790bde0d387bc839f10544314021839e0082148c52310cd073e14689a280430bdc1d9802b0042211468f81cf05220fc4245893b0f4a1ba464085530ece25bc1ca84cd1ed9122e68f80270042045c422802b039e119424581a1034e244c4a281030ea23d042bc8f48891711947b78f3b09fe1ba47bb43f18522166c17b8d1f0bf60ecc422892f12f21444081841d119e0922148c8451a3e429414889810a2a256217bc48b0f4a00ac010886105ee0fc44b4498389da220a1f8c48b12ae0bdc245884513064f9c4f8816307e1260e2dc830e85ef122c17b496b8c42258643c88ba85ef211417b48618c2e5444ad948458f4a218217bc8450f4a00ac01082f7261e074c4b095b3130125862ff895885ef185c17b83b292b327a44ab850d076627d44a4c5a1119e563a17bc845130227a42fb846508c614344a486210b360bda4a4c8b5204a255cac789f4903710dc40d493f9f46111a494d541116d24762868624922f147c47dc0ad028d23d625a91e691e7168c31088f190fe4fda474c5cb0abd230e36d850090bf10e418343b393c61eb4216830710be230c84088f1074e0ecc1de830f0ece33c447448f1a926278a474c96b12b2263c49f8999084256944c5485f90be347c4748021004e045c01087ad085a1ba4640881b060645841f093ca91d3264442fc935293200ac0108027051a252468f8973022e040c42f81cf1e7606844ed48e18dd24d2246cc1652b71235e310887f1bfd233e400862091870efca4948a1881e45da449c511126910ce21983a70ea2526c95d487388161eb421693148507143428889290506264a0e6c1cd0b2921ae000920890d310c40da923090cb1cbc2de8e7490c703948194861860e10e442fc4650056008423487a5216e184c3a781cd0b31211623384630be6146c420c0e709c50a362e1828c90371ba4182444f88160ecc22743af875e115a3f7c5f301ce08f23f4c39b23d11df6205877c8faf10e49b147d58be64c923dfc31508663492141c51f05050ac614a82b08f0b1fa4117477d862a0e6c1aa42778f9a09da1c1c3150736109c1c1474588564c5239bc3b704da0d5a390c87f0c4d1c3e4f8816312ad1b7e43584ae8d9352dc83b87f68d8b0664356c7350b291a6e3ce92c6852317dc2fe85ff0bf20a4234cc43327851a46289862483530664807418393c6060c4f885a312ae0a344d1418388ca118c234872f23b6354c2ae85cb12d2056c0c1901112ae1fdc2d088fd13ea06a42c78a050e6a19be2fe95c08cc3058cad6463f8332076c12a80ff026118d63d7851d0c6118b6399877a8b0b10ac9374577885243322a8c6110bda18b22a6c2d50bc914fe21a93628a73172c2264537881a45da269d19b0a8913360cf81a312f1130e20691ce8353184c0d4448b88ca118c2e180ad095d11462d9913087e717fc210958887e327d44ab802b004226040e781a11ea50ec60b18d5108ca3d6c10c851506fa3d743fb84ed110d0df60b1846708c64fdc1168409018241ac4da4373886a40aa1b2c4f11fcd0d8e12d825d0f6d0d163d29510865714e4443430f88ca118c17bc51f095106a6232846903510a46232846912f206a44c1428d88ca118c05884ae85071194231938684ef22dc13b427d8816115213bc5fb0c4509a620f844684871774a0142178d124682104c40f255d080e308862c82973e7c78181211e8904ee2078d968123290c0628b0680df19b42a6406d9ee63dc430e8f7c80d701ac7b7856f1f8d01ae2b6856b1ef5001e2798f48800b19bc863400184be1e0c3c2806b0002118c6e0868128e657341918005000e0244758806d1cba052c299925d1d6a01bc23187850bc60fe42ec85d11c36080c24c870f197a04ec75e42039c363a44aea914d11ea3af434c8eb8829702440028eb5012200140368e5d000e3ac400095cd00d6052c9328d6903d6080c75c869b0d3a1a6474895d50f7e3af2101c09100d6052c00094731b821b6c39791ef24b9052e0488005000257343428ebb2346001404880012b9a01aca3983231d76199446588e30e421c0c75e869f0d423a449cc8e1a80db001c00280911d6201ac0009473064657343408dc10ba2177c1a2889d1d76156c6b4925d0a7e3ad433291ef0d361a7434c8e912baa01b475e409180d60004a3980910e5e052a048c06b0002001c0488681113a17442ef855b0295024600080910297145492e40918002573404886a10d324762048c00100d651cc8588007800e00146e54069a1e218da003c4a1000100160008069094a0244003800500d60004a39814b04061cbc3bd85df0ba2339cae686a10d321a7c2858dc10d5e2324817828d23de1ec43d78e010a1a2f045dc83951561080e00095cd0eaa052e048800504860002048c00500d20004340806b0ba2177c22c809082530e84858400580d600046e0868108c61e143c1925d000a01be86f923c800b000492e806b1b8248f4000925d00d21294002806b1b8201bc36a8ec480df00043408069094a) (q (ReplayFast.packedGroup 6 0x3f643104341916615e41a04cd38272441200cc019205904ee00c813a999f0064ad14ccb803247fa664c01927e1331e00c955c86b300641ac4cc380324a92660c019208d32f600c916a997700649144cb7803251aa659c019284d32be00c91aa99570064a7b4ca1803253e264fc01928611bae00c86ea915b00644564c9b803246ea64bc0192735324e00c9156992300648724c8d80324782644c019252126be00c89ae990f00649174c858032365a641c0191991300e00c8d40941b00645064bd5803235d25e9c0191add025600c8094979f00646a54bc780324bea5e0c0191ca52ee600c8e289763006471c4b078032392a55bc01926e52ace00c908e940b00649c149fd8032424206ac01901a9234e00c9088903f0064875465f8032197a016c0190059022602f81e10111023634680610cd200d440f919511a602341c991fd24fd234e33488d2903f1a34334881e8f27184c3a7879293eb04b492d48bf829e07e402388be93e3216c4f4c39128ed278e1ca945693831a2c8d249b58a22404a4d1c41d080608c43e68f192555122e1cb848a845b058c1164079803210bc15d831505f649b411383e327a600b403c9482931f0fbc1f083509303015c6e0921b240d255e00c80d72a9924d600c80df2069224e7b68eff03b63d623c6c78d11262f3c2d08bcc9127168c2cf8bd48f1b2acc55b859d1569038600c80e100b1186e00a913888d3172c81c4465873e487a1bec38f28fd0c3e27d91e685430c24a0b40198032268a146c51120b500661468018843b10c40da839f2461060e08893668043180c3bf85230c3e22d447e888f0f1a1e2c2bd83d10439006630d80192242263c4fe40198542008400c859b0c36060a010c95700420df400c859b08ca11a42d089c1140a27d41ff83970bfa107c223885111fa1b14ae089810e6a440200cc61b13c6224c1878935083e17f400c89b5139f0c242008fa4803335544d180192996255c2fe88b511fa570439a9025139e11942348d85216a27d44c086150b5e163a4edcd551f4609a24ead1d5116d27160888435211926b61ff89ac8d8b409447e900f0d8a57024d6c397088d24ee1d0929c90cf10d495446578eae0fc21d8c61506e50df630d89e2861f0a841be83b10b5e0c3a1d8c021076222d4812895710ce26021bec51f02220df21d8c0210c360ec42fd86250c46142c49d4269880609a21bec65700320df24d2c4f11fa50e6e213839a931710a4829461b8f62186a4b9c0e505d125a628f86fc928b067c1f946918bfa1a42493c40927ed0e6e1cd92309227213c8094867940a27d4430c4251a351fae1de82b48e1f1ec43bc44538f62114a32dc42d0f290df61be8fd109fe3d0a32bc01906fa13c42798f468c9b03fc3f54635a93647aa2b8c40f23d5119e3d891dc86fb00642328fc11e8213d47e2401980320a8689089fc85070004174402b8b8218d200cc37d054200644c786db11260a0c01585fd13223884312897313aa262c45a870f280241dc07f94b68057264449340198f624b1c00c4027a1323e6a00cc46708560a84141857106fa195c326802b00321bbca5386d88033009c00c80f5122500ae233842b04460a841be802b0032009c20791dd24f61bbc32d80f721b656fc2e585d10be240ac0c982f9066d196e21582230c9a00ac00c865b108a0aec17583fb1ed6546c143446788ce0a0c44985fd00421b6c43044678506224c2fe857108c61e744ab89691276235c95889c085430a84233898e85430a0c44985710db60a844b98435128a24ec433497393223884212897285430a844cec7b104112186430862485431b6c449828306fa26444ce85710032009c71084251302372c0888145028e0a8407d499d86fa0a0c44985fd0db63884312842513161c3c4b9899b82225002433c283112617f41be86db0c3e22d438788fd0c2a219a4ccc0ab29c9265e1df927a93270e9482749918f3e55d2141c37d0505263e01083b091270084502457180422814449850b0db63bcc2b8498b883e108c4e2470f8efe1b6c45a88b711fa41dc3c7878b07a2107c4ea89db096a300c28045718bfa1dfc387837d1126142c36d95751c4218944ea897307a2108c45a88b7138a23f483b878b096a1414280888301fe15c4a0089da8fd3102c3f449798bfa1e2a4b7c8b72025256639a94fa925f108c71047218e4237fa449c0210e1e0ec2330c5a30cc11c3e379861b8c66268a233d49d13450df64d1802106fa52741d844638f3a08221bec37d097e119423384630e1e17cc28a955b09c61bbc7fb8ffb200a1a2c333861b1f0e338c91580371e260a949cc8fec8e1f0df401086db08ce118c50285fd0a2a25a47108625078a109421188b71302273c3e68231045e030427185cb0bde40c4387480f85aa203a30dc667008648aa1bec46708c6142c1be84e12ab6139430d8893243225a444980c10b96008436d892f06e704441b94945822240aa49dc59b2149186e1be85538f3a41ea1bec37d0a16224c2a98968876328143cf89e286fb1b541be83b1004228144da84090bfa142c23284630952166c311935f116e24d43e68231022203040a243b18c36142c11490a50b5e170c2dc89f512ae27c49f3852307610df6010850b140a260421290a50b5e170c2dc89f512ae27c468d915d06f924be5028981263a24044da87cd2b39) (ReplayFast.packedGroup 6 0x440e94225844a03541f14bd98f3e2b7a55dcbb716222f745ec8abb128325046ff4ddf8576206a6edd47309c9375e2018fa49a2f184c68b4dd38e5e48126d8c7a50b7a49e41d687510dc21b9465b87749b2f100c4288853204a1f3480781df045d363e28d95b4993f0e8464f4d3b9a764b7a6bdc5ef1b6133563d78d8e8e8b167466a42e180020b82245c3ff0915102e20587449aeb088c9d94d7380c246026b3c393295d345e0de94d88503011c1404d138c2a345a3cdc4370f35337600a8d128f7f0e843df43f787d20fda3d3c7a719b934863678ea0999b10249884c039c5e300a5e0c42f1781332683293bc993f10bc64f4c8d82fe4952643c413199127961ff937693730ffc9bc49af80024f624d4c3a1190d269eae69268867f000419f498d87724b324c5c421272d26261d694b887ef0fdc64649858f4a26ba4a1c8b5204a527a38ac31d0e2924fea689416927b1074150493788024bba183c42d0f520c1a432c51b21711eae8a78d212389197628d86558dd21bf2327d3a71b8221922e9c93f0c450ece0749390804b00944ef898504c2262c4a1898d108909964d889e4804b26146cc87ab04ca08a449e801704c6097c01283b307ba174a1d9c265045224f413082630602193c890840304be26c436a82ed018227e49fd8231083e1f341d989368c9f097ca3382ed0dde1bc47f18f8d1e663f540958ccc84cb1954327826104c61974132896504421054a9f8989060232444c6c6ef1bdd26264d88261086a25f44d483ff137a49d44cf493d84c6097c4b98965080624f44dc93a910a2214c42c90250f9a213c4a989210bfe403c80881df0c4524f612f826312e6359c49e8395072e26344d389889adb10dc1fd49a984c219645004973882a25ca4c2c9a91309196632c93a89353366c15389a89ad30e4418995009ac71f341d9c8b71369047e201841d0bfe0ecc224811f241926c613082631361356e184938a928710a44a14cb1883e32c26a8c407191532c63cf958693db167476d49b1886e35b24d3c411074235d24a0c7cd116e343a49cc7a519e1248689089f8922b147437f475f8ece1d7c1ab4911a6da07ca472c40304c6097ca6e823090270e746a847ab871e35ca167c21910a2214c42387cd059e5672381c60f0f551966428902511fa371231bc7af1ac50a9e6cb80170052097c01286590e0652ec07983b7031a204c31b8765054e23947b18f611eaa3d9478d8673196248ea472c9410612244449081611229204e0148017031a097c7c68fab1ece35ec799470384c2097c71242a7854e3e9a31bc76b29750a9e32c8029002e06347ab89390a66097c7c1832d054e204c47286368cb319641db94ba8cb3269c4f685330cb21c0c498830913611c0ea5d825f1f563e9c7c187650ce63ea47d087030e36238c6ad49a79b3644844d38d6912a627e4a5d83ab139651dc42890251a5226e64dc897c93db1964890826104be52ec1578dd30ede27b4057893093db26c44fc895313da0c242d18f9e9ba700a400b819304be44a44de4659a976193c32e87330a66005c12f80250ed619646eb80f71ba5375e299847904c2097c7c68f951fc6484c7df465984c2097c1578dd7027a039c32c86fe9baf193c32e87330a66097c6e9d16f0aaa3e347998fab1f7e372e1698dfa9b9317fc85a4dc5904e513498e4dbd8bfe111c9fd885110b20304812884f0492189407f8da38a16050a4dcc26104c610d46d149a787fe10044d349638bfa1e3a4afc79f140108ae062822a9297168c311493992be24e44a5495f92be258c4dc4db5877a52ea6d8c51520a9366e3d88d9a9b5b05844a94da382220bfa6cfc51b0291250e1318265081a54fcab583fa9273250c0b489389b3b0ef43bd4d9b8c66267a2e9c5d32a7d258e0b089629b33267c6cbc3c1297533de1e08cf69b2b0f0405595429b271cfc9754d8f8a3a1bf26c5c73f1ac9361e38b833292bf058c0b2895e9b0318140d08cfe9af70b4c4a04d79880e52fa6bbc61329c535d600b802904ca097c1a983510e5e063a4adc95b1ae752ec4cf495b8756267a4a0c9a7128205844ad4d7186123c826b7c41d2a4535b637483009ad3254c4de839713bd359e1c794ba9acb0c4ca704d61872254326aec3912a05355e052826f05551e6e374879a9aa30a548574d4d8192031c58e4d4b860a2f4c17f4d498a1a28e2440c3051102326a00dc01b002203d26a3c7572359132e26582469a870a949db4d41862a0e7c1aa4d3f818e4fea69ec435200d1b263648c8a8ff33e6c28887f89a73144cade4d358342168476d4d31886a04441264d2b8e9a1bb4ad04d01886a3402693c4b50a1e1f9c43c87cb02621344281808508d612242574d25a90a20044da4d218212006268cd02b27ae321268bc52f0382164a689c023003a331a687c5a11a4513b63bf84ed09e2220c480878a9a17100c06292b32b3934263cf89ac99eb1e7c67a4d078772083a3c2c4030f0a09a2681d025201d340630890070032094267fc41d19f750541234cf78156085267ac41f1a190b960d093de85c30b8417283fa99e7029c04d802c99df1d5c0de93dc99d702e4026801899cf40ac1ee823a8ca719441d083150ca6191c5e04ce19b82552c2724cdd8ea2359a408c6b70db11c2e02e88108a971c2c2a5873299b31ebc37e4cd58a4617e42be48b38bfe)))) (q (q (ReplayFast.packedGroup 6 0x45cc21790d70db100ee0028fbd1fc2199c465907308ee14cc46490c9094e12747ee8fc70a8237e44558fe91eca3dec0fc88bf029e205c7c540079fc200147de803d00863cc47c582a519c63f9400384c71fa6129c24e813d1fba23fc7e34007800a3ef47f08667007a3cc40218f8b054a338c7f286ab119641cc0208f6524ca3fa4238853b0a8e3f74359849f094e3f9c7e38fd305fa001a019c0051f7a011402380491e623d947c5853d1b9500c67f080051f7a199c9cc400b800a3ef423a8df9098e13247b28fe513ee3cc2004c5c3042900167f080311f16002478284a31fa612947ee800b1f8e1a2c00280331192432445584f31ef63d2433a8f9304c233ac7d48cdb1e6100ce0188f8b0cd2002c88e8fc680630024782800500623fa42aa886f19720d3c932901701620642018c00b1f8e1a2c0048f05094a3f740188f7b115621c446891a28063002478284a31fa6002c7e38de500e600c47c982a5134e1a741b2403180123c14002814f03f200c47f4866500e6002c40c8fc68063155440b400b8012126478240099fc200140048f9300ae3f1c345803110de3fa401984a11fba002c7c5895d22fe07b40f188c91f663dec864807f06f6329c856400b800a00c401984a11fba00247c980571f8e1a2c340800b03be497403f8fb30a6609647bd4033806200247c98057010a00147e984b10066153c92e8f8a806300247c980571f8e00c47e980331f16002c03d8006806700247c980571f8e32d47d44031800a128426c84d71fba3cc47f280331f1600ec0ec81e300623dea019c4d509b2128423d847900123e4c042800500aa002c0ef801d00fe084c47c818e8013002448f87d0801300240194031829e015423c84d909aa23e485f40098012001434083431f5235cc798803108f213640788fd303b24a3a018c25f000a00241a183cf1fca198c7d480671e9233ac7bd8e1d11924324346925d0a9e3f746f988ab1c1d00267d48fb3010a00140048f3100623e4c159868d011a35cc7c5838b24ca0172018c03100ae3f1c031928b1f16002c03d807f1e923dec0f08d6a80130014034800900af020c02b4069810a3ecc7c982b3011a3e2c12f92651fd219949ed80671ef633ac7a440099f8e3ecc13080091fce0bf47a4812109e601a47e984a11fb9002e7d480571f8e018c3458261000a1a040ef8fb300163cc4018812702ba022c7f2838b11a2468c7f4886f0daa32e2005cfc70d1602140058f7b03c2079c7ee84b109b20964299925c83cf1a2c00284a11bc23f4c7f28329251d002e0028055029e33ac0168f49024201a47ee854f03fa002c92e40699f8e1a2c04280050b3607b4258808f09b20e2c437805d91a2468c7f440098d1600140348fdd03da11cc46488d121920e2c45584ff00123dec02e8f4883bf0a8c44e40698942269202bc0571f5101766758f3080af12547e98057092e3f744fa8261000a01540f681e31f663dec0a78ddd005a10d464d936a80af12547e984971fba001402b8fb31f5227d40f18f7b1bba0fd421a82fd2055015e24a8fd3092e3f740f689f51f5100ce33a8f8a8017385485f40059f523f8402e8f49001600cc7e380050ac6128c7e980571f260bf41b24057a28e1a5a002c00b094a00cc7e3800b000a3e2c34080571fc201a492e81df0d5e07a446441df9fc23f1c7ee868b1eca079c7bd806b1156077c43888d123463fa422c820f1569079e143828503ce480412f87770e4e2ee491e41e79fba02b46f7878c80d33f8400580331f8e1a2c0028f8b0d02015c29981e7055211641438fe90646199403486a683cf3f8435788c903ce07a615291f31f25079e858828680671264005cf0500163e4c0308fe11eca00cc0f38fd3025a49620f3cfe100ba3d240028f8b1eca00cc0058f930d1a018402b88f70b12198c7988fe509ba0b9c669400b80ba3d2440a8fe1238200147c58f6500163f4c24a84a11f8e3f740319190801704b42788257011e3f1c7bd81e724923eca002c05d1e923f847b2803f006a19a47c987c71e0a00147f28679103a232c851925f00163cc4163805109ba334c4088fd303d23f9a40ec0351f2620747f04005806a3e4c7f0803f000a428c465881da34a1a1c40ac2fd1fcd1f1e7f087c72146232c24c89c11f8d1f1e92f800b000a3cc41638fe509ba44fa02ec81d0f8e3e2c7f08f65007e0174385928b102a1f4c1c58f311fca428c468867909ba002c1638811249e3f9a40ac7c71f163d9401f8005102a0e2c38547c79eca1f1c019881c8f8f1f1c40ecf0509323f1c27984a31fa51f1e7f08f65024235ac0f381db1f663dec3e38f9321aa20741c590e28f8f0dec151924900fe45947e3869d0f8d35ae6b58e0f9f8e12544fa8fd29ad704840ae84ff09e6384a3e3c4ff1fcd19d67d48035806a3c147078fc70cea12647de46758f8e19d47e947c78f8e3d2401a8f051ad63f849078f308f8f472c7f04675806a3c14707849d1f8d00d67f080351f7a19d43e34e139fca3f9c3788fd2806b00d47078fc71fc219a424a821f1fa5247e817891e9c1f3b1c7f04e0da3e623220f4c68704c204b427892470d563f1c02f88d11ef60e2c675808f1eca07a484185871fb923fe34588ff234223247b290c9050222ac7bd4df383d2078c7b28ceb1ef537c63a5831d070d37be28c91129bc3153c7804bdd802a) (q (ReplayFast.packedGroup 6 0x1f24405824707a622a23ccc967261a27323a0c46108be1dfc30188868d57118422e86aa84071ebc101470ba63a1bc627a88268dd717b4991466788c2117433346b7824200b424285588d67069c73e82530af91ac62b78d8c8cbf197c4bf438b882a405406c844d01d60e2a32fc1030cbd1aae27b92628d2f25544f9869712fd1a7691285448d2f18142c482532b1d1a2e3bf846108be180c4428d848d0f100c1cb8681a33237fa33cc1a313c919d6240936e8cd70c549d64669862a0e7c708466789ee22442be46638f6a529a317c6110bda18ba32fc45d08be182484d82488cb7402c041465388ba117c28785028bcb086c230845f0b92202c12345dd8f9a4fe2149c0af0525176e05682108b2f12e4090458988c211740d0857c8aab1854969454d84e20ad22a3c24104a90b7e7688189082650f416f83508a83065c546453d85760f7c18d82eb2066013c0164539885e0a54180865907de0e3c96544ff8d2213f643f8d5089ef117c230888289d710bc99844df88f216ec2f7817d1d2e1ac429580db07d612ca26bc515096513561ac91d3017d13260b68358898f19948c644c18c220a9c12844a1884e362499b829507de1cd4a618300893b1b54831449b880232c20c6c02d031a064c06c951c88f7105411d447582220c0a239c7a90cb5080e2e0820284d7429c1354031826e4f3a00bc0170061089600b822488e3005c6d84459802e1eaa1fac01719d50fae00b8cf28717005c680437b802e194a1b2c0171a3101e600b807886b3005c49a4345802e255a00cc017003104ee00b813a8653005c6674325802e332a173c017190d0b8600b835885a3005c65d42a9802e32da153c0171965099600b8cae84c7005c6554261802e328212fc017193d096600b86ea84af005c4564241802e326a10fc0171911081600b898483db005c4d441e9802e32120f3c0171805077e00b8a0c8357005c5ea418f802e2f1a0aec0171781054600b8bb8827b005c5d84139802e2c1a097c017156d048600b8ab281ef005c50240f1802e27f206ac01701a9023600b88d28117005c5e74083802e197a016c0170059019e170828480af35ec2ee9448804b08d411b83dd003f172c128401784c6005c12f802512e62484045899f1b6a365402b801f22a1015e30c8057054e277a012c08d133e005c0458921004a36d411f861901060984131825f054e52ec20a82e9071e0abc0608f831f1e3e8422580850cd2215c3f38067025e24c2046c99f1b6a277a012cdb513be36d411f861901060092045c9b1133e36d4a5d912107820edc1d5805713be28044e5897d137a254c014c3ff13c5005e6cd8965011a277c4cf808b1b32005c01480f1031a26f40128dad1ead03c620180250892214c3e682a708222392012c025058e0a9a046d1211362015a045c95b0116106c20f89b113a1022e6cd89c308460992041c79d12fa4a6c02b406f8826323a034d0b5204e4022031c3eb0bb61e62030c5bf0c61017e30685ad0c6d015e02b89f880bb0f043bc401f803e00a41a2405792be277a02ac2711c55010e6398c8b169901063cf8a8e806f45cc77a40358dfa1adc37f403384f2330a018c115022600b465994f280170acc02482ac800f097c160802c800b3ea40058f93000e3c140028fbd006e00c4468838b0e163d2403d80351fa612b4259812d0d4600ca01ac00b1f26001c78280051f7a00dc01888d107161c2c7a4807b1fc2232c83990c5097e428c1308de51bd200d4037854d1e623e2c05c813921de013c21a8c9b21f203dc17a841507f6054c0a8803b8a72094201ac50b00163e4c0038f05000a3ef401b803111a20e2c3858f4900f63f844659073218a4a0c46490c904c2199c6f18de71fca147c3788fe70d0e00d47e3849b1fba456c6fc8fe91eca19dc01d81271e6243bc6758986807700c44659073000a3ef47f086671bf23d940038f05006e23441c5870b1e92428c0058f9304c2023c9218df31f663cc40ef92951f1500d601b80631932022c27e84f70a46049c91f40338116017c84285871ef500c63578fe0801700147de8fe10cce49fc0038f05000a3ef401b8fe10cce087c7e980311f8e126c7ee80351f16097c03088c911a240bc1c590d524a635cc7a48df31e61001e7f080051f7a001c7c9927d00163f4c24e8fc7000e38347c9400b80163f947d480071f2600d47c5804904be3f8434680051f7a463c01891cb1e623f1c7a4813701720f3c1738077227e446426f8c8680173f840038f930d1a00147de86670d56232c464907323e63f1c24e81ab1fa5001e7d48fe1000a3ef46f28075000e1a143458fc7093a127c7e98fdd0066002c7f284c7101e3e2c152886b0cfe3fa48e4866a80173f84003868b1f8e12747e9849f1fba1a1c7f380051f7a1adc35788cb20e6428c85e8f3100163e2c0218df50bca165c25f82c71fd219dc36c400b854a338a003c007000a3ef47f086670d5648ac25f803b1fa6131c8c78fe51e62002c24f8fc709e63d248fa913f05ce3e2a005c0051f7a3f8400386670d5600ec7e9918f1e6248ac2638fe50982232c83984770a66428c25f8fa91bca379c7ee84a90a8214d46fc8fe91eca002c7c585e504d622fc8fa82c705a20b241918f7b1e92237c3a08125008202b40588205145e3ecc1928240808317941638677008a13acabc8151015e) (ReplayFast.packedGroup 6 0x197c11d906707ba0f844f0879f135a5314428465f818225fc212821b0bfa1dfc22d846108be197c49980e71262279a321c64313e616844aa8675a676030438689e10f3e17f422d83e513ce24744b088ae8c87166c05d45878be2071c09780f10ce9152e2ce894e89bf1e94102847f1f7d134e3d2877087db147c0a443e58a2a137a05ec17b242e4c6c1ac81bb01260832012c02526ca05e40b68458817718546ea85270be2088405e9029089a156411b872b07ba0f94240854b04a202ec09740bd8c2a149c0ba8187070602f4097802d092215521c1c6150a4e17c4110824f2056339c09783ed23110436378878e804b06dc9b19365004a0f9c1ee810d089a54c41ac404d809a27cc4b3838311ee16242fe877f0b0e25fc47b842509a625542c485fd0efe23942f2879d033e1e622c3c45b08ba18542c3864302b627bc40e869c8707134c47b85890bfa1dfc4f089550f3e1eac1c1813b12fe26fc1c783950cd6273249ac51b028524ae22d84610a89134e495879d09a64b1c4f04931910e21d4457492b809a23dc2c484d30efe27cc472897f1b662782490c4251c31134e47b85890f3e17f43bf8967009a27cc26987ab027625fc1c7911a89a71e7c2fe815b02fa27bc22d846109a6188a48fc7b12101161e30a845b08ba161421595bf0172094419280511f76161c7db48ff87ea094247bc04d1196280a472c46108be086c2ff91e691bf27cc469c30713c1232e4f988bf8c2622b63d2933491531d3c49c489588ba117c2fd8500911314bc0e0817323651f56372879287a3117422f83298bf6140a026c967009a0ca41e887d4902f0efc2e1870e8fab448422d84611266279c4fd85130bf21f540ad817d13de56a42a247d5a24227ec2fc851308b6117c3ea8621116e21dc26880c91366105411a47d5a24227ec2fc851308b6117c40b43d1809a0f440be823926760f7c1ee80df01a61f5489089fb12fe17e435989cd075a21ec40c820a90f706bc0dc8358903302ac4d047d5998a1164132824c87a3013419483d12242116c230845d0faa056c0bc816d12fe27ec4f7845910f615148e289cd1112280c447873f2a591f564f7912113f625fc4f387d501be034c1328d308fab117422f8237046a00942e583dd033240ac07f850d11290f4619485890c0a0f4445a89e7092f143431043d18c0a086c230845f110e116c22e84968653013489085f3065234b483480e704761f54a7f83df07ba27ec40c83d088b3043422c487ba6ce1f4422cc10900590f462fc815b08b6118422e897f13de278422c854514061d04444877f07a2223c39a873f0afa27340cc83ad070d20662fc815b08b6117410d89ef0d3a125e6dd8dc3092e3742194c04d103208fc194870d0b1224cc4f0841d0cbf144432f4819865225fc407c17d047253fc43d43298b1217e440c897f13de24cc8fc901729fe26fc4d98405101e273445489e10612106c7d283290e8122a6a7f85f308b6118422e845f236a419c0ad80db0a8a09942888889233e41dc07f8502901f117422f936701fe144440748198b1217e44f789330d6620644e646b388c211743594819843617e440c87350d561dfc3a88a029033086c2fc88a907a62064455d2d9116922a62fc845b08c2117c44388890a861c5c1d69178910b0c2420e92ed282d21ee99d83df01b63314132802d07ba16f4999824c904310d4120824c90331444310469d88b6118422f869c809b01344aa46a78fa210c42f8824d205606fc2eb835909aa1a9a3e8c10d26c11eae230845f0436479a38ec40f257d0f462fc846108ba54b435587c907a24c9a333c38703b70f7c95f404d809a259a09dc46108be188c09d88b5079a0f2c443404d8b12199c0ed804d13c227bc0d081990e3a25fc8a887408e3b17e41c1871c8e831e7c501438387fe0e5c09dc46108be174c1e883d323cd013620781a10332013422685f1103225da026c199034220842fc845b08be01343a09069027625dc4ba85f120ce03043d587d0827706640d0804d081e068c8cf838302764afc4e3404d881e061c0268977047610ac00f47418332068441081a30bf21d048cf897e8fa3188c4b084d08e83117422f80ff070604ec49585110fa2189a1c1c199003a01f403d874103260e0c4e3474188b611743a048218f3a21ea3a0cfb70a9e3f0a333c5890cce259c3a0879d104221ee8ee897e90e31e748ee48218e82076c2c489670cce1e7422e84610bf215f444c883f13c21e7c4f7897f1406375430b930f19e226fc41089cc8e83162422e84610bf215f43e488b90c451c766ea89be8ccf117423085f90afa2264405821b048e0f4c33346a781e245ba321c40f08560d922c4d12113f5076e2c488710c061dfc321845b08c218f431c845d0e82199c44485450a8605940ed871d11c6232c43d86a7110a125c24c8f14910b3c3c2528ffc90f7116c31e86390d4e3fe422d845d1fea127c786487188b6117440ecdcd1b7e125c6db48198856007c8da4817818225ac26848158f3e111a3d5d1210a1a25ea2c4c5890f5520461d09230901f18843e8c87b0a0514268e185088f8f021c7e447aba242118422e89fb140625fc2fc87ab0c4622d4447857d033245423d5d12113f6116c230845d0f3a33c439a952d1122222c2a2815b02ca26fc102939313411626230845f043618140d085891132))) (q (ReplayFast.packedGroup 6 0x1fc0e9445d82a20c1222dc2bb086e1ba4640905328561c44350818f20650f4618a839d25950ed615d842f05f6408c8548845053a063a1cdc7b5041105d60ba9448821b409447e810c84a710541368e2b05764fa4822817b076a0d5c1a883e7062e0c6433b902317a6320a012c3d1004a280a09dc8b51239009601291510f4a04ec678424784da4c0a012c02512fd04ee129845d0f8d009612980250b1217fc27b824711ca188c1e988b5116e3b6c81287cd033204ec4f0845b12aa06846ff90b513e626fc4e687590735116e2c48253048e239422d85bd1ba104ee012858904a6091c47283cd0bfe188c45b87cd045e08c41e98edb195a04ec7d281dd023a25544998819004a1624129824711ca116c1e685ff0c4622dc3e6822f02b60f4c76d8199027607744aa838f2941116e012858904a6091c47283cd0bfe188c45b87cd046203041e98cad01fe27bc9fb895508be3e9408e893308b626cc6fb89e71342146c230c0ab0285116e012858904a6091c47283cd0bfe188c45b87cd045e056c4f7870d137e222c230845b0a861c5c22f813b071e0d5c13689a088bf00942c48253048e23942ff8623116e1f341e689ef1116118422d85430e2e1c344df822f02b613dc4f0877d139a1acc46f4247848e13dc26f8588848f091c4f988bf09ed091e22f83cd0b3616242ff8253004a091c40190250f9a22d4118822f0c4a03040ad850b28fa176a123c45f0b1216844aa856307a613dc2ff845d048e39f40cc856f139a0eb43a88389232e3aaa22fc4f70b1217fc012821908c2117c2e4880b0c72168473e895508e2273231cc0250432117c23085890bfe172440584f713e618e480781991aed18e646f84f68bb724744f344f787a2280a1ecc5bb0bb50f461e881d907b218e21e8c9550b120094230845f04a61dfc10c85fd23ce168c27b87ff1bfe18e431e84250846190c4bb83d11376271c0e487570735190e01284f70ffe0f14117815b0c72190c28489be8c87108c4e646418e5e50ba31ec6390f62118422f8589004a4dc448082530bfa1e3c36d88b70c4a142c37e46398b1217f4129802508c2117c9b888b70c4a1dfc10c91e709ee1ffc31c863d128e190c6878dff13b226dc397942f0a1a274a31ec5890bfa094c012846108be4dc43bf821923ce13dc3ff88530806107c223901103d6255231cc6390c7a16242fe8253004a118422f9371116e189440189010e1625c231ec589004a118422f9371100618f40cc900f12fd18f6230845f0b1200949b882530bfa107c27b87ff2022056c4298403088e0e3c3bf821923ce166c10746398c7206d4698858904a60094230845f26e222dc31e89b5124918f62c485fd04a60094230845f26e222dc31284f70ffe214c201841f2ae2112409589328c7316242fe8253004a118422f9371116e1dfc10c91e70b3613dc3ff88530c7226d449289230806107c22390110d160e3c0ad892d123206dca5146398b1217f4129802508c2117c9b888b70c4a142c08888fa87b34b444aa425384a60f6450145098e5e1df21ecc3d90f3a4b4427b87ff004a25546ff92b1137d13de01285890432118422f877f0bfa17221ecc3d913c1094e2c485fb04a60f64469425387b21e1c34e84f70f46242c46e89f312fe162432086b31cfa094c30e88070f96458c44a44f78f0e1e74012821908ba117c42f8cf101fa1d3436d86ab0c7213dc43e85088c7318f431c845d0f46243c46686a91d311aae842808700fa2652129c5890bf2118422e82528d3b1e7498289cc87b31e742c483d9083a106c3a0897f1a8a27321ecc5890f3e1a743ce85890f3e0f64355874113de27cc4aa859d0e1a17e44df83b909b62734359897f040a1cb4902470d804a51e40b487fb111a24aa355c5890f3e280c3ce85890f3e0f644f989550b7a11c44e68697137e1bc435583c113411bc63ce8c808d571cd4a3d8d61040a25fa34bc3b91ba50f662c481d90d3a280c1ec89f3072a16844e68d450d2d0f660ec80250b120864230845d13e616842fc869719e2351439a89cd2a5a1aac0d1889907b220fc1b7469d917e280a33ac7530e92020a32fc2c1054d194e28d81448bcb0e9c88445838806069c30284ca8a971d643cd4025a24200944fd43f58856185447f858487071054072823c846702947448099005907a61cb8d6e830f08cc0c3838307ea07a403e855487cb1854097825484a7069c73e82530b0505063bc826320f5013623c84d6804b259c02683e50bca050401243d187a2168c2a543d1929a16844f5414193de168c2ce895513e60f442fe877f08c2117c28a89e70ca6220c10d81408ca721f432f865287a317f43bf85111b8e13dc43e83d10cbf040c0a0c53f12fd00962f285fd0efe0f94026846108be27bc49985a30b3a25544f98025015a25fc10d84f7110e200c43e88750cbe279c0738517028203fc413465f88b622bc28683d1018203fc28f81408c87275c2d189468bcb0f942f2804c81db036c076802c8bcb280c26fc9ef0b3a232a1f2c04d0c86280c26f89e70cbe0f944aa44df8cbe255445f847113e6273426f861d1a3e116c22f897f1cfa200c43b84d101824cea26fc70d13c219d423889cd083622fc4f987a508b6137c4bf81a71bda179233ac5f90bfe27cc3eb897e8cbf16844654643809a17c46ea89bf0c8625fc212867512aa) (q (ReplayFast.packedGroup 6 0x9c22f811e843f101c118411f98f6009c5458c5f0576087c5cc85b518fa1e7c1b3869118da405c5a3811f13450d9e3cf85ff116a230481288fd298a216c80792f9085e112c1b38c4c8b6b31ec545802718be087c5cc85ff083a0aec40d80ff0492200c81287cd10a222d42da8b4708064d4c2248c6d0f3a1b5474245b5886e1e045cc85ff05762a2c1109017082a31b41fd8513210e116a10fc5110bf6347c63e879f083e16d4636922120b62d1c1ff821f186116d680b8b47080632c463e85fb20b6106c2fa8c4c8abb0aec206906305d219ec44e94730ab906060c0820e8aa320842ea816d2361143e119938889ef1054a8c4453877e114a260c40f0881117e2068441877e439a21ec7c10c890e6e3748437057650ac90d437199021ba43a68747045703dc37c4069936a2004a114061a2ba4d32013ca8b07fa009c030851900d2317c1848c0f0daa1ebc37f406995da1c0c63e851907361ed422f8b471732521440187cd25ee237c6188c0f02c2101c115406195160ff4013806918be146421e8b9906e21e7403043718e0631f420f92ed0892505c2018370887b0ff401385190bd6184421e879d0b7e18aa21ec3fd15da009c0348c5f087a1c0c63e841f0892214c3e686110a321ebc27b862f18ea4fe45a3443d880610041b8cb47202e303a034ca8b07fa009c381845f18fa2e64a4288030f9a0e6c5a387b525ee16fc61887ab28f231d2013caed07fa2a2c63680690f3a143c62f80270612110421e8c0f17ae1c0c63e84c11732182c0819485100e20143e58839296e1b6c3c494cb189a067c1b88d65051649d461844c18612303c1c58b4726a6031c3fe88791d521afc48a40279516143c62f80690f3a31b41fe84c1173210740138c7d0c16040ca4288070f9617b4a5b40278c1e4cac36d81030c12009a260caed1516143c62f80690f3a31b41fe84c1168e100c9a987cd10a61c0c63e841f0d0e110c618838f072a147447b8c4d006a097a260c43507fa18445768a8b0a1e317c034879d18da0e2c2a8862f1a7a094460784c10b36142c07f8199019230c409983970fca124c0f981650b6a31d2287c069087f1e7431b845680d32bb41fe8a8b0cc6317c2878b9900d20c246078bd70e0631f4a668741189a07441ff843f033e1ebc61883b71efd01a63318c5f0a1e2e6420e8a8b07fa1c0c63e8069127e303a034caed0c1601a4388450f95da2a2c3318c5f18da0ff4111850f0612303c381838b18fa2d1c20f8d3f1af20e5461881ed1899143e545866318be31b41fe850f168e488420f841b18fa1e9c626450f95160ff45768c6d0cc6317c1c58d3d181e130407f80c91862143c1cb87b88cc731b41fe8a8b08520e6c5a380c70f6a198c07c8f3291ff181ca2048fb8f0642ca2f6c6db19a90e2e2f6838a804b00948a947c5804a1f12007c025001d19160128644918b009446247c1804a1f023ddc0250f750af615e82a686f310a420682bb06f2413a47bc5bf0ef5239620692be91bf1b5437f48dd8ece115a469c6e30551233621a82230daa104415d8e2f243642a442280ef02a249b4440469f89521a7c81e43fd87fa31ea43ec4790b72135a40cc5b91cf1174615d8415086a088c71790a927d205441828881022a044c2e8926c8faf4914209831507424bd4a238cdd05a21e66120945089a3030423584d087fb0ff454587d70f32317c576887d1031232e36d8d1c912b185c3ce933490fb144421a841f0f3e208c60782bb202e31b4348957511821b6c42d9053060a342403d811318624fa465e85d18ba20b9a411c3090935207693682fb03a51f5e3cc83fd18be2d1c54587d71033347c63e47d795da088c3cf841f1a1635e46078c31082210d415d8e2f215205448298bd7053209b40c78e2a8f331e6463d47c78b721eae28a84790dfa1b9c81e47a38f6209f23ccc3fd290e2a2c57683fd0f32119c5a347998a2231f42fe92f7186237fc3fe87cd10f222dc312879d0f32103415d84c3257e0e3c626831329b6099c17582e90d7e1b540608e0918d91e663d88c7d25ee30c42fe88d70b362f5c1de8d9d20ba41243bed3410d420a543ad43fd87fa31ea3acd2ed13591c361ca90928d670c2434ec51109350ff634e8a8b1732317c1fe8781083a17fc576870d110a303c15d881b01fe09248128851116a26b43598c31088e10441c7839500f23132386c6e9086e1e0420e85ff0f3a018c640873524f23e6c6268805204a0e540cf8543107221441b78c311abe0c4481d8c0e87fb2e6434e8a8b18fa317c3cf85ff15da1c34607874107fa100c1ff86b3168e30c445a8221204a0ed46948c4c8e83278c388cc4d299a2f5a386cc5f0f3e107457684010612278ca0b8c4d10a2409447e8827263a03fc36d934917ad1ace20183ff168e30c480b8dd518da558428986208d57268c08f812b823a04aca9b469d8d3a1aa621486e90f5a56848bb845707c24ba418083bd22c11a765cc8a8b133a1a743d892d48d3b2d1c63e8c0f0d1753549a64677a2ba37fa321c19f116518f636a907a8c7351fc45a4637877a2f5a2f4c8fd1045176e3d785e88983104c94c85ed1c6a061426090d9199246ba260c431098202e480345b7886a06d41d68df1053a0e1c2c4c18f0a79150ea7a90b4840717b410144f78b6e18da22fc5eb0a3234420a9c15308bd137e3d691dc88bf) (ReplayFast.packedGroup 6 0x19aa014c4a7151e00a4253901700fa02ec53d841f066e2a0c53383ff0b9a111c1c88a73149a06f41f845cd8bfa1a7219bc7350eae19bc484885b14ce22ac53940bb8bfa00a42d784a7202e02ec19b92f3113a17342e58a83147a36bc09d43378bfa1cd43378907031b213c0c2c91d150502ee01485af044207b42539017066e1cd4979889d0dae0664345407d840600a62538a8f00fa50346c885f10b5e129c80b8415017643f4226818d092206142ca819903961a2c50a8a3d14ce00a4539469d9f462472345ca3714ee29ac19cc50d07e50616a0687350eae061205dc07d0b5e02ea0c2c337083e19bc484885b03090cde2fe8a7714d6108c682891c80fb129c097807c857f143453f424b8a1a28420c9c4f50c4904be50a85a3150d01f6253807d2b22188c45a88c1204a216c09780ff151e064c2d793d5057e1d5c12581cb038621b215fc9530e6a092c0cc8e471479092e2ca86d709221a2c23d412fab22188c45a9025025e29f41e48a3e825f209c51e407d894e2a3c03e9401094e17f44a986230e6a230442d812f032729ec20f8185942a26b4533412f8b5e064c0c283e90d3a4f5409741858b5e064c4988d130c2a10540c2823d0b9a173c2c7833704f20ce415f41939a26185420a82550b2a4d4436b83e9092205d411e80bf05a101f69b484a704962a3c2d7841512a61cd4689807d126208d43e081928497129c12587350eae254c547433d88362002125c8890c2a16bc20a93d50f7201f4498824b067a08d203ec5950dae01f40ba847a92a7343467a842314d5227620a817b242e227236bc5cd24390e3618a838c8d9f1b5c3678082929f107c684494d897203c24a3d473095d207e3b4876f06a9178e3ae876506a90cf620a822105d20bc600093c6857f09e420a93e1091e1dc43968083057e1b34178433985d20fbcaaf898e866f071c097881f017d061644481c71262072420a8221030a0b4440f80bf0bc60cdc1fd8339067a0bc41308776926303644984733927e2b6c1c88ace8b271b4c13085930a5a1ccc3b84547886a151a49fc395072e307a49cc527055219d4499c4832b5d24c6075812e925b070420a812f0326036411e892b8b9e02fa48cc2bb1231249630a8113124a0902155c3ab0555249629792a29247107c40a83ff1769246620a93b0921f03640d84465837a1192480c103096a508c2818c41091233ba455c3ff13d106c60dd81b0913b08f40bac0d902e91eaeadd8c668b3312242cc44a7894e56ec63384a72b761eaa436c81f0d3a00b23d5c7ab094d1f962ff88ab0c491eae21290171f36409445a869118ad1df67398b56894f21b43be87e51742405c2538dd515562e4c20f86911182216c4d68b74894f405c5c9901715561eac5cb85130442168c5ba81ed17020e545ab83b713563ec42538fae8f57107c2fe83ff135a0e5c42c85d3109e168c3d5486d8fca2e32400c5fb072a174a3fcc3970b46174a3f2c4150f6a03ac11a87c180a6239a3dcc3e927ae207a3dac615086a40ac12881c104811ece2d892f28f571a445c8477da02e1df41018b8d17262e8428986911182216c5ba841f1c421b6c1ff881507222d5ca658b80836306c401644ab892212aa3d3c50d15091e560d8816d041d1df69ea877c87d716c401683eb26591236462886d09191df60bd92172636036401681bb0e8316cc68347118f0e01020c3c4150be216a423d818708991a7606c80bf0b9e11ea345c0d905cd01060208a7a8d0f16cc27b9365036e4f74689913100fa173401680b908f5198e2d981b7078202c41094637880e4e3a00ec01d0022064a2e0c1df0dca11ca0a9c15305fd165e18487f880af48546bd80572b16165a28cc1df2b41094e2d18fa482eb03ac016412b8a5605d208fc16503e5022e1d0921e804f009c968811f004e2a2c62f8309181e2f5c15d812b0e0631f420f808b257a10bca6583a919f20a545cc86db01fe408c30588270f3a202448385c1277d022e3818c7d083e17043d783c10bda41243bc808b274a1d6c5a38cd91a6e100c28c843518da4e3c5cc412b9516047c62f8309181e0aec5eb802718f618dc63e879f0256313474483a919f20a54a668d5704822e62095cc7b18be18dc63e879f023e2a2c5eb8309181e009c3318b9904a604ac5a342538f3e405c1294663883e1e7c1018b47080626d445b88c10f9a216c645881518da0e444668c3084a731b412986911862191646083ff13e118de62f8a8b023e2f5c1848c0f0c5f36ac37484370f4a3a143ca8747031d18ae217930a8c1f0f04824877b0efa1de22fac6a10eb517b614b809929c917ae1e094bc825704ac4d145b5831e1be2101c4350576105427b803b1042090413293e3205500ee0d6816d0075047e01385b50f6616d408f8c0f004e2a2c62f8203173217ac63e85ed0d162d1a2f6c41d181e4ca46189485204a2144a0b8d5f0f3a0e3c1c885c1189a2f5c14a93410ef5080e08f8c0f0b6a009c5458203168e17043d786311a7a142c9ca45eb8e0616d601392d118f6047c6078a8b18be16d434e8c7c8b6b2a2c08f8c0f004e16d45a3934d0fee409468f92d7173116d620085b517321074442879d19021d443a68747189a3e6c3fc9025019221446368d5f01ee0e442c58c3117ae077c0bd93928b6b144430b929b20621e7462685fb06cf106c82d411fa242)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31cc1ff805d271e2d3202ec01b0f3e00a400f8ba10bfe31cc289841525ae201c81288b50c42166c02e8c790be23994075c1031a4d017628985ff25ae409445a86210b36040c403879f0f3a18642d18af11a4e030481981d504c2017200fc01b00521e7c639879d003e4f842e88b4d26a6031c3fe88791d521afc717813c803f006c3cf80290bf631cc289879d0c3230dc1ff801f169a010c06387fd0ff61f3443c8831116e3aa445786210d7e11ac2cd80eb18f2085c3a481d5027a09c43958682842f30dc293937f18a20c4c2288af10e661dc40b087172a0103ae2d1853b15e235744c48c50803f10d420a801b0f3e00a430a822318e61e7410b82610e920aec81988451262007c075837f124a192409e427b8b460594310832f1066230210bc5fb030e006c3cf8029186e1a1c57883970c2a144c63c85a302ca188445c8493122100a600d879d2679008e15484d28037006c16d802327c21cbc2d4877104c209ec09e402380360b6c9f08e2f02a249049f08e2f02a20aec20893ed0df216bc7df82611fbe3f8c3b880050ef2085c1a38f6680371e9416d801b004600a40e6c96b14f500a62d485068037008c53d82db003638bc9f0897680370aec16d8e2f08224fb401487a500464f840a885110b5e0f5490d84a7246a211400d896d060a0c0c17d843522ca45cc9a587530b2a18940cc88b5116e40943e68877039a2be45c3832b17090f5637a9355031d07fe30a81b70a8d0736723895c80b312a402584b08047008c1ea8fab058e23bc7f1402385b638bc3d2802907aa4f840a880230daa233490d9591018247bc2858625116e1f34ab88a2a80470b6c71793e102a21044014802303da0c541d0943f044e551c02c40238f4a0f5401480230b3616a42d985dd151d008e35182db27c238bc15d841100460ee40ff82610dea063c85881cc83ff0b6c1dc8e2f27c2054415d802907aa104490d84a705d648d4646801b12da0c0c43591730ea61bec9ee850b0332242451e40238d460b6c71793e102a20aec014802304c21bd40c789332162123c2ca84b103fe1a92499c411039b4fb49aa40239c5e4f840a882bb0822486c25382eb246a006c4b68279060603d4435917300461d4c0e646a380520b6c71793e102a20aec2088615086a1ed4815905304f24f0491a82e90dea063c02886a3095917766aa88b7142a2a1c2ee8a2a92471cb43bd427b84f64252355c3b72161196e39889328103149c2c780812285134e2d4874f09a5141e3da8481890248421eac50707aa0b6c35586d50cb6486a355c6ab136a22dc3e689548d27107c20d8b828cb703046b195708a0f0f544da88b70f9a55c406082bb05b610443f687b487ab0b6c01483d50a0e104436a82bb05d609b4add8af28a0f0f5446682da87ab00a4add8b0105b64f8401489b5116e21dc20882bb086a38bc0a883050f6a48d413c86bf11ce03047048b40879b0c543ab842f07424a3216dc3cd14f60f3416d83d50a0e169c32d88b711821f3442d90111bfe22ac0ad8a1512e229ca32dc5fb123a189428585a715061b54a1784790bde1cac39293550cb5140e2fd84b50a1a140a283c029079a28aa16dc3d500520f3416d83ff0bf628f420e8a2b150e51e43fb87cd204a214c807824911564ea40cc80ff14e60e3ca4a8a4c85b700a41e683d5145622a454782db116e1f34a3c8a8685b7107c2fd891d0c4a142c543947915061fdc47e82db0f1d0f5653383cd8052248c1e6897507aa2cdc4da88b5116e40943e68d512b3637fc0ad944b170a2b74692942318b2345c61c43d592ea169c29383cd124600a428885fb0d2626d445a88b711fa41dc3e68d512b3637fc0ad944b15ba44c439a937f0a0e30e41ea895a92eb248c1e68693136a22dc3e68965a8f2316a349c02912462cda1e6c92318490d063498340865708642fd8c8b018e12d49f283cd065622ba491c5110b5e00a44ba892312ca1aac4da88b711821f3442d9353202251e46ff88ab02b625eca258aa712e22dea4bdcaa912e22df24bbc15124792596add8b00924725d401489770b5e26d445b88c10f9a216c9a990111156056c491852728964dfc6224923936a22dc3e6901102b6230442d88ab1bfe51e445a90770bf616bc4bd81b70a0e2594491821101622f424bdd36915a925de0148975136a230442d88ab07fe22a45a68b2f083e388440a875708621b6c1c79331161d25d6014897516461aac5ba497592ea26d445b87cd2022056c9a988b520ee23f430a85fb0b5e00a44bb81b70a0e25ec293914528921cd43378c2a92f726d445b87cd26a630a44b2841f1c421b6c91e4507a38a03fc2834977936a230442d840326d230749648acc92eb00a45914507836e1d3c76a93dd0db612242834971875a353a309d37f14e5152e309854a92d7319c6928b8c927316a4a8285a90ea624e24b3c1690f09259661b8c7928f22d324afc5fd2b0525761f98c4092b731646138d511671255e2018b4c92ab4d4c5c94923871e0f044914953890212ba484c5ff0c4a0fcc45a8d0314d50dae1b58a2714260584532489d8f020aec6b6486d882a00b40ba8179047920062868a828f8316bc3b847b98bfe54d2014c8bf00511a2e7e58fb91eba085c7e6466b833e33fa2e6c1cb038600b2253c26d20350cde06088ae8177107c45a88c11ab2216c40a407d8742) (ReplayFast.packedGroup 6 0x1f344fbcdff1bee2faa4f3c7cd13e104ee09d8b010bf64bdc4f38b7482770c1c09d8b4d25ee17fc1838c371bfe1fdc3e69025116e42d43118c510e1f166c387413b93ee1ec409d8b2f033e26c495c413b8bfe1ec44c3813a93ef17fc3d892f7060e27d415d891d13bf22dcaa089de93eb17fc21489ee92e322d445b90250f9a42d44b849f38db60d224f8cdff1bee2d6a4f7d4c5027527ae6ff8df717d927a645a88b7204a1f3485a8dff183d279e4d08dfe93c322dc48e49df916a22dc81287cd216a37fc5f6898717c1276e2ff891c8a0f03042834045828a051c02280fa93b34aec62249d7800630520edc1db275927066fb8c1487d342041f492f7138127568ee863316b1274e2d7870e938318cc4e049d18a1a56aa4e6c50d11ad23662d188d8939708649d149c79642236459446678332067c62284270eae199a4e1ca3d26ae29ca4e0c40f01ca25cc96d95be937f144c12549bd8a262002333c3a70ccd26ee3ef86bf092925662fe8dff0fee1fec47e88310f22256407549b79bfe2f924d9c94b10fe249a387c7570e1d26c636d89688e1f0e9c38749a7934e3cca4d5d10d046926a631388b70f9a37dc51549a78192554a4d2c5fb134321fc48e499f916a41dc1a443cf879e1bea4c3c427074e4aec1ef929c92eb25d455649859bee2c024bfcaf12b4e31424becb312b4e2a82398c7310316510a4bdc0a1028525de5ba8721160125d6581872116ed25c65988df717ed25b65b48df7160525ae6a68a2d019a29724afc5fb123925762008c068c870e5c9fc822f03ba3b6c5c88b6f0c862d4a4adc1dd13a9178628885e092ab1e7c4af4815883e2052328c7b111bd160e21085828ac30c243f140678cf6019a1a4c50d0ac103ae20380ea85e30d2417845c18ca217024a4c3c120f124ce3d8863c9263167469148f78f5e23da496c7a50d2d0b7e1f782de9223108c488492b8f3e276a014c3ff00511a4e20e86928fab000c01340718f4a1f52018c0710061249615d8cf8902710bc409437b885e0dea05ac1190169141e82782bb08520f8c2068506859f102416744ed8c0e13b2265c41d099500862ce80208d8b17f436242b187560ac2488c1a31b15220621a888080f3104403c49098c0a2522480c00314ad23be1ca8c4491b7100c5a047a78a221e9a46ac4030ba523161ff85d28c6f0e5431b4863971a217ead38c3e80471e9401187929067143462b47db8f3a4d4c4b480408e6717ec31040238faa1b8401146c79bee3002237c68f0efe21dc10d84b5020a1b7444187070e8610f447592f10d862312236c403202207749d4443d88de11b421e46b58bfe189445a902515be42d461f46a395ba42d461c40cf8fb6033a343caf91bfe2db2341cc5718ce2cdc5ff85fd10c518b662b8c67166e316c5ff85fd0c5919d66fb8dff17c5198eaca8b268c93100496446438b521aaa31bc40328ed18b60668660892b147c37f42c58f3a1e7c42f8af08103149c2d780810b1e125424782c48bc3143453b45dfa0560fa44958ce6858b17c42ab855905520b1407844bba7c21cb404142c589760b122eed251005244b2257cdb9095d038615d80e08a8f016c2a383e28b9f285c51f95a714e916562d186428b13123c2c4459385521dda2c4c7530d490a8e69b82bb05460a5c4738e2b02ea531c0c741239e9a048c78445618bf64b3a18ed111115d038614d831d01c20fea2a9c2bb081a440c2bb86ef05460baa05ac05b016a151e35f896c863b0c7414e85888a770a6c2bb4507867e0ba2269c5cb2295133e5738b952b4e311a23bc2fd05650cae02580470ab1000e001832b25a90dfe37f803504c20aa43b841cb8ef2072c3bd43479a420aa20f0c1e11df10cae3d8800285b70aec20692dd20c5006e2f0801a857309b48ef904484e310a415d840d283e440c9fa84910962251c9404217a09218b20e5c67f0ce9061e177867b05d105ae14d81cb0ac1006e2ef94d707f5000e001801b0f3a4cf40204029880e2cda001c01b0006007e36a8552800700a400f8c570a26000c9a58187082205ac3bf8b8d096a086c08194851006201c8128877110622d402e86210b3614d462d940d1a4e031c59b41878006007c0148c57184a061c10b8b8d166e109431b4217a696144c4ad9563171e1fdc3fe87cd0206409483b87e7116e091448081310c42078c57041878052007c001934b18ae144c20a816b0efe2e3425a821b020652144018807204a21dc44188b50c42166c02e853518b617c47328d2680bb12d44579051099d000e00d801f18ae144c02e8003082205ac2fe8b37018e14fc5ec866118b616a415d87b504f24fac908416b803e00a4633400380ba007c0148c570a260b1c6128c670efe17f459b84b50432101c6a880c70fee1ff43e6888710f222dc29088af1d521884336859b0a6a4dfc61f84230626211c35a86c711aa236c15c816b000611da075c31302c253ba02ec5d1030e006c20a86150f3a03ac02e8663057610d448c85af042e0704a6385930279085e15d86150a8e090449640eb803e2f1202ec6d300a9007e00d879d0c7a00a400d879f0f3a31cc289801f174217fc02e8c3708224b5c0818803100e40943e687cb116a4d4ca5b8621169a1b6c2cd940d01d631e406085a315e20ee40bd8923047a1de433a85cf04c23a0202ec01b0f3e00a400f8ba1083a)) (q (ReplayFast.packedGroup 6 0x27ce28985ff0f3e10944f98c5b0b4622cc0cc819f0cae30fa4f9c5a91f36272608189c39a4e201a4d6c6190c51268e0018c15000625b63cf8bfe909b1b9ca1b4061819e04ec3ce846d000608243ce929f08ae0ef42ff8bab177a2c3c03090b488db04ec06780410276033c3ce929f085211b42ff8a73216a200c3e68df71456103c87d8a4c88db000c52d413b917e033c426813b08da404a09dc84d0276033c00188c110b628f44b68ba116ce2e344b9c41f054125b621488ed881e23ae87d8b56909b17fc48e813b019e000c45a88c1204a216c4ce884d290a305449e8c66909b40945478a7b2a5e20541c7947f1385198e47e90251c8e37140cc903688db144c6a443d5871e2052186c42f21c104ee067813b061a404c2898a3c86ff269c7998a19019a28c2186c13b019e000c07c88b70cc61f345c695550f62269a09dc5ff123a033c001813b116a230442d88b70f9a0c344b58a8f18ce268c5a6430d8bfe409485a8003084a391c186925108da4ea4224838f28fe29cc1848b14861b521453d413b8bfe22d481290b525ee1ec44ef8457074e2cba067c0cf0f3a4cf41ea80cf061a04ec1a0879d0bfe21343cf84970b36168c1bf8c78909b17fc24b879d0b36168c62d837f8be2149c28f8969109a1b9c1bf484d8a3e125401a95449023147c347c6e70df90f56067813b068222d481286190bfe42d41ea841d0f3e092407f8c511a8e18a21f8c08502850f5645a90250bfe42d461f8757116a409430c8c671c8e06641f88628819f033c4af429f853e0c0a0cdc2bb12e5033e067868f03360c3445f88c110b61a4c4d683d50f132e041ca956528ed0f5645f85fb116a23f420a82bb01ca40cc0c38ba116ea1e3ca0693e127d21b6c24385af07aa25a2347c68f12bd11be5a78b69102611ba3a1c0ff13e51a3e06788c110b6066c3ab854b1742253c5ba867590262d5a237c94f16b50a1e2178221082a0aec07281cf03da25cc0c388fb046a063c0298d37050d033e0cd813b171900f6085810f0059003e0828e0925e200f400780ce887b0a5489b8cf8833b0eac14a80af0565066e186813b0cea17fc3c4891d117e17fc45a9025216a314445a9025201e066c0ce841d1182216c4d685ff049242d445b887711fa086c2b1877f263a363434784b50a1a041436e88870e0e1d0c475884d13923074237843d082601745fa47898bfe1d5c3c4891c8fb700040704789883a22d4460902510b6403c4d6819907e2022c5da46758bfe24742ff88b5204a42d461f88bf18ce22d42b1909d116a23f498e8d8d0d1e4094723819b033a209c3bf85ff216a22dc10d84b50a1a221c383874311d621345ff89dd08dd0e160c781ce861b0e143ce933d02760c341a0cb8d0f3e2e82186c79d267a0c341a0879f169a4cf42ff8c151bee1fdc81290b5201e31440cc875707e22f7a1a0cb370f3a4cf4633830d0efe17fc10d8bff1bee1fdc3ff902520ee42d47238c3f0eae00143c483408c7719d459b430d8bfe1e7499e830d083a1e7c5a6863b0fb61fdc8129077216a403c1248c51033203fc217908d0db612d428685010c4212242cd91708fb71e7c3ce933d1bfe30dc9f08e2f02a21f6a31dc5ff116a22dc81287cd216a403c6ff8c510332204461b430d858e17fc3ce933d0232158c59b896d184a37fc3fb9025216a28346208757000a18ec28688ed10560c3428f8f9c941b17fc6ff87f7204a42d483b87ff04361dfc4138e47187e03fc2178757211a001436d8341896a143428085c90e0e0d024b6c79d27c238bc4acc15112d120463ab808a870b04ec4088385171a257c331c8bf116a22dc47e87cd12da19bc39a8b0127f237dc4f88b630b521aac5a743858bfe247445f85ff116a22dc46090250f9a216c85a8663201e11b492893a903ca2cbc1c783848cc717fc45a9025216a22dc3e688bf0d8e198ca3f83a112b22cda501c3a100f1274e20189d31b2e4ea43fb81e51a05204609d88bf1022280c4af8a0591822e3442d8693140a111c2018b00940b0e545c04a03827622fc408895f116e2e3458087cd1bfe55c406083e303da2dd2408c5ff10222474500c5ff116a22dc46090250f9a216c85a8c3f201e11b459748118bfe1d5c408891c93a740442018d9703d64ea2408c42f116a22dc4609025213a1f3442d8c67083a403c4d6819908da204459249599182216c45b87cd116a409433a846d201d247e2008af48d8f1b1c59c43858bfe188c45a88b7204a51fc3e68b4d24ee08bc6fb81dd201e300209dc429123e04ea138c6f3060504ee1388b0104e204ec214879d04fa0c1c5d08b750bfa0e145c084230a1a235c2cd89b112b10e162148757074e4afc1ef8385052a2d5a138c13b0f3a0c1c1388b4d0bfe10a413e8307186e37fc3fb9025216a31443ab83a7257e0f7c1c2829517bd09c609d879d04e2274a4fec50d116523662ff88d893a717fc214827d1646274c59785430e6a147c2d78969006a1dc437382a911b22d124fcc8b5116e40943e690b51bfe37dc5f042718bfe10a409d879d04fa27e413889f70fee409485a89bb17e909c6214813b0f3a09f42ff89f913f6103428686210b36168c13888030f9a21dc6ff805d08d6147c9aa837f185909c621494b1104e03fc13849fb916a22dc81287cd216a37fc60e49f991ca1d5c1d392bf07be0e1c0cc8e471006) (q (ReplayFast.packedGroup 6 0x4d746044101860e4bdc3d8813b0762000c2fe8625116e1f3408081e326b62d020f1ca251bfe298a09dc13b172a2d0c61585ff26b237fa09dc5fd0c4a22d445b90250f9a049c4c390b5026b30646ff8b28824f2bec6ff8b6e820326dc58c4081957e28449ad8a9a801f003c040861506e626f2040c0810f3a4cf40078101024e2f641628ae0824f040416d8081001e1e748ee8003267a158c97b81db142a2bc43bf85fd15862a7c5668ad9019212d43ef8219081237dc21183130d861fdc3fe87cd1396221c3f38879116e0b344578621026a14d4830915e8203003c040879d267a049c16d8041000604c408082290bf618842d1859b019218640f18c6718f2149c2f88d5326fe24fc6288629291a4df44298877027508a630c88c110b618a42368c6718a20e54a4641e3819203e46b88c66820302043cf879d267a049c0f18b370bfa0b6c02080030262032430c800f0c2a088c08086210b36168c62d85270be24dfc61f84230c524df409d887511fa072437c93810d721b620e4c6db0dc6072209dc8af1c1211ac35f813b0aad04063cf84b513ba17f43ce933d0082000c09880c90c32158c45a88b711fa41dc43b88af1c1219b435f86c10c5211b461f86f908461b6c3c883490a021cf439c81010919078e09380810f3e17f416d879d267a010400181310192003c30a8435045237dc31687fd205616a42cb413192da3052093c00f0102049c098879d267a47740ed92f703c62d321b3c5a90ef5078e6fb87fb0f9a20c445b85fb0c42166c6288c3717be03ac38b8d9c8263049c16d800f010217f43ce91dd086a076c97b836714562cbc59180c9096a108c1c98313094203fc1ea859b0b462d14693883b0796166c0cc81e30aaa04c424487e120ee0ca21ead1dd03b62cbc1898393080a032430a862107aa22dc45d882f10ee1f9c75481330c7e0b5419744a1a3ba076c59792f716460c4c1c98435280a06641ea859b0b462d1458790fb29da0ef41f0874928f611721eac621116a20d41e5c36f0e6a53b458743678f3a37dc3fb90770b0a03fc3ef9497069107263c882a929f904ee46986f8824f02043ce82db00064cf460a82db001e02043ce91dd0efe17f40018b1b14b612d410c80c703b64bdc4fb866117ea2fac3fb87fd0ff6058420383930626221c43c88310666536c45786710e0a1c6c3e1880c823f0e4c08f408181020b6c4df800f11520f5416d8081024e04ec20085fb0392285c56d830906cd07264118a1482770b6c00180811585049e0408adf001e020416d80031586119c2fd813a81030204007800d0db6471407f811d8bf6267c48e40818a1a072404082db0006003c322811d024e10040d24127823a0b6c4eb411d8392020441181c90102003c16d80030aba191434888c110b622e424988bb0fce22d483b89550e6a264436d85fd0efe000c30a8657079644ac5fa940d072a402425a8c0b1756221c2d185210942049c08e81f50a0606642cc4657800620541ca8bf48c8b500407f8645136a22ec3f38c1506123a92322c6911182216c411894f00fa11b45d141c981020b6c007800303922a3ca9785fd0c4a230442d8815072a29ca0e4c0032a5e072454785fd12aa189439a88c110b6253c40a838f1c7a4cdc521455d81020b6c00183d50aba49440d28691196222dc46083090f9a216c6458815072a2c522aec08105b6000c1ea855d24a24b24539455d92262162236c1c90cad020628682db001e0f5423684670aba319c23386150bfa189453d88b7117622e461f80c910ee1f9c249892f08461b6cac08bc50e6a02042508c2507261912250c889076e128407f8241026209cc9d7464598b6168c30a8435184a05940f9819904aa16bc2cbc0ff1a4d020670486bf01021bea2aec46700062ffa250c435060a4dac1f7937507c911b616d800301f20f5434187b125ee11b44b787cd1bee2c8c5158b2f0726032479c83bd161d11b616d89d725ee000c2fe8625116e1f344fb8b1a87ab4da400743a3874612820edc3a703b50b6e1d8800e839f2fcc9fc8b14834b17ec48e8c511182106c1ca8e9c80c317ec322891c8037147c0578148801f018455588bf00c2006c0078a1700062b1406481a50b2e2b82007c00f00c22f640d2c00f0f3a01843198ab880370184578800f00c2006c5ec879d08522b0c84089bb153d01765618df7153d006e5ec82bb0f3a17fc21490810986103454f92f721f623942868acd00360694310859b039e1fdc43a9479043e566c02e8ae90182056c235855d05b615643b0913b0dad073e212902511fa391c413819901fe440c2bb86db22e61ab43c841a588520aec45a88b7204a1f34413821f01fe0304a0f801105b5033e18484011a71003e03080cf001e000c4df85ff0c4a2b7c460885b142a24f4561400f819e018457880610a1a10942ff86252b0222d4460873510b60f540078adf15862b6420080ba801f17fc31284250f7222d48128e4700ca11b411488b710ee046416381cf0d7e254456c81a5001d11b656f8ad9153e100c05d43d5a04a391c0cc909d011651fc56f912b07a9033e0308af108521ec484085ff019e2b0c286813b8c4a22dcaa08a9e819f10a42ff82bb13dd018609d879d267a018409d834100c204ec3ce863316ad018609d879d267a033c030846d0276268c4d680c913e6319c2cbc41d0b2d) (ReplayFast.packedGroup 6 0x29a42d0844f203a173a1bfc037098a0dfa284c8b511fa361453944c588ce003c01383d50bfa168431188b511fa36145c0842711d908b644587cd0b42148c0b1822d26e213142a2437f806e0dfc2aa85a10bfa188c45b85090a2628ac3e68df714b5142601b85550bfa168431188b511fa36141bf855d0a1215de2f28b2e8a1317f42d08623116a23f46c288b70f9a031c4fb93e526b608b40ad8bf50a12302a2aec9a914b50dfe206837f08564b122aac00f004d0dfe007802707aa155407c87b106fd15560078027081a17f42d08623116a23f46c283d5257e2e022a9c5a12949141e5c48945187511fe088847e857309b415c88cf06ad12864bf8ba0878b168431188b70f9a34d44be897113d20f142838230891b407461b424f849e1c2409f447f886240ac12685cb08fd09c620790e7255e04441b98d310b9611fc8da870904e242b215fcdd518f10a3608894251a6100de0078037133a318414685a10c4622d447e82bf02220dcc69885cb08fe30fc6c28c6688ff1f4435381bf06b223e409f8047046d0afe4ce8c67133a0f545c6428d933a317a138c07f04e2051a01bc00f006e2cdc007828d02220de42f2919f008b419428f8044851b2d1c23f8b4c806f00dc630828d057e343c45b82c58f9a37dc5ff42bf97fa26846fb428d851a044421a82230576423462f8d0f116e1f346ff848d18490a361468c5f1a1e22d445b90250f9a553c43086c6851b317c68788b5116e0b1415f909d18cd00de21487b1006e04442f28d310c664abc1f09424806f1ec497b8b9b094200dc68788b713be13d43e6828c806f31f45cd92f7006e257c27ac8b713f2279a01bcb9b006d12865cd92f7057623942508d0f0b4227ec2868976894331f44fa8b98891b38bc2088481a15205421bccd3106e617640888435044652a48278577211a0de42a9807f283911fe58083d5884a34d21e5c7b1081652a44f542bf8f9a2e34146c7b111ca1fa44f84037923a22d445b87cd1bee317c3d888e5130e2d92007c00f006e2b92129c19d1561070e0f683f9140500de00783cb117e003c15f800307aa25740e18037051a11fc5428c0918d60c242fd825288ff11fc1ca8a6d0d662fc223fc5fd091900de00783d5038600dc146c41f0836311a01bc1c307aa003c01b940d03d60afc001895d088e216442789b51505070e0e1800f07aa0afc001803702d60a3463985fd083e1204236847f091b111c2e988590b46213c4da8a7e89030f54007803702d631cc20f82bf00060a3424041c3801e0f5415f8003006e05ac14685270b524dfc0e18481172a56ec542448189020e5c53195bb16dd12062fd84472882214442c9025109e189428884f5104e28e215fc8bf057d11fe1cb8bae857f120400783d5076211fc4ae82be83d70e5c0f54481806e05ac24041c3883e10745ca416b8eae10bc110841307420dec18a93e1011605ac86b80830386097ca079445005a0d4c16082f08903003c23f83d512ba31cc1d885fd18520e5c4a7944110a22164812884f1726064c413447f876222fc01b83d5001e0a1c6228b93057e17fc85a83ff204a30a445a940d129631a215fcc451726278c639428d88020ffc5f2427f883610745bd41e3883a1c3209dd5a7187100de00783d503c600dc3ce879f267a2d0a01bc3d5006e003c0f18a2500062c64184813b110a2bec9b48b29083617ec14641e3801e00dc00183d501f2078c3ce879f267a2a146ad8c0883c7003c01b800307aa0b2423f827f1152078c542427f806e003c1ea82c908fe1ed49b4827f083e35e42fe8d550c4a252c2cd848d1a16298c24082be891b26d4480447f800628e49ae8b60806f003c01b83cb8f3a4cf41ea82cd8f3e31ca164c4030bfe10744e986230ba6256c76d41db9bfe308201bc8bf001e04040ed8c7318ae236c5a0841f0bfa10d408894011af209fc6aa86251296166c2858c29006e0e54a2093fb0db603049b5814301460f9201bd3e1086a0444a0281c7280200dc621427f9182216c477826883d70e5460c4037806e1d4c2c6891b095202bc23f83f7283d00de9f0872f0b52149c21a8111280a071ca0086150d56163c3b88037283e123c23a82c107ee1bbc1f2827f2129076e45f800f0202076c1e581db001e0f5446d82cd0592107c6aa8d0d0e6a07aa1eac00f0202315a0edc101117e003c3ab81db172a31645a1841d13a635e476d8c2b0332022a0edcc5711b62d0420f85fd0eae35e40f581db1aa907ae20f88b711821f3442d901104d207ac32143cb972a31645a189d3099d0b3657d89e316510b264e98b92858b280450241db9296166c4e98b9102522dba09dc40108062c62080c00f15ca267408083070276076c183800f02762d0c97b8c2b1bfe1fdc81287b1172a17fc85a929f188d04ee97b800f059204ea0edc3b10f4d04060078ae502021e74214800f058a420418392f718562d0c6ff87fb10620b345ca81db188e03ac5e58717077a0b6e2d7877a859b37fc3fb90250bfe42d446b870f188d0b1697b81010f3a003c16291dd05930ec40ed800301f21dfc5418b41180e31146148409018a108c1c983131792272ca6d83bd05923cd2162c1010f3a082409dd2f7001e04ea114cb3b0b46271a09dcb411726199c61486771c8d040621487b12102003c57287b125ee0c1c09d83b1000604045428b4303c7)))) (q (q (ReplayFast.packedGroup 6 0x4a7a039c8cb069100de0398037034a001c3c0800f0506009c53585a12b4e28dc11184390c2e45449eb881c8507001c112c781086e49b415d841110364ba4085822501aa1fb466041a590e6001a01bc073000e003c0948037082a06942fc85a10c4622e4249828314d629840d195a7023e28dc53c84390c2e0d92141c2830b42218a0d2c03715160694141c0e5082a4544a958bdd135506962868506806f0a0c01b85f90b42188c45b87cd034a569c10286868507009c511894114c108163d282050da612520d2cc171bfe2c9a094c537000d01ce00380730f02280a039c00700e604a40d285f90b42188c45a9025050e347c51b8e0701fe249452341a5801e0a1c5454129882a537a039c007001e01cc01b85f90b42188c45b87cd025216842fc8623116e1f3445a90251bbe03fc0888e070d0d00de4d2803680e701cc0034129944637fc5304073881a537a01bcb351bfe308a003c00f006e001c03981190a26009c68a88c110b60694094828308960c2460a4129834a00dc039800f0232009c2898d151182216c48481290442001c217837f062a104c86b8ba105720e3c5ef854505820c34000825f06a50f16160830c86ff069401b8073001e046401385131a2a230442d8909000e0dfc1e2839708df005c5db43c5806e001c039800f0232009c28989091a2a230442d81a506fe0ae6225830905710dfe5b48b77072e0c2422541a5806e01cc0078119004e144c4848129000e06941bf85d117410dfe2898d151182216c61b82e7915631420d2c03700e6003c08c80270a26345445a9077121204a400381a5078a2f7a0d2cb59124a1d0ca65419b8be208f4268855e80e704a40038037001e0dfc0cd81a518fa17e42d08623116a22e446090250926216cac7846f00e629743248a7480e710d42d08111049a40ac0cc90650b960b9c71a807300fe056c0f9838f072a0acc5df446f96d219245c141a5834a093e20083ff17d9066e0cd8a8f082a039463e85a109424f546ec82350b9605cc22c824e8337066c49f846e8337106420d869314ea0aec08880e5051a0bfc0cd82a5027d11be63e85f90b42174c1ff8c3686ff003c01b8007025231f42fc85a10c4622d4812958f06fe28fc00b8a4e86ff11fc5d0426d862a0e741368351282637f2094c007006e003c09481190a26009c68a88b70f9a4d4c5a64129800e2d340038037001e04a463e85f90b42188c45b87cd000e270215cc017175904a60948c7d0bf2168431188b51182409441a885b2b1e0ae45168b0316620aec21a8111072a106c0d182ff28ee0a2c98942b988060ae420d8c508573188c460885b088e0a0e1ca8c50825304a463e8b4d080617e42d08623116e1f3411880c1116a4094ac783151742073e20882bb050635d2094c129169a17e42d08623116e1f346ff8c36825330cc5a489a51bfd001e01b800f06fe04a408c8513004e2554411873f039e0ae45fa800f006e0dfc09481cf05721a44460885b0232009c2898823062a104c11089550e6a24241d0800708dd0ae62898119004e255439f89090b3208840f641cf806e04a434888b70f9a4d4c0078119004e144c4aa873f0e6a208c1bf81cf162a204c58241cf806e04a408c8691116e1f349a9800f004e144c4aa873f165e070c1bf412986fe00dc09485a11aaa073c28485a119ea1cd44098a4c800f10c471e81bf038a435c12f835325ea517c00382f0839f00dc09485a1083e4b9c36d8cf50e7e0f5415c837f039e16145c08bbd222e10d4088837326d6172c173458586fe00dc15c8129039e168467a873507aa204c23f8b56839f16846aa88b70f9a33d439f83d50b0a073c6fb8b2e839f3554460885b116e1f3420f92e70db6073c58a8b5d0e5e09a4808838f02b6219c1f783e106a916162d08d55116e1f3467a87350b0a37dc4098b0e8b0b168467a873510262eaa094c2b9006e003c09485fd0d3a303c200858f102904a61bf8037001e18642c281290e6a14344aa4129902604a22c2ccf50e6a204c5eb42bd857a38f215cc37f006e003c2c2858d0b4233d439f83d5057216662e88b80857316846aa88b70f9a33d439f8b2f177a08b41db82b90e5e312a2c6c5850b420f542c685990ba228f22cccd55116e0c543e68411145629341d0901104da4f322c6c5850b420f5420f92e70db627143be45858bfa2a2c2c2869d0b1a03947688c4d2ac2569c2e88b988b1b16342c7c395189916361348b468b0b17f4143858513c104a62cd81290f1916163e6831508222f5c136839d06a2056c8088b4686ff00dc007837f0b423554460885b129e33d439f83d5176a2dd400b8c1c8abb1cfc60e94cb17690dfe28685fd0c4a230442d894f186100de1bf803718cd151618a839d26ea0a9c6c44037801e00dc1bf80270a8a1a4445a88fd1b0a0f545c68c3f178a005e1d582950016005c67c865f2929151601b837f14f514f652a8df7144513162d08623116e1f3431d43c59232005c49240e18576038447d86d3031e05449dd40e1857610c420a822120660bac42280d901c20fec17f81150a790dfe01b837f078a103c262842b21f62f7a262c3c5001e009c20785a11742569c95f8c50878b0f1407c896b0f623cca1e2c40d001e18641e2842b0f4643ec55d43c5898a1f542d085f90a26239497b83c512e913160078a8b145a343c45b87cd1bfe) (q (ReplayFast.packedGroup 6 0x4a6c1e581e507ae0ff428685a10bf22424310892916cd0f5e1eb83fd96020fa6286890887af14342d085f91212188446b88b716ea1f3480893f902b62e5c397873716ad07960138b99168e17fc20e850d07ae147c0848c0f1bee1fdc812900f216a07946268faf07562f5a1ebc5ff11ae22cc618819f09b631321e5c79f087631f45a685f90b420f2c1d7813087971e7c5a685a10bf20f2c63c89d127f10f2e28685a10bf218643cf862111ae22dc61b87cd0e5e40440ad873703a90ebe4e88df686eb068421288b2857b058487b4037806e347c00782bd06ea009c2d085f9006e001c3ce86e91902178439a8621116a4094447927922660cb47b98cfd0b7229e4a4f8b8686eb00dc15e837508c6001a1bac873001e009c2d080070f3a0dd494f81d11ee6237464043758b4217e40cc81a3034210cc57b89cd16d509ae154826a857b0af401b432d834606845bc42bd845a001a135c5b90ee108b63ce819b8dd225a201fc79d260900de003800f045a00fc1358c61006e317c2d082bd0082144c31088b5116e223c43b832d18ce16842098c3f03461cfc67e857f18b61714290872f0312066a15ec00f045a00fc1358037057a319c62f8dd518b6148c630877f187e068c211873f19fa224444c87c9107e240ca1986db096a044444183d706ea0c0a1a9c41328be3374663835908b208ec2e585de806f003c116803f04d6318400382bd006e0d4c013438783461cfc81f43538b42309402085130c4222d441a8c67122230fa01bc2bd006e08b401f826b000e003c630813118be309463384050b421dfc61f81a30726244418984230e7e20f441c90ff112e1b6c2bf85c710920adc433432d8c320b1600b8628857b08b401f826b178a005c01f426b90e2001a0f9c29b222901b62128c66807f003c0038037045a00fc62f834100da319a01fd2f7001e001c21f8b9b03e60af40e885a1081e1e74840863308ae1064a90838f058a06847b98cfb1ed21d9c3b6803f000a3dd47bc86890cca0cb413542c58f3a275215ec40f0f3a4aea0f9c43f0f3a168420792bf08ae074422d838f0fe207cc0ad91b50be20af439f81a3000a1d9c7b942bd983a059462541f38b42154c16281f2845b00dc003800f045a0d4c63082bc86a7001c3ce800f081617943198bd70bf216841a98b1113a20f2a1a9c5a10bf2143431088b5116e20d43e689f716462444597422d806e001c007822d17360af60988b3718be37dc2d089d0845b001c3ce800f045a2e6c63e82bd04fa10645d085a1034227f215ec50d0b42188445b87cd13d62d32116cb9b045a009c2d082bd0c42144c51e8a2b14b61c8c430422d97361e7411685a1092e0af645a88b7204a1f34430898516cd08b66078b99168e37dc21287f7204a23f47238dc9033231341d392bf084e0f7c1c3873513621e4201bc22d000e00dc1d78c66845b003c0038037075e317c630822d057a174461242bd857a1c442d085130c4222d441a8911187e038621884150446038215ec0e508f6172c1b9422d8b42186459b83e9184a08b453d85130c42031c45b86610f9a316c9f2872f02b61cdc314422d8b42125c1f48c25116a22dc47e822d18b61cbc15e8c3f28661b6c4e242bd8822088c21883a1062a4bd4a2f8353250e4a14178813905790fa62d089cc875f1e74a54406d8b420fa201bc00f1736001c3ce8619006e01b42d083af0682319c1f4c1a1084a27f21d7c79d11ca0fa41d785a11742314454781a10842144c45943af91ca16843ce83fd147a144c31088b508b60ebc5ab43fd8b421e740d0842510c222cc404850b0a26241c5398365a81650ca036c3fd07d2317a01bc00f000e1e741b285a1006e2cdc1a08c6710c20684212880311665694116850b00da309201bc00f1736239401b85a125ee112c22dd025106a21845c0891116e900de2d08ba1169a06842868036889722d424b439b9012241ca1943659736317c5a38b9911ca313485a88030f9a37fc97b8c3080db316c39785b900da360c3bd41298e5e447a01bc8b311ae1094210848d18a1001e0078007006e04a41b2437f8db613aa1b2cd1f050e0d9468788b5204a563c37492790f110d963748c0f24f210049648c4c858b068c5c042878bf61a720d2c6170f361ba4088847507022652094c109000d0476112839a82131e94374862f24f24a8201bc0071a3e00dc08481190aaa168428985f90c4222d4812949f1719042608c800f004e168428985f90c4222d48128129000e10b43d68109081e43ec5ab85a10a2617e44a186208213046407c949f134d01ce22d889c806f00dc003800f00e604741438c5f0b4206942098c5f0bf2188c45a90770c2e10e453d91c527ae12d428680ff0212141416886db046a3b5407e80df1986178a15cc9a51bed0a1e08e8073006e001c00782870826317c2d08863062a0e843df87510d32186c03f9115102650e2143cc5f034b17e42d08623116e0b1459b411d834a01ce003800f023a0a1c15c8c5f0bf2168431188b520ee471407f80728573047414380070a1a2e3498386b4850f2284003411d806e003c14382b9023a001a1a4c7671fbd04768e280ff0c2e34bc36d811c850f00dc00782870573317c2fc84c4850f00dc003800f050e17e42d08623050613d459795a716010a1e2fd828312be22d427a902515fe372459642838f5a) (ReplayFast.packedGroup 6 0x5548bd44838906500a343c1bf23791a0e2868bc88d0300fc578467788761e741ca867198a218b631686288cdb56ac9a9466b8e7e5602333c79f083e342a332cb1d1b0a2c52331cb4d182a4d34547465f88220ee41118431062a21a494292870271195e3cf8c368c931684322c5110e65190e4da8a748c7f146c46f463b8a3603a436a8ddb076503ee0a3813f0a3603ea317c51b01ce0512316c51b0756186e37f81ab0ee5185e28f945c8c0732e43bb4601842a32e43bd45e98a3e50d222ac5ef0d6d0a3621587b10bca11541f0828c8bc7146c89345df835e52b22ecc3df02b1173e00a801103ad171e051809700590e1e30183868b8b082c055945a8b33565c07d8121269d163e085936a8b1b0c6c0b892e48b0b12cc2c1cdb9056915fe9ab946f1ad1155628d8554887b109481288fd104e391c07f819926924e7421e455b810a05222aac4310fa209340a281bf0689020e22d80828a8b02bc49a45378596211a283c6652731141620d84010d0100de1cb9041006d10f6217843c89eb0fbc18c8d4a898b02ac9c440e58576039469d40d585760352072c41509ee039411a84c502da00f226fc179046d111620f844489a317a433144cf8b7a4cec0be887b041d03566988183086a04440d681b3051a0354262c0ab027d12860b7817f005909760cc93c481131eec3e9808884b7096c12e8846892f09e4016448d8c024ce2239c6e919021d3486e445b885e0a541d58139299d0e6e1cd8e7c876b10441da44598da61bfa227c3e10582436a225cdf70fee107c1be8da0887f0c4c6c94439a2422bba219c73f1ac1109e98f92f888330af479943fd8722160a1f4d4c711010af615e80c9018e2a5215eca07019a282a141ce7d151509b6576813b95e24f2456c403f81fa1e740ed929b007e003c003813b18da16842fc8135172607441fe821b04da200c40290250f9222d41418c291baa35fc63486210a46260c3a24283800e03f409d8b93007e31140078c6d0bf209b440288390f3a076c4c5827f8e6a320209dc1db114204d60038b41027604d401f800f03a2001c6368b930bf216841fe826d100608a43e68c5727f231a2136d58f0d4508a62dc8f72829f10843de413581fa1e7409a840b026a076c8a8842d0c2e03f43ce93d7000e003ca88814f18da16843198cf108ae1d9c7af8b0d02c22eba09ac1db085a03f43ce827d001e001c0ed8c6d0b4217e409a835d034609b45908afb045256e42a1815b0e6a11cc3cb86e50dc217542e582a90b72156a136cc2903d70e4c0934135801e001c0ed80fd18da16842fc879d007e306459488d70a16195201fc1db007e03f2093c2bd1bfd03f6093828303b6001c007813503d6104c3c084390c2e45449eb91c520ca2f746618cbd05a20be407e85e31da907ae63685a1188a569c5c9413584da04d40038d0f1182216c0f58b410c6e315a0f5c0070506311209ac12710e6076a093c00f026a0a0c00381271852009c2d085f9188a0e4c62b83ff0836174a093c12703b6137c0078135004e0a0c0ed800703a20ff461487a9188a0e4c7bf83bd0b42569c5a94127824e04ee68f81da826b076c2668283001e07440ed800718da168461483fd026a04ec13f81eb07d10ff60d181a116f50fa62d085f9118904ee09d8b84826b1ea47be41278506001c0078c6d0b42343c45b87cd024e569c09a428387d20a0a1e5c3092af50a0e003800f050631b468788b5204a0f2a141c28303b50fa6a4881da87972e4cac78c56857f1684211873f1a19076e0038c73057e1e7c3ce81db000e315c97b91dd000e30a40078c6d081e2e4c4308805107224444ec42bf800e31cc15f8007001e0fa463685a119ea1cfc1e543e9800e003c63683d517250afe00382bf18b2076c3d891dd0f62076c207800f000e31bc2d092bb099d0afe0ed8007001e31b468788b511fa36141ea82bf1872119c5bd42bf8e3a315a0edc1db000e0b340ed8007001e2d0463688db1a1e230442d92c9057e0f2e622801717910afe1648b9283b7076c15f80070796315c1ebc79d08150f2e136800718ae001c5a08c73185237fc3fb88351222179462241db857e001c0ed844f18ad0dbe603934d1505076e1368d0f116e1f3445a88fd000e076c1b78b431b0a1794594436f9bfe30ac6c285e518310d96160802c83b7076c59942bf800e2e4c1b7826d057e1e740038c570fd231cc3ce85a106ea21842858809188a241c1b2436f800e2e4c1368007168231cc21295a518510afe13680071a1e0afc45a88b7204a1f346ff836f1726343c45a902510c24bdc62c436f824e218461542bf96860f5457d426d801e001c63641e5872a19aa01bc39707fe110a003c00704da225413681e5000e00dc3ce800f0a1a0afc2fc85a11212188445a8835111e0f2c3748c8124f21cd45c0841b0346359481f836f16ea2e5c1888b57076e50421e5c397072a2dd426d8b80857f066c013426d8a1a001c01b843b001e07943cf8c7d07d22e8413681310b4217e431088c110b622e424982bf18a20e543cf8c7d0346168421d948d03ea010404281110603147c0a342bf8c32005c0ea426d8c321e7c63e85a10bf2188445b888b04da22d441a90770ba210d407082bb186e3144189841b03460db414583010e860bfa136c415072e0e540ea8c3718a209b415f41e5800e00dc3ce800f0796))) (q (ReplayFast.packedGroup 6 0x70404b806f0a36044446692f7086a1c5c3968727050a054418188670b1e465c1f0898f095220740ad846b04aa17dcab086230e4622dc92887cd111608bc2a48b44829701bc28d8111119a10d40a5807d0aaa4ee20a5c7270ed221220a0c72d0e4e1dac091c1510df9046e01780b38222146c0a3407d87de0f848ef887b28123704431404b8a361cb4393884902a21da418186fb2ad212c2017c04b00fa027412b802e80b31444539404799ba1e64663402f8646011c4248fe30e021c9c357802f1fd5011e025807d01521ed40138515076e005c466804700b2446412080b305324e346a182fd0df603dc393831f06ae0ddc7c295611e7902ce025807d0152027428a80590226330c4669119008e1ed401383b7002e0ab413a80b30eee1a7c24c95611fae3f0c7c885071fb502ce0008d1f086a088c393875d06960d3c0a8800519221a1435284990d16052c7eb8f29231e3eea02cc7b5076e005c4668435109a093481590650b96175c07984e70dde03dc18283030e4e350c8ef40478152027428a8017119a127c25287630ed2011c88c824109ca0c7c377937b01ed011e3da83b7086a0934023805880fb0edc21a8223056639bc3f482b5052e0004139807d08260bd4a288cc3198e1c9c648407d8a2a225c1db82b3271a12c415a8273052e1fa4737801700fa11dc89a407d919a1d8c3b4805904820bf418f80f70df5016621a824d2056419443481d301e60f8418f8d4b2511012e02c83a100962334059884927c201f40e340b380963c1c7d585151faa04b452640598096233402c841300eb212483d87270632502202cc059004e17e402588cd086a3eac03a8f072836071c28a884919c237c4393828106ad01d630c878d0c4622dc28a87cd1faa04b434440598282012e02587d70f52491402c876f0ed61d9403a87a9004e17e43eb8d1f0c321e34311811b03c101d621a95150166501c28a8255053e01d418185d523da464c0a8411ba48a17cc20988cd0236036c28a8123022a21c417086d100020be437d41239e22048c77b411b882608f408d81730481016602587d700fa491446686c30f52009c2fc8d1f0c321e34311805903c320ec45a407d8826390202cc5150e3d012e025807d062a0e84a23837b210a233428a8751016601643b481e08ea3009c2fc86190f1a188c45b87cd0d121d4438f91191df91a265208a4b1436249c504414b8d1216742d0873f15a9012e466804b0296071e21a946d2836545428a82511042172c2eb87d08297347c02580270bf218643c68623116a23f43f888cd0ea2071c3b7814b1f3e446428a8ef0838f347c02580270bf218643c68623116a23f43f888cd038e446428a8efc8ea31d443b7847c8ea3145423e94591df9012e21a861520561ed49f0885d0ede224c018804b0a2a4d543a8485d8c2a217421a82510f6a4f8444b81e10502012402585150b5e1cb44c7935502a2437244bc7b5112716bc23e42f9886a088c089811505f233023ebc315086a088c20987d71123435c12f47e1886a0f96a12824c838f10d4815824d0c2a50941f087e08383044421a9405038e07041f287c3868a1f0a050c0a1260122263ad918b07de0c649d283048d87104c089811505a21b0a2fac3ef07c2517a263c5f50ef10786a8993b483bb224c26381dd03c1131e7bc8f751ede3bec2638f52808f0edc9c98e6f008e42fa43dd45f28c121d628b80af19ae1512439cabd1b0a2b1234ec69d15c121c60898115198e0b841db828490d3054c6d283548833092c07c84190101218e2698254890310d411182bb1c5e104424089c4837f06fc0e248498a2a1a3c07b907a907f03e404082bd1e4d0e763e6839c86cb0d94a0f429f8dce0a7a41ec3ef24e5092e288824a907723f43f846b987de1ae41fb480da3da05421ceca93156237dc55741c5873a52520dfc29519f207141ce81bf05822034016481d99865182406c27328aa263a3f8ca451b0a293a3f4c29905651f865ee946102a70fbc0a942f5822a044c21a8223056a0acc17a827319811f4e15d84110fd913ce7a88fff09e6400a3e8c04b09c51f0e16091408f7b149c72d47a9886a2224922824128a20f923adc64b0c8e1d6a3d1c51114291e6eaa483568f2f17540c584850abd1e2663c93c918951df65c082bf17410b9668d88050926200c44582e50aa71cd42a99345071e1c5c3b9432d83a20cb47be476d95a64f245734761807e2bb2351cc790d462d3237bc2630ded1d4607b84e48e8b28f439e8b668e8703dc805473da6ba2c0239cc0fd15c51cde2e180ad286a1de4043821088ef11dc37e40718f4a01c2399cfa51bae247a391cbff15be316c4d98b368e2302b46cf46e18842069c45945c5862a104c0bd931b10f61712038c3b900e21c443c986e109751c4e2d9933e8e2316cc64a40bd8b6602f2387c4a1042904362ff810c861f15d418747059b0a1cfc48187c909d91b9643f934c86431c4c190400b855a002c14441418b5e050236cc8b71261160627885808d87330ca1c46c191e2252a35cc27521e915ee17e86fa89db0864291859d004213b42bd46b78b3a4d7a35ac61f07eb22d447e8d85187d040608085f3236a0fd411d46ad8e5e19042dc84790d3e1dc2353c5a30b42316c3208c5e8d47249c60a469d9b0a2b42344c5a10b3a2baa003cc29000e2b320aad1bd02ee) (q (ReplayFast.packedGroup 6 0x10842ca4019904e2efa008c01900224bdc68f88cd005d004600c801100ea044497b8d1f013a076c0e9804b0032004468f807525ee02740ed808100ce34c2040c0190f3a004468f807525ee02740ed81d30a360444397843503c203ec13a8365053e020412a80f301661bf2079c72f0c960c648c583e1277221f2059c72f274a03dc0ae87748103054c0df942480eb006403a803f010101f697b809c80eb00640088d1f25ee010404e81310c8217ec28880270b42011c6ea811a808f1b94310401180324bdc0088074805f00fc04e4011805e04441d8804b00321e74017806f0a36044421a80110742011c9dc80b2808f1e74088806f0a360ec400883a101e634c45ee90bf008e4342008c0f3086a01f430d941f0022518c023835681e71cb43938122805f00643ce802f01e502060408d1f013900be017811504ae006401780ff25ee347c04e8131008217ec288811b24ee1f8c479830918b5046e5a6879f166d03ce205807481431e7c63c409d97b22bc2040c3d7003100be00c879d086a09f40178075807e2f6468f8680805f00643ce843504fa186401783b71a3e18a2023c2850cf641ea017c0190f3a10d40178413248a347c040804700ea0a5c04e82b281031e7413e86190e5a1c9c0a8830507ee2134314402f80321e7421a827d0c324714126902b00821854162802e80a30dec396872704be0fdc07b8151246500be5ee906501e6145478b4019805e006408d8481001e088c0f6841105761cbc21a808102260454050833f05d201446c882e080a343e40c58bdd00a209442ea88e88143045408980a11b22331a050c411057655cc3f680a08103088c0f68081076e071a040c00f044607b439780808237233400c40a188220aec21a82230102044c08a8241198246f40008ce881030aec21a824d0fc2054c6fe401981020edc00c8144810300bc00c80fd001e0c8c68f872f02360444ab680270bf6092c76886810c4a02040508173116a0af437a86f311fa3cb47958f231e5e36142c8882c8237046c6988139062a511c01786870e5e10d40a0802d05820bfc1c085b92161050639885f505fe0c141c0814082730064017811b001e04e42dc851f015e0acc8cb84b082730064017811b1baa09cc2fc8d1f0e5e10d409c83e10501046e00c80fd0236005c55c411b886a09340178019028a213400780270bf203f4397843502a6046c8838189060a1dec12586f301410506394815081f717bc295817702aa0c7c2af4019805e1cbc21a801907420edc0a0811103a6146c17c8067237a0d9414f80fb08f2052a07dc76f0ece1bfc39480f680cf088c21a872f076e0e8408881d305f2146c0338dd5284a4194868870901f5052e2f795af2b62052c270414180320edc1d0802f0e5e10d40a082a7280e21f2153c5ef090a062c83f855f17ba4f420a0c435049a00bc397801907420edc0a0920110f905062f78485031641fc0a0411b8e5e0f8435c835529021c2408d4019805e1cbc00c835b054e09040bb8e56854f10d4126802f0e5e00643208017086a40ac2ea81890d5605548bd8f3702370ddc1594019805e1cbc21a80190222046c12a85d5285a06262dc802e82bb175c26995932755046e0178019086a1cbc08881e104ea074c28d8153284a0f84a04881880331cbc21a8019062a0dec343811b048240ac2ea8821086a0a9c16084b926d60bfc37183810e2a1dcc07b815d0de6120a08dc5ef090a062c08d855f029714a407b40198bde1cbc21a80190312491416f86c306ae50946e082f4803317bc3978435066a00648de82510f2e208200cc5ef086a2f74832814b01e60fbc1f091df287250246e080191d6e13a219ac5a90f7a1ed218fcdc10a9e0d5a121d475116d019e2f783350686019c6e082430abd0be62f7848503162f7417ad4530abd09d608883150d0e511c3e1802c837f0f840df41e18bde12140c587310bea046c2af85291a95074e2d487bd038106fe8c5875b22d1052e3f082410a5605dc3cd411b890a062ca108cd0814303f441f402f83c2347c088802f001e10d42fd80a110ce0bfc36d86e7232e046c0a583b703a61cd40df827483a71dcc37980af03a509d600795610c4506fe45a88fd12f21a0209cd41f277209d4acb8da281430784088802f001e10d41f783e102960edc0df884d02360d54050824d06a61c2414b82b2814307840a583b70222213408d83ef07c20d54050813884eb03f413a8624850303f400785fb086a22243bb859b0c4609d61ce88b684e7003c3b041e79a86050a0f0c4350446052c0f082bb094e1b340f341e1805e003c97b80270bf2052c00b8d1f01fa092c31288b511fa1a7443986811b0a208c50741d3856a497425641c785761f820b9c00f004e17e407e8418829700bc0a2c0fd1571050621a8bdd0499025e84f9186805f00bc0888097076e02840e0804a827342fc698411b8e5a1c9c1fb815110cd012e1db80a10a36151405780d71cde0acc0258297271a00b425888750dfe1bec3b1831f02a1025e08d802f0a36044421a80a3012e070409c83a102824ee41b2814b02e60c0c37d9197095213740a241738282052c30c86e7239a47b41fb831f0eca1e34279414b8ede1d9c18f8848827300bc08d80a3038201bc28d8111119a10d40a5817300fa1ddc43393b90eaa1b8c8f6813882e700bc08d814b0146) (ReplayFast.packedGroup 6 0x552091c16f02fe062a053c01102c6029c091816f031707e4410412380220ee40b1808b0e5a4a4c053872702a2083c4c781ad1101022e0b18011086a4d8c00a80270bf6166c1038201049a09443118113022a175404580a5024620820b1c011086a0ee4111816302d60854109817f04ca0b0417882b482e70d34179416b8b8600420b1c011086a4d8c00a8027077217ec0b18215042605bc0bf81b304820d920b1c59b0116188a0aac35700920a143ad87768117230442d88b70f9a22d447e87f101162eaa0a5cc4b1b0a31e2091ccc302b102fe3638c58814314f453b408ba69a022c9a683091615022e5848b0b160a2c442119416802b412c008c015009601f400892f7044a0272008c015038601f400a822500220aec20892c3001e012c045407d80fa012c00a94d30212027203ec0150386012c00a81090006028203acf710af23f02025c03f00ea186400a804b0576042436a84a70c5101d6025879d25aa0052025c01501fa012c03a87d50b42000c3c08411002201f418a82fb1bd6373c3df869903e6207a03ec01501fa012c03a901700f901d63c0843724da1044074807507c6227203ec011002a000c0e887d50b424bdc0258781086e49b407e8411057601f406080ef19061bb405f81a11afa3df47b990a9192e1da43b786cf195102fe68788b70f9a2e34ab88b0080fb10dc20882bb07c64114177818705d2227485486cf135e13d413c833b05e2427ca0381dc80eb104415d80e901661f4c177818700ea00b2025c0fd002a104415d801125ee4b0c0e187d50b42012c42f86931a69012e00a82bb01fa104496187d5038600443be401580220054007803f00961e7403e93350baa4bdc26d8aab017e2bb40918ae515b2143473e81a71166200c2cd87cd1aa60172091c015001e00fc02592f700fa2bb426d8011155602fc3ce8c810e6a558457482f715b101f60258015007e01f2025c0150096048c374814b0b361e9499a85d51aa625a40b9414b802a00fc02585fb0c4622dc3e68dd500b9048e00a8681002a012c0918531002200fc55583a1062a10bc94e812f8fee017602e8ae48247005401f800f01430044045c26d1555012e00a803f001e004402584db2ac202062fd8623116a40945558ad91cfa003c576404b802a00fc5788015001e558400a800f00222e6c01f8623116a23f455584251db636340cc8735011609b200ac04b25ee02842cd80150f3a027421b88bf1f324cd464085d50e9a03dc2c581df0cb6558200ac1230142012c00a872f0102166c0088aab04da0e841bd801a8103190400a406f81ee0fdc919401581420054ab0401b8a2a1ddc3a581ab101a1bea00ac04b01424bdc0088aab15862b7c57884012b7604bc059806f153e020400a801b0eae1734045401b883a17fc56c80bb0c4a04343fb82310182006c55c40a1a5ee012c050879d02960272050c0a1024710dc374815481f7086c31188b5204a10949738d0d104e0c3c72340a18096004497b85fb0c4622d45558af101f62aac5618adf15e22b6420080bb1aa9012e091879d009616842d180a10a2a1ab2050d2f70f3a01b43c386e90f26074a036c0a118b5012e091879d00224bdc0b18dd523ee056c0a58341009601b43cf841d18f20b940e9406d80224bdc6ea91f702b61e740a583410096316c62f806d05c9012e2ff93e102d6012c3cf81e518a1012e2ff92f70f3a186462d8c3f0842067c6e4804b19f62014285838f092618a40f880850dfa1bfc1598e6f17a5058e97b81230f3a18640c581630e5e19040a5811b038e1e7c20e81d31a3606844848803100a142c3e684930cc655c433b80c10ab607d20e3d2f702461e740c581630c8200440e383a10251071e62f81a103a208a20b1c18b02461e740e381630f3e074c484958f0a16200c3e686550d45074e013865d18f9058e091818b038e4bdc3ce81d3029606842ff879d023604c462d8163124e1fdc3fd888f092622342a9903e83a74bdc62f41c7a5ee158c45f8131038e1e7c35187f7204a372480783cd037d071e3ce92f7117e046c62d89270fee40946e48c3f074201443ab87728317004497b81230f3a0d040a5c4370dd2052a0c4c7c90b01048e09185a10b4606240e38dd5031617fc20e8c0b18ea10040b5870d1895071e0c481230b4616840c582c9168a19045a3418b8b4616840088b970c822e620c4d2f70d4e048a0aecc41117e30ea091c12303120b242ff815d031647dc2ff82c903161074ad383c91a6a3b6c07f819928a20b440df831507424bf20dfcc51117e31320c5c41d24a21c345979307169905760918189031647dc20e95a719ea0f2476d92e70e6a03fc0cc86db28a20b440ae8303052e2ef20c5c2c924a2278c59783d1161d062609192f70312319c26d885e8313048c21292f72b4e343476d87350332022c61f41778c4622dc3e6935f2b3a29ec060865282bb10bc14d838c82ab1e940a5cc811f321d341154123a5ee00440a58b8d16ce2e8420084db0245052e2fe801125ee188c460885b171a2d9c67a84010e6a4b240a541538f4a146c37e414b8cea2e020a2cd2514a50506a0c81f6827310942108ada82470cf45c040fb885e0c5449d40f381fa003c3b68738817f10742108ad081670b0408584b901ae02fa040c5170b8e051c0a4810f068901d608784f480cf2d1c73e8b2e8097))))) (q (q (q (ReplayFast.packedGroup 6 0x2a22044cc3f08424f240d389ed18b901a620987a502ee4cd4877922680c7004400d80c300d2003400480630112036c0658a7281b716cc06183b9242e05ec20992450be650e411e83e707de03b40dd953b27720842065c089001a01a40088071080217fc54780bb0309022600d800d00d200440bd893d10a2409480781990e81018e00880710b664f8406183b90bfe0224031902510a222d40e3818480c7004406183b9083a17fc0bd8413201e018c12440698022158c00d80c325a229ec091842508420572031c0ff0332032c108400d8036004406d8027018601a420e8063001a3b6c0d395bb14a50036add800c80c710745fa93c9034e018c76d40698036004496880c300d1036e008801b018601c406d814517ed036e008801b02f6485c1dc80c300e216cc209810d029a49142f99439047a0f9c1f780db01da06c49fa8210829b2eb40a689db180d053626888b4821b006c9f080110b660ee406192d100d2022408680ff2a6e54e452d410d8022006c0bd80c30772104c0658211056a066492e8ca507e5032e9c9884d07ee054422e830307ce350c1a8406980d22952061c17b0826088418a842f11223502044d21702f6104c92285f3047a036c07681b1011102661cf85c481130264108406786fa22d2031cc0d0b3a3042028c5ff0176189420e810c8037002400d805116cd00362cd8a590b3a0ee40068a8a80a317fc00d816300222c6c52d8c0b20962ffc93b8051182a018c2cd859d181e485c0c580ad0a3e2fd4a1a80bb092218940b980658a1a301a031c41d0bfe188c2e988b501760e3ca3f8bf480a3006c008904b17fe10746058011077201442cd859d001a303a028c5ff0022188c76d88b5033240943df8bf51cfa01c4607401b8012014458084090432014400d81630012004451e904b171a01945d0877f1aaa33d4495841f00c622d445b87350f9a2d5cace881305962e041b0884680cb1ba42fd8623116e1f346fb81531725018e2fe841f0e65014600d80510bfe188c45a90250022412c59b84010792403c07f8199161e07140338b2f017622fc5a64051803617fc31188b70f9a56140ad959d0186032c20488b5204a086c0b183230022076403183b900a2107489283c911aa403c16580ff00ca05340bb80890732210c3dd89ff0efe0d8a044c8b5204a403c20e821b017639f41af89ff17be31f44238089015616cc65f41778f4a206c64083ef07c20b0ca0781de80a3004482585ff0c4622dc3e68df7116a409462d8c5700a2319c0bb882680a322fc028417781fe05da031c01b0bfe188c45b87cd2b0a056c45a902502c6004497b8a7b0792403c07f8199011607143a0828314e50146008904b0bfe188c45a888f204a086c62f85231cfa30fc3df81990afa3b6c16e83d309f2479a00dc00900362c0400d859b02c600240088a3d172e412c2ce8b8d1732485c0c588bf015a147c3499435096612440b98b9324ba549c28695670fbd006e2cd8163002217fc00d805125ee2d345158b45166e16742008b47242e062c056851f165e12c405d84910c4a05cc2868b4080a3006c2ff859b002210dc1dc87a5117e4c1c64089231f321d340ef83f7104a2cf448e88b5204a019a00dc59b02c6018c0e98a8718f24bdc62d8011077201440f887890896006c63441d382c6018c2cd859d03a6014600880ad0bd207840f881f280370dec028801a83e70ee45eb85ed0fd242120f8c0ad0bd2185c1dc9217031612440b9925d056a13443fb8df71791078605685e90c2e0ee463e9217092205cc92e82b517bd074e97b8011077210242ff8a7b151e2a2c20e818b14e602ec312810d0fee56140ad900d011505ce059847d0059018e2cd816300221e0421b86e907721e9445f8f991902248c031874d07ee48140b9816b150e1674545416b8a3e1cda0b1c16b02c64bdcadd8bfe82c705ac2ff816326be074c0b585ff02c6188c460885b127a4d7c45a902502324bdc45f9307164e39f4013416382d6058c0f041e59a4a2c720f0c1192b7607840f280270b3a302a0f2c011060e19a403441e1ab764bdc0eecd251801058e0b581dd023222fc98380270b3a058a0eed35d02d6074e97b816fab76349459c416b82de4bdc08c800902d64d7458186b315f1071e1848693282d062e3ab846482d705bc0c58011077200249ae859b15fa1674013800da7c21d3c0b5800c83170024580816f02ff17ec9af416f80122d9a0b5d25704b1058e091935d08422caa0acc309160901a60348bee82ab4b5c53941238a221f9208ac1a7099501fe2e7943907ce0c5c03f40a7862a4fcc05284a080ff173c0eb94392a7601fc8b640a5844e0f12004c011044610d40048d310366027c1dc80a502d6085425082c105e24c0a052c0110012027c1dc8d31036606b40c184350222029410a817f06c902960088009013e0ee46988183086a04440fe942507c2029204fcd31036606b40c18111086a027c0558364814b509441e813e8013347c004408b961e2eac9ae8a4c8093044c08a870e801310d4008804923f24c6c0bd90390b9640ac89f83b900110126008808b062a06d410e839f27e640c49b385d502261284107820b02b22084024875e811710d400883b902c6022c091820f035a029c052826504820b049c982ff08ba0a943938356814f00440b18123011610d49b183b9014e) (q (ReplayFast.packedGroup 6 0x56740598a8480c74d6c5318a61019a4d64ab84059a5a2016459b88231699016602980631459015e02c851125a2015c00485dd0bf21894460885b116a23f460a8bff1b0a255440a8bf50e6a0e3c0da93371755015e96880590a220164004813f029a00842fc935b00a62cdc20f814505422cbc4288859036a10c41d688fd109e37c433786270e6a15ac2b783890a2a015cab48f80829b17e49ad8b4c827f17e49ad8b2280b301640298a5a821b29ec0a28a72816710143bf841f0936434c40a40638012014c2fc86251182216c45a88fd1446018c4aa83ad036a1cd40b14059a5a2014c53d80090042014c54785dd021a00842f780530012299c0a285bd01660162086c5ef14f617e431288c110b622dc3e688b511fa1dfc20f849b102a043410c95852b3a0b2c3db832714cd04362de8d85144202ce0da9031075a175405940578b76015a06dc00917f213fc5f140b384260cac04fc82102e2083a029c02100a610d41b98d310222060c045809f0baa172c0d981ad0b7a051c09f85990026163c1b286e70dc61bcc1e082a90ef501362de80ad0099014e01085bd06e634c405985d5036606b422a40219a3e053406d802100a631e429f80270a22043462584230cd5053606d8a87004306140a680db00a614fc013859d086a00840e3810d02f2265c2fe85e10d6905e62ce85fd0012107c89581451f4a0c245fa410da06206d41d6810d0b9605e4a838236838f014c29f8027086a17f4288861f116a230447e885b1b0a265c004912d184a19bc39a85fd0012107c4b185d305421b6c1c78be109d62e8a010c801004107161d688c6804316742fe861f0a12008481881b526ce0eb439a85cb293643620c2c053007753fc01d81ad0f32099201dc435104209440b6803b0baa17620a6c14d00a6319c207904d17bd053606d814d02a714fc013414d82a6036c2ce85f90f4e05345478c1518e64d9c18480c90c99054e06d80530a7e054c2298c6682a7009c2ce85fb29fe04340a6c009049e30545478c510612555a086d031036a154206dc08b00a5032e145899881170dcc69881110b96175c0d981ad06b2135426f802c80a7347c06581b71b66022c029810d029a036c004866717ce14444da895511821cd442d8ba7115602645f9410d821a014c54340cb8116014c065935d1815036e9ae8bfa8197032c029810d01b5032e08680270116014c00480cb029a199c5f3814517e6005c5d3414da6ba3032065c053021a00245448a65028a29bc00b8a4a81172d14029c10d00a6022c06594790f9a22dc49880271b66034e4da8a7a819705342fe8435030a054c06981b501961cd401385fd126241b42764185801236cc0bbca6102bb4d745f140d38012034c0ae935d17d105762fe80090b3a4d7c3828be081a7034c54541538012009c53086b717c50536004814d0f9a22dc0a98db3136a29f20a9c009029a1f3445b8931004d022e029810d02a606d40ae817728f21fdc47e866f0e6a02640454177801205dc333851112aa1cd404c8ba282ef00247598a4282bb00240a687cd116e26d4498802708da293a0a9c153004e05742fe817728f205a43e68785116e0e4402c862482ef107c0db8009030a342c28889550e6a16cc6898177174506162fe800914be29442d98185123a298c52183c10162160c26b4185883e1dfc2018219116a22dc46088fd0f9a216c337823104d2505c1b0853682ef4e140ff415d801205343e68853116e0574455864282bb0024534935d17d9054e00485f90b3a24c445a88b711fa1f34a3c814d083e36146eb8a5f06122f820a6d47914d24d345f6409987524cda031c66502a605340ae4053821a14fc013853f0bf6043404c8623116a23f40318053166e14fc2fd84350132188c0da8523116a223c47e8b4d01961cd43c5952d09e20082065c3a50c69014e086800901960ffc0298a1d163a14446588173802e0562029c009021a032c1ff81b50bf6188c460885b00a6107c67a881505421cd41c78163a66e286a029d367022606d45888e8904660ea4410820b00a60ac2065c0cb1625057659c8d85164d054e5928d85163d05364558a2112e62cc2065ca1f164a032c41141459b0a4064455410d8222027c18040dba5a229e2069c5f914d21c1452f406380c62cba065c511143d02662ce802681271444515407f8a5e1142031cb471b0a2d3200dc3f70d79003625e85e68013004400494eb0c9d002600480110036104c0bd800d0772030c0319039017a172c4568b9b0126188c2cd957f041e02ac03f4093916a23f4044cb81174236145cc406380120034008801b00c6022404980270bf2026449886250a2228ea04cc43b0186230442d809900d22d44a0b841b170101a61dc817b0bda01a204cc8c110b622d447e81c7147e361451a40938022002400d800d0186018c0448071012626d451e40939182216c0e38a3c811300240068b6680c70024006801125a22e32006c011003605ec209800d20964c6c81c80d301be172c04c83b9017a22b4031841d011202ac0498cc328b5022610a820b0b365562031c08918bd0036008801b01b60434008801b0186018c013800d0012032a086c01b00224b440618063004e022406dc7a508d24cd2065c0cb01b616743c440db880217fc31191250612142453a40cb883a4f2473e81a7204a3b6c428859d038e) (ReplayFast.packedGroup 6 0x42e05b805114b502de05b88850215043e08a8a72821701440048a4d07821454058858328b902fe20f85d2816f0084028820b014314441848401104617ec82d841b17024c1c5d04091861210042fd85111046416c5bb841b260e2daa028c03901ce1c4201cc091043200e402880ff004200242fd80b7021607fc2f087b90c4a1f3c1e98425084222d445b80bf20ee1f34050818526b60562085c171027e014400487a50b7a22b4238810b021e10dc3748c810baa172c09081e10e9a156416181f121b905c60108039012202dc0fe813f0a6617ec10c805101fe076400480bf0efe10944138e050f7232b440190251012202c3e688b5120e071498e959b09de057c2e485670e0e212c44d85a4827f02dc01c85fb012200240c287cd116e20cc31240b7804201440048177219e02dc0b88417086e1e949838c811bd6543c86b81e0816f05dc02880212a2e446401c8091016e433c004819502e21e947998f6702d204fa0b8c177007202440ee817082ef01340b880390122014407f817702de319a0bbc009104e200c3e68965184905c601c81b682b32fe45f784b50a06345c441857317f904fe53c80c517f502de0048176812300e459b40658156542a01cc05101fe056401c80650bfe107412488030f9a02dc6fb809106dd02de0ac80650bfe014407f841d0492200c3e6901102b656ec01c8949148102460328021007205642ff805101fe1074124902510a2432c40187cd202255c420184490792166ca9b821900120b5c16582d3071e03040ad850b2a2e024419387b7038e0a246d44091a01a0242032c0210e8a00e60ac8051027e00e42ff80ff083a092481288511012200c1e4859b2a6e019420e84030892432c1c787cd2ae2404410c80091bee0b2c05b947911560c9c1ed877f01a331cc6348471188902de2858baf0156161201cc4bf0bfe03fc20e824910061f34808902510a2432cab88039080611244048119043205c40bc88ab064e0c2c41487dd01a202dc0d64171883a100c2ff80ff0492409442884492196200c3e690112ae2202410c82cb02e222ac19381ad87b61dfc0d641c789ca36e470141ad82de2f7c2628c5082e300240d68bb4827f056409f8021038e2d844af88c110b605c20e3c1c703a71ba43d28968838f00840e385fb03a6077c42987cd1bee2e4a0efc8ab0a1a2dec0ce8b52838f00240e3887f03bd06b605581ad260504fe09f815882e300840048b5b11562d742628b4e827f05c4010820110a6013409f41af835e1632100c8ab004205ce5c084c516ad056602880ff001205cc10085ff083a0924812880910a2241c1078a1d16260ffc4558449162a05640f993071639083e200893d14364ea450f8391144207cc9838a2c840300840b98af50e7a28620b9c05102e603fc2ff841d049240944288009164622ac59784c5161d07ce98e86db0a7105be3d2865c82c726640a6d34305fa0532028c021122e01440b1816f03fe080453d415d801205720b7ca2304022be20b1c051122e05bc0b181f3041e56ec2388a7307fa084645f8026841f56ec543878728f21f3442988b7260e22ac49881be83e756ec0048a6682c705bc0288021122e082c0b18021041e4d740f989b482c7083c0b189b4841f00249ae8b5a8417008451e416f80a2245c0b78a2b0403040c7a5416f80a249440108917143214442fd8af50612416c20d8af711c22bca028c021122e01440b781ff03bb29ec9ae81dc83cb1fdc3e681532b1905be511816f15f10146010891703ca100c02882012b76296a100c00916d22d6c518841f0a2226d47108cb111821b6c5a8885b269222ac5ae405183ca080448b80092b76081c1058051149a3acc539420bab762a3a103d5bb14cd02ce10c8625116e23043e6885b202202ccab8420183ca4d740108917147907960108917040228740f28af48403245c1008885122e28aa100c02114321acc58141ff96be4d7451b40bf817e269462c41fd96be0ae45c241f39182216c455847116b907c66dc930283c31ba42de88ad0f4a17542e5851927021be20efc95f16dd074e31288b71182216c3e69571202208646fb80b31729071e5ad8df716dd06e61d681b9042107164af8c20836f00845c641b3a04a23f43588e4680a3100c455805110a106b66dc8616822b0e4408a4171804205c20c2c18517f651e45f141859bee56146298169184105e60048bea82e70084580417180122dd20b1c8b711821f3442d947911562df44708b5482a7409447e870a829b0f3c981413f8f9a51e45cb40db875a549421785df0059014e95b908a8043347c010805302a501660db82230bde149c30a89390d9612dc35d405787ea1892010c0590042015a031c31307225222010c02100a64cec0be89490b7a071411c83e107ba158c031913f220a025c4a9406384720f841ee83e480b30084407805780ae0164031851100a6143452b406380c64d7496880db00b2015c28680530012298c53b814514da3acc52440db80b2014c02b87a680c70164288805300ae01642868a2480b34b44031805900ae17e4029813f00a600245f58a5b01b613fc0a28bf1002e2e9209fc00914ba30245f684fd0c49018e02c8b1d00a62874968800916262c5c1ff8145196205cc58a4059a5a217e402c935b0432015c029800900c6189445b88c10f9a216c0508df72b0a))) (q (ReplayFast.packedGroup 6 0x1554031408181962b7a031c19900c5011602286e901661eb44b440458196003c0688aed01662674059804501a2032c57880d101a604bc21480d1047e53140d983e1257e0202069c8e5027502ce06580d115be032c0088045001e03440598ac91596034c56381a7067102ce06580b307fe032c06880450bfe045456c80d3a60e034c06580d115e1034e06580d115be032c02280d101a6094c07940d38196034400780d315d9041e0d9947f071e02da069c0450a1a10943bf85ff04361894ac084b5116a221c8128575201d02ce00780d115d9011606580d11556011406980cb0022001c0598d31033213340ab8106816702cc069410b81962aaa069c0cb021502ce0658011000e044406880cb01661ba40d2899508ea2b7c0cc828b13722b62059c18d0222032c0688adf001e034457685f901a6058c068868101662b0a069c00f01a22a6c54e8aa101a6257c0a286db116e2a5c9a4839c831b032c06889c5040a1b6c56f80d102c603444c88af081a72a84069899082c71434572410b81a22aaa022c0cb06f2003c1388d3102221794022410781960344007806395b22bc456f806315d9034e2868a9a81974b44026c021035202b4010804d01a6042428f861718ce315c23584250319023e2178c4a809b00840d48021015a034c2e18163083a032c1c785ff011e1894026850b020e1a0a047c8b5116e40943e6900f202206640ad808e820f153415a84b304de121a047c0ad2569013602680d3035a142c0dd85630b7a14cc20e81630806042c0ec8119015a041c2d2889f114a228c41587d911a20c2c04786af1e15013602681b6837710740b184030bfe0e3ca99934727f506de06981b7015626648cb85e8836f1a0c0d6c5ff02c6189445a88b7118240943e6885b201e4044865819902b60e3c1ec40d58a6a22ba069c02101aa06a40698b8c83531b54074851b030626642bd846081a7008406a8109015a185c28f846b0bf6034c5d08b930c4a264445b86db10ee1bec35f92f082d702b430b886f02d50656460885b11562ef2083c06104ba3b6a028c5fd00a1041627d8107020a221c3e285750e0e14920b1c02101ca058a0c6c50d12be1ee445b80ff10ee0cdc0a14079873e01e20c2c26104d5058e01080ad0c2e245c28f85e908d603fc0a480c101d206141238162830b1224586831d0a05060e36a83b302e203a490d40a7873e029a0bcc40728e105de20e844282e716841ba4101881e04020b8c63b0bc505a6325845a82af060c23f4135849610e201fc1d9007d043e32385c082170b1c010404b83b2012a07ec1570641037e0ec81da81a3076407e40cf83b204d2065c4031b7902fe20a82a281771e7c05d40a18bfe07945474099895e0ad204bc51326b10246203816900c100869688020811b2d142ce8b4680cb02b42d8851f122e052405c80df036208342648491096101862ff82430c450146a628d328073123445a402180c2014401c8021171a29ec2ff85130c4a22d48128bc500ca508c61f40658bfe29ec2898625116a4c1c21e8c6680c300e400480ad0c2e36e49818bc480a300e40288c56807300e40288c0712be00e4032808d001244ac0288c070122018420e85ff116a2304812885b201e09249d4819901fe0e3c5fa94951755024600495bb14a1023601c80ad0012147ca2e8db926062eaa032c02116ce00e60508065019e17fc01c8051011a063442c408d80ca00e40508097019e023445f8a8e811b019420093a9071e023445580390142033c28685ff0c4a18e4539408d80ca00e40508009019e299a032c0390142025c0108065050e22ac5ab8b81037a1d5c04c4065804200240488a328073028404b80390012032c06885b3017e0f04032879503760d6404640bf8b6610042ff810b015a02fa085c199037a132c1c88bbc81a316cc2ff850d0c4a22d45da902503520192065c0970042032c2d9806516ad032e05080090042025c5ba8199037a257c01088b5106a2e0420d83130722032c1b640bf84260e3c14393a8816f17f405f40a1814200840288b93083a24dc54140a180a2002405686171b724c0c5e44097807202dc0be809700a200240508027021608e48b783dd02e1028605080d1019e17fc04b8401001205cc983810f14cd03460288c6d0142025c05b85330f0e014400487a519021cd46148d6101a105ce04b843700a2002401c80b702fa042c11c916f02e30f8406f87a5103611cc6698162816f028404b80b702e2074c0134171801205c40b987a5260e320439a8d61189505ce2ff821b0a4616743d28ded11e905c6616841d0b3a3b6c0d39307183902de050805118da0144634841d0bfe10042ce83c91db6174c07f8199034e0e3c5e4949518890286028802117262e640108009016e028451e40b78a1a17e431288c116ea216c4558172812f025c0108051110a2e8420f82a110b2213c3488b92812f025c0138a8f016e05667598a4c816f00240868a66812f02dc01c823907c20f74056851f286a025c0a340b78072014405b41218efe086c14889308197032c5ab410b875a133a069c50d172502de056851f0bd2185c1f680df090e191c8c3814680a3042c05b805101a5042e08588bf00a2009c45a9025024202dc0859307027f39f461f4121816e06da085c0b7004201440e640b7821626d408580b7004222d481292d716cd) (q (ReplayFast.packedGroup 6 0x167402340e5820604cc94b8244819f16842fc88d6807f4c1c01f810f085a1e74374917707c218cc86e403f9a3e0394067879d0bf6320437493071a561cd43a3803f15be150c61f403f8f3a2aac115803e81cb002c3ce80f3267a320498380270e6a0392079d3070016033c3ce8109267a3204013873501e6358456c81e917e903ce5558b8116ce068c18489e4819f1e7419180cf01330f0438981091a5617b484285c301620262072c00b00ba358451e40cf917e033a071c6470a2a170c8f640d78f3a0dc2067d307019d03562888800819f002c013879d25361e746408735177a2d5c6b08bc4817b40945c080f300160552056c3ff289d01760058a72803734ac00d8518805f170c7f7400b805e442c0054019983a37245ba400b805e4b440088bb5005e1794017800b25a2003c8348b0f1572058400881710a36017400c861d0b4602f46fd8bd108f23ee200cc02f0f3a115c1c7800b25a2003c83480ad161e2ae46ff87fb09261fdc81281610a36049c0fb8085028e052407f80d701c60c945ab819f003102f6005802f25a2003c834851b002205c45878ab902c201747ae8f9d03220b5416985270b5217bc7e78f270d96098c26e80e30aae448c9fe82a880bb00447c3861d1f123d542d48190801700bc96880ad00ba1e7457680df20d2146c5a380110c7e30c46ff87f7204a02f45cd8b99216a31341d380cf0dfe0a5400540cf80ba2f5a05ec157005d02b60b780ad005e2284067802f060e017457640ada5a200ba032c409019a08c43fe88790ffe086406a403583624c84016402f845a01743ce80ad00ca003c28d86ff04c61f0405e879f00ba08b40568065001e146c3ce81390dfe1b4401a86fd0dce020c0df8151013a00440d487170e4a01b46ae88d9169a00bc1a0406580ba08b405680bd0f3e1e742d98065186e4f841dc892312b10196116879d00ba02b42d98173017a1e7c02e879d045a02b4639806502360394036816b0262147c24a8811006a06120b5c79d0b6618643ef81d50d7e0f0498186f90dc6072a072c0bd045a019408d879d00ba02b44c4879f18e606fc1c883130b6603944dd813080cb08b402e8065015902f605e822d035205ac00840d5875e035467640bd817a08b402e879d18be046c0b5800f013a146c6ff87f7204a04e437f86fd006a1b443738083187e37241a081c10222038c4bd416b80ba317c3ce85b302d605ce28d813907824c0c01a81ca82d71e7402e8c5f0b6604e41e0816b0ef503963ce905f0e2e12541308770817b08b402e8c5f01ca06340d480bd01390396191802f045a01743ce8c5f06820394007809d0a3604e409786ff187e1bf4368826311b2054403685a90e4a1dc2072c22d00ba317c3ce86190b66039431483c1260602ac3004139845a26b2056cc5f0f3e31f2045cc3f18b6236456f405d815a4bdc05692d101161e74116805d11ca52a431f80cf0a3e2b64555879d0dfa1b6c1cd868080bb147c056910b0272022c02e80cf015a055c116879d02e64afc1ef8189186e2dd45f5886110061f3424a8849124e06aca408c2c831337fc3fb902517be21845ab417382e62ed46ff83930fee2e045df902510c105ce2d085f9034230dc60e8b751b92068c39f839b02e6062440241a18b42069409381a1170104e602e808b015a033c2b1879d161e0ef495792e30dfe1bf48e6800b05fa21d202ec0ad0f3a4a7c05692d1045a2b340ab8aab01162a7c3ce805d15b204e473e81a72a520c4c4028ae910722ae41de92af0dfe1bf41ef86d1001605441458c9d290101760678ad9155639f440187cd00b905360a693168353195c61240ad835208b404580ad013a033c30c887d015e18a20d4c22d0c321e7404580ad013a033c08d80110c7e17742d0806d27ee1fec44693ef0e2e06a43cf8c37034a19c20d4c22d0116046c056809d00da168400886190f3a033c31f85dd27ee1fec44693ef0e2e30940d2862d187d02b62b1879d015906960d181ea827f0f8486e40398bf216743108dd10071022e116808a81e7409409f408b8f3a08242b1808b013a02b6056851f286a20448c389168117022c079818d8f3a08240c1c04b184903ce191808b01be00bc3ce82090682319c4308805107224440c1408b8096195c017879d04120e5c3cf80df0b4217e41a081a12b1e33fc4028165092631e40fa808510f900be3ce820901161334059802e81a7145c1494063820e018c07980d300962dd41ea8c3682c72c8c1648b7481a7133402280f301a60024031813b986e0afc60e8017176903ce0838063008a04ec83480b301e6011409d90690646018c15f8163030730fc0978bc482c7018c2d0839707fe02da09dc063128204ec59b8b4d057e15da09dc063128216841cb83ff016e2d32079cc6709162e82031c0cb00222b34022816f00c610a4065804520d2146c2fc8af1153e055c555813b03ca4afca3c821f2b360f8457480c102b603cc0284157a2160a32031c0cb00222b34031810782de0112031c0cb15be018c083804501960044555813b157204be80b829507560ab40058db91b1d041e03180450a36032c1ff85f9008a2bc45558a9f0276041c3fb88b528f2087cacd862315d203040ad80f38b3651f2069c111086a146c4e282bb01d20ecc0c189250dce079c17f40b3822218ba031c0cb008a158c26681111a62) (ReplayFast.packedGroup 6 0x6c1a084350b8600e408d856101e603fc85d8026803f006400a803b0272003c0d4800b00fa0ee400d8341086a088c020879d003e10443ea82bb1c5e174406190a902360544063803f0df1007e00a80190bf61e7400781a9001601f401d869700da04e400d83410262170c01c811b003e019201dc015001e00640d4800b00fa0ee400d8341086a0104466803b0262046c2fd934d018a14443fe80470fce166c0618027217603fca458048807f1afc01f4019912a006c007800b0f3a2dd451e807d00e20ee401381090a220064580806916ad006e00d851100b9006e02e801b0bfe0054007800b035201f40588139017a009c3ea818b0b6604c40d080c90206270ca1140bd8036005400781a9001601f41dc85ff018602f43108131116a40940e1818481630054007801b0352002c03e83b9019e04c43ea80c3038602c2067c01b002a003c0d4800b00fa0ee43ce80bd004e4f842d9892302a2145437b8778817b0054007801b0352002c03e83b9017a030e00a800f03521e742ce812900d902f6005805d002a003c00d81a900fa17fc023811b018602c637081a080bb006c00a800b0081006e02e851102124c1c00580150162017403e8071004e24b42ff801b017a166c2ce80cf083a31a46058f9b0192272205ec5ff047e00543708621017a22d2067cff30dc230fa00dc79d266a175c64087471a561ba400580b100fa01c407b80e3003502c6005821100ba144402e85ff001e035c983810901622fac6148c1d061203240d380e4816300540078c2480bb033c005879d00fa24b40388027016205242ce8c81260e1cd40a7805c816306640d387bf00b900662fc8b67008e04a47a74015802a02c4007879d019e1a6c56680df0032043c111842b08ce2c8c28885fb023e2fac261849d296203f406086611859047e058800f0d362b3406f8019021e17ec067851108ce2c8c005879d269a10243e688b70c8a23cc2d08c2d176a063401340198162003c34d8acd01be00644998bea803308fc067800f0d362b343ce929f0032200c3e6934d04122c8a087c00f16e9033e007800b14cd02c63ce8633021e10b43749307027e4aba04ec3c10b7a05f4806406581f2316459c8c5d0bf6558c6728064807f38244b08644803f1dfc032400f807e007c007806d016202742d1816501be186400580410f3a14442fd864511ae22d445c811b0c52409424990170262101483d851510921b2c37e816903420c4c1c98dc9023e09ec0fb83410332068c1338085086a009c15782fd280902c600f83230f3a170c0c883c10162523c06782168323186401f800f0c5100e600580410a2210d401d93630272009c25a859d1b9a00e20c2ce7d0341003e3ce8633001d033e33f82b4801f007c3ce92d1001e103c8ee92bb15722f445ab88d91779003e968801f00161e740678191004e1f54007929f0b5e21243a487710e2e2c3c0c287fb10622ae40758bbc83231e7421494a7161e033c00f92d1030a1f3445b8563003e558432240cf8016293200fc03f003e033c0c881890139068661f879f18a1064601f80cf003e002c2de819100061f541018415202e2e6c1a081270272030400580410a26086c08184b51a4e201c45d8f9b048a18841e98569114d064600f832300161e740d080271c1644bc6dc867d0e4a05440c883c1056a128c37e41a1807e16f4191879d0ac6183c0c8c03f019e26b209cc2cd18ad033e231801f807e002c09c843b07fe010408d81a10faa033c00587d50bf20aec001843b023601043cf879d0b7a007c6398043018e1fdc3fe902510f2349c96b8e09115e03fc1a086bf08d610d437c82ff0dc61b9c8cb82a9032209aa0d0c03f027210ec005804107fe1e7c098866306121f3442988b7015a31440d2809d072e05dc0d0834103574da401341a582721e7c01f800b0876010409883090cc61f3442980ad18a218647598628827300fc00581390faa534c020811b034a033e067809c834b00fc00580410faa17e415d879d0b7a007c62b85131aa2031c3fb87fd20ee21e425a8e09115e349c35f846b01fe040c37c83410db61b8c37384350a020aa413582ff0912064636f920481fb239420684290576127436a85ef0ca203bc26c884528d20fec07e88b10abd04e601f800b0f3a04e4020811b02624d343e688b70322027406f81a1034a009a0d0c03f001619240204191807e04e408d800b008204c49a687fd0fee409406285bd0322009c2fd81a118ae319ca428341086a165c85d41a1827200fc30c81a0832300fc09c811b00160104098934d0fee41dc3ff82190c321e742fc81a118ae144c02387df096a064463341a190fa02c43144139801604e401381a10f3a0694007418d8b520ef40c641a590921c94a1741a18016009c191879d085211041ef8ebf07c20efc2d58db3102e51ec3a4875302a2437495686f90162545c14482b4831b1dec3bc90490e56098c09e4139807e1e742fc92d1031a037c5728139153e2b0c2898d510432011c3fb87ff20ee1a043ef84b503231dfc35f85c90df21594461418d8ac61e743e340ad872202b2079c5f901e5062606f80ed8a2a21f423c85b9025612a403b80ed21722534a3e4185a69a51e46054173ab3605c60ad944a82d750bc23c935502ab1c943a182a88293002c543413980162852093c5f12a3d033e28880ce81e7)))) (q (q (ReplayFast.packedGroup 6 0x168c4e7404d80d21074026806680d30004012804b16ea01ac034806680fb00940c1800080d7007c00080250096002c6138c2f081e168cad392bf183d019e00080250096299a02ec4250016168c4a580670ba50096012803f803e06240004025803e000406f803f0166002c012901700ba253c42c884f136a002c02e85fd129e2164427894b150d01761cb80470bf6007c0058c79182a0f2c4a5403f807e0094000806b0bfa107c02e8b9680db18542c394aa807f007c00080df01da000400585ff004a0e5c1ff93a910b2213c4a5885111fa078c245806d00fa0204047803e81030ffc62481f3179901f600f8001001617fc012839707fe4ea442c884f129631e2036c01f004a002c00085ff072e0ffc9d48859109e252c06f901710a201b40a9862480db30340f48a88807f002c01285ff00020e5c1ff801f01be1074a9980ff01ce4ea442888fd25f21cd442c884f10aa124c26581990be653141f087ef02b600fc2cd86c526a2145c0a1849909c500fe005862703ee142c1f84025804a103c214807d007e029c475403f80fa0094000800f007e002c0138d6700da119c5c0407d807e10940268025001e01f42338a3c80fb0094000801f01be405c0078a5b080a10a401f877f0016086c212806d14e60e4c1898dc9033e200c40292b90f6e20e436d82b7254e0db2036c71d00490196a2594f1285d01060328000804b007c00080df01da007c00080df202e00fc2fe81d9001601044ee8c3f18b6022c5ff82bf08460e4c18985a302ca252c5c6840518be4b9c68688b7016620bc53d83330a221b7438c80250a2a16bc8004041800200fc2fe800b18b6252c45a8bc5087a005c5c6403f807e01f4288801f0e3a314402084671741010618980010726046400f80df0be6002c6e488d91006409463c882f116a189c2d084790faa009c9b78c15285e056c2028d86807f007c023800f18cd00060008011159a000404081190f46002c036803f0bfa01040008ad9115654f442c406d8002020408c8adf0f4600040408119008202ec01380a7155610a456c803f0bfa002c0368ac3080a0da445a86248177000456c803f00164f242338aaa80db00fc21180810232002c33587d480830104036803f083e0004040811900162b0c1508859109e1e8c01f800b0bfa1892036c0010e3a2b7a020c42f007e17f400080810232002c15d901701c204d431288b5298a01044728aa4807f01b4000c081017603c401f80f30016008410180c30002033c2898b92819f107c00595810e7e2e02000c0cf0016008410182bb082a2dd41108000819f03cc061800b0042080c0a28b810083107c15d841502320884005842f0082388436d8013a996414c067942b05360a7400988e7030e21aa079c00b0042405c079400182f60e7c8f18001061903ce00580210406030c079845f003e002c5c295990fea1a42079c00b0042080c2b88b8c81e302ec0058021040601aa05dc03f0102002c69280ba81cb0aec21788fb02a2033a05dc00b2b7602ea067c2bb085e23ec829829d0fb6063c17540bb8436030c005801f0246144408189b507a610843e788b5017612d462c8571188d02ee83b85f9110e15cc1944081819e002c0658081008a02cc55540818016033c0658011159a002c06780cb008a03940408011202e44ac05d8ab9025e2b6205dc41f0bfa002c1c880bb2882064ca9940818016033c007808081cb002c06780d7819601b2067ca15001600841018a3d008e002c01080c308be035c15d84150006007c9e480e5024e36440678a5f07721cbc4c68cdd22f20f9c18c93a519050396061800b008e4f24110802108be035c2fc80e5202e07b4536812114dd03963bf85f9001629942ce80fa81af002c010820301ae011a067c00b0042105409380d90b7a05f42f882bb019d035e51e80c30016008408694cd1499033e21781af10da4fd40dc40a38146224a061c00b0042032c3ea40bd916e23043e6885b1bfe253c59b40b1953e51e4574403b801600ea053cdb3020102963ea935d182900ee01d947880fb007c633407580162c044a08b9880e7002c0854071803e2d3202ec3ff00b901b600f8af08073039c28b803880d7007c5d04065803e0192034c4250099019680b80de80bb002c3fc404d8016048a023ca8f003f347c005801f00121aa4008804d0faa17e400184110f0210dc374926d023a38bc15d905300ba1b5436692e92186151c8cb8c9303ae03fc03986a10dea01ac0028623116a409403a80411d26178200fcd1f003e2dd4032800b008e018c02280cb003e1aa42ff87a50c7e44b45668c3103c6152c60e4047803e011c032c01f0d523092023c04716e90176208839f014a029c18a91e327e6125a024c00b02c62b32023c00b040d007e3d2800b003e0344023839702de22fc64080271f6a16841a440478f4a002c00f80d103b21aa40b788bf1a3e4c1c1968026803f347c00581070d52007c0058109004101062888d48807f002c80b802080771f3436c403990ca12e4a2585a708f204ac2e384ab01e1007e0058adf142a56ec555401ba6ba2faa00cc00b00424d745614015965e3544622400f801641a4022400b803200543ce800f0352002c03e803b0d2e01b402081390a26007c1dc801b068217ec01c81310faa1744061866d023500e600580150082144c00781a900fa) (q (ReplayFast.packedGroup 6 0xfe2cd801f001628542d085a31bfe009c54387fb0a4e50bc4188717014203ac3098a3c807700e400a800f0b36000454f85a10b46009c5a28479285e1cac392851502a24d5403782a8807300e400a803b0016034457284ff142900ee00580d1009500e600a800f00d6007c0058a8f15e2168405240158016008422f800f0072005401d800b0042000c061859d001600842cd803f028a56ec014800b0042312c7a78515085e0eb40da91ef01c637c40a8403f801600842cd80291fe500ee061859d0b36002c010800300522a1a00ac0150072002c010845f0186002c01d84ff18ae05146228eb3179100ee061800b02b2043201cc039001e030c2ce800b0042000c2cd801f005231e201cc015080e030c2fc80258002007c0058c73151e025c0214015801e166c00a802500160084001802988f221f428a809b23de47342544015801e00a4061806b0002166c0058b4114561a4445a88b711fa06cc3e68d85160200541d6803a8053003c012c00b0042000c000808c801f002c0078029007e00943bf85fd007208642038623116a22dc3e68dff008e108c18992e7108e1b6c15b886700e5011e00580cb1546018c1d88ad68073009401f80290016003c00080470072014415f805307622c02029c00102ae2bfa028c00102ae2bda023c00b001e032c01285fd0096000405e8622807f00a40078047007e014400580012b4e2cba028c03f0016032c025c001153d00fe2ff821b0016101c04880610c46059c0af803f1169011e005800f0196000400f8071080e01840b08af08053002c00780250bfa00a4311800b0bfa086420388b5116e1f34a3c959b02ce057c01f8dff01962aac031899b15d900fe47e90250efe10944138e47263a363412d81048053179401440398016032c0008a9100c60ec454e4029804a17f4005800f0196017401f8622804b002c007806b004a002c06b402584ee37fa007c00b001e00a401280390bfa011c31188b70f9a37fc2fe800b0c4622d447e8a1515b24d7c6c287d51585011e01c800f00520094000800b153e2cbc15f87d5004e2c6c202805107260c4c00f80df116e20bc0324039801e00a4012804b00d5009600f800b0042030c00182bb1a4622d447e8025008e10a401c40478016030c0238d23116a23f40128d85116e1f3410f80c10bf20084000810d002a30fc20f892b19ea06543c7838f0e6a328c36d85bd0eee34dc1a340258016030c69188b511fa40940108003003e014c2068c511cfa0092029c00b0186348c460885b003e002c1738c66808f01ac029800b00421034970804680a701ac061800100162cdc0a28b2e8097007c0058af1151e144439040298bca00a2023c001001628ac4908b008053002c01485fd008e012c31188b70f9a37fc029841f125633d4973838f0e6a1b6c2758ab880a717f40058623116e1f346ff8ade8097011c014805d0095014604986268097000459b4047805210bc00580210576019c1d68047083e56ec67a92e70e6a1b6c2759525060a414c0258b56808f003c0058021008e030c69188b70b7a00a403384ff0f9a566c0ad821f01820aec2178c570daa40cc02882ed00a60f7c5c68cdf28e5019e00583ad14f6107c67a92e70e6a1b6c2758a4c808f002c01080290002011a025c1130b6d011e58794cd002e2c0201dc1b50302027a014c01f001601ac014803b008e1f54013804b26d256ec5d04047803e002c4a08af08077007c0058a1714fa00ec4a081aa8053003c03580010052007c00580210186348c45b87cd043e566c060815b008e16f463380432b761b545d082ed00a6005c4c040418dc6020a01dc01f0016285c1648a3e801f007c005800f007617f431188b5116e23f43e6804100ce51e40a54041800200ec0078b2f168a000400585fd0c46230442d88ab116a23f46c280c3007e1f542118d0d062622e424988b7105e1f340588b1b02ca0e4c2028141065e2c3c04282670fd500fe00080bd1531003e000800b007617f431188b70f9a00fc6ff80b1001600ec2fe8623116e1f3401f94790042003c020841f25ce1b6ca658bd08083002c01d85fd0c4622dc3e68965007f00fc01380010076010402e8b37161e4cbc2368b00807f000401d804100ba00fc5a2402d844610bc15d840d20c60fec07780dd0636090429d802c807f158c0208001001617f431188b70f9a22d444788fd204a148c0588b3710c201d401f83a325fe4082020c00b0042010420f92e70db6532c01f4041801600840008993166d00ee00f806b007601ac02085fb00cd00ee061803b18f101ae000807080cf1f5406180010016188c45b87cd1bfe566ca3c836b26be2b0202ec41f07fe00040058cf5016e4b9c39a838f072e0dfc5494041803e002c4a080408097000400f800b167229f40bf8c00808300ec575403f80022c3a01cc40d298a00969708088801f002c4c980208003007c00080df001e00fc0058063004a012c01c8c30801f0094000804b001e168c616400f8002019c005804b004a00fc0078041225a007c06f80b300d602dc1ca85fd16ea30b402e8c1c80cf00fc007807c807f01ac01f801f0002037c80b80250096019c3598bea807f00fc233807c809b11bc60f403f807e0132035c0250002012c034c01f186d0136033801f0002037c80b80250096002c034804d16ee2dc45ad85fd083e) (ReplayFast.packedGroup 6 0x20bc6b4832f0ce601ac99e806480d70e54044950d0e761c6a016c04b00160ffc0348313072a106c10d804301264d5c0168803204a019441787b710a205dc035815b02c2059403a80670be240a41c18717066200ea00ac04d00d210840038009001e0e54005801500864d5c40190250f9a21446af803b0c7a01dc9a98075082a01ac0ad8165089a17c4033406b8c16150c39a95b90afe166ca7d4015800e002c99e801500c9013611f879d0f620134047806b00f201f4008875900dd023e3ce8007001e002c1ff808e809b1ec43ce804b00d2067c3d2804313c601349e492b908060ffc200828b00ca1b6c03a800b00764f842c483848137023c1ff84010016089401d4041805e001c00d805b0022002c1cb842f052a0eac7cb83090076532c69b94e70081026636d86e911fe010a039c79d0c2a003c005828b086a01ca048c435082a24641f4818e80e74db44dc4053886a50141818199012101460298073019a0142029c0c9018a014a01bc717006d025e06380c91635024e3bf804281230a2c4dc408f8c12078a046c41f084d022e1c8831302f2333416780ac8113167c1cb81651b0102160da94950226143a000c0010871020e0008bba81030004700407d80022dfa03dc00120e901e60008a7080ef0004638407580022d2a039c001150101c600087a080df000460d406b800230f2034c001189d019e0008c7680cb000463d406380022dca030c001171501760008c5480b7000457740578002301202ac0011765014e0008b3e80a30004514404f80023192026c60b083a0e540cf89e3216a0f1ca1d403d807a532c2178d370dc6020c36994e8807b249405c803d04421054026805501c900f64928295007a0b8c15580b9026e52ca01ec9250172532c15d842f009a0bac02a804f02a203d4a63803c809b1afc369805b01c9012e000912118c501263ce8144808f1b54a5a4043800231fa01fc14d133100b60008c35005210fc62740198032009c2d9802d0002318c01ac019004e16cc01680350f4a0064013933d006b0064013853f006a00640138001173a00045cf803f0002010a022c0011739010e96b902510a20a84609403f80022e7c3ce8989005200ec6af8851204a4b5c5ce403b8002304a01cc001175100d600c80270b6600b400c80270072080c15d84f7082a16cc01d826120660bac06c803f0782010c01a81171081010e248809b128d00fe00c80270f2a0faa01dc019004e10542d9803b007e05b40fd86d704761ecc0ba403f89ee10542268235121e1b5a01dc019004e13dc15d8415047216cc3ca83eb01b211ec11a86d703f2002481981871dfa1bd410b403989ee16cc20a8757037a036c36b80d9047500ce1e0802f80022f6a016c60d0dd500ae0008bc280530004a60401980324ca400740258782007c9a09049098d00660158001186a130400c40218f4a026200fc3c10ef5006600080190f0e001c1ff8a8d0036313c1c8873f08662e741018c13061211143ce8bdb0ac60f0404e8ff1005e1d6c2cd8216803700047598bda803300040038c7f273e005600083ff0c0a4c1c6278d61022a1cd437840118002065a007c0010a81002e0008c348013000454640078002318a001c24105fd000600580070012004420882bb0196030c2fc8003044610d48548e2f119a0544829830500f6044c00a8001001e0304ab880d526b1003e15d8411039e00cc1744001802a003c00080070006002c00480110cbe030c00c851112aa1cfc5974019800e002c0008011019628aa00ac00f000e000c0058009119a0044065865f018617e482585e100ad003e00080070006002c00488cd0022032c06185f9003e003c4ab8024801f001c008801f2096319a001c00f0016001c00480112096032c00180c3002a00645c68a3d1702033c39f851319ea2e4c2cd80291e9d006600580070386002200ac0070022030c00580cb0012412c9e48015187e56ec5394015876a0fe403c400f8016001c00880cb2096007c54787ab1741001e003802102ae001c00580450042006403180150196003c00f8b75186e2b346188beb0bfe102400d81e5185a05c41174021800e008400783b10016018c6184021801e002c00380cb00020124010800f030500860058007001e032c566401b80161b0200cc0e90939001e00a8007001e002c00d8038800f0064007803b0faa00840058acd000e0f5415f86d516ea3074422802c8077005401d800f007e00e4021866717d5010e00a803f0072003c005815c807f00840078001003e002c3ea8c25009204ec566403b80420004007801f001629a45928c27159e56ec5bb89b51182216c31b804c8043002c010845f0032030c0058021001e00e461285111322255436d855c8073003c5334019801e01a200ac00f00022c8a007c019002a003c2cd80391bfe00ec01f800b008a17bc28d816a807f002c031804501a62f5a01dc5a30016032c00f956118f217f40f283b1172d00e6005804500c6032c576803902e6002c065801f15e217f40f283b1155500e600580cb008a018c576801f15e217f400080b103ca2aac05181c080330054007800b008a032c0008a9f0b42168c5a38b450bde50bc28b847902aa123cacf4015801e005401c803b001600fc02187d50032358c6ff4043807e166c2b185a12ac211e443e8515095201dc00c91cd2479))) (q (ReplayFast.packedGroup 5 0x347c96880830fc23eb47d881130ada15ac7b6800504ca425c82986e723521bcc874401fa5a200ac00f4035a13e00d201cc2bb089d006608c8018806b465c8c382fe80570ea4042402980560e5c02a40258f5e14742df8cd50d1e116437f81c9207a43a436a8486802b10ec08c8041002900861ae82951e563c7c346828f205e23248d290c11e3a36e4792400d82320032001c0390006016c01783bb003f004408c8007006a01d40148069083600fc00580210086024c00f803b0612369c045807700ce16f402c80650092009200fc043086a0f0403485eb057634dc30380470f3a007c2e191a8808f0ffc046814501321cd4032807f110100fe008800b078201a408c80450842442c003803500520ffc03a802100863e5c219860b0612019401d85b3003e1e7469f808d0cb2259c04c80770e6a0a640338d210b25007e2d983c1003e1de4824871704c2357409e872b00cd00e6004800300b600bc01c9303048e0f0405585e90b8633dc10980870c0500e6004800300b600bc28f803e806f00e4015402381f23c84006c09700a2015a001c04b004601a4003804500d60024007800b00de019430a88a9086a3a3c0038395001e002c1ff80430c0e10d4001879d011a026439a800d007601cc829400d8012003c00583ff0f3a4b2442b87e7072a02641848505005e01d42d7800d00a6344c0398113048201b4054847d096649741574003800e0e54004800f00160ffc02186070626106c001803b06125234017885110ae23f43f385af26fa003437e86db03921e44033873502ca00dc3b8400d8a16145409980c900ed000e21a861504460aec0178d37008e000c36d908d02261be42da82610d9a02443c1852d04d60032001c02f0086001c004800f00160ffc0014047808e1ed2001c2bb086a181c2d7863d00ee52dc36487cb00ea241448c87910e6a0b6468980bf000501be0378d1f008501be18983950e7e359c48890ff0cf21e7441b86db06121f34017803b086a1be469b82bb00f6024403b935300e901ae0118045005e147c0578111028d01362908cec80971ec40164023809a008c016c633005d008e02680150046066c0258069008600b49ab88050f92200c3e6819f072a08fc31483b700d601bc03283871b26019c188941080df0edc9f082db0e5a2562035c069072a076403a93f91eda019c0e8872f06cd00b69ab902510a20e5420d84470c6e100403a803b012a00ba011c0150096002c034804d005a1e1c011806b00e2026a011c39502ca019c011806504fe5432035c90b205e2434471800b0626067c1ca841b00d61fcc41b81ef13160db434a88bc80d7002c1ff8313072a) (q (ReplayFast.packedGroup 4 0x10400140018002147401740018a3e147428a80010016001401180088003147488580070a3a147c004910b0022000400a8003002e0112005c51d0006145401e40058a3a00bc28f851d0a2a002c00f80050012003ca6580f9001a0082002c01f0e3a147c28e8515003e003c0058009016a00640028013006e18ac9a483e1058200e4a8b811719a617c400e8234802710bc20a82bb0025001628f851d003e0014004400b80161bcc28e802c80171b6c28a851f0a3a0024285801f00161ba400d805d009e12d4002802500c1001600b8004804b181c08192c12909006e00483090c5200f401d400b80120064000800f001600a40038017002a0e5c031400b8016001c1ff8098800b2f141848bab005e0014013801b07162c3c9fc87f711fa1ffc10c870317be1dfc20f8607004a16b402f937f009a2f22002c0051571009e01786110bb62f4200dc01b003f1474001401ba242009c00d91210102007c7d7402782320064015401f803e000400c850b004d007e2858031004e007a018c03303b2142ca64812500623cfa019c12d1dfd00ae00783c2804f1ebc38185bf19aa23dc34789150dc646a482484bb0552542200fc0190101006e89080198036000a008c0110031001689080330a7e4b4400f80370232003c01385c3003614fc21a82bb006a) (ReplayFast.packedGroup 1 0x50002001c3188002800f16fc00140058f5e000e001802f000a067400440058096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40184 : (runProg 6 (evenMask 217) (s40184,get4 s40184 0) p40184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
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
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h46 h62 h80 h87 h88 h100 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40184 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R Z7797 u116 116),(R u1 Z3 1)⟩,⟨Z600,(R (R Z4730 u62 62) u126 126),Z600,Z600⟩,⟨(R u29 Z1502 29),Z5463,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6382,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3688,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z930,Z4871,Z930,Z930⟩,⟨(R u100 Z1753 100),Z5883,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2558 113),Z6554,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u39 Z307 39),Z3882,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5071 u62 62) u126 126),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u39 Z1998 39),Z6074,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2893,(R (R Z6785 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z500,(R (R Z4248 u62 62) u126 126),Z500,Z500⟩,⟨Z1406,(R (R Z5256 u62 62) u126 126),Z1406,Z1406⟩,⟨Z2214,(R (R Z6236 u16 16) u80 80),Z2214,Z2214⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7362,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3517,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4756,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),Z5599,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6426 u116 116),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z179,Z3729,Z179,Z179⟩,⟨Z986,Z4920,Z986,Z986⟩,⟨(R u100 Z1855 100),Z5968,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2616 113),Z6586,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z359,Z3998,Z359,Z359⟩,⟨Z1304,Z5118,Z1304,Z1304⟩,⟨Z2083,(R (R Z6112 u16 16) u80 80),Z2083,Z2083⟩,⟨(R Z2970 u60 60),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z519,(R (R (R Z4307 u20 20) u62 62) u126 126),Z519,Z519⟩,⟨(R u124 Z1443 124),(R (R Z5312 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2249,Z6282,Z2249,Z2249⟩,⟨(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R (R Z3285 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3581,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z741,(R Z4784 u20 20),Z741,Z741⟩,⟨Z1624,Z5662,Z1624,Z1624⟩,⟨(R u49 Z2500 49),(R Z6466 u88 88),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z247,Z3764,Z247,Z247⟩,⟨(R u93 (R u87 Z1082 87) 93),Z4959,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1925,Z6004,Z1925,Z1925⟩,⟨Z2744,Z6628,Z2744,Z2744⟩⟩,⟨⟨(R Z401 u80 80),Z4062,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1345,(R (R Z5163 u62 62) u126 126),Z1345,Z1345⟩,⟨Z2156,Z6154,Z2156,Z2156⟩,⟨(R Z3022 u60 60),(R (R Z7073 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z551,(R (R Z4464 u62 62) u126 126),Z551,Z551⟩,⟨(R u124 Z1459 124),(R Z5364 u20 20),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u124 Z2287 124),(R (R Z6314 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3325,(R (R Z7453 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4827,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5742,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,(R Z6512 u116 116),Z2522,Z2522⟩⟩,⟨⟨Z285,Z3830,Z285,Z285⟩,⟨Z1128,Z5011,Z1128,Z1128⟩,⟨Z1971,Z6040,Z1971,Z1971⟩,⟨(R u120 Z2815 120),Z6676,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z471,Z4156,Z471,Z471⟩,⟨Z1364,Z5213,Z1364,Z1364⟩,⟨Z2188,Z6196,Z2188,Z2188⟩,⟨(R u124 Z3082 124),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z573,(R (R Z4547 u62 62) u126 126),Z573,Z573⟩,⟨(R u93 Z1486 93),Z5431,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3392,(R (R (R Z7477 u16 16) u80 80) u116 116),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z607,(R Z4735 u20 20),Z607,Z607⟩,⟨(R u29 Z1508 29),Z5480,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6394,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3707,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z934,Z4888,Z934,Z934⟩,⟨Z1765,Z5902,Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z6562,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z328,Z3886,Z328,Z328⟩,⟨Z1215,(R Z5076 u20 20),Z1215,Z1215⟩,⟨(R u39 Z2003 39),Z6082,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2921 113),(R Z6822 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z504,(R Z4262 u20 20),Z504,Z504⟩,⟨Z1410,Z5262,Z1410,Z1410⟩,⟨Z2225,Z6254,Z2225,Z2225⟩,⟨Z3216,(R (R Z7404 u16 16) u80 80),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z671,Z4763,Z671,Z671⟩,⟨(R u93 (R u87 Z1581 87) 93),(R (R Z5623 u62 62) u126 126),(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,⟨Z2478,Z6434,Z2478,Z2478⟩⟩,⟨⟨(R u100 Z183 100),Z3735,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1029,Z4930,Z1029,Z1029⟩,⟨(R (R u100 Z1865 100) u116 116),Z5978,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6594,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z366,Z4016,Z366,Z366⟩,⟨Z1321,Z5129,Z1321,Z1321⟩,⟨(R u109 Z2115 109),(R Z6122 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2982,(R (R Z6939 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z536,Z4326,Z536,Z536⟩,⟨Z1447,(R Z5322 u20 20),Z1447,Z1447⟩,⟨(R u124 Z2271 124),(R (R Z6295 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3297 124),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z748 u16 16),(R Z4790 u20 20),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1630 u16 16),Z5687,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2507 113),(R Z6476 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z263,Z3793,Z263,Z263⟩,⟨Z1096,Z4982,Z1096,Z1096⟩,⟨Z1937,Z6014,Z1937,Z1937⟩,⟨(R Z2757 u56 56),Z6640,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4080,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1350,Z5182,Z1350,Z1350⟩,⟨(R Z2162 u46 46),Z6168,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 Z3028 124),(R (R Z7080 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z557,(R (R Z4505 u62 62) u126 126),Z557,Z557⟩,⟨(R u29 Z1470 29),(R (R (R Z5388 u20 20) u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z6318 u16 16) u80 80),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3333,(R (R Z7460 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z906 u20 20),Z4837,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5800 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),Z6524,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z289,Z3850,Z289,Z289⟩,⟨(R Z1142 u88 88),(R (R Z5040 u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1975,Z6050,Z1975,Z1975⟩,⟨(R u120 (R u87 Z2822 87) 120),Z6694,(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z478,(R (R Z4184 u62 62) u126 126),Z478,Z478⟩,⟨Z1376,Z5221,Z1376,Z1376⟩,⟨Z2193,Z6204,Z2193,Z2193⟩,⟨(R u124 Z3090 124),(R (R Z7293 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z580,(R (R Z4616 u62 62) u126 126),Z580,Z580⟩,⟨(R u93 Z1490 93),Z5437,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3397,(R (R Z7486 u16 16) u80 80),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z615,Z4742,Z615,Z615⟩,⟨(R u93 Z1531 93),Z5498,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),Z6410,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3718,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R Z959 u20 20) u23 23),Z4904,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u100 Z1800 100),Z5942,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2588 49),Z6572,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3974,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1254,(R Z5087 u20 20),Z1254,Z1254⟩,⟨(R u39 Z2039 39),Z6090,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2934 113),Z6856,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z508,(R Z4272 u20 20),Z508,Z508⟩,⟨Z1414,Z5278,Z1414,Z1414⟩,⟨Z2237,Z6262,Z2237,Z2237⟩,⟨Z3237,(R (R Z7416 u16 16) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z695 u16 16) u46 46),Z4769,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1591 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2486 u80 80),Z6448,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u100 Z187 100),Z3741,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1039 u116 116),(R Z4943 u20 20),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5986,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z6604,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4042 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1329,Z5137,Z1329,Z1329⟩,⟨(R u109 Z2128 109),Z6136,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2992,(R (R Z6944 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z542,(R (R Z4362 u62 62) u126 126),Z542,Z542⟩,⟨Z1451,(R Z5345 u20 20),Z1451,Z1451⟩,⟨(R u100 Z2277 100),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7437 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z773 u80 80),Z4800,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1654 u88 88),(R (R Z5707 u62 62) u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2511 113),(R Z6492 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z270,Z3799,Z270,Z270⟩,⟨Z1106,Z4991,Z1106,Z1106⟩,⟨(R Z1946 u46 46),Z6022,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2772 120),(R Z6654 u116 116),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4113 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,(R Z5197 u20 20),Z1354,Z1354⟩,⟨Z2178,(R (R Z6175 u16 16) u80 80),Z2178,Z2178⟩,⟨(R u124 Z3032 124),Z7157,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z561,Z4510,Z561,Z561⟩,⟨(R u29 Z1475 29),(R (R (R Z5401 u20 20) u62 62) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2316 109),(R (R Z6323 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3351,(R (R Z7464 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z922,Z4844,Z922,Z922⟩,⟨(R Z1733 u36 36),(R (R Z5809 u62 62) u126 126),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2530 49),Z6536,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z293,Z3855,Z293,Z293⟩,⟨Z1146,(R (R Z5056 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u39 Z1983 39),Z6058,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2869 120),(R (R Z6716 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z489,Z4211,Z489,Z489⟩,⟨Z1384,Z5240,Z1384,Z1384⟩,⟨Z2203,(R Z6212 u116 116),Z2203,Z2203⟩,⟨(R u124 (R Z3099 u116 116) 124),(R (R Z7299 u16 16) u80 80),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4668 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1494 93),Z5445,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2362 109),Z6350,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3432,(R Z7641 u88 88),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4751,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,Z5589,Z1553,Z1553⟩,⟨Z2435,Z6418,Z2435,Z2435⟩⟩,⟨⟨Z175,Z3724,Z175,Z175⟩,⟨(R u87 Z969 87),Z4910,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u100 Z1848 100),Z5958,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2612 113),(R Z6579 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z353,(R Z3987 u20 20),Z353,Z353⟩,⟨(R u93 Z1287 93),Z5093,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u120 Z2070 120),Z6100,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2966,Z6894,Z2966,Z2966⟩⟩,⟨⟨Z512,(R Z4292 u20 20),Z512,Z512⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5301 u62 62) u126 126),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2241,(R Z6272 u116 116),Z2241,Z2241⟩,⟨Z3261,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z720 u80 80),Z4775,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1595 93),Z5654,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2493 49),(R Z6458 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1065 u23 23),(R (R (R Z4950 u20 20) u62 62) u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 Z1906 109),Z5994,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),Z6616,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z383,Z4050,Z383,Z383⟩,⟨Z1341,Z5147,Z1341,Z1341⟩,⟨Z2145,Z6144,Z2145,Z2145⟩,⟨Z3012,Z6991,Z3012,Z3012⟩⟩,⟨⟨Z546,Z4442,Z546,Z546⟩,⟨(R u124 Z1455 124),(R Z5354 u20 20),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 (R u100 Z2282 100) 124),(R (R Z6310 u16 16) u80 80),(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨Z3318,(R (R Z7445 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z87,Z3618,Z87,Z87⟩,⟨(R u49 (R u1 Z846 1) 49),Z4806,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5724,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),Z6500,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z281,Z3813,Z281,Z281⟩,⟨Z1114,(R (R Z5000 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1963,Z6032,Z1963,Z1963⟩,⟨(R Z2785 u126 126),(R Z6664 u116 116),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z455,(R Z4128 u20 20),Z455,Z455⟩,⟨Z1358,(R Z5207 u20 20),Z1358,Z1358⟩,⟨Z2184,(R Z6186 u88 88),Z2184,Z2184⟩,⟨Z3044,(R (R Z7191 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z565,Z4531,Z565,Z565⟩,⟨(R u29 Z1479 29),(R Z5407 u20 20),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2320 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3359,(R (R Z7470 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3675,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z926,Z4852,Z926,Z926⟩,⟨(R u100 Z1749 100),(R (R Z5852 u62 62) u126 126),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2554 113),(R Z6546 u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z297,Z3868,Z297,Z297⟩,⟨(R u87 Z1190 87),Z5062,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u39 Z1990 39),Z6066,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),(R (R Z6749 u16 16) u80 80),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨Z496,Z4232,Z496,Z496⟩,⟨Z1389,Z5247,Z1389,Z1389⟩,⟨Z2209,Z6224,Z2209,Z2209⟩,⟨(R u124 (R Z3103 u116 116) 124),(R (R Z7304 u16 16) u80 80),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨Z593,(R (R Z4702 u62 62) u126 126),Z593,Z593⟩,⟨(R u93 Z1498 93),Z5455,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),Z6366,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3452,(R Z7748 u116 116),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,Z7802,(R u1 Z4 1)⟩,⟨Z601,(R (R Z4731 u62 62) u126 126),Z601,Z601⟩,⟨(R u29 Z1503 29),Z5474,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2394 45),Z6383,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3697,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z931,(R (R Z4874 u62 62) u126 126),Z931,Z931⟩,⟨Z1755,Z5886,Z1755,Z1755⟩,⟨(R Z2574 u116 116),Z6556,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u39 Z309 39),Z3883,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5072,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u39 Z1999 39),Z6076,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u49 Z2895 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z501,Z4252,Z501,Z501⟩,⟨Z1407,Z5257,Z1407,Z1407⟩,⟨Z2215,Z6238,Z2215,Z2215⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3527,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4757,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1566 29),Z5602,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2458 u16 16) u46 46),(R Z6428 u116 116),(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩⟩,⟨⟨(R u100 Z180 100),Z3730,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1017,Z4925,Z1017,Z1017⟩,⟨(R u100 Z1857 100),(R (R Z5970 u16 16) u80 80),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2617 113),Z6588,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z360,Z4003,Z360,Z360⟩,⟨Z1307,(R (R Z5125 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u45 Z2084 45),Z6114,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z6935 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z522,(R (R (R Z4308 u20 20) u62 62) u126 126),Z522,Z522⟩,⟨Z1444,(R Z5314 u20 20),Z1444,Z1444⟩,⟨Z2255,Z6284,Z2255,Z2255⟩,⟨(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R (R Z7429 u16 16) u80 80) u88 88),(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R (R Z3286 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3582,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z742,(R Z4786 u20 20),Z742,Z742⟩,⟨(R Z1627 u16 16),Z5673,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2502 49),(R Z6468 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z255,Z3765,Z255,Z255⟩,⟨(R u93 (R u87 Z1083 87) 93),(R (R Z4964 u62 62) u126 126),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1930,(R Z6008 u116 116),Z1930,Z1930⟩,⟨Z2753,(R Z6632 u116 116),Z2753,Z2753⟩⟩,⟨⟨(R Z402 u88 88),Z4070,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1347,Z5164,Z1347,Z1347⟩,⟨(R Z2157 u46 46),Z6156,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3023 u60 60),(R (R Z7074 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z554,Z4470,Z554,Z554⟩,⟨Z1460,(R Z5368 u20 20),Z1460,Z1460⟩,⟨(R u124 (R u100 Z2288 100) 124),(R (R Z6315 u16 16) u80 80),(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,⟨Z3326,(R (R Z7454 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4829,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5745 u62 62) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z6516,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z286,Z3843,Z286,Z286⟩,⟨Z1138,Z5023,Z1138,Z1138⟩,⟨Z1972,(R (R Z6042 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u120 (R u87 Z2817 87) 120),Z6680,(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z472,Z4162,Z472,Z472⟩,⟨Z1368,Z5215,Z1368,Z1368⟩,⟨Z2189,Z6198,Z2189,Z2189⟩,⟨(R u124 Z3084 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z574,(R (R Z4548 u62 62) u126 126),Z574,Z574⟩,⟨(R u93 Z1487 93),Z5432,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3393,(R (R (R Z7478 u16 16) u80 80) u116 116),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3467,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z612 u80 80),Z4736,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),(R Z6402 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3708,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z936,(R (R Z4892 u62 62) u126 126),Z936,Z936⟩,⟨(R u39 Z1783 39),(R Z5907 u88 88),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2578 49),Z6564,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3887,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R (R Z1224 u20 20) u23 23) u56 56),(R Z5077 u20 20),(R (R (R Z1224 u20 20) u23 23) u56 56),(R (R (R Z1224 u20 20) u23 23) u56 56)⟩,⟨Z2030,Z6084,Z2030,Z2030⟩,⟨(R u113 Z2927 113),(R (R Z6823 u88 88) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z505,(R Z4264 u20 20),Z505,Z505⟩,⟨Z1411,Z5263,Z1411,Z1411⟩,⟨Z2233,Z6256,Z2233,Z2233⟩,⟨Z3232,(R (R Z7409 u16 16) u80 80),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z692 u16 16),(R (R Z4766 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1582 93),Z5624,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2482,Z6438,Z2482,Z2482⟩⟩,⟨⟨Z184,Z3737,Z184,Z184⟩,⟨(R Z1036 u88 88),(R (R Z4935 u62 62) u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u100 Z1866 100),Z5980,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z6595,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z369,Z4023,Z369,Z369⟩,⟨Z1323,Z5131,Z1323,Z1323⟩,⟨(R u109 Z2116 109),Z6128,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2986 124),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z538,Z4328,Z538,Z538⟩,⟨(R u124 Z1448 124),(R (R (R Z5325 u20 20) u62 62) u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2272,(R (R Z6298 u16 16) u80 80),Z2272,Z2272⟩,⟨(R u120 Z3298 120),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3593,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z767,(R Z4792 u20 20),Z767,Z767⟩,⟨(R Z1631 u16 16),(R (R Z5691 u62 62) u126 126),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2508 113),(R Z6478 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z264,Z3794,Z264,Z264⟩,⟨Z1098,Z4985,Z1098,Z1098⟩,⟨Z1940,Z6016,Z1940,Z1940⟩,⟨(R u120 Z2763 120),Z6644,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z406,Z4094,Z406,Z406⟩,⟨Z1351,(R (R Z5185 u62 62) u126 126),Z1351,Z1351⟩,⟨Z2170,Z6170,Z2170,Z2170⟩,⟨(R u124 Z3029 124),(R (R Z7081 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z558,(R (R Z4506 u62 62) u126 126),Z558,Z558⟩,⟨(R u29 Z1471 29),(R Z5389 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2313 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3335,(R (R Z7461 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3642,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z907 u20 20),Z4838,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1712,Z5801,Z1712,Z1712⟩,⟨(R u49 Z2527 49),Z6528,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z290,Z3852,Z290,Z290⟩,⟨(R Z1143 u88 88),Z5041,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1976,Z6052,Z1976,Z1976⟩,⟨(R u87 Z2828 87),Z6696,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z481,(R Z4192 u20 20),Z481,Z481⟩,⟨Z1380,Z5235,Z1380,Z1380⟩,⟨Z2197,Z6206,Z2197,Z2197⟩,⟨(R u124 Z3091 124),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z581,Z4651,Z581,Z581⟩,⟨(R u93 Z1491 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),(R (R Z6346 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3399,(R (R Z7487 u16 16) u80 80),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z616 u80 80),Z4744,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2420 109),Z6412,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z172,Z3719,Z172,Z172⟩,⟨(R Z960 u20 20),(R Z4905 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1817 u103 103),Z5946,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),Z6574,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3976,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u29 Z1255 29),Z5089,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2045,Z6092,Z2045,Z2045⟩,⟨(R u113 Z2939 113),Z6862,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z509,(R Z4280 u20 20),Z509,Z509⟩,⟨Z1416,(R (R Z5283 u62 62) u126 126),Z1416,Z1416⟩,⟨Z2238,Z6264,Z2238,Z2238⟩,⟨Z3258,(R (R Z7421 u16 16) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3570,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z714,Z4771,Z714,Z714⟩,⟨(R u93 Z1592 93),Z5642,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2487 u80 80),(R Z6452 u88 88),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z188,Z3756,Z188,Z188⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z4945 u20 20),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5988,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u49 Z2682 49),(R Z6606 u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4043 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1330,Z5139,Z1330,Z1330⟩,⟨Z2136,Z6138,Z2136,Z2136⟩,⟨(R Z2997 u126 126),(R (R Z6945 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z543,(R (R Z4363 u62 62) u126 126),Z543,Z543⟩,⟨(R u124 Z1452 124),(R Z5347 u20 20),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2278 124),(R (R Z6306 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3309 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z774 u80 80),Z4801,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1655 u80 80),Z5718,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2512 113),Z6494,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z275,Z3800,Z275,Z275⟩,⟨Z1107,Z4993,Z1107,Z1107⟩,⟨(R Z1948 u46 46),Z6024,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2773 120),(R Z6656 u116 116),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4114 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R Z5199 u20 20),Z1355,Z1355⟩,⟨Z2179,Z6178,Z2179,Z2179⟩,⟨(R u124 Z3033 124),(R (R Z7173 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z562,Z4519,Z562,Z562⟩,⟨(R u29 Z1476 29),(R Z5402 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2317 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3352,(R (R Z7466 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z923,(R (R Z4847 u62 62) u126 126),Z923,Z923⟩,⟨(R Z1734 u36 36),(R (R Z5816 u62 62) u126 126),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2531 49),Z6538,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z294,Z3856,Z294,Z294⟩,⟨(R Z1147 u88 88),(R Z5057 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1984 39),Z6060,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2874 120),Z6724,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z491,Z4212,Z491,Z491⟩,⟨Z1385,Z5242,Z1385,Z1385⟩,⟨Z2204,Z6216,Z2204,Z2204⟩,⟨(R u124 (R Z3100 u116 116) 124),(R (R Z7300 u16 16) u80 80),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4687 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1495 93),Z5447,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2364 109),(R Z6354 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3433,(R Z7660 u88 88),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4752 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),Z5593,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2443,Z6420,Z2443,Z2443⟩⟩,⟨⟨(R u100 Z176 100),Z3725,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u87 Z979 87),Z4912,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u100 Z1849 100),Z5960,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2613 113),(R Z6580 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z354,(R Z3988 u20 20),Z354,Z354⟩,⟨(R u93 Z1292 93),(R (R Z5100 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u120 Z2072 120),Z6102,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z6902 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z513,(R Z4293 u20 20),Z513,Z513⟩,⟨Z1440,Z5302,Z1440,Z1440⟩,⟨Z2242,Z6276,Z2242,Z2242⟩,⟨Z3263,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3577,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z721 u80 80),Z4777,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1606,Z5657,Z1606,Z1606⟩,⟨(R u49 Z2496 49),(R Z6460 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z4951 u20 20),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R u109 Z1917 109),Z5996,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2719 113),Z6620,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z386,Z4056,Z386,Z386⟩,⟨Z1342,Z5158,Z1342,Z1342⟩,⟨Z2150,(R Z6146 u116 116),Z2150,Z2150⟩,⟨Z3015,(R (R Z7053 u16 16) u80 80),Z3015,Z3015⟩⟩,⟨⟨Z547,Z4443,Z547,Z547⟩,⟨Z1456,(R Z5358 u20 20),Z1456,Z1456⟩,⟨(R u100 Z2283 100),(R (R Z6311 u16 16) u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3319,(R (R Z7446 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z88,Z88⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4811 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5736 u62 62) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),Z6502,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z282,Z3816,Z282,Z282⟩,⟨Z1118,Z5001,Z1118,Z1118⟩,⟨Z1966,Z6034,Z1966,Z1966⟩,⟨Z2787,(R Z6666 u116 116),Z2787,Z2787⟩⟩,⟨⟨Z459,Z4130,Z459,Z459⟩,⟨Z1359,Z5209,Z1359,Z1359⟩,⟨Z2185,Z6190,Z2185,Z2185⟩,⟨Z3051,(R (R Z7193 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z567,Z4532,Z567,Z567⟩,⟨(R u29 Z1483 29),(R (R (R Z5410 u20 20) u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3372,(R (R Z7471 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z927,(R (R Z4857 u62 62) u126 126),Z927,Z927⟩,⟨(R u100 Z1750 100),(R (R Z5855 u62 62) u126 126),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2555 113),(R Z6548 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z298,Z3875,Z298,Z298⟩,⟨(R u87 Z1192 87),Z5064,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u39 Z1993 39),Z6068,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),(R (R Z6764 u16 16) u80 80),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨Z497,Z4235,Z497,Z497⟩,⟨Z1394,Z5249,Z1394,Z1394⟩,⟨Z2210,Z6228,Z2210,Z2210⟩,⟨(R u124 (R Z3104 u116 116) 124),(R (R Z7305 u16 16) u80 80),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨Z594,(R (R Z4703 u62 62) u126 126),Z594,Z594⟩,⟨(R u93 Z1499 93),Z5457,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6368,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3454,Z7775,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,(R Z7807 u116 116),(R u1 Z5 1)⟩,⟨Z605,(R (R Z4732 u62 62) u126 126),Z605,Z605⟩,⟨(R u29 Z1505 29),Z5476,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),Z6386,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z141,Z3699,Z141,Z141⟩,⟨Z932,Z4875,Z932,Z932⟩,⟨Z1756,Z5890,Z1756,Z1756⟩,⟨Z2575,Z6558,Z2575,Z2575⟩⟩,⟨⟨(R u39 Z315 39),Z3884,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5073 u20 20),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u39 Z2001 39),(R Z6078 u116 116),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u49 Z2901 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z502,(R Z4254 u20 20),Z502,Z502⟩,⟨Z1408,Z5259,Z1408,Z1408⟩,⟨Z2223,Z6242,Z2223,Z2223⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7402 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3531,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4759,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1569 29),(R (R Z5606 u62 62) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2459 u16 16) u46 46),Z6430,(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩⟩,⟨⟨Z181,Z3732,Z181,Z181⟩,⟨Z1018,Z4926,Z1018,Z1018⟩,⟨(R u100 Z1859 100),(R (R Z5972 u16 16) u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2626 u116 116),Z6590,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z363,Z4007,Z363,Z363⟩,⟨Z1309,Z5126,Z1309,Z1309⟩,⟨Z2107,Z6118,Z2107,Z2107⟩,⟨(R u124 Z2975 124),(R (R Z6936 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z524,(R Z4309 u20 20),Z524,Z524⟩,⟨Z1445,(R Z5318 u20 20),Z1445,Z1445⟩,⟨(R (R Z2266 u36 36) u60 60),Z6288,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3585,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z746 u16 16),(R Z4787 u20 20),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1628,(R (R Z5678 u62 62) u126 126),Z1628,Z1628⟩,⟨(R u49 Z2505 49),(R (R Z6472 u88 88) u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z261,Z3767,Z261,Z261⟩,⟨(R u93 Z1088 93),Z4965,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1931,Z6010,Z1931,Z1931⟩,⟨(R (R Z2755 u56 56) u62 62),Z6636,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4076,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1348,(R (R Z5176 u62 62) u126 126),Z1348,Z1348⟩,⟨(R Z2158 u46 46),Z6162,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z3024 u60 60),(R (R Z7075 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z555,Z4472,Z555,Z555⟩,⟨(R u29 Z1468 29),(R (R (R Z5371 u20 20) u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3327,(R (R Z7457 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3637,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4831,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5746,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z6518,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z287,Z3847,Z287,Z287⟩,⟨Z1139,(R (R Z5027 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1973,(R (R Z6043 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u120 Z2818 120),Z6688,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z475,(R (R Z4182 u62 62) u126 126),Z475,Z475⟩,⟨Z1369,Z5216,Z1369,Z1369⟩,⟨Z2191,Z6200,Z2191,Z2191⟩,⟨(R u124 Z3085 124),(R (R Z7200 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z575,Z4550,Z575,Z575⟩,⟨(R u93 Z1488 93),Z5434,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3394,(R (R Z7481 u16 16) u80 80),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3488,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z613 u80 80),Z4738,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1528 93),Z5493,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),(R Z6404 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3710,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z957 u20 20) u23 23),(R (R Z4896 u62 62) u126 126),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R Z1789 u36 36),Z5910,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2579 49),Z6568,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z331,Z3888,Z331,Z331⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5079 u20 20),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u39 Z2032 39),Z6086,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2928 113),(R Z6842 u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z506,(R Z4266 u20 20),Z506,Z506⟩,⟨Z1412,(R (R Z5266 u62 62) u126 126),Z1412,Z1412⟩,⟨Z2235,Z6258,Z2235,Z2235⟩,⟨Z3234,(R (R Z7410 u16 16) u80 80),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z693 u16 16) u46 46),Z4767,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1583 93),(R (R Z5636 u62 62) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2484 u80 80),Z6440,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u100 Z185 100),Z3738,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4936,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5982 u88 88),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z6596,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨Z372,Z4027,Z372,Z372⟩,⟨Z1327,Z5132,Z1327,Z1327⟩,⟨(R u109 Z2121 109),Z6130,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2987 124),(R (R Z6941 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z539,Z4334,Z539,Z539⟩,⟨(R u124 Z1449 124),(R Z5326 u20 20),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2274 124),(R (R Z6300 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u120 Z3299 120),(R (R Z7435 u16 16) u80 80),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z771 u80 80),(R (R (R Z4797 u20 20) u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1632 u16 16),(R (R Z5696 u62 62) u126 126),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2509 113),(R Z6484 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z267,Z3795,Z267,Z267⟩,⟨Z1099,(R (R Z4989 u62 62) u126 126),Z1099,Z1099⟩,⟨Z1943,Z6018,Z1943,Z1943⟩,⟨(R u120 Z2764 120),Z6648,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4095,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1352,(R (R Z5192 u62 62) u126 126),Z1352,Z1352⟩,⟨Z2176,Z6172,Z2176,Z2176⟩,⟨(R u124 Z3030 124),(R Z7111 u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z559,(R (R Z4507 u62 62) u126 126),Z559,Z559⟩,⟨(R u29 Z1472 29),(R Z5397 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3337,(R (R (R Z7462 u16 16) u80 80) u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3644,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z920,Z4840,Z920,Z920⟩,⟨Z1729,(R (R Z5805 u62 62) u126 126),Z1729,Z1729⟩,⟨(R u49 Z2528 49),Z6532,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z291,Z3853,Z291,Z291⟩,⟨(R Z1144 u88 88),(R (R Z5045 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1978 39),(R Z6054 u88 88),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u87 Z2831 87),Z6700,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z486,Z4196,Z486,Z486⟩,⟨Z1381,Z5236,Z1381,Z1381⟩,⟨Z2198,Z6208,Z2198,Z2198⟩,⟨(R u124 Z3094 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z585,(R (R Z4666 u62 62) u126 126),Z585,Z585⟩,⟨(R u93 Z1492 93),Z5442,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2359 109),(R (R Z6347 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3413,Z7611,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z617 u80 80),(R (R Z4749 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5508 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),Z6414,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z173,Z3721,Z173,Z173⟩,⟨(R u87 Z967 87),Z4906,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u100 Z1845 100),Z5954,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2590 49),Z6576,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3978,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u93 Z1281 93),Z5090,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6094,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨Z2942,(R Z6863 u116 116),Z2942,Z2942⟩⟩,⟨⟨Z510,(R Z4288 u20 20),Z510,Z510⟩,⟨Z1419,Z5284,Z1419,Z1419⟩,⟨Z2239,Z6268,Z2239,Z2239⟩,⟨Z3259,(R (R Z7422 u16 16) u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z718 u80 80),Z4772,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 (R u87 Z1593 87) 93),(R (R Z5645 u62 62) u126 126),(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨(R u49 Z2490 49),(R Z6454 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z4946 u20 20),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5990,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2688 49),(R Z6608 u116 116),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4044 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1335,Z5142,Z1335,Z1335⟩,⟨Z2138,Z6140,Z2138,Z2138⟩,⟨Z2999,(R Z6971 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z544,(R (R Z4364 u62 62) u126 126),Z544,Z544⟩,⟨Z1453,(R (R (R Z5350 u20 20) u62 62) u126 126),Z1453,Z1453⟩,⟨(R u100 Z2279 100),(R (R Z6308 u16 16) u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u120 Z3310 120),(R (R Z7443 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z776,Z4802,Z776,Z776⟩,⟨(R (R Z1656 u80 80) u88 88),Z5720,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z6496,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z276,Z3810,Z276,Z276⟩,⟨Z1108,Z4995,Z1108,Z1108⟩,⟨Z1961,Z6028,Z1961,Z1961⟩,⟨(R u120 Z2776 120),(R Z6658 u116 116),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4115 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R Z5201 u20 20),Z1356,Z1356⟩,⟨Z2182,Z6182,Z2182,Z2182⟩,⟨(R u124 Z3034 124),(R (R Z7188 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z563,Z4520,Z563,Z563⟩,⟨(R u29 Z1477 29),(R Z5403 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3353,(R (R Z7467 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3671,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z924,Z4848,Z924,Z924⟩,⟨(R Z1735 u36 36),(R (R Z5841 u62 62) u126 126),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2532 49),Z6542,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z295,Z3861,Z295,Z295⟩,⟨(R u87 Z1186 87),Z5058,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u39 Z1987 39),Z6062,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2880 120),(R (R Z6733 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z492,Z4219,Z492,Z492⟩,⟨Z1386,(R (R Z5245 u62 62) u126 126),Z1386,Z1386⟩,⟨Z2205,Z6218,Z2205,Z2205⟩,⟨(R u124 Z3101 124),(R (R (R Z7301 u16 16) u80 80) u116 116),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4688 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2381 u126 126),Z6358,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3434,(R Z7735 u116 116),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4753,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1556 29),(R (R Z5596 u62 62) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2452,Z6422,Z2452,Z2452⟩⟩,⟨⟨(R u100 Z177 100),Z3726,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u87 Z980 87),Z4915,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u100 Z1851 100),Z5962,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2614 113),Z6582,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z356,Z3990,Z356,Z356⟩,⟨(R u93 Z1293 93),Z5101,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6106,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z6932 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z517,(R (R (R Z4305 u20 20) u62 62) u126 126),Z517,Z517⟩,⟨Z1441,(R (R Z5305 u62 62) u126 126),Z1441,Z1441⟩,⟨Z2243,Z6278,Z2243,Z2243⟩,⟨Z3264,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z722,(R (R Z4782 u62 62) u126 126),Z722,Z722⟩,⟨Z1615,Z5658,Z1615,Z1615⟩,⟨(R u49 Z2497 49),(R Z6462 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),Z4954,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1920 u103 103),Z6000,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2731,Z6624,Z2731,Z2731⟩⟩,⟨⟨Z392,(R Z4058 u20 20),Z392,Z392⟩,⟨Z1343,Z5159,Z1343,Z1343⟩,⟨Z2151,(R Z6148 u116 116),Z2151,Z2151⟩,⟨Z3017,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3017,Z3017⟩⟩,⟨⟨Z548,(R (R Z4462 u62 62) u126 126),Z548,Z548⟩,⟨(R u124 Z1457 124),(R (R (R Z5361 u20 20) u62 62) u126 126),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 Z2284 124),(R (R Z6312 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3320,(R (R Z7451 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4812,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5737,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z6504,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z283,Z3818,Z283,Z283⟩,⟨Z1121,Z5003,Z1121,Z1121⟩,⟨Z1969,Z6036,Z1969,Z1969⟩,⟨(R u39 Z2801 39),(R Z6668 u116 116),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z460,Z4132,Z460,Z460⟩,⟨Z1360,Z5210,Z1360,Z1360⟩,⟨Z2186,Z6192,Z2186,Z2186⟩,⟨(R u124 Z3079 124),(R (R Z7194 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z568,(R (R Z4545 u62 62) u126 126),Z568,Z568⟩,⟨(R u93 Z1484 93),(R Z5411 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3373,(R (R Z7472 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z928,Z4858,Z928,Z928⟩,⟨(R u100 Z1751 100),(R (R Z5862 u62 62) u126 126),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2556 113),Z6550,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z299,Z3880,Z299,Z299⟩,⟨(R u87 Z1193 87),Z5066,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u39 Z1994 39),Z6070,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨Z498,(R (R Z4246 u62 62) u126 126),Z498,Z498⟩,⟨Z1395,Z5251,Z1395,Z1395⟩,⟨Z2211,(R (R Z6234 u16 16) u80 80),Z2211,Z2211⟩,⟨Z3105,(R (R Z7306 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z595,(R (R Z4704 u62 62) u126 126),Z595,Z595⟩,⟨Z1500,Z5458,Z1500,Z1500⟩,⟨(R u45 Z2385 45),Z6374,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3455,(R Z7776 u116 116),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3464,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z606,Z4733,Z606,Z606⟩,⟨(R u29 Z1506 29),(R (R Z5479 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6390,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z146,Z3706,Z146,Z146⟩,⟨Z933,(R (R Z4887 u62 62) u126 126),Z933,Z933⟩,⟨Z1763,(R (R Z5894 u16 16) u80 80),Z1763,Z1763⟩,⟨(R u49 Z2576 49),Z6560,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u39 Z318 39),Z3885,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5075 u20 20),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u39 Z2002 39),(R Z6080 u116 116),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u49 Z2907 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z503,(R Z4256 u20 20),Z503,Z503⟩,⟨Z1409,Z5261,Z1409,Z1409⟩,⟨Z2224,Z6252,Z2224,Z2224⟩,⟨Z3211,(R (R Z7403 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4761,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),Z5607,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2461 u16 16) u46 46),Z6432,(R (R Z2461 u16 16) u46 46),(R (R Z2461 u16 16) u46 46)⟩⟩,⟨⟨(R u100 Z182 100),Z3733,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1023,Z4928,Z1023,Z1023⟩,⟨(R u100 Z1862 100),Z5974,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),Z6592,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z365,Z4008,Z365,Z365⟩,⟨Z1310,Z5127,Z1310,Z1310⟩,⟨(R u109 Z2110 109),Z6120,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2976 124),(R (R Z6938 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z531,Z4318,Z531,Z531⟩,⟨(R u124 Z1446 124),(R Z5320 u20 20),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u100 Z2270 100),(R (R Z6294 u16 16) u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u124 Z3296 124),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z747 u16 16),(R Z4788 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1629 u16 16),Z5679,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2506 113),(R Z6474 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z262,Z3773,Z262,Z262⟩,⟨Z1095,Z4979,Z1095,Z1095⟩,⟨Z1936,Z6012,Z1936,Z1936⟩,⟨(R (R Z2756 u56 56) u62 62),Z6638,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4079,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1349,(R (R Z5181 u62 62) u126 126),Z1349,Z1349⟩,⟨(R Z2159 u46 46),Z6164,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3026 124),(R (R Z7078 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z556,Z4487,Z556,Z556⟩,⟨(R u29 Z1469 29),(R Z5383 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2308 45),(R (R Z6317 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3328,(R (R Z7459 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z883,(R (R Z4836 u62 62) u126 126),Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5752 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z6520,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z288,Z3848,Z288,Z288⟩,⟨Z1140,Z5028,Z1140,Z1140⟩,⟨Z1974,Z6046,Z1974,Z1974⟩,⟨(R u120 (R u87 Z2820 87) 120),Z6692,(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z476,(R (R Z4183 u62 62) u126 126),Z476,Z476⟩,⟨Z1370,(R (R Z5220 u62 62) u126 126),Z1370,Z1370⟩,⟨Z2192,Z6202,Z2192,Z2192⟩,⟨(R u124 Z3088 124),(R (R Z7201 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z579,(R (R Z4615 u62 62) u126 126),Z579,Z579⟩,⟨(R u93 Z1489 93),Z5436,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),(R (R Z6343 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3395,(R (R Z7484 u16 16) u80 80),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z614 u80 80),Z4739,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2411 109),Z6408,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3716,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z958 u20 20) u23 23),(R (R Z4903 u62 62) u126 126),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u100 Z1799 100),Z5935,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2586 49),Z6570,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3889,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R (R Z1226 u20 20) u23 23) u56 56),(R (R (R Z5086 u20 20) u62 62) u126 126),(R (R (R Z1226 u20 20) u23 23) u56 56),(R (R (R Z1226 u20 20) u23 23) u56 56)⟩,⟨(R u39 Z2034 39),Z6088,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u113 Z2933 113),(R Z6850 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z507,(R Z4268 u20 20),Z507,Z507⟩,⟨Z1413,Z5267,Z1413,Z1413⟩,⟨Z2236,Z6260,Z2236,Z2236⟩,⟨Z3235,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z35,Z3564,Z35,Z35⟩,⟨(R (R Z694 u16 16) u46 46),(R Z4768 u20 20),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 (R u87 Z1590 87) 93),Z5637,(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨(R Z2485 u80 80),Z6442,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u100 Z186 100),Z3739,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z4937 u20 20),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5984 u88 88),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),Z6600,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R Z374 u16 16),Z4028,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1328,(R (R Z5136 u62 62) u126 126),Z1328,Z1328⟩,⟨(R u109 Z2122 109),Z6134,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2988 124),(R (R Z6942 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z541,Z4336,Z541,Z541⟩,⟨Z1450,(R Z5343 u20 20),Z1450,Z1450⟩,⟨(R u124 (R u100 Z2276 100) 124),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7436 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z772 u80 80),(R Z4798 u20 20),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5700 u62 62) u126 126),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),(R Z6488 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z268,Z3797,Z268,Z268⟩,⟨Z1101,Z4990,Z1101,Z1101⟩,⟨(R Z1945 u46 46),Z6020,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2770,Z6652,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),Z4099,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,(R Z5193 u20 20),Z1353,Z1353⟩,⟨Z2177,(R (R Z6174 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u124 Z3031 124),Z7145,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z560,(R (R Z4508 u62 62) u126 126),Z560,Z560⟩,⟨(R u29 Z1473 29),(R Z5398 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3339,(R (R Z7463 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3647,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z921,Z4842,Z921,Z921⟩,⟨Z1730,Z5806,Z1730,Z1730⟩,⟨(R u49 Z2529 49),Z6534,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z292,Z3854,Z292,Z292⟩,⟨(R Z1145 u88 88),(R (R Z5049 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1980 39),(R Z6056 u88 88),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2868 120),Z6708,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z488,Z4208,Z488,Z488⟩,⟨Z1383,Z5238,Z1383,Z1383⟩,⟨Z2199,(R Z6210 u116 116),Z2199,Z2199⟩,⟨(R u124 Z3097 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4667 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1493 93),Z5443,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),(R (R Z6348 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3422,(R Z7636 u88 88),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z618,Z4750,Z618,Z618⟩,⟨(R Z1552 u126 126),Z5587,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2424 109),Z6416,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u100 Z174 100),Z3722,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u87 Z968 87),Z4909,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u100 Z1846 100),Z5956,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2591 49),(R Z6578 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3980,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1286 93),Z5091,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u100 Z2069 100),Z6096,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2946,(R (R Z6886 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z511,(R Z4289 u20 20),Z511,Z511⟩,⟨Z1425,(R (R Z5296 u62 62) u126 126),Z1425,Z1425⟩,⟨Z2240,(R Z6270 u116 116),Z2240,Z2240⟩,⟨Z3260,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z719 u80 80),Z4773,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 (R u87 Z1594 87) 93),(R (R Z5652 u62 62) u126 126),(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨(R u49 Z2492 49),(R Z6456 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3759,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1042,(R Z4947 u20 20),Z1042,Z1042⟩,⟨(R u109 Z1905 109),Z5992,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z6614,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z380,Z4046,Z380,Z380⟩,⟨Z1336,(R (R Z5146 u62 62) u126 126),Z1336,Z1336⟩,⟨Z2144,Z6142,Z2144,Z2144⟩,⟨Z3011,(R Z6975 u88 88),Z3011,Z3011⟩⟩,⟨⟨Z545,Z4427,Z545,Z545⟩,⟨(R u124 Z1454 124),(R Z5351 u20 20),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 Z2280 124),(R (R Z6309 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3317,(R (R Z7444 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4804,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5723 u62 62) u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6498,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z277,Z3811,Z277,Z277⟩,⟨Z1111,Z4996,Z1111,Z1111⟩,⟨Z1962,Z6030,Z1962,Z1962⟩,⟨Z2779,(R Z6660 u116 116),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4116 u62 62) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1357,(R (R (R Z5206 u20 20) u62 62) u126 126),Z1357,Z1357⟩,⟨Z2183,Z6184,Z2183,Z2183⟩,⟨(R u124 Z3035 124),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z564,Z4527,Z564,Z564⟩,⟨(R u29 Z1478 29),(R (R (R Z5406 u20 20) u62 62) u126 126),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2319 109),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3357,(R (R (R Z7468 u16 16) u80 80) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z925,Z4850,Z925,Z925⟩,⟨(R Z1736 u36 36),(R (R Z5845 u62 62) u126 126),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2553 113),Z6544,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z296,Z3866,Z296,Z296⟩,⟨(R u87 Z1187 87),Z5061,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u39 Z1989 39),Z6064,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 (R Z2887 u116 116) 120),Z6741,(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨Z495,Z4227,Z495,Z495⟩,⟨Z1388,Z5246,Z1388,Z1388⟩,⟨Z2206,Z6220,Z2206,Z2206⟩,⟨(R u124 (R Z3102 u116 116) 124),(R (R Z7303 u16 16) u80 80),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4701 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1497 93),Z5453,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2382,Z6362,Z2382,Z2382⟩,⟨Z3451,Z7747,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4755,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1557 29),Z5597,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2456 u46 46),Z6424,(R Z2456 u46 46),(R Z2456 u46 46)⟩⟩,⟨⟨Z178,Z3727,Z178,Z178⟩,⟨(R u87 Z981 87),(R (R Z4919 u62 62) u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u100 Z1853 100),Z5964,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2615 113),Z6584,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z357,Z3992,Z357,Z357⟩,⟨(R u93 Z1299 93),Z5115,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u120 (R u100 Z2075 100) 120),(R (R Z6110 u16 16) u80 80),(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z6933 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z518,(R (R (R Z4306 u20 20) u62 62) u126 126),Z518,Z518⟩,⟨Z1442,Z5306,Z1442,Z1442⟩,⟨Z2246,Z6280,Z2246,Z2246⟩,⟨Z3274,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z724,Z4783,Z724,Z724⟩,⟨Z1617,(R (R Z5661 u62 62) u126 126),Z1617,Z1617⟩,⟨(R u49 Z2499 49),(R Z6464 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z244,Z3763,Z244,Z244⟩,⟨(R u93 Z1077 93),Z4957,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,Z6003,Z1924,Z1924⟩,⟨Z2734,Z6626,Z2734,Z2734⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4060 u20 20),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1344,Z5160,Z1344,Z1344⟩,⟨Z2152,Z6152,Z2152,Z2152⟩,⟨Z3018,(R (R Z7071 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z550,(R (R Z4463 u62 62) u126 126),Z550,Z550⟩,⟨(R u124 Z1458 124),(R Z5362 u20 20),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 (R u100 Z2285 100) 124),(R (R Z6313 u16 16) u80 80),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨Z3324,(R (R Z7452 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4826,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5741 u62 62) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z6508,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z284,Z3823,Z284,Z284⟩,⟨Z1127,(R (R Z5010 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1970,Z6038,Z1970,Z1970⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z6672 u116 116),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z465,Z4138,Z465,Z465⟩,⟨Z1363,Z5211,Z1363,Z1363⟩,⟨Z2187,Z6194,Z2187,Z2187⟩,⟨(R u124 Z3081 124),(R (R Z7195 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z569,(R (R Z4546 u62 62) u126 126),Z569,Z569⟩,⟨(R u93 Z1485 93),(R (R (R Z5417 u20 20) u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3375,(R (R Z7473 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z929,Z4869,Z929,Z929⟩,⟨(R u100 Z1752 100),(R (R Z5868 u62 62) u126 126),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2557 113),Z6552,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨(R (R u87 Z1195 87) u88 88),Z5067,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u39 Z1996 39),Z6072,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),(R (R Z6782 u16 16) u80 80),(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨Z499,(R (R Z4247 u62 62) u126 126),Z499,Z499⟩,⟨Z1402,Z5253,Z1402,Z1402⟩,⟨Z2212,(R (R Z6235 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7352,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z599,(R (R Z4729 u62 62) u126 126),Z599,Z599⟩,⟨(R u29 Z1501 29),(R (R Z5462 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),(R Z6378 u116 116),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3458,Z7781,Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40184 ok40184)
