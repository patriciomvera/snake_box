import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s38101 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457291) (lf 140753864687732) (lf 57349)) (node (lf 95119232770189) (lf 139651063988320) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 8855337974269622157364) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792233005) (lf 1130537662458789992) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7305658333200028598407) (lf 3424597) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973740181) (lf 12214501430) (lf 101716973740181) (lf 101716973740181)) (node (lf 47834326425623) (lf 1080973869248675912) (lf 47834326425623) (lf 47834326425623)) (node (lf 7584161873) (lf 828752500785184780) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013723795) (lf 3408255) (lf 12013723795) (lf 12013723795)) (node (lf 1548459) (lf 7895981175048344272936) (lf 1548459) (lf 1548459)) (node (lf 17047478486) (lf 1130533257969762312) (lf 17047478486) (lf 17047478486)) (node (lf 69826975260759) (lf 9076861016248450646038) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8412526037914533249156) (lf 918828892922937388) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 8855247897879028072492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 1130511269615927332) (lf 7986798631) (lf 7986798631)) (node (lf 1040507) (lf 130856380727406) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335435) (lf 3326245) (lf 1335435) (lf 1335435)) (node (lf 7449468943) (lf 117659019165736) (lf 7449468943) (lf 7449468943)) (node (lf 8707854109071898083468) (lf 1144013269855109172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 9002641686692668473352) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476787339) (lf 3490145) (lf 11476787339) (lf 11476787339)) (node (lf 9002857884217955877012) (lf 17046683712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 9150666036628746534988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153054011597586640) (lf 6124994650483552600078) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10256777044238822162438) (lf 13087653934) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548469) (lf 810740296198815784) (lf 1548469) (lf 1548469)) (node (lf 876579) (lf 1130533258238197772) (lf 876579) (lf 876579)) (node (lf 136905775440055) (lf 8560226089090658467876) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 127005338427527) (lf 1144021519413788718) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259986953) (lf 9150503889449974857772) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 1130533259983028262) (lf 66527500509225) (lf 66527500509225)) (node (lf 9445872513900345131196) (lf 1153030369411907652) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 9463472261) (lf 9463472261)) (node (lf 3154485289) (lf 131952938975276) (lf 3154485289) (lf 3154485289)) (node (lf 62128917192783) (lf 1135019264605519936) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438324303) (lf 1062950676256882696) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13758472325) (lf 3178861) (lf 13758472325) (lf 13758472325)) (node (lf 100617327796375) (lf 14362001486) (lf 100617327796375) (lf 100617327796375)) (node (lf 778267) (lf 136347495694420) (lf 778267) (lf 778267)) (node (lf 68727597867093) (lf 1098997065864609806) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1810581) (lf 1335380) (lf 1810581) (lf 1810581)) (node (lf 175926223028284) (lf 9298059825442386935848) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990819) (lf 1130537656418992142) (lf 1990819) (lf 1990819)) (node (lf 66528440393833) (lf 140749837746214) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 57727112224777) (lf 918844288233209928) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 819750794927980590) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899593) (lf 1130517868833275972) (lf 136904835899593) (lf 136904835899593)) (node (lf 9445881521099734106302) (lf 1062968272603676742) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1543626759) (lf 3227973) (lf 1543626759) (lf 1543626759)) (node (lf 12282405043) (lf 139649654702126) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 1117024657037197376) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788374758) (lf 1153035862943596552) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1171597) (lf 3252619) (lf 1171597) (lf 1171597)) (node (lf 101717040857256) (lf 139652339056726) (lf 101717040857256) (lf 101717040857256)) (node (lf 6510321741) (lf 138002668584987) (lf 6510321741) (lf 6510321741)) (node (lf 139104664461493) (lf 7674584207470803320854) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88253503491431971867082756) (lf 900827139132686376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 1080956277062631464) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 1130493676490096662) (lf 16443613413) (lf 16443613413)) (node (lf 141303956283577) (lf 1044942878038360132) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1044936279962468488) (lf 13087014990) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5302231115) (lf 95663954755630) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133265261412394) (lf 138003206504528) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3195139) (lf 140751985573968) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286727) (lf 3162383) (lf 1153052362060709992) (lf 286727)) (node (lf 130304812884133) (lf 1135039060579942512) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 8855355988668131672116) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091627) (lf 1130537662727225452) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11342520455) (lf 3490135) (lf 11342520455) (lf 11342520455)) (node (lf 103916265447589) (lf 136351656640566) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248672278) (lf 9298276015816687157320) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 132507192107217) (lf 1062950676525318156) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5704425477) (lf 107213658325027) (lf 5704425477) (lf 5704425477)) (node (lf 2056383) (lf 6641611585233067819048) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348688) (lf 140754333794312) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 69826975031351) (lf 972868789983297572) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88858040197222780681601030) (lf 1080958479508570156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023044231) (lf 94563235004460) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257863) (lf 1130531060825522212) (lf 15638257863) (lf 15638257863)) (node (lf 2056435) (lf 1099005864776204392) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218744414351) (lf 138549740404776) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806735) (lf 9298059833138968330294) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298240007368016167116) (lf 828752500516749320) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1155085) (lf 3195235) (lf 1155085) (lf 1155085)) (node (lf 34638307581975) (lf 131954818023496) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 9372062994310682837068) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577896691) (lf 7674584203072756809742) (lf 16577896691) (lf 16577896691))) (node (node (lf 117657878806662) (lf 13087719478) (lf 117657878806662) (lf 117657878806662)) (node (lf 2072765) (lf 810740298346299432) (lf 2072765) (lf 2072765)) (node (lf 1925349) (lf 140754333827084) (lf 1925349) (lf 1925349)) (node (lf 135805995245751) (lf 9076734923155465437220) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8486285992611741450374) (lf 109955995140131) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874249) (lf 1135001672419541036) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751456828358694338600) (lf 140754334040102) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 2089087) (lf 1153035866970128452) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 10000375941) (lf 10000375941)) (node (lf 7583686697) (lf 98967723868206) (lf 7583686697) (lf 7583686697)) (node (lf 12396716465226540220488) (lf 136347495546944) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 69826438291503) (lf 7674728314962298044424) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11610988677) (lf 3162479) (lf 11610988677) (lf 11610988677)) (node (lf 135802505322663) (lf 16912449614) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 1135039055815114836) (lf 1810643) (lf 1810643)) (node (lf 68727329169461) (lf 1153051256509267982) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14832279693) (lf 1335392) (lf 14832279693) (lf 14832279693)) (node (lf 614467) (lf 9150503887250951602216) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1130494775867523092) (lf 7852597349) (lf 7852597349)) (node (lf 141303956300021) (lf 972891879862042662) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 128104447402149) (lf 1080973874818842696) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595131529) (lf 9371765740242601426990) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803241) (lf 1130534361507938372) (lf 136905372803241) (lf 136905372803241)) (node (lf 141304359002361) (lf 140751985492038) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4764917767) (lf 3162439) (lf 4764917767) (lf 4764917767)) (node (lf 16308953267) (lf 12080234548) (lf 16308953267) (lf 16308953267)) (node (lf 46734814781461) (lf 918844280784126024) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144046262788341934) (lf 1098997065461956616) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1712271) (lf 3424633) (lf 1712271) (lf 1712271)) (node (lf 136351858458792) (lf 17046683744) (lf 136351858458792) (lf 136351858458792)) (node (lf 8389369933) (lf 1130484879457419272) (lf 8389369933) (lf 8389369933)) (node (lf 1117027414004498612) (lf 1062950677196406806) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 99517413531813) (lf 107213658636328) (lf 99517413531813) (lf 99517413531813)) (node (lf 112713432342661) (lf 9372026945722454507560) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 1130512368188047382) (lf 16443547813) (lf 16443547813)) (node (lf 141303956185305) (lf 118760544862278) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11611234443) (lf 139651063988302) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 9298122879135705120814) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 1130537660848177232) (lf 16040943787) (lf 16040943787)) (node (lf 3318163) (lf 9076861048134287851600) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 1153055660864077932) (lf 1204357)) (node (lf 1062944631225090188) (lf 94569274638376) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 98962489638964) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 140754334613612) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13490004101) (lf 3440987) (lf 13490004101) (lf 13490004101)) (node (lf 134702591025317) (lf 13690830912) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 1080976068271784012) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303419347177) (lf 8560181039900245147660) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 98966046916740) (lf 131954482479139) (lf 98966046916740) (lf 98966046916740)) (node (lf 1126004373065187498) (lf 7527055300772736909352) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 876645) (lf 1130493675819008012) (lf 876645) (lf 876645)) (node (lf 113039213249465437307715638) (lf 1044936279626416164) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 88859811120685952352403462) (lf 1135014320024813612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466154191170060422) (lf 8855337969871575646252) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 1130538757407031332) (lf 16040911015) (lf 16040911015)) (node (lf 14020088513050675347548) (lf 140753327554668) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483101701) (lf 3211569) (lf 2483101701) (lf 2483101701)) (node (lf 131403384938639) (lf 100067101294636) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465414) (lf 100062001266742) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298226494919463764140) (lf 1153011673687425032) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1207006482449645572) (lf 3178857) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11437512784544503578646) (lf 13690896460) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564376776) (lf 117654187327566) (lf 14564376776) (lf 14564376776)) (node (lf 16577880243) (lf 118759604994062) (lf 16577880243) (lf 16577880243))) (node (node (lf 963870385950048390) (lf 1597504) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523358271) (lf 92365419708456) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 138001058480142) (lf 1925351) (lf 1925351)) (node (lf 135805189939383) (lf 140751985213476) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 2751782949) (lf 13086916672) (lf 2751782949) (lf 2751782949)) (node (lf 110514274869385) (lf 9371909854331165917228) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 16846094520) (lf 132506789404873) (lf 132506789404873)) (node (lf 14093884496544902529086) (lf 140751985475652) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (node (lf 7583834157) (lf 112161863598126) (lf 7583834157) (lf 7583834157)) (node (lf 14027432137) (lf 136347495596096) (lf 14027432137) (lf 14027432137)) (node (lf 110620845065368920025317422) (lf 7674737322161552801800) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 43433863536651) (lf 3342703) (lf 43433863536651) (lf 43433863536651)) (node (lf 9076653869361651925142) (lf 16107044948) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 9298239994716249522262) (lf 1827019) (lf 1827019)) (node (lf 112434528969722038816768052) (lf 118759605043220) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 352291) (lf 16107724912) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 1134999473396236328) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 1130517865612050452) (lf 7315693605) (lf 7315693605)) (node (lf 141303956300009) (lf 1071975469710950438) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 101716168319113) (lf 112163272949836) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906121) (lf 8855337970971087274030) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052579048063144) (lf 1130517868967493702) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 1157564759124410608) (lf 9076861042636729712710) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 11208302727) (lf 3342663) (lf 11208302727) (lf 11208302727)) (node (lf 29140480991253) (lf 131953475846196) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 1080973869248528456) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946257) (lf 9003074032256896827400) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1712265) (lf 3219847) (lf 1712265) (lf 1712265)) (node (lf 1007677) (lf 138555109113976) (lf 1007677) (lf 1007677)) (node (lf 1826911) (lf 138001058430984) (lf 1826911) (lf 1826911)) (node (lf 69827109511283) (lf 972891878788300822) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 125906229469349) (lf 1080971124227833896) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026930679425286276) (lf 783720899605282860) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449944167) (lf 1130533258909286422) (lf 7449944167) (lf 7449944167)) (node (lf 9445854497302812360920) (lf 140750777417798) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8633859947400709554314) (lf 138551552344148) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551710789) (lf 1135002771931267118) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792478797) (lf 138004548747372) (lf 68726792478797) (lf 68726792478797)) (node (lf 3449251) (lf 1062977069904658536) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 109962437656616) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 9298122882434240004148) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823917) (lf 1130538762775740532) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 80396297311661228071944203) (lf 3375457) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 6936804533563976614036) (lf 786496) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 1135019264605585484) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153054011731837160) (lf 140751985016844) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3691175943) (lf 13087604776) (lf 3691175943) (lf 3691175943)) (node (lf 4094074925) (lf 8855220874082240544808) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 1130512367516958732) (lf 876647) (lf 876647)) (node (lf 140204444672231) (lf 1153029267752779812) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 100616656707719) (lf 107214061289518) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259987013) (lf 918828887218683948) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 1130512369261789222) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224719085) (lf 140753998643318) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630618117) (lf 3391797) (lf 4630618117) (lf 4630618117)) (node (lf 1071952929991475342) (lf 11543363628) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750412365) (lf 109957605818432) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856929871) (lf 882806691161735176) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11610988683) (lf 3309929) (lf 11610988683) (lf 11610988683)) (node (lf 105015777091735) (lf 136353133035596) (lf 105015777091735) (lf 105015777091735)) (node (lf 16644776136) (lf 136347495694414) (lf 16644776136) (lf 16644776136)) (node (lf 66528306159701) (lf 8560181040999756775438) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 18790662152) (lf 13691805772) (lf 18790662152) (lf 18790662152)) (node (lf 12819292335) (lf 7896107275837910876200) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 138003205963790) (lf 1990891) (lf 1990891)) (node (lf 9150697582724241866934) (lf 9076861023945032040484) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7046766631) (lf 136352529055808) (lf 7046766631) (lf 7046766631)) (node (lf 128107668906183) (lf 9150666019036560490540) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608430249) (lf 138005085356148) (lf 128108608430249) (lf 128108608430249)) (node (lf 141304358887647) (lf 972891882009526342) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1006706695) (lf 3506497) (lf 1006706695) (lf 1006706695)) (node (lf 1369155863667130408) (lf 11677728814) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1728595) (lf 1144031961552699456) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 972891877848776712) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745222795) (lf 3277173) (lf 11745222795) (lf 11745222795)) (node (lf 101717107974313) (lf 14362083414) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056395) (lf 1135043453861691488) (lf 2056395) (lf 2056395)) (node (lf 139104664576181) (lf 1062968269248233492) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1400995) (lf 16913031292) (lf 1400995) (lf 1400995)) (node (lf 55531042086981) (lf 963862685677174824) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906709733) (lf 1130534358286712852) (lf 15906709733) (lf 15906709733)) (node (lf 136905775456441) (lf 1153052357631524902) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 828755251310133384) (lf 1135019269370642508) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8560262138234951729288) (lf 9298077843139431333934) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052578913616040) (lf 1130534361642156102) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 141304291852528) (lf 1062968273274765392) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 13355835527) (lf 3178833) (lf 13355835527) (lf 13355835527)) (node (lf 11363716799950764785684) (lf 12214337590) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12544308434414017740820) (lf 963880277863219272) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7584211025) (lf 9002677717688710758412) (lf 7584211025) (lf 7584211025))) (node (node (lf 3422724115) (lf 3506557) (lf 3422724115) (lf 3422724115)) (node (lf 417835) (lf 6641602578033813061672) (lf 417835) (lf 417835)) (node (lf 6376054863) (lf 118756382826504) (lf 6376054863) (lf 6376054863)) (node (lf 69827109511255) (lf 1071975468637208598) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 125906229436549) (lf 810742501865848876) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630151028807) (lf 810742496161595436) (lf 56630151028807) (lf 56630151028807)) (node (lf 7986864231) (lf 140747554906134) (lf 7986864231) (lf 7986864231)) (node (lf 9445854497302006923448) (lf 1098992670636671056) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3020201997) (lf 1135024766928781398) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162573) (lf 819754094670823476) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930605) (lf 17181638683) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211529) (lf 1099008065946943596) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3178765) (lf 140753998905462) (lf 90117)) (node (lf 130303739125925) (lf 1117024657037197347) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947084) (lf 9371846808334429126708) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016824881924623630630988) (lf 1130538761970434152) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1122313) (lf 3539285) (lf 1122313) (lf 1122313)) (node (lf 99517816152213) (lf 117659958689846) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426781003799) (lf 1117002666804510792) (lf 65426781003799) (lf 65426781003799)) (node (lf 13577312605488510992464) (lf 7674584201973245181964) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (node (lf 2056381) (lf 774711501327269928) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348688) (lf 1130534357481406472) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 69826975260727) (lf 1153051257046138902) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8412526040113556504708) (lf 918841537910636588) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 9297969755648862617644) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 1130512369127571492) (lf 6912794663) (lf 6912794663)) (node (lf 1007723) (lf 134154915610740) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1597579) (lf 3162407) (lf 1597579) (lf 1597579)) (node (lf 61026049810471) (lf 11275075624) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523139655) (lf 900819985864589366) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127590573) (lf 972855593964519432) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624270987) (lf 3514795) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424645268) (lf 112163608428616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 9298239989218691383372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1990771) (lf 972859992413749262) (lf 1990771) (lf 1990771))) (node (node (lf 118209782145171) (lf 12080930868) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091061) (lf 7379508369780556333096) (lf 16980091061) (lf 16980091061)) (node (lf 942147) (lf 1130534357749841932) (lf 942147) (lf 942147)) (node (lf 136905775308983) (lf 8707800041680603316260) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 127005875298439) (lf 100066497658934) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729796874309) (lf 9298077842039919706156) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820872) (lf 1130534359494672422) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 9445872513900345000124) (lf 972891881875308612) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000343173) (lf 3408183) (lf 10000343173) (lf 10000343173)) (node (lf 4362461229) (lf 136350985551916) (lf 4362461229) (lf 4362461229)) (node (lf 53331750395977) (lf 5637783616) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324271) (lf 1098979473275912200) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1417357) (lf 3195245) (lf 1417357) (lf 1417357)) (node (lf 135801968418983) (lf 786510) (lf 135801968418983) (lf 135801968418983)) (node (lf 680011) (lf 138546787385428) (lf 680011) (lf 680011)) (node (lf 68727597867061) (lf 140751985033230) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1548429) (lf 688195) (lf 1548429) (lf 1548429)) (node (lf 1597507) (lf 9371846801737359360040) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 1130538755930636302) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 206716307161204) (lf 972885282792177702) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7046766601) (lf 109962102161480) (lf 7046766601) (lf 7046766601)) (node (lf 114912455598217) (lf 7896026214343152943150) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899561) (lf 138003206406212) (lf 136904835899561) (lf 136904835899561)) (node (lf 9445881521099733975230) (lf 1071975471858434118) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617368583) (lf 3260741) (lf 2617368583) (lf 2617368583)) (node (lf 12148170899) (lf 100067638165556) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1144050653250650176) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017710) (lf 1044953869933412360) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14026924173) (lf 3277175) (lf 14026924173) (lf 14026924173)) (node (lf 136351858475188) (lf 16107044960) (lf 136351858475188) (lf 136351858475188)) (node (lf 8389402717) (lf 16846094363) (lf 8389402717) (lf 8389402717)) (node (lf 1135043461982863588) (lf 1153011674626949142) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 88255274414894044227608610) (lf 918826688060915747) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681115941660810297348) (lf 1144006672785342504) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 1130494776001740822) (lf 15906676933) (lf 15906676933)) (node (lf 136905641238745) (lf 1062957276547874884) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1044936279962452104) (lf 131954482479182) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7181279307) (lf 1135002771931168814) (lf 7181279307) (lf 7181279307)) (node (lf 16040960235) (lf 1130531063778312272) (lf 16040960235) (lf 16040960235)) (node (lf 3219847) (lf 8707908152260916215888) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211535) (lf 1153056760107286632) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 1144046255204073507) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 9150503893848021368884) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 1108015258624950299) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13490004103) (lf 3539287) (lf 13490004103) (lf 13490004103)) (node (lf 103916265447573) (lf 138550679928886) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748167) (lf 9372062992111659581512) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303419363561) (lf 140749837533196) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5704687637) (lf 13086867491) (lf 5704687637) (lf 5704687637)) (node (lf 1466539) (lf 6715398561528040243240) (lf 1466539) (lf 1466539)) (node (lf 193520556818512) (lf 1130481581190922252) (lf 193520556818512) (lf 193520556818512)) (node (lf 113039213253971786519593046) (lf 1153012775078117412) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 88859811120685952419553314) (lf 1080971124496269356) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1035945575462789314) (lf 94564442964012) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257831) (lf 1130533259848810532) (lf 15638257831) (lf 15638257831)) (node (lf 2056427) (lf 1108013064030961768) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1089541) (lf 3309863) (lf 1089541) (lf 1089541)) (node (lf 131403384971431) (lf 139649252048936) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197556295) (lf 9371846809433940754486) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167084) (lf 7674584199774221926408) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 42334217674763) (lf 3260771) (lf 42334217674763) (lf 42334217674763)) (node (lf 65424633159703) (lf 138551887888456) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 117653516222542) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662547) (lf 1153011674090078222) (lf 16443662547) (lf 16443662547))) (node (node (lf 117659959222418) (lf 524323) (lf 117659959222418) (lf 117659959222418)) (node (lf 1564735) (lf 7379517376979811090472) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1130485979371716622) (lf 1990885) (lf 1990885)) (node (lf 140204310323415) (lf 1153035864822644772) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8486322021408760414342) (lf 109964249595968) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455614661) (lf 8855401020266358947884) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205487591464) (lf 138001864130628) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 69826975227999) (lf 1044953873959944260) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 11074117765) (lf 11074117765)) (node (lf 7583834159) (lf 100067235512366) (lf 7583834159) (lf 7583834159)) (node (lf 12396716473473078771784) (lf 138546787237952) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 69826438094895) (lf 972885280778911752) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13758472325) (lf 3244399) (lf 13758472325) (lf 13758472325)) (node (lf 135801968320663) (lf 17046683726) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 1144046255204073556) (lf 1810635) (lf 1810635)) (node (lf 112434676557187077582389332) (lf 1153052356020912142) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 120958896734348) (lf 786499) (lf 120958896734348) (lf 120958896734348)) (node (lf 680003) (lf 9298077839840896450600) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 138001058529300) (lf 7047258181) (lf 7047258181)) (node (lf 136905775554793) (lf 1153035864956862502) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101716168335497) (lf 1135017070347386952) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668971721) (lf 95663954591790) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789159081) (lf 1130537660042870852) (lf 132506789159081) (lf 132506789159081)) (node (lf 141304359002353) (lf 8707908146763358076998) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 4765048839) (lf 4765048839)) (node (lf 16308920467) (lf 12080283700) (lf 16308920467) (lf 16308920467)) (node (lf 64327135158293) (lf 8855355999663247949896) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144045712696983726) (lf 1108004264716713992) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1155209) (lf 3449251) (lf 1155209) (lf 1155209)) (node (lf 516157) (lf 136355548954736) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 1130485978969063432) (lf 16980353229) (lf 16980353229)) (node (lf 1135041812513980596) (lf 1098979474215436310) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 95119098552453) (lf 107213658685480) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026932878649893058) (lf 9372080988917983051816) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15369543845) (lf 1130517865746268182) (lf 15369543845) (lf 15369543845)) (node (lf 141303956185273) (lf 1044943977549987910) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15772000427) (lf 117660831105108) (lf 15772000427) (lf 15772000427)) (node (lf 1053954476615417994) (lf 9371909855430677545006) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444023324234301610) (lf 1130538760359821392) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326211) (lf 1153051260938453072) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 1153056760375722092) (lf 1335429)) (node (lf 1062952877763674252) (lf 95668786282536) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629957) (lf 1116991671688134708) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 1130537662861443182) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13490266249) (lf 3473755) (lf 13490266249) (lf 13490266249)) (node (lf 134702591025301) (lf 639040) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 1135019264605536332) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507057856721) (lf 972891878117212172) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237015) (lf 139651063988259) (lf 1237015) (lf 1237015)) (node (lf 4362575925) (lf 783718699374067752) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 1130494775330652172) (lf 942181) (lf 942181)) (node (lf 140204444672243) (lf 1062950678135930916) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 100617059377319) (lf 95668450885678) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575395639430) (lf 9150485875051465343020) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 140754334023716) (lf 16577781959) (lf 16577781959)) (node (lf 14020088513050675347516) (lf 1099009163311087726) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 4630585349) (lf 4630585349)) (node (lf 131404458745999) (lf 11543248940) (lf 131404458745999) (lf 131404458745999)) (node (lf 100948774286038799349235726) (lf 9298122883533751631926) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298240007367613317292) (lf 828753600028393480) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9887797121270128132100) (lf 3211625) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101717107957927) (lf 117661435084876) (lf 101717107957927) (lf 101717107957927)) (node (lf 16644776150) (lf 1080981565829988430) (lf 16644776150) (lf 16644776150)) (node (lf 9224480056519836713138) (lf 1098979473678565390) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675913) (lf 13423108168) (lf 1543675913) (lf 1543675913)) (node (lf 4228309039) (lf 7527172394363048755240) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 1130511268139532302) (lf 1990887) (lf 1990887)) (node (lf 9372063017957968363734) (lf 8707908128071660404772) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 22542605918217) (lf 117660831105088) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013063) (lf 1080958476085887020) (lf 119311039013063) (lf 119311039013063)) (node (lf 132506789404841) (lf 138004280049768) (lf 132506789404841) (lf 132506789404841)) (node (lf 14093884496544902398014) (lf 1153049061109858372) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 13221798021) (lf 13221798021)) (node (lf 7583834153) (lf 11677581358) (lf 7583834153) (lf 7583834153)) (node (lf 16174948557) (lf 138546787287104) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735787) (lf 972886380290555912) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 43433863536647) (lf 3457393) (lf 43433863536647) (lf 43433863536647)) (node (lf 9076626847213796245654) (lf 16643981396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 9372026971011221946454) (lf 2056415) (lf 2056415)) (node (lf 112434676557187076642734132) (lf 1098979474081218580) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 417827) (lf 16644333688) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 92365419872296) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 138003206012948) (lf 7852564549) (lf 7852564549)) (node (lf 141303956299993) (lf 140751985229862) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 128105521160357) (lf 963882483530252364) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443769540) (lf 9371846805035894243374) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8855486620552901755048) (lf 138003206422598) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 1157564759124410608) (lf 1153051260267364422) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 13355786375) (lf 13355786375)) (node (lf 64324987297813) (lf 136351522422836) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262509879364) (lf 1144024264971239496) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7584211053) (lf 9076861008551869251592) (lf 7584211053) (lf 7584211053))) (node (node (lf 114358739894408) (lf 3391869) (lf 114358739894408) (lf 114358739894408)) (node (lf 516147) (lf 139654620758136) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 1130511267736879112) (lf 6510338135) (lf 6510338135)) (node (lf 66528440377431) (lf 9002947939163911618582) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 99517413499013) (lf 1116999921246863400) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026932878448541828) (lf 8855220876281263800364) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986815079) (lf 1130534358420930582) (lf 7986815079) (lf 7986815079)) (node (lf 9445854497302812360888) (lf 118761215950928) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1417261) (lf 139651063988308) (lf 1417261) (lf 1417261)) (node (lf 51132727140421) (lf 9150666020136072118318) (lf 51132727140421) (lf 51132727140421)) (node (lf 68726792478765) (lf 138004682965102) (lf 68726792478765) (lf 68726792478765)) (node (lf 3482023) (lf 1071984269159415912) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 1335431) (lf 1335431)) (node (lf 3154468903) (lf 112161460944936) (lf 3154468903) (lf 3154468903)) (node (lf 8707800064226900869260) (lf 9371909858729212428340) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091597) (lf 140754334679156) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9597722763) (lf 3408225) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759972) (lf 16107044928) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 8855401037858544992332) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919587536) (lf 9003074034455920082956) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5838659591) (lf 11544059948) (lf 5838659591) (lf 5838659591)) (node (lf 8389107765) (lf 9150368779262130241576) (lf 8389107765) (lf 8389107765)) (node (lf 942183) (lf 1130517865075179532) (lf 942183) (lf 942183)) (node (lf 140204444672215) (lf 7674737337554715590692) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 127005875314855) (lf 1080959575597105187) (lf 127005875314855) (lf 127005875314855)) (node (lf 40136939708425) (lf 7896125292435443646508) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 1130517866820010022) (lf 1908841) (lf 1908841)) (node (lf 141304224719069) (lf 7674737355146901635140) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483200005) (lf 3424565) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260750) (lf 11543412780) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843434573) (lf 1144024264971190336) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574799) (lf 891813890416492552) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13758472331) (lf 3342697) (lf 13758472331) (lf 13758472331)) (node (lf 101717107859607) (lf 138552156323916) (lf 101717107859607) (lf 101717107859607)) (node (lf 778333) (lf 1144046255204073550) (lf 778333) (lf 778333)) (node (lf 66528306159669) (lf 972891878251429902) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 18790645768) (lf 1335374) (lf 18790645768) (lf 18790645768)) (node (lf 17114325175) (lf 900812290893873192) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 1130531059349127182) (lf 1925315) (lf 1925315)) (node (lf 9372063017957162926262) (lf 1153052357497307172) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 57727112241161) (lf 138551552344128) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125705) (lf 9372062976718496792620) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803301) (lf 138005219573878) (lf 136905372803301) (lf 136905372803301)) (node (lf 141304358887615) (lf 8560226107782356140102) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1543577607) (lf 3522881) (lf 1543577607) (lf 1543577607)) (node (lf 1369155863667114024) (lf 131953073193006) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 5839167571) (lf 136347495694400) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735727) (lf 8560226073697495678984) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11745222791) (lf 3309941) (lf 11745222791) (lf 11745222791)) (node (lf 136901614297269) (lf 131955757547606) (lf 136901614297269) (lf 136901614297269)) (node (lf 1126021967398977738) (lf 9298276037806919712880) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 139104933028069) (lf 9003074038853966594068) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1466531) (lf 17046986878) (lf 1466531) (lf 1466531)) (node (lf 46734412128261) (lf 8855401018067335692328) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 1130537656821645332) (lf 16443580645) (lf 16443580645)) (node (lf 136905775325369) (lf 891820490707484740) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1044936279962468516) (lf 1144026468625399884) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8560262142083443769480) (lf 95663149400110) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925227) (lf 1130537660177088582) (lf 1925227) (lf 1925227)) (node (lf 141304157634800) (lf 1071975472529522768) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 11208417415) (lf 3211601) (lf 11208417415) (lf 11208417415)) (node (lf 11363716796102272647188) (lf 109963377180726) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12544308438262509764628) (lf 8855401035659521736776) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 62129722695761) (lf 972859992279531532) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570207763) (lf 3539325) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558540946620442) (lf 7379472340983537303592) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 118756383612936) (lf 8523604055) (lf 8523604055)) (node (lf 69827109511223) (lf 140751985098774) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 6641602578041397330052) (lf 94568939257900) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821735768226848834) (lf 810742496564248620) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449927751) (lf 140754333909014) (lf 7449927751) (lf 7449927751)) (node (lf 9445854496202495295672) (lf 140751448506448) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7315234853) (lf 1144031966183538774) (lf 7315234853) (lf 7315234853)) (node (lf 59929625468997) (lf 900818886352961588) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722466349) (lf 17181925592) (lf 62129722466349) (lf 62129722466349)) (node (lf 3227913) (lf 1108015265201700972) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 286725) (lf 3195149) (lf 8781713156148537688168) (lf 286725)) (node (lf 130303739125901) (lf 1117024662070427760) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 918833285667848244) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016824881924623630630956) (lf 140754334580840) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 4899282953) (lf 3359063) (lf 4899282953) (lf 4899282953)) (node (lf 134702322573477) (lf 12214599734) (lf 134702322573477) (lf 134702322573477)) (node (lf 65427317907527) (lf 9298239987019668127816) (lf 65427317907527) (lf 65427317907527)) (node (lf 132507192107241) (lf 972867688861040652) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 945853788350218387) (lf 3506559) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1564851) (lf 8855211866882985787432) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348688) (lf 1130537656016338952) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 65428660084791) (lf 828753601907441700) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1368103) (lf 107213927120940) (lf 1368103) (lf 1368103)) (node (lf 118210990497927) (lf 7527091331768779194412) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 1130517866685792292) (lf 16040927463) (lf 16040927463)) (node (lf 2072827) (lf 135254427238518) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (node (lf 34637770711055) (lf 131952670539816) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028331806791) (lf 100062001102902) (lf 61028331806791) (lf 61028331806791)) (node (lf 130307497500845) (lf 8559928836122088685576) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624500363) (lf 3539297) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 13422411848) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 9372026965513663807564) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913395) (lf 8781325797102559870990) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145159) (lf 13087703092) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548461) (lf 7527082322370501181480) (lf 1548461) (lf 1548461)) (node (lf 106994141370981130044981282) (lf 1130537656284774412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204310421719) (lf 8781587017975575740452) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 6715398561535624495238) (lf 1135007172595253302) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120437257) (lf 9371864818334892130348) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820840) (lf 1130537658029604902) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 9445872513899808129212) (lf 8560226106682844512324) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074084997) (lf 3424567) (lf 11074084997) (lf 11074084997)) (node (lf 7583686701) (lf 138550008840236) (lf 7583686701) (lf 7583686701)) (node (lf 62127843418185) (lf 6443089984) (lf 62127843418185) (lf 62127843418185)) (node (lf 61030076637231) (lf 140749837500424) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1679501) (lf 3244397) (lf 1679501) (lf 1679501)) (node (lf 135801968418967) (lf 16107044942) (lf 135801968418967) (lf 135801968418967)) (node (lf 104576584825608356753915930) (lf 139646433230932) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528305913909) (lf 1153049057485979662) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1810573) (lf 1597524) (lf 1810573) (lf 1810573)) (node (lf 565315) (lf 918826688598081576) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 140754333843470) (lf 1876069) (lf 1876069)) (node (lf 206716307161192) (lf 972886382303821862) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 101716168335525) (lf 109964249645128) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906181) (lf 8855256906177794457646) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108474212521) (lf 1130531062973005892) (lf 128108474212521) (lf 128108474212521)) (node (lf 9445881521099197104318) (lf 1098997069622706246) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 4764852231) (lf 4764852231)) (node (lf 16308936883) (lf 12080119860) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 1144052852273938496) (lf 16309182611) (lf 16309182611)) (node (lf 1080995317913796782) (lf 1062968268442927112) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1171593) (lf 3309943) (lf 1171593) (lf 1171593)) (node (lf 1116994424628740264) (lf 16643981408) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 6241820749) (lf 1130480481410842632) (lf 6241820749) (lf 6241820749)) (node (lf 9298276040563618513076) (lf 8781397859094644441110) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88255274378863047984037892) (lf 918841537642201128) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943859833552900) (lf 9150666016837537234984) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 138001058545686) (lf 15906676901) (lf 15906676901)) (node (lf 136905641238713) (lf 140750643200068) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3154485291) (lf 136352529055822) (lf 3154485291) (lf 3154485291)) (node (lf 5302214667) (lf 8855401021365870575662) (lf 5302214667) (lf 5302214667)) (node (lf 15906726059) (lf 1130533262801600592) (lf 15906726059) (lf 15906726059)) (node (lf 3227907) (lf 8781695128555888640080) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3244303) (lf 9076870070726705397868) (lf 1106053)) (node (lf 846771849111306380) (lf 1144046259834699888) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510062301381) (lf 963869282075787316) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057873069) (lf 1108015258960576620) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 110512261111943) (lf 3359067) (lf 110512261111943) (lf 110512261111943)) (node (lf 134702859493557) (lf 139650191573046) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748119) (lf 9372081006510169096264) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192074449) (lf 972885281047347212) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12147925139) (lf 13086916643) (lf 12147925139) (lf 12147925139)) (node (lf 2056371) (lf 783718698434543656) (lf 2056371) (lf 2056371)) (node (lf 193520556802128) (lf 1130484879725854732) (lf 193520556802128) (lf 193520556802128)) (node (lf 113039213253971786519593014) (lf 936849888569327652) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 88859811084653856798556166) (lf 1116987273641484332) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 963880284776317062) (lf 7527172396562072010796) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577847527) (lf 1130534359360454692) (lf 16577847527) (lf 16577847527)) (node (lf 2072701) (lf 140753059119208) (lf 2072701) (lf 2072701)))) (node (node (node (lf 872488965) (lf 3326247) (lf 872488965) (lf 872488965)) (node (lf 131403384971407) (lf 95669054717996) (lf 131403384971407) (lf 131403384971407)) (node (lf 52232104501263) (lf 963870381587415094) (lf 52232104501263) (lf 52232104501263)) (node (lf 8855504637150434525356) (lf 972867688592605192) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 42334217674757) (lf 3309923) (lf 42334217674757) (lf 42334217674757)) (node (lf 11437260579116744491030) (lf 139651399532616) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136903762043081) (lf 6443139150) (lf 136903762043081) (lf 136903762043081)) (node (lf 16443662515) (lf 972868788506902542) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870385950048390) (lf 1335360) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592311) (lf 8855256902879259574312) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 1130493675953225742) (lf 1876163) (lf 1876163)) (node (lf 140204310323383) (lf 1044953871812460580) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8486322024707295297670) (lf 112163272884288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125765) (lf 9150548925446248644652) (lf 119310502125765) (lf 119310502125765)) (node (lf 108807751488355205353373736) (lf 138001998348358) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 69826975227967) (lf 1062968272469459012) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 13221601413) (lf 3473723) (lf 13221601413) (lf 13221601413)) (node (lf 4362444841) (lf 11677466670) (lf 4362444841) (lf 4362444841)) (node (lf 12396716473473078755400) (lf 6443139136) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 110621361578709332567834702) (lf 8560172030501967134728) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 13758734477) (lf 3285391) (lf 13758734477) (lf 13758734477)) (node (lf 7010591510958326464662) (lf 14362001492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 1144050653250650196) (lf 2056413) (lf 2056413)) (node (lf 112434676557187077582389300) (lf 1153056754067488782) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 303139) (lf 1597536) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 9371864816135868874792) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1130511268542185492) (lf 7047258149) (lf 7047258149)) (node (lf 136905775554777) (lf 1044953871946678310) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 128105521160359) (lf 1144024267454660680) (lf 128105521160359) (lf 128105521160359)) (node (lf 119311039013001) (lf 7527172397661583638574) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835670185) (lf 1130538759554515012) (lf 136904835670185) (lf 136904835670185)) (node (lf 141304358969585) (lf 8781695123058330501190) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 9597689991) (lf 3227975) (lf 9597689991) (lf 9597689991)) (node (lf 8929043885775664726162) (lf 117659824472116) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672045637) (lf 9150503904843137646664) (lf 64327672045637) (lf 64327672045637)) (node (lf 1974385) (lf 140751984984072) (lf 1974385) (lf 1974385))) (node (node (lf 14026907785) (lf 3539321) (lf 14026907785) (lf 14026907785)) (node (lf 499763) (lf 138554572243056) (lf 499763) (lf 499763)) (node (lf 1810637) (lf 1130493675550572552) (lf 1810637) (lf 1810637)) (node (lf 1135043461982748852) (lf 140749837615126) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 125905692598437) (lf 92365419511843) (lf 125905692598437) (lf 125905692598437)) (node (lf 918844288368394372) (lf 7379481350381815316524) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041038983332) (lf 138003206029334) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141303956054201) (lf 1062958376059502662) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11745452171) (lf 131954482479188) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 1080959575597514798) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 140754334384208) (lf 1941613) (lf 1941613)) (node (lf 3350935) (lf 1153052360450097232) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 1597573) (lf 1597573)) (node (lf 8707709974640019669132) (lf 100066832859176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 1135006070466052148) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091621) (lf 1130538762373087342) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 900812293645844612) (lf 3490139) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103915996881045) (lf 688192) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 112156629172300) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303419347153) (lf 1153035863212032012) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3691175955) (lf 11274616867) (lf 3691175955) (lf 3691175955)) (node (lf 4362575917) (lf 7895990182247599030312) (lf 4362575917) (lf 4362575917)) (node (lf 827459) (lf 138001058463756) (lf 827459) (lf 827459)) (node (lf 136905775538391) (lf 140749837729828) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 96218610196615) (lf 900815593925050414) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646665) (lf 9298059827641410191404) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 138001058676774) (lf 16577781927) (lf 16577781927)) (node (lf 14020088513050675216444) (lf 140753461772398) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1409392645) (lf 3309873) (lf 1409392645) (lf 1409392645)) (node (lf 855780147877691534) (lf 109962706092076) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644900102929465358) (lf 1144014369366736950) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 972868788104249352) (lf 1957999) (lf 1957999))) (node (node (lf 1207006484530044932) (lf 3228009) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 101717107957911) (lf 13690994764) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354006221000) (lf 1135024762163740750) (lf 136354006221000) (lf 136354006221000)) (node (lf 2007157) (lf 1153029266276384782) (lf 2007157) (lf 2007157))) (node (node (lf 153933104447496) (lf 13423370312) (lf 153933104447496) (lf 153933104447496)) (node (lf 8523341879) (lf 900812289685913640) (lf 8523341879) (lf 8523341879)) (node (lf 1892547) (lf 1130512367651176462) (lf 1892547) (lf 1892547)) (node (lf 9372063017957968363702) (lf 1153049058962374692) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 57727112241189) (lf 131952334995520) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 1116987273641721900) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915977) (lf 138004548485228) (lf 136904835915977) (lf 136904835915977)) (node (lf 14093884496544365527102) (lf 9076861041537218084932) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1369129474180087848) (lf 11677630510) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 16174948553) (lf 139646433132608) (lf 16174948553) (lf 16174948553)) (node (lf 132507192090799) (lf 8560181037701221892104) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1215997189164187654) (lf 3482023) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9076653869361651826838) (lf 16912449620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 9298276023513268551766) (lf 1728715) (lf 1728715)) (node (lf 139104933028083) (lf 140749837598740) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1351843) (lf 16644595832) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 1080956277062533160) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1130531059751780372) (lf 7852564517) (lf 7852564517)) (node (lf 141303956299961) (lf 1153049059096592422) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 128104447385737) (lf 1080976073842098252) (lf 128104447385737) (lf 128104447385737)) (node (lf 7969930299079227113608) (lf 918829987938271278) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150634525732254580904) (lf 1130531063107223622) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 141304291885304) (lf 1153052359779008582) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 10134610055) (lf 3490125) (lf 10134610055) (lf 10134610055)) (node (lf 11363464594523139899412) (lf 138550545711156) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12544200348022960848916) (lf 1080973869248577608) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129856913489) (lf 1153051256106614792) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 516123) (lf 139654889193596) (lf 516123) (lf 516123)) (node (lf 6510338127) (lf 1130512367248523272) (lf 6510338127) (lf 6510338127)) (node (lf 66528440377399) (lf 1153035863883120662) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 125906229502117) (lf 1135014319756378152) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 810742495222071340) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 1130537656955863062) (lf 7047274567) (lf 7047274567)) (node (lf 9445854497302812229816) (lf 1044949475108126800) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3020251173) (lf 117660831187030) (lf 3020251173) (lf 3020251173)) (node (lf 59928820162629) (lf 9372062977818008420398) (lf 59928820162629) (lf 59928820162629)) (node (lf 59930564993069) (lf 138005085618292) (lf 59930564993069) (lf 59930564993069)) (node (lf 3547567) (lf 1099005866923688040) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1597575) (lf 1597575)) (node (lf 3154436111) (lf 11274928168) (lf 3154436111) (lf 3154436111)) (node (lf 8707854109071898132620) (lf 1116991671688233012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091565) (lf 140753998102555) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11476770955) (lf 3440993) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759956) (lf 16643981376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 1080976068271931468) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153054011731837136) (lf 9076861010750892507148) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5838921751) (lf 13087637548) (lf 5838921751) (lf 5838921751)) (node (lf 8389107757) (lf 9297942731852075089960) (lf 8389107757) (lf 8389107757)) (node (lf 843811) (lf 138003205947404) (lf 843811) (lf 843811)) (node (lf 140204444672183) (lf 972886382169604132) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 100617059360903) (lf 1080959579020197934) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 918828888426643500) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 138003206160422) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304224653501) (lf 972886384317087812) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630683653) (lf 3506485) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664227982) (lf 117659287601196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412361) (lf 112155421147200) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574767) (lf 118759604944904) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1155205) (lf 3391851) (lf 1155205) (lf 1155205)) (node (lf 135802102669479) (lf 139651667968076) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 1117010363385823316) (lf 761939) (lf 761939)) (node (lf 68727329415253) (lf 1153035863346249742) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1220749) (lf 639043) (lf 1220749) (lf 1220749)) (node (lf 17114325167) (lf 8855337967672552390696) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 1130533258372415502) (lf 1925283) (lf 1925283)) (node (lf 9372058511608756486326) (lf 1044936279760633894) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 2751766537) (lf 139651063988288) (lf 2751766537) (lf 2751766537)) (node (lf 128106595147913) (lf 7896017207143898185774) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 17181925560) (lf 132506789388489) (lf 132506789388489)) (node (lf 140204310388959) (lf 1153035867104346182) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 136351119769646) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 138546787385408) (lf 5704933395) (lf 5704933395)) (node (lf 140203773485231) (lf 8707800026287440527368) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95667109314694) (lf 3162487) (lf 95667109314694) (lf 95667109314694)) (node (lf 136901614297257) (lf 136353804124246) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810525) (lf 137997836312584) (lf 1810525) (lf 1810525)) (node (lf 139104933028021) (lf 9076861015148939018260) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1351717) (lf 17047249022) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904130) (lf 9298122875837170237480) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241477) (lf 1130538756333289492) (lf 15638241477) (lf 15638241477)) (node (lf 141303956283625) (lf 936856486981271620) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1044928033423917192) (lf 13086916686) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262142083443753096) (lf 1080959575597367342) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 1130538759688732742) (lf 7449976939) (lf 7449976939)) (node (lf 3162371) (lf 1098997070293794896) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3244369) (lf 13355901063) (lf 13355901063)) (node (lf 11363716799950764670996) (lf 112162400469046) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1761367) (lf 9298122893429356281928) (lf 1761367) (lf 1761367)) (node (lf 7584194665) (lf 9002686724887965515788) (lf 7584194665) (lf 7584194665))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 1564861) (lf 7527046293573482151976) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 138003205914632) (lf 8523604047) (lf 8523604047)) (node (lf 66528440279095) (lf 1153049058022850582) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 8412526040113757855906) (lf 900814494413422636) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98530627489893313900199942) (lf 7896017206044386557996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927719) (lf 1130494776941264932) (lf 7449927719) (lf 7449927719)) (node (lf 2056315) (lf 127557845844072) (lf 2056315) (lf 2056315))) (node (node (lf 7315234829) (lf 131952334995552) (lf 7315234829) (lf 7315234829)) (node (lf 59928551661581) (lf 98962489475124) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792429645) (lf 1130533264412213352) (lf 68726792429645) (lf 68726792429645)) (node (lf 3293449) (lf 140753327816812) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90119) (lf 3244301) (lf 9076861061328427384936) (lf 90119)) (node (lf 103915460010125) (lf 1135039055815114787) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 7896125296833490157620) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016382146554406048989228) (lf 1130534364192292972) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9740205152082650513412) (lf 3424599) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702322573461) (lf 131953610063926) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426780905495) (lf 9372026963314640552008) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419363565) (lf 118759604977676) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (node (lf 1564843) (lf 9150359772062875484200) (lf 1564843) (lf 1564843)) (node (lf 193520556818524) (lf 1130538755527983112) (lf 193520556818524) (lf 193520556818524)) (node (lf 69826975162423) (lf 7674593222366639472676) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 30239724216359) (lf 1080958476085461027) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007083520135) (lf 7896026213243641315372) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577798375) (lf 138003206144036) (lf 16577798375) (lf 16577798375)) (node (lf 2089211) (lf 17181638840) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 61026049777679) (lf 136350717116456) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523106831) (lf 900819987475267638) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127393965) (lf 8707538817509052563464) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 909820592747806859) (lf 3162467) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 30239992635415) (lf 13422559304) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 9298276018015710412876) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852679251) (lf 1153003977508569102) (lf 7852679251) (lf 7852679251))) (node (node (lf 100065692762246) (lf 12215148598) (lf 100065692762246) (lf 100065692762246)) (node (lf 16980091053) (lf 810740297540993064) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 1130538755796418572) (lf 1892581) (lf 1892581)) (node (lf 140204310421687) (lf 9002947946860493013028) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8486322024707362447522) (lf 1144014371850010678) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259970569) (lf 94564443127852) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 1130538757541249062) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 9335178535360133824700) (lf 8707800059272789360708) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221568645) (lf 3506487) (lf 13221568645) (lf 13221568645)) (node (lf 4362461225) (lf 139649520484396) (lf 4362461225) (lf 4362461225)) (node (lf 62128917192781) (lf 131948912164928) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438291535) (lf 7305793433487435923464) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13758734477) (lf 3309933) (lf 13758734477) (lf 13758734477)) (node (lf 105015642742935) (lf 16643981390) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827037) (lf 1117024657037197396) (lf 1827037) (lf 1827037)) (node (lf 68727329300565) (lf 9076861011850404134926) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1810621) (lf 14362894422) (lf 1810621) (lf 1810621)) (node (lf 581699) (lf 8855355982071061905448) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1130493676355878932) (lf 7315726437) (lf 7315726437)) (node (lf 206716307144808) (lf 1153030367398641702) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 92919941079177) (lf 1080973869248479267) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502109321) (lf 9150404811357684154414) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803273) (lf 1130533261996294212) (lf 136905372803273) (lf 136905372803273)) (node (lf 9408965512754617893054) (lf 1108004268877463622) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617434119) (lf 3342661) (lf 2617434119) (lf 2617434119)) (node (lf 12282388627) (lf 112162266251316) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158341) (lf 918844280381472840) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144046262788374702) (lf 1071975467697684488) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14026924169) (lf 3342711) (lf 14026924169) (lf 14026924169)) (node (lf 136351858475176) (lf 16912449632) (lf 136351858475176) (lf 136351858475176)) (node (lf 8389369941) (lf 1130481580922486792) (lf 8389369941) (lf 8389369941)) (node (lf 1135043461982863540) (lf 118759605059606) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 88255274414891845003001860) (lf 92364211552291) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840344261) (lf 9298239969427482083368) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 1130511268676403222) (lf 16443547845) (lf 16443547845)) (node (lf 136905641107641) (lf 936857586492899398) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11745468587) (lf 138551552344142) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 9150548926545760272430) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 1130534362313244752) (lf 16040943819) (lf 16040943819)) (node (lf 3293443) (lf 8781713142954398154832) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3277079) (lf 9076897092324469669996) (lf 1138821)) (node (lf 1062952877763674276) (lf 1144052856904466556) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323589) (lf 98962489589812) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 1130538762238869612) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11342520453) (lf 3391835) (lf 11342520453) (lf 11342520453)) (node (lf 101716973625493) (lf 13422362688) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 112156629123148) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419363537) (lf 1153029266142167052) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12147925125) (lf 117660831105059) (lf 12147925125) (lf 12147925125)) (node (lf 2056363) (lf 7379481348182792060968) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 1130485979237498892) (lf 843877) (lf 843877)) (node (lf 113038991888536552793096246) (lf 118759605174308) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 88859811120682653817520134) (lf 1135001675037114412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035937878814244998) (lf 900814488709169196) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911047) (lf 1130537657895387172) (lf 16040911047) (lf 16040911047)) (node (lf 68727329366077) (lf 1108015263054217324) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1409359877) (lf 3178801) (lf 1409359877) (lf 1409359877)) (node (lf 131404458746023) (lf 98967589650476) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197523471) (lf 1080963973643878454) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368015970476) (lf 8707601867903835865096) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1206988890263601156) (lf 3342691) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11437512784544503578662) (lf 13690847308) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354006221000) (lf 131948912214094) (lf 136354006221000) (lf 136354006221000)) (node (lf 16577880275) (lf 1153012773601722382) (lf 16577880275) (lf 16577880275))) (node (node (lf 117659959222406) (lf 548928) (lf 117659959222406) (lf 117659959222406)) (node (lf 4362592303) (lf 900812289283194920) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 1130494775464869902) (lf 1876131) (lf 1876131)) (node (lf 140204310192311) (lf 1062968270321975332) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1384489) (lf 13086867520) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 9298122878036193493036) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803303) (lf 138002669437008) (lf 136905372803303) (lf 136905372803303)) (node (lf 14093884496544902529118) (lf 1098997069488488516) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 11074183301) (lf 11074183301)) (node (lf 7583670313) (lf 109962840309806) (lf 7583670313) (lf 7583670313)) (node (lf 132505178579145) (lf 131948912214080) (lf 132505178579145) (lf 132505178579145)) (node (lf 110621361578709332567834670) (lf 1153029265873731592) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1171471) (lf 3309935) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 786516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 1144052852273938516) (lf 1827027) (lf 1827027)) (node (lf 112434676557187077582258228) (lf 7674584206371291693076) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 319523) (lf 16107462768) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 1080956277062484008) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1130512368053829652) (lf 7315693637) (lf 7315693637)) (node (lf 136905775554745) (lf 1062968270456193062) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 128104447402121) (lf 112163272900684) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035209) (lf 900815588220796974) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579048063176) (lf 140754334285892) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 141304224751857) (lf 1153049061244076102) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 10134560903) (lf 3293511) (lf 10134560903) (lf 10134560903)) (node (lf 1482805) (lf 12080382004) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 9371864833728054919240) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856946281) (lf 1153049057083326472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1712269) (lf 3187075) (lf 1712269) (lf 1712269)) (node (lf 499739) (lf 139654083887216) (lf 499739) (lf 499739)) (node (lf 2072797) (lf 1130494775062216712) (lf 2072797) (lf 2072797)) (node (lf 2023543) (lf 972886381230080022) (lf 2023543) (lf 2023543))) (node (node (lf 99517145063557) (lf 1080956277062172707) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412634141899923931268) (lf 7895990184446622285868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1130531059885998102) (lf 1892455) (lf 1892455)) (node (lf 136904835801273) (lf 1098987173078532166) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15772016811) (lf 136352529055828) (lf 15772016811) (lf 15772016811)) (node (lf 44535388921869) (lf 1116988373153349678) (lf 44535388921869) (lf 44535388921869)) (node (lf 68727060930667) (lf 138004280311912) (lf 68727060930667) (lf 68727060930667)) (node (lf 3416479) (lf 1153055658985029712) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 3490073) (lf 1138823) (lf 1138823)) (node (lf 1062952877763625100) (lf 11274813480) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132676) (lf 1144013269855010868) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823949) (lf 140754334629998) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1006739467) (lf 3318163) (lf 1006739467) (lf 1006739467)) (node (lf 134702322458773) (lf 14362001472) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 1117004865827668044) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303419314385) (lf 1062968268711362572) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5838659603) (lf 11275624488) (lf 5838659603) (lf 5838659603)) (node (lf 8389140541) (lf 783718700582027304) (lf 8389140541) (lf 8389140541)) (node (lf 827427) (lf 1130511268005314572) (lf 827427) (lf 827427)) (node (lf 136905775538359) (lf 7674728330355460833316) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 127005338443943) (lf 900827139535339566) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453701) (lf 9371846803936382615596) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 1130511269750145062) (lf 15503777959) (lf 15503777959)) (node (lf 14020088513050138345532) (lf 140753864425588) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2483134469) (lf 3375413) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664260774) (lf 112161729380396) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712209) (lf 963880277192015936) (lf 1712209) (lf 1712209)) (node (lf 69826572574827) (lf 8560036922513145774088) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1155211) (lf 3260777) (lf 1155211) (lf 1155211)) (node (lf 105015777091751) (lf 131955086458956) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354006221000) (lf 1144031961552699470) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727597867123) (lf 972886380693209102) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 18790662164) (lf 13691543628) (lf 18790662164) (lf 18790662164)) (node (lf 8523341871) (lf 900812290088566824) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 1130517865209397262) (lf 1892515) (lf 1892515)) (node (lf 9372063017957968232630) (lf 9003074047650059616292) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 2751782921) (lf 131954482479168) (lf 2751782921) (lf 2751782921)) (node (lf 114912455614601) (lf 1135001672419639340) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915945) (lf 138004682702958) (lf 136904835915945) (lf 136904835915945)) (node (lf 141304358953199) (lf 1153051260133146692) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1105927) (lf 3440961) (lf 1105927) (lf 1105927)) (node (lf 1369155862459154472) (lf 117659421818926) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 131955422757064) (lf 117654187327552) (lf 131955422757064) (lf 131955422757064)) (node (lf 140203907735783) (lf 1153030365385375752) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9961593105863866925062) (lf 3195253) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9076653868811560468630) (lf 17046683732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 1135039055815114848) (lf 2056403) (lf 2056403)) (node (lf 136905641320629) (lf 9002947938064399990804) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1368227) (lf 16912769148) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 1134999473396285480) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1130533258775068692) (lf 6778560549) (lf 6778560549)) (node (lf 136905775456473) (lf 9076861025044543668262) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 128105521160329) (lf 1117004870861127756) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560226109437932765320) (lf 8855355985369596788782) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579047833768) (lf 1130533262130511942) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 141304291885296) (lf 1044953874765250640) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 11208351879) (lf 11208351879)) (node (lf 11363716799950764785700) (lf 139650057355316) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12544308438262509879316) (lf 1135017065582329928) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7584211049) (lf 1153052355618258952) (lf 7584211049) (lf 7584211049))) (node (node (lf 1543675923) (lf 3441021) (lf 1543675923) (lf 1543675923)) (node (lf 1007679) (lf 6420241649148895789096) (lf 1007679) (lf 1007679)) (node (lf 8523620447) (lf 1130517864806744072) (lf 8523620447) (lf 8523620447)) (node (lf 69827109511271) (lf 1062968269382451222) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 125905692565637) (lf 783720904101576748) (lf 125905692565637) (lf 125905692565637)) (node (lf 47834058006599) (lf 7527082324569524437036) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274535) (lf 1130538756467507222) (lf 7047274535) (lf 7047274535)) (node (lf 9187586568371679461560) (lf 1062963873617641552) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 4094009381) (lf 1080981571400237142) (lf 4094009381) (lf 4094009381)) (node (lf 44535388872717) (lf 819754093865517108) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 138005219836022) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178761) (lf 140753059381352) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 1204363) (lf 1204363)) (node (lf 7449468967) (lf 11274977320) (lf 7449468967) (lf 7449468967)) (node (lf 8707854107422429315212) (lf 1135006070466150452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 140754334695542) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13624254603) (lf 3473761) (lf 13624254603) (lf 13624254603)) (node (lf 9002839869819446395028) (lf 16912449600) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 1135019264605683788) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153054011731804368) (lf 1153052355886694412) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 47832446984211) (lf 11678277678) (lf 47832446984211) (lf 47832446984211)) (node (lf 12685058221) (lf 9371729708147047514152) (lf 12685058221) (lf 12685058221)) (node (lf 942187) (lf 1130531059214909452) (lf 942187) (lf 942187)) (node (lf 136905775440087) (lf 972891879727824932) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 127005875364007) (lf 1080971124630487086) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 8855355984270085161004) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642281) (lf 1130531060959739942) (lf 66528037642281) (lf 66528037642281)) (node (lf 9445872513900345131228) (lf 8560181070686570725444) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630814725) (lf 3522869) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 11543511084) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434569) (lf 1080976068271767616) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856700463) (lf 1044936277747367944) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 11610988677) (lf 3457387) (lf 11610988677) (lf 11610988677)) (node (lf 135802102669463) (lf 688206) (lf 135802102669463) (lf 135802102669463)) (node (lf 778323) (lf 1144031961552699476) (lf 778323) (lf 778323)) (node (lf 64329148440629) (lf 1071975468100337678) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1548437) (lf 1597518) (lf 1548437) (lf 1548437)) (node (lf 139650796011694) (lf 9150485872852442087464) (lf 139650796011694) (lf 139650796011694)) (node (lf 1990851) (lf 1130534357884059662) (lf 1990851) (lf 1990851)) (node (lf 2039929) (lf 1098979475289178150) (lf 2039929) (lf 2039929))) (node (node (lf 7046766629) (lf 918844286085726280) (lf 7046766629) (lf 7046766629)) (node (lf 119311039013061) (lf 810743596881182766) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789388457) (lf 1130512371275055172) (lf 132506789388457) (lf 132506789388457)) (node (lf 9445881521099734106334) (lf 1044953874094161990) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 4764803079) (lf 4764803079)) (node (lf 3691421747) (lf 138550143057966) (lf 3691421747) (lf 3691421747)) (node (lf 5839151123) (lf 139646433230912) (lf 5839151123) (lf 5839151123)) (node (lf 140203773452463) (lf 9002947931467330224136) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9597722761) (lf 3211639) (lf 9597722761) (lf 9597722761)) (node (lf 136901614280873) (lf 138552827412566) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510321749) (lf 16845832219) (lf 6510321749) (lf 6510321749)) (node (lf 136905641205941) (lf 1153051256911921172) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 29140078370853) (lf 900812295390167080) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926090784102505085681668) (lf 9371909852132142661672) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241445) (lf 140754333892628) (lf 15638241445) (lf 15638241445)) (node (lf 141303956283609) (lf 118760410644548) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 8560118005452542083208) (lf 117660831105102) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1663051) (lf 1144009971320078382) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 140754334302278) (lf 7315742795) (lf 7315742795)) (node (lf 3187075) (lf 1108004269548552272) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 13356032135) (lf 13356032135)) (node (lf 101716973740197) (lf 12214452278) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426781003847) (lf 9371909869724328706120) (lf 65426781003847) (lf 65426781003847)) (node (lf 7584194641) (lf 1153003977374351372) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 1548467) (lf 774711500119310376) (lf 1548467) (lf 1548467)) (node (lf 17114587351) (lf 1130531058946473992) (lf 17114587351) (lf 17114587351)) (node (lf 66528440148023) (lf 9003074039953478221846) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8412490009117514285188) (lf 900814488306475052) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217785703672605851654) (lf 810742497369554988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798663) (lf 138001058660388) (lf 7986798663) (lf 7986798663)) (node (lf 1024123) (lf 129756869099628) (lf 1024123) (lf 1024123))) (node (node (lf 59926403915789) (lf 131954482479200) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 1135006070465888308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 59930162339885) (lf 1130534363923857512) (lf 59930162339885) (lf 59930162339885)) (node (lf 3326217) (lf 140753462034542) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p38101 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c942ee86730c9d45be02f9179010e1ff444b882b0ffe21444388347029e160c8b78f292286063c77082a50b060d1c3ff885110e20e048bec47d025545be2c1814f00be1d5c8bd87fd22de225c152882b031d45ee0439179805600cc78b834d0aba45de1e28370a2df161c2c1814f0ffa45bc44b882b031a087c792868b1e5545d610e818ca2e70d1c39c911508fa3c942bd8380a2e30d1c0a78583031e0e04152847d0e7145be2c1814f068e1fe43ff87fd11e2214444b88a910e220ac1c0818d08fa086439c85390d46199429285dd1e4945268a4882ca2db1cfc24b84b6a2d704741c0516986c6459e82c886aa2cb003400c9163852604428b0c8971055457e3b68f2aa2ab21bc8aa85a2a2bb053c0c7914b031a0a9479482190b1a1edc88a85390cc5456e0198360a2b3151c2d444918a7219aa246c491091a136a8abd1530b51455644b88b8a2a7434c4585151843e0632872c7b71e5512a639a865d0a850ec61a783b121c9129e25384cf095141c603f9070a29f1aa42b38542a29b159c8735021869a40828a5c2ab2255452642888bb0b49451e1ca83ad0b52152c78b5145806200b474151438afe121c1c05141912e1ff289fc06f01290b562c9807307210b4e169830505a944f62ad87630ba944ee2ad87650ba944e60308097001544ae0a7912aa26f086433351358cca19ac3e687c2a267209c406c8e1101944c624a8390a25f00440068126a25b0034094512b8aee019c0c7438b869e0e2a151c079071d0a7e15182ff053d415e03f905691bf124c1c5470b8a4a1c2c45488f111bd2ffe1e0855d0b9d2dd65c18bff063a2dd25c1c31706260c545c1412f899a131c19d87c2825704bc00c812a8e1b1c7485046ed8ae6152435285a3116223bc46e870c8dcf0554025817a8c671bb429586e68c5f18cc294862ea25315d42d451278ad6060a892c6a92247159c372512186720b3288fc0fd0251447642888ba82cb053401b81ff02c9446e07e8110a23303f404d80288e771e1c3c287d48e6f1cdc299873aa22f0ac4481884591d6211288ac58d0f6e1cd2889c7350e660b2c2515111857e128a46bc8f111ad443e0ac81e9005143b602f90eca21b0864332510b8036150a884c583220f0d1c1bf5105868e01ac1c048d9919a2362881c261062144060ab85910a8543fe33487f6a1d70e7c87550fd8396164403881a89037021c40d90fb91e21fe287cc8b51067238441950f78b4e43d60c690f38cd222c2878c8ef105d43ae87190eb010d43be8698878a1db0d1c1bf808710d243ae47787f6a1d30ea41ce8cf4910323ac44050e7869a0f1c872c04706e11abe2a187890d5e136a871c347029e208c434818f0dfe0e02870c3c50b9d23ce2c285d08fdf23cc3f7889b0a0d437e197834091d323dc3a187f18fe223a286ec3170f25436e2718790a1b30d141b050d7868e0dea86ac81921a723bc43450d1829a05923c9c77f0f25433e25584b4a19b1dfc18d8792a19716142e750c58f124312864c3450a960e8c1b050c7900e2072862c6ab09b510061f084e10801430e3c384ff0e5e1f0a860c7810df21eba85fc31d0c021e5a85ec8a11146216285dc4df0a051e9627587a4a1731e143d187a50d5215842a150b782aa01142b4829103a2060285ac05106d91f8e00587e30fc142ce2f383eaa1631e1c38987c3099e1aca857c5090f6a42b647e8898902b23ac40a50ab867a1f1a854c55f0392174a853c157057607340d550a58cee15c42d550a38a9a059283ec34f20f9428619d87c0a13f09a4188509d84c20b3a84dc05102210e4e24a8392a133007c094509791de22c284ac0fd02591f1e3c387c6a1070d3c8415093869a05540298028a1230ebc83f48db83ce0832464c8ef11911fa63f488daa11f34fc26d508da10e22ca845c56b00a60dba844c89710c9421e478881aa10b09bc1715083892a0ecc1c65081876a41fe2c49076a0fb12541d98390a0f703fc1884821809e0a5c08847ed8fda208283cc34f071941de1a7838ea0eb1e643ed5071869e41c2142c2850ad21ab437547918efe1e42839c5e30cc141c62cb838ea0df055c0d6506d81fa049a835c5390dc941a60f3823aa0cf0d3c1c95065a0aa1422831c34f0b2e0e4a830c1570b2e06b282fc1e70c3a084a82ec861100f2384403487791fe21da462c8e1118920fe35486e28feb1fd441f505b8f0a1e9282cc8f110bd415e2cb81aa910b23fc4425055a03a226a444c8a31111414e3f88886908f22244518846a0a3219444b881ea09f13ac20f47c18f0e1f02826c85f11e222ca825c6c306361e52824c5e30c55411e41d88eb11ed41160f382368bb3161c2e745d78bae149c2ec50438a6614e433050418a4e14a4330503f815217b481c48d38b1a1cd23f9c7f311a540f63c084fd0c761eba81dc15902b60c4281bc78109fa0cc431d9037068140e60f38212a06f405c3da50358f0a0c9c31387a6a067408c1a0503182d20c7c106502f90aa20e647a8838a05b0d441a984daa057116c244502984c2409e0f3831f062140960838136a047407442a50218ace0dc2453c8190cd323bc41146678cce14c4334485b8fea216a3efc7df114e149280fc0fd0051407647a88f291fb23fc47e501b863e083a80cc525116223bc453501791fa23fc429501589ea2b1a286c3e7082d142e28684bb0a15) (ReplayFast.packedGroup 6 0x3b3a1c9c13f0b36077483a8ee100f645141a785970725451609f859b03c641d477081dd00f6055c71581c31b0a3c6c1a385750742017c25c83d7069a474c23e838110d223bc3fb91d11d9e03f40288029010e45140a4809f0919474e15d812aa3a3017c09f83a10386473e0178086a2db45b47945075827e166c0ee8e2b0386016c8e2807f0b2e41dc1ca83ad1e2e152c83184931e5215cc8e691470b4e1d04336867d1e563c9c83a8f22a39b00cc09f91cb8386472645c91c7912e1ff4043506380fe418a8e2ce2b02663b3c02d813f03863c6c1a38575074212cc23e838110d223bc3fb8087238704f48a251c18386021a8dfd04d225146f609f83ad1e2e152c1ca8573228e169c3a0866d0cfa19dc7958f271e463c948ddc5610bc61e64314511d8ffe44742d351b9a23a1ffa8cdc67d0b4d20d63fe8257112e20d2898c82d0a4a214445750af80fa44c21c7c34f072a0e3a790c4f7215d230e47888c2827f3c848cd813ea36f154c23886d0827f04fc78f480991de2022465c8e1119546d60fe854f07fa461209fc13f23670e5425c51a987da02c28c4d0f104ad45ee0a7917f031a0a9410c812722f3007c06e517582663b828b2c043012921260f68234835b23fc42482fa827f3c840d6813f00f23aa40398e2b00fe3c1c02b801d1e3e0ee42c481b722f61ff444b882b0e22160446f8f28827f06b47908f1b1e1a04fc8c48f1f00e23c1c0368ea9043a015c2c1814f03ae0f448d481910d470a9417343bda1ce3c5a09fcf21035a3c6c09f8f070b0638ac1de80751d52015c0db8711104623bc3fb86a3010d1c460a781b722e90ef67158ee11e3e45e409f8f1b1e0e015c0db80870b060d1c3ff87fd10a2225c438882b070204748bf413f9c563c7c03d8ee11e1a073478d80570ede04cc767916505ce3c9c3b78d85054a0af479486a50e221ea40a0813f1e561f643ea86910f4d0b262bd842f220d06b60d68e2b1e420b241a78589077a0e3a8d8c15720ad46be89980d6a14f1c3c853882ca2d31c8c16942c99e42466c78d81ad1c563c8478691af22d23b8478f916f1e0e075c04a858300d6053c89780e5054a3aa410e82c9032145a68b491af87a23c7a8d6cf2705260ba28b4c06903ae0d1c04a80130056011c02180411e2e3b3c74180f701ca3aa48d68f070b1606ac2ea913b057a15147938f2908e245a48a151ad80d6053c1a38097043a44e43f088f1101603528d5c34d06e146a62c1806b0591468e06b880d10d9465e2948664a32b135426884a0a3230c2c11a518d81ca3aa2878d0f11045462e18082348a2f0d34026851685170afc173428185160a0418851858bba181a898c589069e0ee48985171868e0aac8a1917f22c345844374517882a0dba164c347232a20b20d6cf21035a466c16491a9059206bc2a2858b0ba2175428b8f170a9e46447914517878a3c7a164d19b0591145638985428593145c28791850a2a0b248c285150b12465a468c7990fa50b26783805d23150b0e16182c90621145628b850f1e36017c28a858b0b0a3c1c7928f1f22f2021c3fe88971056454228acf1b22e23c7c02f918522f2021c28a918d1e0d1456794805f0a2a45e404387ff10a221c48a188d11dc145c678d91711e3d463628b850f0ffa225c415818d0432087c7928685234145c602f91850a8a145c2879179010e1ffc3fe8851112e21c441591a31e0e06348b886a91e4e154c78b918d21c14616791854f1e2e0d348d58589230946ae78d8f230a9e3c5c28a850f1e3e017c8bc83c5010e1ffc8cac85110e20e04472c47d096906b679081ad23362392853c85111cd239685391950b1646a2454c8f111521492388c57f068e450c243886f0e22225c47251958ab206bc8ca486582ae06aa3f4c7e910c9237647788dca14f429c78f51818b120ebc2ae85d4a14f460478d8f23035e3c3485391a9836e3c1a8c7c2930dd1429e02f834702ae162c85381ab1dc20af4794914310d623c442f8f1f068e45e40998ecf231e3c5c8bbc55d22ed463e1b083fd027a3a0a0d6cf21231e06b28c5d18b0ffa225c415818d231a08642c4821f23423c928d3c5e30c59469610f8650a347055c78681cd23330af40d545db868a00cc1b141ad835a3c848cc8f072336176a8c6c685231946862f186648bb73c6c2ed86a3a2f23c7a2edc583029e017c1a3808721da1fe43ff87fd11e2214444b88a910e220ac1c0917f031a08643518f290e0a14942ed86451e4a467e34285850cc91a8e2c1814f031a08641a386a2a33b11f4152812ca3333c848cc919ba3123c328cccf210b1606b48cbc559232e3c328bbc34d22ed1a8e2c391710a721a8c29286451e4a1a143325197839a46568c885d0a327125c84a51918d223caa0d6cf21035a463e8c08f1ea31b087c792518b869e021c01580331e2e0ebc2ae8370a3131dac795518783de0c428c2c3af071d43ee87d885ea307053c2c082ab031d46062c4834f07720e3a0d6cf231e423c6c0d68f1ea2ef01448bb517f829e160c0c7516f8b16429a872d0e51e4906b602f9179010e1ffc4288871068e45bc78381ad1e52450c770858b11a3429c78641ad80be45e404387ff10a223448b78f0710e21d5c0d682bd1e1945ce47a889b0a0906b62c58157035a0864795917322fe15ec79287b70d16410a8bfc347070211f439b87a90f6e)) (q (ReplayFast.packedGroup 6 0xdea07ac28b01ea0eec78f40f5869e0a2c07a806f071a125478f4217a1ee3aa2108c2110602085a07ac28b01ea01c478f83bd06e200d21dec28b1e3e03d40388ee100d23c6c1b8c597077641da07acee11e0e3c3407a8f1e827f19bc2d14121898a0bec8de889481eb0a2c8c6828b027e019c01a81ab1e5215dc15581b9225620b442888bb11ce221c1b887411e4e148c41488cd101e209447887e110463b3c021916301ea04821b8c28b077a04fc2d2867706e23c92411c28b029e03dc07588231d05148e145813f068a148c78b870f229a463a443c28b077601cc1a7847d071921a603990768a4306e4443437187760d8603982d58b1e41da0d5c3bb069e124c16a4035851604fc78d8371006a06ac1ca83991e3e3c5c8a68f270e8245b20d5cf1f006a0dc478691931d9e0ef409f8f1b0aea0d1c14581ab1e521d047958f27229a3c5c01e85211e0e06e444390e31e4a23bc42e88b106c2466c2d383ed1e4619b48dd45a18bc618a2290c03506e23c34145873f039647520d5c3bd1e1a00d41b8873f027e3c6c2ba828b23ba125c15f8f070e6e06e444390e4806b0dc439f813f1e3615d41a3828b1dc221a476780f71e1a3c7c0d583990b423c5c8a68f270e823ca479591dd1e0e053c07280eb1d523a0c01a91390fce225c415917c83573b844348ecf1e3e0ef478680f706e21cfc09f8f1b0aea0d1c1458d85212e3c1c8ef91dd039606ac435886f1e5223c444b87410fc2233c793914d05d23c5c146803d21fa3c9407280eb1d523a0c89c842f04421484328486986e21cfc434839509723c7a434cee110d23c1c84b83bd1e3d425e78d813f037245c479483710e7e15d41a388871e4a16348798851105a45fc08e838110de225c45c915d1e5521a61b88f0d0e7e0a2c0e591dd235a3ca23cec57523ae425c89443719e3e3c348af83710f3a3b3a28bc5630a2d1e764348395051604fc78d83991e2e011c3ce81b9029e15d407580e51d063aa404b821d031a209447891a8904700d489c43718f3a04fc0dc828b1e3621a41cc8f17008e0d341ca83bd029e15d42cd837106da14bc29385290ac63c8c8e8867d1dc2169445888ef1046452c0c68f290432087c8be8f250d421992434c28b077a1e740a7813f1e3615d40dc9129116223bc411818d043a46320c7c14f0aea0d1c89488b111de208c434916b031d40a619c90288f3b04fc78d828b1e0e01c43ce839507323c5c023809503963c328d4c035069a20148d4836ca37b228c42750fd839601c40ab90fd0b2208ac11791bca3c309bc088479d9e0e04fc78d85751e1a477c437889711723c7c783813f077a168c0d5cf2b0eda19b414581cb00e2055c09f8d850cfa19dc7918f2521fa1644115822f03560acc188879d0fb5477e14591dd1e5204fc78d8575068e0e048a1847d23a63b828bec13f22560a948be51dd80e2072c8ba515d827e15d40dc88870b4e3c94336858d22ba43cc8ecc8511059466e0dc919aa3270a2c021813f00de03f48b18f270e823ca415f9192a3af053c1a3882310d2063c8ce8380a3a3010c03791cd81fa00a406284ed07d210728dec1ab21eb0acc18843bd851604fc2a2854b077942960dc814f214a087c87a517d829e063410c821f1e4a16343db8491222943de072828a9123163444850f3827e15d445d91bc910f053c10f867721ed217e87985a688df011c1e3913e88d30a948be437f89fe42aa1b1c03d068e209441688f110a2217c438836106c60e041bf846f08d213e41f084c5110e12228e1d1530b4d46f68e885a6a3670f7483b5199857a1d6c173517582ae46628adc76d096d237e2c988dea2a301fc83b514788e641d644d887f91ea21fa82bc34506c512d63b384b49c57053c0c748918f6e1cca3fec15720ad0a2e78f828b22be3c321c9c14f22a10a2e78f91b320ea3c7c71587fd1d9e0a2c24a9174851738ac78f839320ea1ff47678f0d228e00bc09f81c302663b8425b828b1e522244043514780ba475c0ab8f0691231fe43ff88f110a2217c45d915a910f221c47588908ffb41d478f83931c5604fc0e18f0d0ffa124c24a8f291dc215cc02d91ad167e47348a351ad827e1d048d647fd9e3e3c3483a8e2b027e070c3fe8ee100fa03f409682a505760afc7838f29029e15dc02e818f104a20b4478885110be22ec8ad84b4a31f1d04793515b827e070c1d691bd1e2e0fb41a2854b22b51ff609f81c300b6418c78387fd0a66149c2c9858f231e3ca47928f270e82452c87990a48ffb04fc0e191c30ffa021a8e6d1cd075a3c5a3fec13f0aee1ff444b882b238a47628edc3ad20ed475e02e805b1e0e3b8482bc2bb20ad471603c9066a28b152c2b886770b4d41d678f8e2b027e070c78d83a1238a3c343ad87671e523c9c8eb88b9112e1ff483a805f068e1d6c794813f0742070c3b38f2723ae22c4477886922863b842ba838108fa22e444b87fd104603f48e68f1700a2044416d9145025a3c1c03a91d98e223aa28b9d17310fd47167158f1b00be04fc1d08575068e0e4c0e191c51e0e3c34259847d070221bc44b882b0d4645fa8ebc5490e8244a28e2c3931e1a471477091d585760b9a8ccc5952331474609f866d0cfa19dc7918f2b1e4a178c3db8660872704fc2cd81e322be0e4a8a2c13f0ae60d1c1d0805f0702450c23e8ee100f604b407e9075a3a2) (q (ReplayFast.packedGroup 6 0x481a401c05700e601c40368fd11eae3cac76346a39d3a3fec7c78803008e0f1c04a805700e601c40368fd11eae3b1c21381b9012e401c47a876f0d45200e74e8e831e023ed41a2803907ee47a40728ec7012e0184401807300e23f447ab8397084e202a401ce831e023a748b280951dba011407b8f39029a07e43ee8803016547a67fd839507760f447e8900700d21a040dc90a31eae10942138071201a23fc7634e839d3a3e3c7fd806f1d0611bc7da91e9072a0eec1e683d11fa23fa4803857507ee3ca43408861212e21f40dc84491eae109421382bb201a46b476351e99d3a3fec741846f1f6a44fc0228f39042247a40fc91ed240f10dc1fb841b15f93a0e7c78ffb035e07440eb81cb1e72401c7ab854d03f215dc9018819103a421c3348833116641cc76380e71fd21a042d38257072a0e7410f8fd1201a125474151c3a386441a902d0d9209a169a901c03703f24342900cffb0a9615247da914d201d47fe2b48180a3fb098419c82d0a1f3095c87c85aaa3f7131c25251f98a4e41da8fbc045012947d618f9038a3e7031c20d51f18abe05fa8f7d0871166169a8f6c0f11fd147960fc91e4a3d701ac2c18392a3d306fc0d8900723cf3d5c2918f8ea37f19dc8df4207840e05ea8f2c55721a2414482b51e38d023fa28f0c58b0abe477e43281a9030240a40bf51d78ad606028eac307042547462b5817ea37f0b5480651bd80e641fa421c01f02211f9601f91e102cd10862bb81bb031909c63fc87f7210e19a40b390d1031a38ac18c827103ca0ccc3f288430561106e20d84cb084146ee2c1806b043e109477051b58c3e1a6a8d7c54b237e3ca2871c575073a441c43690d310fa22c487151ad846246a62c8906e91ff08c447f5097a12e3ca28d1c6d50a85466e40280b0840b1cfc259409d840a179404e519380720fdc851518f8a0e4636425889aa147112443d887920b2434c851517f80ca0b2411091a2a2fb16540d448b78e1e225445b5171a0b243628b7c1ef0a8545b6343856ca2d722cc2d15155a2aa441a8b3c2210ca1458e2988628a2c317a404ec09d03e1457e82685a29e3f163478f515d87da0dca82ec54f012e00e40fe80b320ba4362405c21d00c6025c01c83f701ae202c4049059100a21e486c80b30892143c12790e4a2af15642e8514f87ea43228a1c33b062144e62a3867b22a944ce2b18628a24f151c33d85a2a22701bc88f51098b1e419a754c0631d5143be87784489e5300e479450fd8aa6415a87bc11d0701438e22485a707da438a879c21d031923d62c1821d11e943ae39f84b6a1cb087478350e38a8a0dba870c1570b22219401482670209432e78881b91e0931a62388c68a187459c1c050c190fa21822d6c8b10b5716b428785aaa17f22c42d150b580e641e2859c3e9014d42a66c184daa14b0fdc86c50a3a1b2143c8835097a09a4182845c8530681420e830854b007a22cc82c9056a0fb15d4883507380c608742bb818ca0c3152c2d3504b8b1e0e4281ac7410b49112e877844a9e6745846c24f2b884e087404b85831e0d3ca61fb90c89dc33b8445d4f278ac60dba792c6810cfe3cca791c0b700513aa67548583043a3b8278fd0430e653c6e82090ca9e2f16148394f0d854a1cf2783c0d722660632770c87123b2063247fc591035123d68d7819091e30a9409548ef8b2e0e42475c58121d512a62c684a891c7165488945218aee1482470c57721491bb63a086ec842f0d3410b48d58ce646d2388c05d0e2123361a6914e917f01ac8b848bd868e450a457c7411ef922b60a690a291571dfc85f48a389f64302200c439080122862ae90e082c705340b14161829a05820b3c14d02cd0d761a2835c86bf0d141af4365868a0d920c8c14f032106260a7818887030d1c1c0418d829e06320c5c14f03151ec63c087b08f671e043d947af8f021eba44bc77f20951e563bf879486fb0d1c1be47978efe1e5a3dac7810f692136451884c90eb228c4504851914621d240bc8a3102d1fae42887ea8fff21443ff47e7912e1f9a437c89710dd178646a85e08133235404c483b91d620ea449c8f51125212e47a884a8fcb23d43f2487391ea21ca427c8ff109d210647f8840912b2334471487d91c221f2402c8f110091f7647787dc8bc322fc2f04893917a1782292c8af0a49223e4568524911b22ac29244c591261312427c88d0989213644a84c49097223c26242fb909e0bea400c84d05f51f9642582fa8133200404c400b8fca002a3eec7dd00151f9e3f3800a8fd71fac0054ecf8a7218aa754c58300d6109c8834e838b1e0e2a164c06505913616035917e85470d3c15148e782aa449a0b2c55102c922ee0359108910f0d4485947a58f0a1e92416c34d2169208e03e9082901f01f483e47e18b1642a2359c7890d6507c60ac81f08f7f1e1c3df47c38f0e1f0a3e2c7870f8906a60ab81a8834f055c0d343eb86a20faa0c1c155030506060aa818082fb05540be417f82aa05fa0d2c15703490db61a6836c86e70d341b945eb8f1617aa3d1c7850f451e863c287a08f3f1e143cf4391869e0e42136c15b04d905ee0aa817a8f4f1e143d3436f869a0dba1b5c34d06d5148e03d916e877b0cec861438d80fe41821bdc34d21150dc62759034842f10441b740f586160c1c167403581ea3c6c01a8065042d0a2e2ba834722ae) (ReplayFast.packedGroup 6 0x147628e83c0802f3b1c1e080170a3b401c103c68b2025005e3518e73038619b41e0859100b2383c7c78017034e46c4432822f04563f4400c800d04023ce491e831104fe09b42958180802f3e3c3518e73038619b41e0859100b2383c15d82b705663c0400b82190456067418882070056490479c804b00a6013c74e8fb51dba025c1a283a70a9603dc04387f922821f8c45c851d0b4d490601586a31ce6070c2a682011fa241dc1ca9240840f3e3c3518e730386016491e8fd120ee0e541038f3900621534920c0870ff2450484388b902ce16ac13788358e7e0ba2103c6a31ce6081c1448e9d02f648e40f98834a47f20cc12b523d8d4639cc02c82011e72081c1448e9d02f607cc91f42018aea0e8491e401785660adc1e085910d4639cc02c81a9002e003403f8fd1074215d41008f39247b00c42a6911c8403383c91e81f3247e3a741038200a47f15d43518e73074200b404b923921da1fe48a08427100a22e47f480b320c2169c1f68ffb1f6a15141df836ea47b05ec0bf82890a52483e0f88310a3cf17a40f851518d4639cc1ca839b241e174a840c395074245447e8500d895a1ba2202c5390a521ba21e0d00d11ea0f0480390811d3a10148f38f39247715342b8867723de480a91cc02d00b2021a919c0fd051e04428f3d1e70fee19a480688f50d4639cc9198f5700ba0e4a919c3c1200e403433b91e7228222e4202900d0782401c2b888f520c2169c7da85450a92014c8078f8f052207140c047fd838a1ff28f3d1e71e0210148408e9d201a0f04803857111ea1a8c739923300ae017402c805f1eae3b1c7e880e91fd219d484b8fb51ff612541d688eea46710143518e7321023a7401688f5010d479e20286a31ce6420474e802d11ea016c0438f8f23ce3ce41e090070ff241648408e9d24723fa47948fb500a61a8c739900d11ea101402d92330a92403c2a287f70cd248ea91cd2391ff548ee1488181038a0e4c7ab5239a28222e48f38f390782401c8068677080a40341e090070ae223d42d390610a8a3ed41df923780a646aa919c02d0ae219d488ed11d010d479e1e090070a9a1a8c739805b080a420474e802d11ea459e04387f9081b421c9014405881a1014780440d8782401c3518e7307523fa41d08fd110463fea202c3950782401c3518e7307523fa41d08fd11ff60e9c7da8e0f02663b7441684b1080a1034245c48f0916136a840c3c1200e1a8c7399081072a0ea41d38fe91f6a0134208836ca2bb23d435180871ce542068ae88f50d4639cc0708ec700b2021c0708ec721023f4480683c1200e15c447a87f72282232445c867720c2169c7da85110a8a459c8e184291fd147860e28f8e8403080418851dba3b63fea8e1c3ab042d45763518e73005e04f476e50a586e6031c0c15081a01a0f04803857111ea1a8c739805f214a441c876886d005600c4019887d1e723ed4840856b1fd219d48ae8448a14b10bc2128ec701c63fa2840c6a31ce600c40198f391f6a15ac2088372a0ff15c433a842523850f0684086a31ce641fc7e883c11e570e7c85243c1a01a41fc7e8857b0d4639cc02f88f523ce3ed42ae8f2b1eae087c8dd818d1fd220ac1e09141042e021c0168e9c9e57479c7da900d20fe3f442bd86a31ce6420447a8e0f00ee478479c923300623cac7f451e180a64782919c55d0782085c74e8f39042207e457d920d839a3e3a810c0512041085e0268216a3cf403483f8fd10af61a8c739908111ea00cc8768425214b03a47f4507f8d4639cc83f909180b601748f38f00a0ff483484083b51fd201e43518e73214a41fc01990911f6942963518e73074a48ca83fd00d21020ed47f4807911ea1a8c73980870ff21fdc82c866907263d5c83f92371d3941fe83f804f00a23ce48528fb4a0ff383c83f83af1f6a429479c91e1839247821c9c57d072548de0709080a4530b5c1715081a01a1a8c7398ec700b2088491b8669101248a47ab908101ae025c74e813d1d8e3e3c3518e73201a48dc33492291eae148c9045081885210bc7f48fd100fe420291bcf8f245e1a8c739805911ea1fdc04383951ff648d63b784b8a4673ed4918d1771ff548be3518e73005600c40178f391dba48b60e9855f24570a3c0c052298afa1c42913c55b0eba173a912c07d20fd488e2ab90d8876b16241da50a58aae4292910c765201d487e2bd802d1e5548761f385eaa43709841685219a01e485e2a98471242b415c909c8670ffe021a908c55d2355483e2ae8fb4a41b481c76e50ffa1fe0632905c57b1e57109487648f591ea3cac80386a31ce606dc0de8f571f1e3ce4291804f2413202c78043b5876a0a8a1dcc5890ede0ee42ea52078d4639cc0998f01215e3fea900c6a3026639ca8f6c1331e0147a63518e7302663e3c1478edc9e571a8c0e18e729d07165c0d448f58d4639cc47a81bd1e7123d63518e731f1e23d40db8f5691eb06bc3518e730386401c2af852303023c04147880b82663b72103c289040d1a8e07586a301261a8c0d78f8f03963d5c7418f0100ce075c803857703a23ce474e803703f222b440c866921e63b1c036818d043e403484388b324020b547e8880301ce3fa2401c681073a169a351d1ed1d3a3fec3518803101602541ca83bb078e0f447e88fb5200e1a042ba909690171a8c74e8047008a3ed479c821103f2)))) (q (q (ReplayFast.packedGroup 6 0x3fec1d683b3092a12b47da8fe91e020a2442e866922560a947c791e905c90a263518e7300660f047078f2921b23a741f688870292122a13fc225031e3f441e0858f0467419c3518e731ff612548f6418f844a0f0400b80f71eae1a8c7398e0f031e401c2af88ff1dba00bc7c7823310163c04763827f05220a24807908102fe43f45ff8fb5069a443c18882b9024d43f63518e730b06017447a885d0cd2434c6c2919d070142063518e73005e017447a8053242e3ed2763cf8f0d4639cc47f8edd005e063c803855f0782005c07b8f5700ba23d40c080531f6a48643b282e890171a8c73988ff101508ce7c786a31ce623fc76e818f200e157c1e08585002e08940aa8e0f0022060413f8291051247b4013801f02061acc2a185e9062208cc06e4bff88e243f247fc18f200e211e027922d1f1d063e7c783c1002e03dc7ab8583044a1a8c739805d11ea063c8f4828f1e023b748bd86a31ce600bc1e0801701ee3d5c02e88f5106b471c415418f8782005c07b8f570b061a8c739805d11ea382c706818f1e0220d476e8ffb108e403c2b4876703020b9402982a51f6a38ac2a58362908f3c041e0801701ee3d5c2c186a31ce6017447a8e0b1c1a1524423818100a644bc7da82a506c638aa423c5490d4639cc2c1805d11ea0f047058e0d0a4e14a42b58fb508e20d8c841818d0cda443241ac22502aa005c02780fd210206040bd852d0052443c04d8212831f1a8c73983c1002e03dc7ab805d11ea04cc76e804f031d08963518e730782005c07b8f5700ba23d4006807900ea3f447808225200e0e847c791e9031f06042a28835031d10b62b583bf042d089600b80751e0200342af91e9030103de03b88fe802f1a8c73980171eae03dc11281b3085a013c79c4225908e1a8c7398ec700b208947da8033010e1fdc33480171eae43cc7c788470d4639cc7638059044a3ed401980870ff2421c07b80171eae143c2bb9007241248f479c4847844a3ed43518e731ff60e9c8038395246a3e3a216c0f7002e3d5c3518e73036606ec79c8f8f245a401a112c2251d3a04f407b4225844a401c07b8051085a005c7ab85770d4639cc763809706da0fb442388250e21211e3518e73005a466a216c395002e3d5c3518e731d8e08948038577037648e43fb86690e21089691880f781ee3e3a102c04b02fd03de76e8ffb0d4639cc09980f681f715ac91b40f79d8e081480386a31ce600bc02c80171eae06ec5ff80870fee19a4210814f0aee38ac11280f71fa20f042c78f0100fa03e624a906681ef00bc02c80870fee434c3fc834721da0e0421680d10fc603dc07d80f90562211c2444bff8d4639cc1e083a907423fa47e8858f101e47b2102c6a31ce600bc00b8f571d8e01641e08585040a3ce40d992071fa23fec2c1876f21e620ac8a08087073e0e6c7f48fb50d1a2ffa924c68d1fd108160e9855f078216143518e73005e005c7ab8ec700b206dc9038fd11ff6160c3b787110baa20ac1ca91c6802f1a8c7398205200e3e3c2918f01101608148038f8f0d4639cc9048f39037a005a904c04f2459005e10290071f1e073491780170d4639cc76380592412207c8a08087072a175c3b78ffaa4130f0400b8205200e3e3c904900f0aaa48f690192488fcb3ed42ab87e4a413156c0e6876511e508be356826c840b08141e08591247a1a8c739822f2411491603d82bb10c908be10283c10b2208bc91ec07b10ca0aec7c75081809e0a54192817a845f420410286a31ce63b1c02c8f01045e48f4922802b006200cc79c91d71f6949163518e731d8e016484081c3010e1fe484392451e72490c924c13d1d39491684086a31ce63b1c02c82051e0208bc91e83c10b22013c0bd8111064a00640d4813d207148f680785490d4639cc0e1826f24921fe4843924502ce48f2922c6a3248a39ca924c6a31ce6021c922c031247b47a479c50818782164435190811ce508be11782931f1d08be7638205237e3ce491e822f022148f63518e73038601240288e9d1f6a490c1d3881f23b7450491c51bf809e15a414b8180845f08141e08591003203fc0d48865045e0b4414982e90ec2404a102c3c10b2208147e8807f237e41dc1d98ffaa37f1a8c73991bf1f6a00cc1e08591040a3f4403f838f0a963b1c02c81c3010e1fe482c90d907da166c7078fe907ee3a748339077110e0f7424584951e0204cc0a48edca37f0f042c8820523b63f42875c04d06d91e6e8df868107563fa228ec3ad235508163518e731ff608147da92450aea1a8c73983a103863b1c87684271fd20efc28e85450a9a48dc79c451d8d4639cc1d085751d8e01640e180870fee434c1c0847d21da109c7f483bf228222e48759128840b3fec2ba86a31ce60e840e18ec700b200cc2a580870fee450486988b9070244a423e8204802f1a8c7398ec700b219b400b81af0a3a1e6c7e8820124791e6e3cd83c10b22476e03f91daa48f159c1b95245806248f2921c54d240549062b5805306e51e6e0d7866d07821a8c7398fb5074e00cc2a580870ff2450482c90871172415c86c85ab20c20fb42ba8fd120261a3c7f4879b1e523a723cdd0131f6a152c2cd879b247b478479c479b87821a3c03f873f0d4639cc7da8033035e1644707816704de1b1480786330f3648f41ee90670916221e04f8886a47b01fc1e0859120ed) (ReplayFast.packedGroup 6 0xcc43d94e7389fa39ca80fc31b0d921e52154c2a90911401e05f9006a027079c19e823aa01f18f43da5007817200a27fdc16903b13fa6130829c9fa3134420e4fb588323e3e2b191aa8573139c3a182b90f290a9e15383fe9eaf0f841ff47e386361f8c3ca4f398b22069a795c65b067a08dc03b823a9e0323f43da4edd91061fd413e4e9d90b623b2739c63b0f69383637c87b29c1705a414d48ff87c210d247ac0770051228630e905a911321d428148518c3e211e063821290030a4c31947fb8b260e2a3f2c64b0f691f8e82382788f370c2c10746a389ce1b043ca43e58e861fc448143c18e121eca158c11d05610d8e19a82fb8df61eca15cc7f111ed0aa64448904854f214447c427191ee1fc43a3425b841a08ce0f58628844b013c0bd41f782261bbc16841f5832608d20f2c55f02f9063e03e907882c3155c90141498abe047e022817e8133052426d40178782005c0c781e504660a247e880990b0648347ab409984e23cac17d88ff0782005c11982891fa208940f2818f11ea033c3518e731c1638340b08f0122ce3e3c0e68f57010e05341a387f90fee421c33490d321a23614883838103ee07d415482a7023e20043f183e501310586119825b0ff2421c0b08edd01fa09c479582fb11fe08940f288f50d4639cc8b38e9d00921f94024921084e3058476e82fb0466155c2aa8fb52042403a12dcf2b11fe1e6a0b0c2fb11fe0f0400b823305123f4411281e5031e23d43518e731c1638347958f8f039a3d5c2c1920102c209c4043416182c23e3c17d8233078207942c285450aaa48842e7416185f6058447a86a31ce619b4795822511fe021c3fd883304b607e415c41618782005c11982891fa2063c0f28f8f039a3d5c2c18f2b05f623fc11288f50d4639cc1b185c9010e1fe43fb90870cd236140c682a5048642140b043638782005c11982891fa2063c0f28f8f039a3d5c2c18f2b044a16143518e731c1638340998ffb0ede173c45085450a523ed43328363108d3cae1e0801704660a247e886a31e5639ca17dc1e505f6063a707c075203d23fe0f2922f1f1d213607e90928467079411983c51ff5211e11288f5002e0f0410c82311eae202e2c1818c8243116c090479b844a4572119c6a31ce623d411283951f6a00cc1198f390aae459c15cc2b91d3908ce0f28233031d13e610c82a5071f11f409842fb9e7208ce0e98f8e844b079435190911ce507963518e7303ca3ce4112805b00ba017c7808f571fa21ff47c7422585f63f441128edd0782163c00b80790465089617d8fd10782163c00b8079071e1a8c7398847044a3a7401684f92282457227cd0070f363ed42a582fb1fa2211c1e0858f002e01e41c781e51e72063c47a88b909f11e6e3518e7305f63f4442382251d3a00b480383c10b1e005c03c838f11ea021c8a088b90f3616aa112c3c1002e0a2447f81e51e72013c0aa834f002e01e404d802901fa3c041e090070b1e0e3c3518e730066152c11291411172202a423c73f1f1e079479c9007031e23d40e2828f1eae15dc42688b10cd2211a426d007031e079479c81c51eae15dc17d8fd10782163c00b8079071e23d43518e73109a4504707879b1f6a3b1e01980869c1f401c1e0858f002e01e41c7828911ea418447fcfb5075a3fea426d007031e079479c81c51eae15dc14788f51056211e71582a505c5202e0f28f39200e0f042c7801700f20e3c0c788f509f316a42bb91e11ead0bee3518e7305f600ac0198fb5005e3b740168e9d03ca3ce42b58f8f051e429217dc6a31ce6401c1d0857522ba1fdc33490d305f60e02206d1e706210fce39f85aa875f01dc8d6413180ea45e409842fb88fa079479c818f05f63c048f088f51eae23c46c242fb831e23d408e8f8f1b0a07147ab41e5a00e07947e882fb1d3a1a8c73988f500be0e84018881b24850bee3518e7303ca3f4402f900711ea005c07191e30401079600b81e501c23a72112c8f50d4639cc103c05b010d079680383c10b1e005c03c838f0d4639cc018815d031e23d492181e303ba207c8d691410576021c02d8f00831f08943518e730782005c07b8f5700ba23d40c78f390062021c3fc908703ca0a2415c8e9d2406490c2ab9007075e3ed20f2cffb1fa2103410383c1002e03dc7ab8583044a1a8c739818f1e7200c402e88f51c16383487680870ff21fdc82c90870cd2434c86881671b0a06341c0831904be0ccc0f284f905f60914100900707960f147f48fb50846436482b83f308b62132206c18f1e72153480383c10a8a155480790130b0a1a2c3ae85d08573038400b420787820ae480382070572401c2068fe90782161400b80f71eae160c11286a31ce6063c79c803100ba23d42e98b3d0a8a15747da90ed010e10ec8b887f8881b0f042c2868d0ba6151420642b9831e3ce41e0801701ee3d5c3518e7300ba23d44058fe90572089447a86811679202e0c78f390a9a103611286a31ce6063c79c80310782005c07b8f5700ba23d404380e30ff2103474e42b98cda0802112c01707821a8c739839505123f441d08225200d0a2603c82d4844b0f042c286a31ce60e7c9249150831f0f043518e73044a063c1ca82d51fa20e841cf90071fd216142af827f8d1a174a0c7c2250782005c07b8f5711ea063c7e8858f05aa419c13f8edd237e403c42390070a92)) (q (ReplayFast.packedGroup 6 0x216c1a0534b8cb6172c34d4847864a211a9a4c325019a40e29a3c65b0d3104e60898138a40f17dc903534582e2078a9a1c1e720354d062a19337033e0b3a99fc2611c154cf61858214a6770a0c10a53398d7a22a299bc7170e42150a99ac16903c54cce0f3820ea663195432c8542a4cf13b49334f218f023c82468c75f11a14be61ce92f89e0f018c78352d38aee4b4a93dc31724f54bf626f8476a0ff0e7483f51af873a46ba401c5751005425e1d19096a4c3159c930500f866e403a97dc4f3205504fe2b8813ea5b3152497e45558aaa4bea94bc05f25b145ee21c917aa477157494b4e0b863e382a879c1bf247508060e082008f07018c87945e18f061782449c78311250f0619a83c0a6330c8c98c5223807e488a405c06b1015471e27791c682fb15a40be501f89ce407a5ffc03d17fd1476028851ca0e706e483948df869e237a45ec06911794cbe21786730af608842ee8650a65b3e143a08f8288271594209422f850e08ba983c567260d474602991d0a4bb13bc92e414983aa0522477c07f11dd239e02988e6a6570cf432f819720894ca627084470a114c9e0c99120878313ec1e053258e2e1c8493e526186d613b4930532389ee141a990c31f018640a4266814aa6171724985531f8882142a98ecd1d09b54c6e18382fd041d29ee19a8a7aa15b141c85687b283eb0ce40fa53198dba1e8298bc30b05fe05a410748f5846e08ec04d88f48f370c7c3cd829aa62b0c7c16f81690f36382a989c3170d454c460288f8ea61f189c3d2530d867a196c3e045158e321452985c0c3064a05a416f903103c60c2c044808f0532043488744138096082c0c1440b8816104c26d53098ac24a8a327c5dd0c9d08be07f822e88430174210530780a20dca09fc547027d4c162c387570ba94c0e2498736a603178c97fc58f0cc14bf62b987410b514bee1398166a5f301ac83f52f78e0222a2593c47104e62c9a42fc85f03194bd62078628a5e701d406e52ef8aae4bba770c06b1dc14bbe01f92eea21b160c0358669221a0632978c03f0aae4342885c01d22154bbe86c905121a13b862c18ee0877307341dc52eb8ac6013497552ed80ba1482975c41506e543de33490d321ee3612974c3ed25cf152c86c52e58b061c42971c3ab25bd4b862f1858f0d121992832d0650f2d4b7e207837aa36f012c96f519f8ab21dac8cf47e98fd246da96fc565041605fa96ec42f14a52f6e2388bdaa5b70f442504835906a1c42959c5672565229e45390d0a5b30e6c88352d78aae00fc40dc81b21a13c1e113857d08523c1a96ac80901a9430686090d8a5a7151c0dd85a6a5a3168c8268f289d0701fc74152cfa2ea1292966c07101e54b2e10e8af6a59300b4948521f873e487a963c21f23120e4a962c37b2587103c10952c18ab2174a95fc71b09414af601f8557257a0582872c4a521690f0e03190e486df158c02383c306dd4af682890d8a47f490c91f881c81670fdc059519f8d2217428c9c5e3233d02be3e487a2800f001c05740b3872e00e4224919310f6001c40280b2a57719e4212844886bf43ec1af52b98daa1aca95bc1c90ba14ad6106862ea3cb00b40de91e4a5670efc1b5506ba0d618aa863d0c701654ac60de8160a4ab013c92a52af8b0a1982953c563254d4ab614480f2a55714e4318420180be0802954c06b0a4145fe04b842f22fd490e0df9242a54f103c8d352a580be0e02951c5e322014a860b9820ca53f158c1df836f881e0dba94ec5310c614a6e3f68524a533156434983cb0b9d4a5e1e2876f0ba94a561d982d4a527025c059529180be19f42a381c3074215d488e528f87fa0e9c86c528da426436282ec3fd20b9231e463908921b14a2e072823a9063421c41852898442095a943c58b035143c610f857d00ba095c878818ca50b087c8475283812607728f7c1bf23de22b2940c19903c105f6148817ca4ff196483b527d8c16185c2a1527b89c649e68198796a38f1f3c8e352778f9e0ca4277925d20b61b549384845865a0ab41a0884510ad49d60ac81570469495614b9254a4e707b411d517b89c245ea938c6150c12150a937c6d90dc2150a936c4f705f642b4283526b8dea1ae43a14c5989e613dc62c52698a66149c37442fb866a0bea933c14b2042106a932c5b124c70e0c1e952618ace40848d580cb8196052a7ddc4d509a212927d2c4f71541396e7d28e5b07363eea8d3c689234d497e0c98238a4bb0ca43d1525b88b611da443c88709b5496627791c6a4af01e425552558ad2060a929c33d047b1c6c27f87c2847308f418382389157138483288aaa4a3186c20b524f83260b4a926c65b2479492e19c8193249303d411b523d867a1f1291bc0a9080531de36186c518ed20de1568841106d48c62ca81a6a45f138c44b522d88c60412910c15f04e9486603b81a4a2a3454447b52178b3e1d1a8aed15d0e8d484618c815f04f948362b2817ea40f13a43cb52038aca05f2900c71d0f8547b631e87b0a3d3064c11b51e386020bf417f8193046e1edc16751e18ad215943d342fb89ee0bea8e3c32920b546b627488aaa33b1f3432d870ca3370bcc13c517b87c2100a8bcc6dd0f4545c631a87b4a2cf12fc23b515d8fea23b28a8c88108ed43f60898488a14b067489050918fce223a842c7270e5a420630c860d0a85383627d8e0ca08f) (q (ReplayFast.packedGroup 6 0x1b92608cc111986307a608c6c31821525e16e819301ea07d2a4ac5690dd5524e2b28182881b007c133840ca7930b7c9e4549189fe1f12a47c15b004a006c09482d6a91b188c36d87a0a47b13fc91e548b8ac21baa9bac32526e952260a591bf041930463608c10a90f00640884279862609e2260c31909815216027820ca907053c898818a8983097ca414363862e1e5a0d6c8fd035a13041b15483821609e2357c5930d5d52063778742a703042c92d4cd78c3e211a64fc5270aca503a248c5330921210e0078842993b41242f1945c97672ecc64f8bb70bf6335a5d9cbb30bee4e025d9cc9d17654c3e193930ea8ff0c9c36a87a2a8fb0c9c188547b85ba0b3aa3cc16d042151de0b681daa8eb08342f194738aca18a2051c0a307d5330e3628cc2a8e317b4108546f8b36020c0ee46ad8d5a1b92a36c16d0c4a0842a35c10704e951a613482cea8cf064c19c9044920f0cc4483446588ca1acaa32d1ab083d211612f88448a7b14dc29e86608fc71b24273810b0fc532c627d84fd1961518e189945a835b097c0d654618636481aa2fc15502ae076aa2ec5270cc520f608e883c835b1e0437d81aca8b70cc41a0545990a623f4706545389d6514aa2bc44f0b961a82a2ac635047d514e31093db8db61e7a8d1c33b27b51e9627587a50f46183c31091a2a8a316242a15423832607d411c830b2845513e2e681e0a22f07d41859326845b16040c640a1845a028241ec3350e12445c1e048178276205c41e506b8ac241aaa24c565289151361338310a897157c0c05449808a0602a23c55f0421511642a93dea3ff0cd473951d780a6475a369c213041e1b3e02591fe8a271b4c28986cea8870cc473953558cba4d52a20c5cb03c550662c8866087cb1bec1f254138646504c3d350b3853a013c14d4a01827a50624ffca0113fe18ec4f045ad8cd20e542d64c9d8c02327205dc0bb216550fe08e8ad88e7314e42988738a87b1584315543b821e05e414f5439a47a1f0427f94378b2a1ce2a1ac59503c1241e48387b4a8471edca11543382b2055c11b5431833a429403a8238a85f13fc3e3542d8532505c0bf542ba08205faa14c5650c55509e0cb8238a84b098436f86d72681461e3c59186a84708ac167512184524482a10c5310c554d963c49364a3cf08ec11a859110c902be19186dd015d028605091e6a83f1b743e4925ca83b1adc3ef40cb89da0c8406542b18dfe0ac29e1c321021e4f0aa0dc6b5020e496aa0cd417040a0a62900c33b2401505e14c85690539505645985a4a8270a6c2b29382a8230c74351540f83b6078c038906ea6e34dc4188540d89da107aa05c4eb0c361e9a111c075024d06b619988fd1082088c0d654098e3a0b4209ac8150269501e2e486a0a80b195c3e0460b8ca6182a9f9c58527e547b619991ec81930c7c0b980c8a80714d429d8660a7d30c7c0b993e8a803162c2e853ff838606dc79e53fd88c21c5436b93849c6339bc0df8e309ca30e6472853fb84c20b329fcc1331abd4fde47e83c0a7eb01bc09353f38b0e1f1a9f8c30b04194fbe2c38734a7db0cdc706428385060c429f5c2610e3a0b3a9f4c04104191e6e0ba879a902721fc40953e78b0a198a9f2c1e303b646a603891a8a6f30cf49bc53e386aa11d2064c0c9041945c68b88238a7c303349e747078e061c1c85fc7df217d48c6918838d034a01ec25353d184c24ec4814878927a14f7e196834084c7098c07e8298a7bb0c5c3ca53db8e5e1f1a9ecc6dd27af1f3c92e53d58f664f4e27e8ac2a63318743e79318a3db1bec8f6422384461ec29e8c26120520ce43c593408c17182c90e53cf82d208429e6c65f21554de632f865d26f14f2e3e4871d025e1e8a9e4c6df02e20a7a9e3c61f042143f637790fca78b40b485c53c382de0a629e0c61b0f491f9627e87e4a77f064c1674907a69a241a9dec4c909aa107a9ddc5c90d314ee60ad937ca76f079c19e865b261a4da42ca9044a76b067c8224fd1898e3f429d9c78b03d60c429d8c31f02ea1b7c14d53af8c6a1a6a9d6c30505fa0a729d5c59b03c14dd60669374a75304bc0a553a78f9a1c329d2c5ed0d6a1e6a17cc5c902d2076a111c2f904460aba9d1c263204d4e862e086df0eed0ae636082b88197043c065539f889e46d29cec6a50e821fa2443c145019a221a9cdc07b03514e66371829ca72f04340878028a72b0cec13085c70f9a42c4386871d26f60ef43298657059e0b448859101004e04a29c9c4c702954e462389082a71f0cbc52c538d8bc6083a9c5c31f06160a0c10651978a4e465a9c4c11d026d45be185830122dd4e1e185830105354e1613286b28fd31fa45ff538385360a74027817e93fb27f44ff8542a70317e45ce50b184ca1b5c858537f883e0efc20e437f8e360dfa9bec26300514dee36f8772a6f30c7c813903b04ca150a9bbc6c10e854dd6276814aa6a71cb49a95373a6ba0034023906707b54da611b936904754dc61f383e903e14dbe19e87870e5a1c9c8b7d03b22de0c429b6c32d15094dae03b9174a6d301dc432536785ce05a40ee536584ca0c4299ed33d05414d8e188903b03d6150a9b0c17504214c5e98b9026a6bf158c9aec3dd07a601cc833535b80e206929acc0a103e14d5e18f84ed019a052c1478210a6ab197c2a153538e4e150a9a8c1eb24394d3e1969032a69b) (ReplayFast.packedGroup 6 0x36dc10f8ee11342265c31d85cb133d560eac0868b1b7956063c39402aaff1e2c3c48155069e4eac6d9855f28a14eae0d593aaa51f00b42a3928eaafb0ff486c52ff8f161e1c97f557b9ba6370c6f9858f2abd55e6249873caaef0e841d38dbeaadb151c33785a4aad737bc1d08cfcaaab377c872cdcf073634220e8c7850f0e1f420e3ccfd1ba60e6c6e141ab83a25554ab581ab038d3c1e6e183a31bc106ae6d8839503563c1a0e3d56b2aaa0e540e881c71e0f03ec6d683991b55071eab69555072a134c26b90e52ada55acaaa81d1038e06bc0788073069e01143c5830f09b20c243c3830d09ae055407580e5046a029c01481052ae655dcab18f06aaef0e8c6d74f079b2e345c6e08d331b92025c78355738ad61472ab6d555072a55ccab68495031d55b60e88db098c303c46d74bf38f0a1e1c3e9956d17732ee45f9824318c155d639d8698aae755acaaa839501f603c4ab8d571073a0e8c6df55719ba20e646e0556f9ba60e646e1482f84ae20bc4198669116a202c2d285491b4955b633b8e16aad707440ea8db2aad31e2c3c39562aacf10a45e0555583a20754aaa8db2aacb039469a555581ca071c0e895550cd236548398d30aac7163c3355555916207440e381d5035e55546d955618b1a19aaaafc78b0f1205541a6856b0a85555e10c866aaaab1e2c26c84d3099a0554aaa834f2aba15ac3579556aabb1e2c3c38d951b5615dc8a290611b6e19b497f55599c0e45146e35555aaaa5564aad87850f0e36b46d5954320c21cfc33687d11b79556e2ba85771b3155663c5878902aa0d342b585430b1a555e6d88dbb229a4b646dc55559b5a36dc2ba8677228a169c2a38dab1b2a46ec6da836f1b5d554e6f8836f1bc13b8610f8ee0aaa3554469a8d2f255234faaa8d0d30cd241cc6d182c91b31553e6ce90731a7155366ea8dc5073633fa860c54b0a92372a226c3f50a9e4304226554b837201ac42f554983f64342aa3c0630372087442f4e8583f63a12aa2c4470bee4192aa1c54b073244a2aa0c5850b220772a9fc5770b5154f61cb83f50a9e441c00090d890bf15dc42f553ba64654e685e93deaa6f0cc42719514aa6b137c99155338c7a3c82a98c4530c3e1a72a97c31d0bf241929bcc78726f154b6019854f20ad1b3e14886ceaa530c7c81393b30cc91feea948fc8893b12743fd552b8f064a4c413c807104d549ea938fc8aa5339b41cd8fb0aa4f3ec41cb8fe0aa4b031420d5523854a19a46c2551f805a547aa90c05d2a3f06dc04351058b064412463c3fd0072231c46a5051807e4142a8ec4f71112411a3abc7510eae1d647c3551b818e0842828d05106c954662fb9010a2e7137c279917324b520f612f883caa2f13dc18b8331269a1422a8ac3172a274c8c9a6d34d114923a647493dc88e71b04274877f08b613cc85d8899113621fc80e84730f2a1e4417783f1109d544636e8904a93f0d04a4f8858aa1f0cf43e0550d8b120e2aa85c50b2a1342f4a2d521d8c1e4872a83c313068154162798506a2a3407c3649150a91b0cdc85653eb85b64faa9cac2db27290be616f82f891a31a544684cb1864e52323f2c4f71961155619b87e488cb00ec2aa426b84d61192a19c03100691e76035879c91eb50cc47a52d580c24b52851c3972145540e03a911e91d701ac475506589c64192a80c321272e4ee4150479b8ab61e6a780c4f71e02141a1c8c495072153361a78157299953fe72583a31cc53d4614d902105313ab67a88ead043e3afaa7ec31d0f2953ee17e82d0a9f329e41e08aa0a9ef13dc2798ae0a9eb01ec88f54f38d520b421c8c07d072153c62cb8542a9df138426f8b44a9db38e41cc8e3a9ed73d841cd8f6aa9d71b7ca75533da67a0db2a75c1750ad953a6a6b94d99c96536473154c5a98a398c0dc8e34920b0c8c3d3488991122412780cf011131539e18282fd0535539627787a6a9c70cc479054e1875243caa6fc3a71f45537667881c31b650a763af829ca9af535c7d5839b1f7d536ea6b8e4b29b30e6472954d787420e9c7ce54d5a35a297aa69c4e309be27c2a68c5650c61533e07d841aa9430c849cb93b9294153362cb927c853f0dec1b5882d0ace0a7aa65ce3d03863df2a64cdd31a3a33f46f892c91bdd531e2ad855f053553160db81c31e99314e27184df18a5530e18a8a44a98341543ca533d80a64cf2a5fc4e109be27429ffc32324de1e9a856c4f7215938ce9ff94bf037238caa5fd3ff1c7d4aae29592aaa97b0c849dc829d053605549cb54bba97638d40d88e2ca97706f40db8f08a97313b420b54b782aa52da08fc565023d4a76293929ca6c70c7c9b154b782ae0762a5acfb91fae0e8472c54b38ac60daa8a1c33b0e4e51a2788c3fd17193c1618b83409c531e1c130914283833c4471481b5038238ca714ce2903763c12788cf111e7a06cc71f54b18ace1b8a99ec31f009a014499e54af8ae2169aa56d2410541263e18a8317131d310627184e1188152ae190937da0764df41884f51844208747a854a98a66149c37154a7a6260c5c81954a5a03a46b2a51c1b91015326627184e109be3262a50c14b005213240825399a732284c1218a10a733091c1268a2c8d530a7435494172731527e43a850aa93b0cb4300927aa9370cc457454998ac218b2a1fd43f15094f1627793c4998715648244c1f8ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x19dc2d2873f0faa373a098c05d08d216e40e981af02620e541d483a707420f8c35c8d5d02de05c416f816917e636fc1c98d3897e701745f98d77a0e60e4c6314bf386f60d3402e842104321e1c0aa929f07262fcc229866697e71e2c26c84d3099a384c6ec95750d5e2fcc3a08e149abb41cc1c98c6318ca36fc69cd5911b91319660f88e698c7379c6e882891a6d307e029830f06065632449c5470a9238246f492e31bb51ae63c4878505221d9c60f43e3872655ea098c5b90dd611a409883e311724504ac7805d035e11a409888b9228222c4869839320e615dc71582a5084208646e48d330d72452c6b380752ad236fc882847d212a021c0178d4c8d7337243c587872ac237321f1d0c1035e01741c985771c560a9421082190afa169c2d4866d0e7e1ae496c889300660d14210824b043606bc02e83930aee38ac0a795210ff2450482c92e707c6176a449c7890f0e37344698dc88d731e1c3338e1287c71e143c386c10d72223c1f18893120247b46324bbb80664722375c7890f0a0a44a4a44f98ad61e243c283f385221baa098c05d08d215dc2dc81d3035e0e4c27c81311bce1a041f98291051e384c6ac8549005e1c462d391b92a410fce02e839320e634fc2b5834d0aee38ac152878b09b2134c266878702aa1c4470a86af1bb22134a8f8d230826381c96988b121a6441408e8d7300ea0fca426c7f72282434c45c91050b5611f439f87368e2301741c990731a7e557c3c487850dde452c2cc8d7300f20fcc691951f228222e496c85ab1c261cfc60f43f380ba104c04d8e0721264b4c07e88b91ab245048e7413189f211a4839955f084208640d7857700ba38ac2dc87890f0a163438888352a3e2134098857d25b210545dd84131a360fcc6924bbb8f121e146f28e0907e71a041f98c1e882b15ac3c58785052205a47048d25082a18c2098c469035e16e42bb805d1c5641cc27c955f0b1a1c442108219106a21348a5951f054a1e1c45890d3220a11f437f87090cce04c416f81691776090c631413188d216e40e98d5d0262342c69c954e9abb35b46878d3988261a843b682e2909b0174a8f82a51a8637ac6938681010e00bc6ae828f0826005c96988b121a6441423e811d2b0635da41ac5770f121e143c387f72282434c45c91050cce19b42d585a70e7e1bfc2a487ff1c311c46aaf858d0b1e41cc3c487851a6a37746e8914b0d0235a4388914111724b642d58ddb0e7e1ffe1488c1e8e2301d402e951f010e3464017809b109a353a27cc1af00ba0e4c23490732abe13e445c91412a3e1c442c787ff1a6a038c68c47ffaabe06bc234857720e601741c984f9116222e48a0951f0e2216342c790d31c56108410c85b903a606ac18783030f0e441433386890ffe0efc2168d2704261bfc38488e705be322a3ffd0732992038c69c47119a7e038c69144f9835e01741c9955f00a611a42dc81d30afa13e42c68e07253e37ca27cc57d00ba0e4caaf87110b1e13e2388d55f0b324b8c703457d8cfa4b4a27cd55f084208643c385990cce19b4347868925a63842234c5b903a606ac0d7815519fe367cac4857d09f2520c3ff834d00a6557c2b7858f0b1a375470188bf1ade20d441587111a764464234483580ba3aa23ffd4830afa16e40e981ab19fe367c02e81af0f160c3c18487871b8a00cc3ff82351a7619ac2b788348fff03a427c446980ba1e2c3c395931c0616040c68e2b043219ac2c78dd508d221c43ff952088d311a488255938f161e243c3858d11a619ac15282190311520e27c857d0b72074c0d58cff1b3e01740d78dff072620ac8a094831b8a563e0199520a907367c02e8dff072620ac754d1412a3e347c2168dee89f315f42dc81d3035633fc6cf805d035e378c27c8dff072619e441592c7228207cc0438033005e37146aa828f11cd13e62dc81d31bc615f4ac48d9f035e1e2c3c4878702aa2f1c27c834f0b1e150c33085650e761a8227cc1d3035606bc6ea84f92abe55fc7548e0289f3074c6ea8583035633fc02e81af02aa14d42c68e03117e35bc75480532232548427c87f6a23301d4016802f1a3e44646aa4ea99baa160c67f8de300ba1e1c6e283d70066548447587f7191619a48698e2b0e1244125e3cd9f0f160c3c1848787046a34ec3358ea9178b163c6ea457dab1216e40e981ab19fe367c0d7830f06120e54ac78dc52a9a0e946f18def2b2208dc6ff821f1b3e15f41a283090f0e0c3441188df1ade0b5c70182ab178e2f245e086f10c8218ec7029483178a153c34a8dfcab231e2c18783090f0e163c14482350cd5563e1ca80faab1b10b494f8212ab171db470255898b72074c702876d1bdd56160f9955f00ba163c6ff95851a3e082c6fe95878ce64b1aac2d55f0b1e37fc0f9805d061e0c0c0548213258e4b8c33c8de2ab0701d484a557f8f121e1c399873508fa0a94799cf332209514634b8d08a7571e2c3c4834f28a13b860748cf697a71e2c26c84d3099a37346df834f0d5d2f46016802f1a1913e633490d31b0a063427c8380934316240f0499f8f0a1cfc3a094a91b7116e62dc8dab2abe4eac6d985b70b66265e0e88dbc8b7306ac0f081ab19e255fc6d6839b1b2a06bc18783090f0e05542af89970b6616e42c282371b6e087c7708bd30c762f424cbcd95035e1e2c187878906121e1c2a19583046e) (ReplayFast.packedGroup 6 0x150a301c131039207140298bf50ade557c0d581550a1e180c21b878b0f1215c46da85650a860d3c1eb8dd913921a1c6ef46038d02014c09881c90f1237546fe8679069e15949518dfe8a1f19fc26c8437099a17b420b856f035e1e2c3c48dab07ea143c9a28543069e0f5c4e0450f89b210dc26685ed082e143c28c803307ea43644309059118a22cc3018db30b5636e436086c318092fd609881c5035633c25dcc8c32672180a4cbc6610d1e3422029c131038a06ac0298cf08e7b138ca8b420b8f161e14a14862904160fb4672803925cd0b2e24b82ca8b7317c400288a889f316443c58787084e19ac1188ce680a704c40e4805308d307146d9442d8d1e3812029c13108d2557c2ca878b0f1215ac1a6910100a60e842ba805f038a06bc6db8dbb0cee267c2d588b121a6441c2128db11b5e10b494f8d15259236d2234c3a10aea017c09881c5035e36ac5dd954320c21cfc336899685971e243c3859505961cf21d5c7890f0e16543994131835606bc2dc8469026233bc1d58d97074e1ffcaad8d991b3a2ee46d3875b17ea22cc82c84f897eb1e143c390610cda1f446d444f9826211a40d58cef0756365c1d385b9035e367435c8da509f222e25dccd9d0d7236941d392d9116622c482c90d317fe22f46a48d6311e3013c91947ff874e367435c8da50afa369c96c88b31172416427cd14109f115f63c487870eb6105227cc03317fe3524027828f022203f41038d62875706ac0988cef0b7211a40e981af0f160c3c26c830309a60c242668155069a15acaaf83ab1b321abc2c78da7046e368c33b83bf1b364b8c8e1821311ce0a4416f8da52aea1d045dc43bf89a60d340aa856b099a1e2c26c86af1b4e0ea46ce86b9075a55cc6d28d4925b200bc45c91410266021c6b1805711e10eae0d5813119de16e423481af1b3a0e3e2b5838f1b360efc10b92df1a264b246d0438f8d7236942a483a100be557c029907f1006368c45888b90b1a434c8a08da7117a021c6b1802f24663522098c4690b7206ac09884f905be2fd42be8cf3071e43a467b8c6519f90e3e09881ab08d206bc1d588b10cd22fd467a806b0726340c40582191d521634683914b19d615dc8398ce70ffe0a94869838f220915f609881ab0b7211a41d588b10cd241cc67381af17ea33d403583931a0615f440582191d521634683914b19d601d445990590a960e643ce8cfd01fa1ae46748be71a093aa63c587870cd52fd609881ab19fa04c40d585b908d20eac458866909f206bc2bb87ff054a1d6c683914b19d6125409548f1892a41e227cc1ab026213e467e482b81f633ca27cc469035604c42dc81af0aee0eac458866920e6339c3ff857d21a613e4683914b19d620ac67a806b11e211f41c090e91dc12f9e1cc8bfe905701d424a9109061e0c243c382371a06087c5fa870917cd1ffe0c58d850432087c67a95691a0515f61d588b10cd206ac2dc813108d206bc39f84131a0a1d046838cfd09f313e415282bf225633aa27cc7890f0e4c0c4698cf523d6340a1d5c1ab02621e143c383ab0e7e1f5468444138f121e143ff43e38f161e1433686810cfa33dc97a8d00875704c40d583e319e615ac2348577035e1e2c3c283ab22b216ac680866d0d0218a42078cf6875704c40d583e319e616e42348577035e0e5420985a50a920eac68244138d0219f467b92df1a010f8e0d5813108d215dc0d7854b07c6341420995430b52169467a83950cee5644681441399fa1e243c3873f0e82341c6848413073233d420ac59309261cca209c1af0f0a1e1c830866d0fa50f8e09885b903560eae35c8cfc826316e43758469026219a445883ab074206bc1f1857d1056450402e951f0aee1e2c3c290c10b4e19b420992d91a4a13e4704441388d204c433488b1035e0eac1d085770b4e19b4894873f00ba16e41f185210afa20ac8a0951f10de441423e8787082a3aa439b858d05b255642098d229d531e2c3c280171a4e13e61059428882b1e2c3c386612afe38521f1c5b908d204c441591410cd222c41d583a109f221bc882847d00ba547c2be8469035e136426984cd09ae0f8c20a8ea91be2104c98e44158e7e557c1ba84690b72074c0d7878705b205a420a87370a921d042cc8803002e4a9c6f54ea998ca3aa440185491a4a104c7044ea99bca104c68d43e388d216e40d791290b5615243408df5082a31946f443ab826219a445884690aee16e40d787890f0a0f8c1d58ea90ad60fcc849d55f0ad60d340aa8d390a9237d21d5c3ab1d5315dc3c38dc3074e41848a2857d0cda37cc6e993011be1224e2a583a70bb50eae1d592e31ba50eae07d8395075615f46eb43e3826219a4458882b228211a42bb85b9035e0c0c26681550d720f8c1a6856b2abe224c69c8c65085a0a3c0a54d5d9bb61d046ee489380ba151c2a488931bb638241d4951f075a145c6924d399a720ea434085a69a731e2c26c84d3099a37446f486af0b1e37ac6f3874117e719dc2d243e38b721ae40988669116220ac8a08469035e43041f18bf307520e9c6e04bf38aee169c5f986811b812fce02e8ec687c716e435c81310cd222c44159141104a416402e84690aee1e2c3c283e3072a0ecc6df951f0afa00cc9738d191bae0fb42b2820b0c610f8e86081af07c60e9c2d4873f09710f8e86081af0f0a1e1c6df95911b92)) (q (ReplayFast.packedGroup 6 0x37bc6e184a10a960f2c2b285691be237d433785dd0d4a1d042d188b3116222a4869814f140622f46ce8777248a35b21e5c54b00ae014c3c584d90f12134c26687850f0e135c0aa8543079637c48db8629263a0fb401c867721b228344fb90590df245aa1e5c66f0bba244450689f70df21c0485f4227886e157c113805f133e0f2c22a84512262433c2da86c71bee18dc6fa875d1bf518de3c3878b0cc237cc6e18ce302aa1e242a1877d0f0a18dc5048a0d13da27f44ea89e309ce1eac233850307c24632363c7511bf518de2bd834700ae1e14507863b0c6e441c4f389dd121621ac3639338a19f267c1e584550f0e1e143e88dfaa12b507442e508f8f121e143714a0f8f0a1e1c4ed8a0f0bee37c2639c1b71b51267e074899e983f307c31f864b190d307e639863d18e1267e07780530abe09fc184830f0476015c4cf8d231a1608842178bce933f014c2af827f06120c3c11d822700ae136418184d3099a135c4cf821323e200349438c1f211e372482e8e06933f00b4029855f04fe0c24187823b00ae1e2c26c84d3099a1e1426b86932262267ca1487e107da15bc0f98c1f1b46423c0db952a983f45fc69781b71783087c587422781e2089a407c30f0606203a113c05328a2089c2eb83cb19f9089e684876919f9071e2da854280af0e5402b8227178242541bd81c7219e43a460f90e4a2631e2c3c286930c5143a6874839f07363702874ccf7072e33ca867c227072a42541bd80571782071c67a8dbf074a374460f8dde84ff161413f50959782089c02b839501f6071c6329555183f1e143c38c1e98cb014c26c84cd083246dc20b4c1f8ed21a5c3e84bc399fa0e7c6f04bc19786089c02b954d19fe37541cf956b1782378a5f9d57719ea0e646794bc380ae089c5e4839500a60c3c1818bc3038e47441bd80c725892f268748cf7074237425e1c057044e43a45e183a1073233cc5e08cf69787015c11390e919ea37441d38bc11b7d203e0768212844f089c036805701e201bc038801d072a014c3c5830f0f120c241868155046a2f240e29571101e374469a8d991ad2375410e855f260a150c16b8ddd0b0a0aacab38dd8901f089c02b80f1179255c40e2806f00e201b400e839500a61e2c3c484d309ae0554407855f0a862f0c29393050b5e433a5e4c0f1044e015c1ca805323a20dec184830f00da01c411a83030f0e21443338bc31ba234d46cc8dd9085219e410e8bdc97870c2418782350f0e199c5e18d9b1a5e368c213867904422f725e1c7870cce2f0c69b8d3f0cf2087c2128bdc97871e1c333821d1786379c2138a529787087496e4bc180a6307c8e8499f8d26174a468cdd5101f37141cb8de2844f0e5484a41c59b86374c1cb8de080af0e5402b822703891056029830f060605ec0c085650425089e029880e80af015c28782271b8a08fe28781550ad6180c6cf805323a206dcac2422780ae0e541d48227082a070c11f441580a61cfc20a91d12abe23443a0899f082637a460f8df491a3134c1a78155099a1e2c26c856b0d5e014c8e88df7183e37aa20ac73f0f121e1c6e188b7082a373245bc73f0e8236ac2098dca905703ec6e444699c2a1d04709423f81f608fa16ac5dd0cde181a11fc0531b82370c11f8dcb08d2365c8d8807f11de0a9416a847d092637246e6857117e61a9445b4469830a15dc02e95911b922fcc45886691c560a9441180f91ace0aac6e6423f8d7236aa113c057072a1e1c2a380fb1b82370c8608dc711a2373a0e2c057072a20aa02bc34f0f160c3c26c878909a60c242668787061a05541a281c50a960e9c63286030d5e150c2b7858f08d2015c03e807900e60e2467582d7047e339c6778d071a060aac113814f17862f045e481910c821c048984469838a0e9c0aa8c650c060e541d1909519de1e243c5834f0a86163c26984cd09b21abc6838cf719fa014c184830d104633ac16b82ab1a0633bc1878309046e06e4234509580a647da754c6770372018c9634c65838a0e9c1ca8c058ad21594293854b068a0c2418682a323f2015c03e807f00e633ac6778cfd1a02341467385772b22340c2ee8227180a341c2be82cd01f130160a786a5055614945fad1d903212eee0298094838b014c28781c519fe0e54407c07323ed143e0aa855f275507161d2839500a60c3c1848de31bde36cc2be8e03104635bc0e291b11b3e0aacac88dff046e06dc234c21f161507162be8309061a04c683882d681f31e243c385932af1014e0988053072a41c484a405380a604c40e280f91b5906ae3478dde81f304c42cb81ab01f22fd40e281af0a1e36bc4078131039211a2407c07f1aca016c5dd91451b6e4a546d8450f9b5e203c6d841ab835604c40e28daa8357014c09881c502aa3aa207cc053026207140aa80f90ad2301207ccbf5026207140e481ab035e05542878c65212a165c301955f0a8a03e48ac867b0b4e22cc82c8ee11b5545666e28d6f00660fd402d928ca23319ec2d388b320b23b846a681331acd03e603f859701f24462895cdb31b5636e46a5867b2721446621b859700fe46ca84ac053026207146d64ee18066453a754c56b1809319609881c518ca15946da4c6580a604c40e28155180b36b4301c78b0f120d3ca78450f97ea014c09881c5039206ac3c5878902aa15bcaaf850f0c0637546fe834f0aca) (q (ReplayFast.packedGroup 6 0x41f4471c8e310d5224e4718824882701ac1e586b9218215d450380570322224c20988b311c741644fe48938c7e385a209c78708260f3460f8e168e9f1e1c6e28d5517fe11c442e866921a613942b785950b1a367c6ff806b220a22ec23e874f0e6d13963c487870e661cd423e82bd220a367a172c75b044e015c02989c7051e0894293856505ca0af440784e519fe367c0db957e89cb34246d481bb2afd104e4c385a6879705e4113837500ae014c3c484d30f0e135c6f78dc31bee15d42098df5079613944498d53138e149c39991110e69224e1ba878909ae1e1c26988e31b3a01ac5ff847110ba19a486988bb220a11f478f87371be61d3e15281910c9618fc66544e58eaa37ea1e5c4131bea370c6f7805708aa0f2c2728d53112633f2209c74f08250f2e336854b0f12134c3c384d717fe0f2c82c8d9d1166238c39f85a29127015c0298785237e0a3c6fa81c30d972d0459b86c9164513966e1805700a6011485b91dd1bea36741e58d5322ca0a3ca4343cb8cda11c40dc908282f3089c1ba81790cda13941e586cb1bde280c1ec46cb879613940bc866d0afe089c02b86b9079a1b2c4498cff1a0a152c3a085a3116622c482c90d317ce22f467488f119d5224e0bc84e507961b2c2bf822700ae014c44989c70a8a15945068c7b116622c482c90d3117a23c46b8928f027a343a506c053138e15942a2803300ae37f44788d6f117a21ac82c90d907fa04f468f489382f213941e586cb0d7215fc1138057112638046aa8bff10ba434c952847d2b1612ca449c03300be15fc02b854b239631ea365c0570d72089c6e290c10afe19b445b85a31162434c1e68cf3254a11f4259876d1b9d0f2e27281790cda15fc113805700a6283435c86cb1b8a22dc86085a31162434c45e8d670796300467946cb8d7215fc02b8053141e0f2c5b1854b0d9623c44498d0518f622c48698c7498f719b402b81c30b4d31d62bf8c009127152c336857f0e8211c42d188b121a6300467446cb96c6152c3368a0f00a60f2c35c857f068e015c36589c711263414674874122be2ffa449cc750bb51b2e2a5805700a6149c2b292450b7234147048da50bb6413496945b98a961a943a085a31166416446b889320ae0d7436585b91a012d8e1138a0f00a60f2c35c857f00ae380467f8b6318eb21748698c01a54a11f42584b6380ae2ffc4788d54941f134c37784d706ea12ac2584a0d89ca05e433686ef044e0dd402b805309a6135c6f784a1140633f45068d6d090e070c59c4a0d9b8605e433682271bde13945018cfd00ae014c0e184d306ea1bbc26b84a10afe1e1c8308b43167222c438486691b0a2cac15d8d9c89cb36c427282271b6513966d58179044e13946de896d8a96015c34a868f1b6a53746db88c701da3452272c54b0cda15fc21b834700ae014c3be878720c222cc458905921a622f466f8d65079633c401992a5252e224c973848508fe13941f0884f113214145b187011b7a1a543478db51b6e25b42ee88a89417017c7634179933605e2503c76d03a128163c38666940701146e1854b0afe015c85b8df50e82168c45988b120b2434c5f388bd1aa648cc6b6499f9a7a371c032854b22a90f2e02283cd227d05e60bc822700ae1e2c3c38e051c2e373c2a583cb1c2219f4333866104321644aa58da8930f34240dd8da88797152c02b80530f161e143c391b70aca18a4a148d2907da07cc01c90d910ba218433488072526351407b86671b520864a514179879619dc0bc85270796266c6fd899f0afe089c02b8053130e43042d188b31b7a41644e389fd9c36373c5f38d5e938f013c915499f8d7236f24cdc7850d8f1e1c3eb43cb844e37bc702890b03a105e6113878b0f1205541e581790a861b1c4cd8e050ebe07424cdc6b900a6089c02b899f079a19dc4e446c780a605543c4878b0a8600540c0910b044e1b1c4e389fd1336267a4fec057044e261c33b89c9140a0f343b68d08938f089c4c38053138e19dc4b88a0503761db416d88651b51271e02982270106267ea6e867712e11b1e4c38053002a060413780570f161e146e28e010d4a1fa46aa828f133633fc3638dfd0c525374228896093370f3404a46c780a6020c33994dd12e105e62b281790ce6089c33b8dfc82f3089c2b489870aca15142bf805702f237f42d188b121a60b240748d3c82f3089c1e58569130e15142bf834700ae014c2ee81791b8a372c2d186a5116622c445490d3029e271c4b788bd1b2e0f346b3924529b905e62ee8227079615a44c385450afe1bbc21b8375068e015c02984d30f0a1e1c26b86c70956266c0e8876d095a321c6428b3d18ea32043d584e70a06226c80e901f180205e489f94dc9337044c37787850f0e266c2568773190e321459e8c75190249143d584e70a0636a47028e1b113a06ec238813493371e145018cdb198e381470d86bd217d261e39f81d1122338143a08e1a8d8f15a42b285450796089c02b80530f0a1e1c3638e050fa2242e3b68db28d8f17742bf834706061e143c385a31162434c46488bd05921b1c3ef86a51aea350403a890b0e02321c3278b69079a086468281a903763692485cc7b254a0f3468246c78afe168c45890d3116641640028009140e282c973907d0c02192c4c3899b0c6f030c81c43cb8afe1bbc1138375068e015c02984d309ae) (ReplayFast.packedGroup 6 0x25c42f887df0d421d4c4b986b70dc6372a2f7c0b702f2319402b80530f161e243c281550abe1a9c1e885ef1b9a161c2a1897512ca17dc4b846a79b821e2c3c489610a861614322cdc9084a2cd22f7c55f02f202dc6e080530f161e240aa83d10bde071c3388dc90b0a56042a145ef82aa014c02b8179016e157c1e88dc10f0e1cfc33f8b6928021bec37c8f331b2d0f466e0878b0f1216c46e785430d1637242128968838f0f444b881c716c90f462e385b112e6150a05bc17918ca0d1c02b80530f161e243c2878702aa02dc01e83d10a9e1ae42af864507ea2ccc5a5896512c62d3486c854310ba15bc2da85850b0e16c45a48b470ce217bc70a86f10fbd191635c855f07a202dc0bc8c6500ae014c0aa86450f121e1437187651b5d19163c587890f0a37a432284710d4e2d5c4b585f70a8616c45aa46b987a202dc01e817918ca015c02987850d7215a438185750e6a37a42388b57168a17dc8414735a29e413444947039bc638041fa847116891ae61e8854f016e00f40bc8c65068e015c029878b0f121e143c381550d721cd46f183f5169625944b18b4d21b22d1c2f7854310ba19c42b786691bfe1f7c880858d1b3e380c3818d848e6b1ae41e8817918ca014c39a83f50cf62d1a39ac5750d720f4405b817906ea015c02987890f0a19f459e908307a611c439a46b987a2153c2f680b7007a05e402b87890f0a19b435c85750b4e420c459847120b21a848a78de11bd21d7c37146b98cda0f442a785ed016e00f40bc8c6506ea015c029878b061e1e241818de307ea2ccc4b290d907ae218402288c502fe07cc8c28dff2202084c06f8bc687a302dc0bc8c6500ae1e2c3c4878507a237942b286290cda1ae46f18575210611c46f087359bd21b8c3af8dec87a305e4632805700a6055439a83d10ad20f3439f88f10f161e243c28df11bde18a42d785c712c2150a478c05309b2134c26684d7235e238e6f891b726390f4605b873502f20dd402b805307a2166c1e98b3708e237d21e8c0b70e6a05e4632837500ae014c4b6887108e22cdc4b583d507a625bc1e84735816e05e4632805700a6238c478896d10e2154c2388b3712d625bc6fe83d10e6925be029878b0f121e140aa91b70aca347c2a185b10c5125b60838303099a02a40a548f18aea23c4340909691e302dc471857500ae21c423886812105238e3c487850ad21b8c39f875f0ec638148d78e1100a646dc69448938aea19ec830487180a638248db8d248e6b015c0298735236e340402f803324291ece3c587850d7218a2353cb4b12ca2d142a186c10b6a2d22322c785166e2d043608de1167e1da46f640b7816e191402780530d4e05e46d7474f807255f235cc6911bd902de32286b9016d1d363488d2887a3157c02b80530f161e240aa83d10a86162c2c28da10e6f46ec70343d192c20f446f847358abe015c3c5878519ca348401986290d0a482c69146b987ee0fd435c8d1500a646dc6da46b980a6271c1478565044a030c69040b78c8a013c0bc8c6500a62d1405b86a7851e08940618414816f19140bc8c6500a625943c28b4b00ae2ccc8df804f06ea1e2c3c481550d4e1b043648b49164a02dc1eb855f038d02de4b2830f09b2022ca5e80b701ca029a353c64500a646fc6dc464582f231940298d510b06352c5a28d5300a61e145a586b91ab61b045a4876d1abd160e02983f507ee355c8db8d0c879b15a484743cb83863402172d1e726b505e617281791b61089e320863b12de4ce45aa41798c8a1a9c1e683cb0b060b940bc822700ae1cd43a98dba8e6b15242ba87850f0e1f4433694dd0b4e22e48a08dab141633c2353c58307960b940bc843700ae1df43c287870c8a1cd46dd87531906322c64485490aea0d1c27184f70a06226444d88fd203a411c3d987af05d60bd419b87970cde177409f88b111921944215884f0d4e26a43ef47358f0e1e140298057086e05e42c186450e6a0b94113873f0fa225b46d5473596822d0c59d84e309ee140c44c88fd208e2cba322c2e51b79160e11382e51b65139686986690f161e243c389611686150c2ca858d1b2e372445d864b10150f2e0bc83cb1bee37d42b4908f0e9237ea1e5c2e51b7215a417281790f121e146dd874d0dc50b960bc822700ae0f2c35c82e51c0238642ba90c10eb6125c6d284e5116206e42d3866d140e386a272c75b092e369403585750f121e1c869838108fa1ccc2c692a91c250b961e5817905ca387c209c76d0e750b961e5822700ae014c3ad8413092e0b946cf81911aaa271c14782250a4e1594407957f036e33fa0c8cdc50aa6125c6cf806b0b06053c1a387850f0e11c45ff885d0cd2434c27291051176163423e8dff0e6e0a940c8864b0c8a3334a0e8cce85cb1d6c24b86b906ea015c86082e51b2e1cd46a48bff10ba36a434a868f1b42368c463955101c6344a39ac75b00a60a3c17444978f121e1c2ca82bd0e690b963ad873b0d721d6c02b878705ca238c882847d0e6e0a9444981b91b09104e1e5875b044e015c3c587890f0e281c172874f0aea23c4399873508fa125c15282bd130e01ac20991050cc621c410c8bf4930f365c6a48d6317fe01a486148f18796281c2ca8da90b1a16541e586b900ae089c3ad8a0705ca1d3c3c38413054a1cdc23e88e32209104e1e586b9140e224c03580570826)))) (q (q (ReplayFast.packedGroup 6 0x4a8c4e784271a8902ce14580b702f2319402b80530f161e140aa829d075619b42c18e07236e15943188d2303e60fdc05984271a7e148c68185ef1bfe15d42a58f29037241646db8da3116642dc8ee84690b4517be3488e168a470dd43c484d309ae070c0db8dff1b6e368c291858b26d612ac6b990811c2a121c4e94583853a05e414580b718ca015c2a783f50b06340c01990d910ba416486988b30bde06dc6db8da32412148c6ac81331ae517be68183750f0e37fc1eb85750376449c63792a51b6e368c39f86f9092e38522c1c28b07ea17b41d5829d02f2319434d866d00ae1e2c1878789060605542af814906fa109c2c18d3e87570a741ba8179051602dc63280570f161e24269878709ae05541e88e0707ea0eac6ff855f0cfe27546528c6b0a86161c2c585b51c2a368c65081b70df2340c96d8c9a87570a2c14e817918ca0f4470383f506ea015c029859b0cf63244635842707ae34fc02283ab0a4e05fc18783030b07037c10943ab8b3605e41ba805718ca31ac1eb80b700a6134c26b81b91b6e368c92291dd095635cc70a848719350a760bc828b18ca109414e83ab0c8a0f446fe8675192205e4632828b06ea0a7421283ab00ae19141e88dfd0cea31c41eb83f71a42160c2938053061e0c242f780710352037c11d458385160fdc0bc8c6507a234840298db5138e1b3c2c18e0908e232ba1e8c78b0f0a51ca1d5c17918ca0a2c1ba829d084a015c029878b0f121e140aa866d075646dc2b2863107a242044e289cf07ae0fdc68a89c7216e160c692847113b90f46145842500a646dc0bc8c650f161e142b2863103e6193405b805707a20fdc0e181b91a2a339468989c7216e01142ca85831a4a060469385db84de4e721e8c28b084a014c8db817918ca1e2c3c285650c6207cc326854b00ae176c86c905907a119360598d1e8bb7159402991b7007a00e46868511938e34521e8c42500ae21ec22443ab82f23194145869b053b10942bd805700a61e2c187878906121e1c0aa855f07a2150c88589c513d2273c1fa83f70c9a19b42e3829d13ca1a9c0d482190476144486b847d0df20eac00b451193ca0fd43c4878510d621b482c88cb0ca214442ed86e31c11176e1fa83f71a421e144f380570d82176c06f8d008d4f0c3c1848da1046e087c4cc464d8cf2278a1e8c55f084a1e2c3c2858b07a218a432285ef861e0c2411b85ee8c8b0fd43388c908bdf368433c821f17b90f462c5855f00ae1e2c18787890612055433685b106fa0fd41fb829d1b4208dc10f8bce853b014c8db874c851705e4632878b0f0a0a2c6e2855f053a371c31486911b9d0a761458dc502f237043c58787053a19b433892af1b910a760bc8dc10c8a372421286451b9215ec0bc829d051637142af8dc118ca015c3c5878902aa0df41e883f9119e345c437910700be17ba322c29d0bda0a2c6e2855f00a61e2c1878789060605542c28543002a05fc109805301ee365c05b81b70bdf037c67943d1851637142af817918ca015c029878b0f1205541be83d10ade16142c58dc91b2e17748d243d18f161e243c285432216279c4f185f11b9e1a2c6e4857b0ca2086410f92871b2d0df66488c67139e16c42a1429d851637142af81791b82015c699842706fa0a74436437d80ca1e2c3c487871176441c1be82c91b2e15bc2bf847d1b9244046e68661138a171c399429d8f161e1c465932f1b921614330868b1b9d0a2e0bc8dc1016e015c2ba828b1a66139443788b900ae014c0e181b90d0236ac6798d97216e01c48ba90c11b9a22dc2d1428b851615d40bc8dc1016e015c02981c303721a046d58cf31b2e01b485b91752182373445b85a31162434c86b88bd08fa474c6b3428b82f2370405b8053084a109c6e48d3301ee06e46cb40b782f2015c02980b71b820a2c6a691bf053a37142ba90c107a2345c8db8dc70cf6169c45890d309ca038469944e580ca109c83e43d1815202dc1458d4d009e10541478daa853b02dc0bc8c6500ae014c3c5878502aa157c2f786a71b8e0f44314428b82f202dc632837500ae014c3c5878502aa0a2c6e391b70aca18a468b829d07a20f5c2728dc922fe0394699429d853a13963438dce853b19146e0428b82f202dc6e08c6500ae014c3c587890f0a1e1c0aa85ed0bde37142ba85470cf6169c458828b12c22d045998b3d0c022bec34d829d09ca44046e6864d1b2d0a7602b80530f0a15a40ba86cb1b950a2e05b85ef1b8a151c2ba805702f2370433d85a7116219a408383750f121e1c1e983d70516149c2b4829d1b9a1adc6cb957f1b0a12b478646b7820e4774895429d816e15a429385ef1b8a151c2ba805702f2370433d85a71162434c0838c6500a61e143c388bd0c9a359c6cb924522550a2e2f7817906ea0f5c02283d3016e37142a3857500ae370433d85a71162434c2f68c6500a61e2c3c483030f0a1e1c18681810d6e373445b88bd1ace0a2c3268d97220216444b88973248a0a74350464da1a619a41a3814f1b0a441438287090fbe2dac2f88b4c8517151c2ba8dc10cf6169c45888c911660d1c6e484250bba1934145896725ed1ade05b85ef1b8a151c0bc8dc10f161e240aa86b70a8616542c68d9725f2372235bc37502f217bc1e980b71b8a151c2ba80571b8219ec2d388b10bda31941a380530f121e144ba890912ca) (q (ReplayFast.packedGroup 6 0xd3c28780b71b8a37f48db85651a3e180c2a180391b3e15bc2c78dff043e04fc0788cfe827f06dc02e90ff2a4102de1a7878b0f121e1c0aa80b70b1e150c33085650d1e3842090d0712b2102de0aa80b701ae180c2b29071076e0f2a06bc1b9038603c467740b781ae02dc3c587850242381ca14845302f1048602b914511664164015805700a604840bf817b0ad238245ff8d57051e36d2090c303099a013c025814a8057015c029920d02f200ac97440d78006015c029830f061205546e38dc90aca180c5e98d97046e22dc10f88e1161e01741db8cf2816f0d3c02b878b09b2134c2668155016e55648a285650c061abcaae8e150dd64b6470940b7916219a41a7878b09b2134c2668155016e381c2b286030d5e368c70a914b1ae6208c6f940b7916641642a5805700a619dc05b8b3d07660edc6f8856507a2082c1f6803321b102de1a7805700a61e2c26c878909a613343c28155016e164c35790810ad205d47048df107661b2a05bc8b10cd202dc1a78053061e1e2418184d30612135c0aa8e830b2e46c403f8603210205dc8389067042623d41d98123094902de1878303061208dc05b869504263684076821f0842340205bc05700a636a410f8421161e0edc68440618006015c029878b061e13643c484d3061213343c2878702aa31946e88dc1069e143c6f180b700c237942b286292102180c357856f0b1e366c11b8deb1bce06e410f9145163e2c3c45883830cd22c54384818a80c336bc0018dd10a1e378c06b8de9001202dc0f98dc10a96338402b80530efa0a2c6cd91b100fe1ff415282bd1ad637ac35285730242379c07b8d370cfa01842d188b1117223748a0870f08fa412c6f083bb19ee00cc8e041218ae61a942a583450bba19bc09f86ed116622c43d687ab1186416445488dd05aa18140a8800502a61c3c1f883fb0f1e048482b428b800637442878de301ae37a40048dc10a1e378c2a58057051622cc82c874f1a3619f4aa380e11a6d0a2e2bb867d0b45035e3c487850ad20fcc6d740b7800637442878de318ca02dc68d81791bca035c2178de881af035c6d741798f161e14a6840d7801237041fe8ded01ae1db46f040d783fa2e8205bc0031ba2143c6f18dc118ca015c02991b700961b9c6f2817f04de15a46f480091b5e0a3c6a8847117fe1fa405988630d4a23646f58ded0a261d542fb85f9174102ce2a58bff0fd2416428d916a80131d046f58daf0afa3782001c179016e0a2c00180b31bc6035c6f4800900ae014c8db8565038606e467b8daf1b3601148ee89c7082a37ac2ed8d508013000c0bc8de50166378c2248de70bba02dc14580d71bd2152c2ba834700ae070c0dc8cf71b5e366c8ee8deb0d4a1d0409f88b31162416445490d317fe00241c088bd0592354423e8d6b2a0634da224c00302f2379405b828b0166378c06b8de90a9615d402b8053038606e433e8cf71b5e366c8ee85911bd649143a08d6b0b46454c45e442f80a605f46d740d7838633dc85b8dae816705e40018c650abe1ecc2af8003051602dc0bc8c6500ae1e2c1878789061205546f280b31bce15ec2ee80d70a86161c2c58deb1b36112468d8237043e06dc67b8daf01be42dc9048d371bd235442178bda8893053c2a783470f0e0ff43a7885d21a61f7c88286a50de61c046f08de90ec632a206bc053002a47c400181791bca02cc6f385dd0af60a2c2a7834700ae0c3c1818785042637b46d792090ed61b3c6a88de908e22ffc4f8890d212a27ba059c00302f202cc3458dec81671e2c2c287870cc1000e14580b702f2319402b80530f161e243c381550166035c2af85850a8600548f8829d0cc20c3c181866d0d16084c22483f50006351407b8c7301be3422224c68b1c210a763c587850d0a18a206bc28b00a6035c1fa83f7053a37f48db8d1e853b02cc14580d707ea0fdc14e8053089246dc3438d28889302cc14580d707ee17bc2ba83f5053a19b405b8057079619140dc84271b6a36844cf91dd216e005c3a08e08853b05e463283d11bfa17bc0c840d781660a2c0bc8c6506ea015c02980d707a211246fe8191019e19fc63583d701be381468f8469053911260bc8c6501ae0f4405980b706ea015c029830f06061e1c0c885ef0152084c2248045285511261e583d70cf631aa0c8c78b061e0c243c386610cce164411a40d78166015c029866d0322035c8db8d1f0b0617bc68540d7832219b4059828b016e015c029864d1bfa347c0018d3b01ee367c0db80df19fd000e2a78065084e1124851887b10f2000c461905921a62024a9e80d70a320904303464d8166064433680b700ae17bc2c186458aea015c0298d3d075616440e18ce71a62477485b92451a8635046958741227222f22f7c0b700a603dc2f786450386037c6774645837202da2f7c1b91a25160e21390ef09c9148e2c8866a83230644145866d02f2319402b86a1053a1cfc39d44698e7e02a4187830304261e243c38dfd1a76153c3a781fd01ee21745d28d9f21a6441423e86f91122380a14ec0a9061e0c0c1098375053a37f40fe8ba1171a242c1e94191851619b405980570d0e0644702829d8aea152c968419182f231942b280b3016e014c14e8da9036e36a405b81b919fe1cfc05b805700a606e46d990b7138e38044888d550322380a1d5cd3b037234ba14ec78901ee) (ReplayFast.packedGroup 6 0x376407b8d3480c3000c6df854b000e10dc632805700a646dc1e881791a3219b40f9803907ee3ca44309059100e22cc9498d35005603dc6ec85710b4636b437591dd1ab900ae6cc955b03550016003843718ca014c0aa8005005601846808cf3236e15941e8820b19ca180c3368571035633ba030c17b031601846f8820b869e001c21b8c6500a61e2c3c48155236e15941e886030a8619b42b7858f1a46368c0d5c1b9212d062e1a7878b0f1205546e38dc90aca163c2a1417b800e10dc632800300ae055433a817b1b8e15940bc860317a607cc6cb88b70372087c87c417b8ae2001c33a80570a9601840bd85a311664164794805309b2134c26684d711c505ee39f83cd069e1e2c26c84d3099a05546f88df50aca1d043578df680c301cc022805302f500ae002834f000e10dc632805700a61e2c1878789061205546fe8dc519fe46dc2b28d1f0c06150c1fb8d9f0b1e37fc11b821f00562f32002c05700c200140c58dc501ca34ec075905d1a3d062e039804500a6062c0bd8dc283170114029818b035601cc2cb90671b62014c26984d70ffa4b3a0d5c00707ea19ec2f6834f086e319402b80530f161e240aa81ab0b1e150c2b4820b1b3a369403983bb22ca31a46a4420b837215dc2c7867b0a8e1e2c3c385a7116641648a780012aae217a0d5cda30d3606e45a3418b80e605ee1dd8094800b01842f6834f000e10dc632805700a61e2c3c4815519fe340c67985470cf6163c1a283f50a8615a468280b302f6449c45988b120b223748a7835d000a000467e8bb90a3e062c67781b910be0864ab4418b8b1e46c403f82a520ce11f4249870f1a0d05ee67f85770ae633bc683807f22ea53745998b4716920f743a986a081671d046838cfd0afa33c2030c00700c233cc1fa834519fe15c42a386710c6a17b41a7843718ca015c029830f06121e1418684d702ee231c34d8bd719ca2d1c651817b046e012ca6e80790ffa45d447a86eb020a341c682828f0b721b246044061800e19c431a85ed086e319402b805300c2151c34d80b307ea231c63583bb02f6037c68e417b968e18d4187830904763a0c5eb8221075502ce2a386710c6a0c3c18480b301be08ec6998e832a8e365a059c5ed061e0c0c1098d1707f207f45cf4061800e19c42f68dc507ea18d4003843718ca015c34d8c6b00570eec6f740078006018400385ed005602cc0c58dd502f633fa0c5c50f19ea203c0a440b380560184003800300ae014c0598dbf1baa0d142a7855f031648243758d4f1bb62ffc42e80b71bbe1a5c3b585d0816f15bc2c285870b1637646ee8d990bba1a940a787de8167143c0158db300c200ac0d5850f016637fc02b8053061e0c2405b8d9f046e087c58783b31bdd06ae287808329ba06dc05b8d9e816700ac28780610f161e1c2c7842d0cc100ae0308003005602cc6df8dc925fe1a3c6e740b380560184059878b0f0e06ac0bd8d030b1e265a0d5c00301e233d2059c02b00c2000c0598dd90316374c0d58a071bbd062e0018dac816700ac03080070a8e015c02980b30dd6062c709820b0cda266c70b420b80660d142a387850f0e082c6d1814f0aee06ec02e92d3116622c46f990590cd20ecc2be952d25ce38ac5a08b431c2a1b042f88706841746c415282bd1c2a15cc3a086a50b4622c46f988dd07661c3c23e88ee82fb06ec0be418b8f161e1c2c7866b0cc2086433680b70386015c3ff817d80ba217a059c02b00c202cc1d981211b6d02ce01580610f161e1c6f9858f0cc21a3c6fd402b80c200ac059817b808a01cc1db8bba816701840158571000e19bc2a38057016633cc0e185a7116219a406b8d97016e36aa06bc21f084102de02984d309ae165c8d8807f0ffa0af483b906707661292059c061005615c4003866f0a8e015c02988c7016e02cc67286cf1a0a05ec82c88b3228a168c06b873f0e82125c683417b80ae014c5ff8ce9138e33f41d98c048167015c2a388c70c6a17b402980330386451445988b920b24504059805700a60c3c181821302fa34945ff8d0d02a30a3c11240b780c2001c02b8547118e345402b859b29ba451445888c900c200ac2b880070cde1774029830f061205440bb864f0ca202dc1d98cfc82ef086410f8e8319dd054602b914511724504030802b0c6a014c01980b2823f2cd405bc6350c9641c411b8b0e81670c3c18480e32a42021c11d80591d0634ba015c0070a8e000c02b8dbf118e34640159145116641646d6805700a61b3c6ed8bff027a353a015c003000e015c2a38dbf118e34640e180ed19e9001e001805700a602dc6df8dd7236e159468c803902a237540038cf5008a0604137802b1bb219dc08f81b91b5a36648ee90b7051e37746ed8d4f0e8202ca08fc053236e346401c81511baa00ac6ec8057228a22cc82c92e707da0f4434a8dde8057014c0038cf5023e07cc8db8d19007205446ea80570d120f441f692e710c2201c94980e71a69001e02991b71a3200e40a88dd500ae1e2c3c381c3000e45146ec868907a200ac1f68d9925ce054e87d952080571a24a0c400780a646dc68c803900ae22cc45c9059100a4504015808703e6001a0a8c56500ae44c4349815119ea054c6cc84510fc1054e3c58787036e0174a9087f70cd20e4c9578dd882a3014c1e785d71bbe1dac6d640b780ae014c3c5878902aa))) (q (ReplayFast.packedGroup 6 0x70c1df80032abe163c340805323ae05440e1814f0522018400284370ade47440f9835500ae01740a98087228222e484983ad258e20aa0a8c0530006475c0a7829100c247440f9955f0ad6015c0aa8cf51a0a143c301858f19fe33bc3408d03016606e40bb90f8829f33c403080032abe053c2cb8dac829f018400280531b6a46dc6d680032abe15bc02b858f029e36dc0a48d9480c30dd421b80032abe01842c5815107b603ea0a8c1510006557c030878b069a1e242b591010b1605f4a6e8db703161a0421b800300ae014c212817924162d3c8df8bd125d61a6a0c5c00500a637f46ff91b7243e347a0bec1510f16000c1a687890ad60184880955f0b16014c8eb8291082638140e18e1702f3017c002921f20fe1524438415186ea10dc3c58003069a1e242b580612202557c2c5800500a6474402b8d0119fe340c340842502fa2d3c63894dd07b6104c68440618006557c2b5806102a20f8c33c8cff0b0a340a0a8c0610cda001400186810cf205446ff8df3078a03ea0a8c0032abe15bc02b80530f0e16146fe8d9f236e347c0169137027d018602b80032abe01840a880050ade014c8e8878702f216146fe8d9f236e053c09f82190cce05f630f924082f3017c001955f0ade015c0bc8d9f1b461094883886d10fa4aec1f68d9d078a0dea0bcc0050006557c2b5805323a2015c3c5878902aa06dc8dd8e071bfe46dc2c381791c2a00b447581c706f6187c59e4151861e0c246778cff0b0a08dc6818425043e2f3c2d88bdc80c3015c030815119de340c0dc91ba82a3166c1ba80032abe1664002805300ae1e1c02f81c302a205f4043802d02f246dc39b417d8fee548c4264179a376348a0a8c00500a636846d191b7243e344a030c00300c2070c0a88d9d071e36520a8c1c3000a054c02b81512a41054e001856b00a600bc0a791b71aae271c6da41518006557c2c680570fee450433490d31172361440591050b56086437f88351b75053e001856b00a600b42888bd080c3000caaf858d0c6a0d1c002856f00a6475c13791d103e615ac02b877d19ba33bc683814f037233c414889c71a0a33a4352874125b2152441788b31162086c46b88a921a61b3436891051176139c235848508461784262402b80ba06dcac3400781f6000a002c0030bda014c8e8830f0606084c029800323a2031c92040038056018402991b100fe165c28780050106001c21b8309061a000c838906707ba12542498d6f05a204cc6aa804f051e04f420a4003805601840298e830432000c0028007086e319402b87850f0e0544770886110660fd4019867b038609645a68b4b2a6e11320a8cdab000e00140e180030cf6055401580610c0615140298e83043246c402b87fd057a373445b857321f244640f9815080c3000c015850f000a001c02b80610cf6151c0a98d9700ba05f429082192ad237220a9c0070006015c002802b0a1e018433d8ee120b222cc96981c30ffe5572030cdc51b3e00cc2a783f502a64362001c02b0a1e001400380570006371c6fe80330a9601846d080f9837615dc340871080c3000c0aa87890f1600ac1a780f91c0e163c2a185691c1200146e380330a1e37f402b805301ee018469e8059010e450445c92d91be2005c8cc8db481f3000c6e3802b0a1e37f42a58345000e10dc02b80530f0a1e1c0aa86350cea15c407c8da10c0615a470480610d3641845b48b671166089c5a740f98006371c015850f1bfa152c002805725d9000e07c802b0a1e0d3c0028007086e319402b80530f1205548db856507a205e484086030b1e000c1fb8d1f1a46344c2a592ec8007055401585650c06143c002800300ae37140c58bd31b2e22dc02e88e081f300ac003843718ca014c187830902aa03e46e3818b0aca18d43018061046e365c10f8b1081f300ac287834f000a001c21b8c6500ae1e240aa803301f237f42b283d102f24204301856f0b1e367c6ff8149843e04fa07cc0050066020c015850f000e10dc0a483dd18ca015c02987870a96432442e90590cd222cc0308b4d01f20f44105866d295d03e62a580610056001402b81ab1b4215dc02e953f1c560a9437d80f9002d06ae030802b00ae055430185691c124b6400b857d1b690526003843718ca015c0298061166502de8388da080c300ac287834f000a001c21b8c650f1205540e181b71bfa367c1e881790b2e4202015c0050106001c21b8c650006015c0298dbf005637541eb80b71bae46dc68c83f700c102de0018dbf005637540038437000a020c1eb8c6500ae014c1fa806183862cca015c005000636fc0198083000e10dc632805700a61e2c3c481550abe06ac6eb854f07ea436443088c5005607cc0308dd90b0a08942a1866d138223cc6ef876907a9018633891848057000c6df80070356375c1fa80050066015c2a790d910ba157c1a280530f161e240aa81e523e200542a180b71bb60a446d64005800e10dc632800300ae1e2c187878906060554002855f0a1e36fc67a8149005606ac6eb821307ea08946ec837d01be0182112c78b0f1216142a189d50d16377a0d5c0030a1e001c21b8c6507a21a446ef402b800600142878007086e3194336867f07a2375a002c003000a00ac67a4061885234d2015c00300a6015c0038dbf1baa01846eb802b02f703ac68c402b8cf6152c463905d0056) (q (ReplayFast.packedGroup 6 0xfcc302c3bf283e17862f085ef92a2110449f45e18aa625642718509114a216c49483c91261160e130942c8af70c9431b45058742392223ac7c9261d0efe1df847508d60efc3e68787004e00742829201205a0f3409684dd0aa624e44a3893f12b224a44a283e10efe116c15e8d79231d141649f84f108d60efc3e68931069a160c35a925d0af624e44a3895908720f8418b85051156226444d88a5123a21dc80e885b01861e5c1e483cb125211549d389350c6a16e61bb84308b0713c42358939128e138421c8505113640742c193dd12b1160e9ec89250b0625121dfc931077e1f2c194925d24b24f0435a861d12aa24e448e893f0872142c121889d12421fc4a40930c877f11ac498857b0b72275c4ec89d1262623e443a83be8b7315ec2dc45df88ce213a252c395094916e62dc893e8bb7141c18b934c889b0cf422645b992aa10e427a89310a12226c80e8959262625122d3c31302161b148cd83408b4710e4284459589c613844dd838f1359160e08591728af7138c27089d88aa713d449f451f89da40b228dcef91dde3a8c8bf8e7a8a3318748e345138c36471a288c3270c3a1e82287c32711410e3e22984eb071d1316042813a894b12e409a44858276205442b834087e30fc47b58e3e88eb0d3c013801d06a61f341de84ff0e36049c255446d8222052a235c351069a13b42298469818a1062226c65b0475112627680c5029510be061903087a30cc41e8442d89de03bc215c3290295108e27780ef0295105619e904487f713ac05743f384c20ceca0443f1a9da0e841d38f5a87c71ad4a4043d186265164a2d43cf86a20d3431380c7209d0f363c284ef205905067db847102823b7a1e5cfa907fa3a521e4c31727bd0f1e21c88aa878b171c35043bf8a0e13d44e743bbaa124c8a1dbc3371e010ece19890ac876305a40c981f087570cec9f5438f86a20d34928438183aa06021bec0031b1637f470390f31a410d761ae89d50c02262a1aec5f70bf2260a148c1bf03623d3212ac1f904aa0582113c3070419062e2a89548826b0d34113835d052204d40c581d71ebe0e5c7b9437983f64bc2113c34f069a3e74148813506ba3ee41d1822686bb03c409a42559062095215bc33b28450a4609a8395003a005404a423f83f23a5a0c5c18b1f460e647eb418b873a0e5c7d54135869a0d3c09a94d7047e062c14882b6868741d423a42918a5a0d341a7813529ae14d41ca8290857b04744a342b7826a0d3c1a68f6907363d7a148c5cf0ed61fea0c5c6970ff504d611f813505221a5c0c54291869a0d3c3fd425989fe136a0c5c34f069a536209ac3950a6a0d3c1a6813529b60adc7314135869e394c0c5813506ee277209ac34d069e1fec734829108e20e542968535069a0d3ca6d8e630b9e062c7298377047e10dc3a88e6b090e12144f090bb026a22720c5c291069a0d3c1ca85350a5a536c7298e691cc6154c2e7818b13ea27ac233825913be13d41bc87a913ea137c487873f047e10dc1a6834f29b6398c67c8cfb06861fec3ab90bb0f9239ac44c889b136627e4352870b109e407418b85df0f2d09664fd89f70a7614d44ef866104b1062e2968535072a0d341a794db1cc6173c39f823f086e39a47298cf919f60a4429d8353031639ac25084f109fe198473389ff057a27744f6863b13e50af6352857f0aa6119c23682bd13c610ac8c690ba857b0d0c15e89130e1618e44f442bd8c7624fa0c5c34d069e536c73183950a5a14d40c542b7a44e1fea148c34d1c95086e27f821a85170a5c10842598c76399a11fc34f069a08fc7258e53072e396211fc34f069a08fc1cf83a51f3908fe1a7834d1f460e6c7dc42279f7e075c7b44225874e394210dc34f06a64afa105c4510835079604985d0838f1a4c10841bb856e43d20d5c5270a6218b20c5c7570b9d05f6038916480b301641d4808682f3017c018881a82ef15342d34153a5d64c1c0a54151863a17e4271879682930fdc95e40578d3608445c840538a9a06fc40140078bc651743144005807e415a001c005000e36bc02980030ad647444e393752481001e029800323a24904208830f06064b0a002c0070b36015c029800323a215ac1a6878b0f120ec407d924121ce00148808681273e05240a88b4e8293000c2b5805721ce00143c5834d0f1244046f980030ad6015c1d88149084a10a4ab241519be610946e94149800e000c2b580570762439c920955f000a16543c5834d0f12440426984d709421a0402991d101f6166c9cf8cb30f0e32ec0a4819f185e1c246fb414997ba091c6234005800649042b5805721ce03ec003859b00a647441878309000a1a0411b939f02921e1c5b48b4f1632053e3258df28293000c003856b00ae439c0dc8d9c800b000c920856b00ae439c1d88007000a557c02991d723a2134c3c384d70b1a12846f88d9d1bee187c34081b916b62da437c87091b622d9416d8b2c80c306e46ca400780ae000c00383c9078e37ba02bc0030ad6014c030814f138e05440a9823f0006557c2b780571baa353c2c2858b005e37640a48d9882a7054402980030ad6053c4e391d70522018421b955f0ade47440f9834d00ae1e2c3c4815502a6376c6a78549005e070c34080f91a72366445a91011066376412b92890266086469a8d69057648620a9c155000615ac3018151029e) (ReplayFast.packedGroup 6 0x364c2a6829d1bf6108c70f8dbd09b213341b083b91af6129401d8d5f0a3a158c416813d0839129640c90870cd222cc8a592d91b52386c0ab85670c0500ee0018d9300761e243c2816708ca09bc70d876722450ee66fd829d0846387c6de80031b260e4424a8527096a147470d8d5f25b24234232436186c234241dc8d7b27f20a746fd84231c3e408428e8e1b0a4e20b496c82a3082222e46a291db1a510ee64118dfa853b37ec2118e1f1b7a373c28d84a51a120a741dc8e050a5a208c6bd452d8a5a000c6c9803f040d14b62b980031b26155c01f87850ff2450484388b902ce4b642d4826f1c361cfc31943b98006364c2c490af0ede35ec94c805b1c2207ec96b429d894a342428d80031b26373c2ab803f1bf614b470290af1af6016c04392d70ff207ec82c8e1121b20fb46fd8dbd0ede16243c587850ab2173c1dc829d0c6219b46d48e1703e64b1a296c4a51a1237b428d80031b26373c2ab803f1bf6108c70f857301f21a048308da9117223bc8a08495010e016c6bd44a58a36373c2528e0506c237b41e6c0031b2605241e643618006364c1b080ed1c2e43cc694451b9b9e000c6c9851b1c0a0e9c1d18d091bda0d8470b80ed1a5221a42cb8da90cee147e10f83b08a3737ec278d2351b7912962c48dcf1bf636f40018d9306060c3403981d722ca44f46af82a1164e386a211cdbd0afa37ea1e9d0711b510f3e3c4878727dd0f360758d28879706bc0018d93037a06c4684817d1b5108566e78e110006364c18784d9060613346948215083e07fc78843bf86160c0414c43b1837e07e491f40bd802a02f4791438f802a1594951435f80660d7c043434f802244b21a6c34d069e3a4c1fa8e8c869f0fe41fe8fa2869b3f6474b83f71f590af60a68557007e42420f2c6ef25f505063e793c0826b138c2ed4027a69a141a00ac015127d008e81c82fd20d100564a68027126213d4a698507114a216c00a894d077e008a013c931002a25341c784f5297e141c44c88fd077e009c4ed83310aaa193c09a4027929a00541c794bf09ea10e42848027113223f42aa8331087204d619484f50a12229442d8341062a247430e80c320722482013c0150c0e2532011c95d12b200761988f04802b25140f2853b0a5a14fc4a68023094a00543ed86e3003a26dc4dc89ab1376050436086292a3226b200ec78712a200740a0851f139613c418b83b0803b14ec2968629004625544ac89390d82546200ac1e5129a008c2528935129a079401183cd09fe12cc013801d02520ca425281350a6a14b41a78015069a0f4c07480f101de108c1ec851b0222174415e82d91ed23a1c7c0917f1d6107964a681e5136226f426f86cd079507960f2894d079e1b3c4ae43cf89be52fc4f683cf0c891b3e4a69323113223f436741e5926225344a881e512b20c5caa283b112711b3e198893f1ce625420a0c45102811b364db89bd0c7626ba365c4f7201d1ae619b95328d6f030c106467588aa19d2357c88905f51a9e35a87468cf7432c0df81b11e7919d62e3869e8ce3000c6c346678fde1e5a328c00303f600d2302c30f0c0918de1ce83a91c8d1656273845b0216454209ac13512990d460de81b1037e38da09ac13506a2165431b863507950d46328863706a218d4a5f94e28ca30d44327c93f087224e2326c4ef08d918e67ba8f5d07323d9a31bc1350c0f0efc4ae446b9e6a06e47854353866a3c821a8c46b0269086e72786071cad05162a5803f037e48120a0c351069a086a09ac1352806051431b835306a20d340a084ed018a107a1aecf971f1a1d047cc4141a4b22534011878706ba18e492c80230a5a14fc1a686e3202205044f689b10c8b09444c24145828a500a31bd4030c6e008c4a64637a8060d4c29d852d0c5a1e1c09a86370a3d181e1cc8e6e86bb0d7450489910bf627621a9c353280625340118787026a14ec29a8665067a181c31cc6372059181e192853b0a5a13b427786290c0d0d4ea01894d004604d41a9863789fe12ca1eac0c302950d4e29d8535280619941ea83250f0e14b41a983cd0c52221c81c460783ce0c4429a852d004e007400a853f0426083c071823523be064c0b4826c8c0b000c10743cb87963c022f7c32322f111a65f9954c87970cc449841358a7614d409a866083cb13dc4ae4135826a05164a680230f720f343ed4135828a03a40778787026a14ec296834d1d863ec474c905d1ffa079428f83cd0c5107961a78fc9004e007427f87bd0252400c77d8487128d05164a685350a5a0d3c1a6940300460794a018135139225344e2844108d2008c29687870a760d34816851f079a05144e086290fb60f2c7f544698f723f821eac351069a13b4066841887a714d4296834f069a07961ea81e507a5086e27684688047086c01183bf12a224a44928931127e0c4ca9c931e8bc30c4c9ef421b877e14ec29a8027003a0cec38e821b047a1f0409486650aa6254449882531231154e16e924e87630d441a680c509da107c20c85ed086e419210dc5530f92008c1df8351069a25444ac89250bde54bc18d9065123a55142f680c3281a24e2011c321077e18143e485e10f0e14ec29a852d004e007400a802306761c7416d83f3213a0984094821b0ebe0a6c8ef83b11c51181630382db0c09181e303833b0c090af615e89288c0f009c00e823d0252)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf62a784cd09b2105c001830f0606083c33e803d07320e8cab883a7006a194467b803f037e22b40398819103a19a4462818d07fa346c06f80411a6e02543c181cb1b3506363288afd230a072c63187831b3500f633e854f0006058c01a83f5171a07f4688803d038603ac676403d80061e14902803d1002351a0b1c67d0a9e00fc0fd91ee829f000c3c28de51b1637f4340803f0aae06fc1d1814f0ec2058c83088b3210e059c137863282c715cc2bb8017092e36820a7c0151bfa000c3c587890ada38240a7856f0aee150c0ab8da0829f000c6c58557007e1e1483088b31be2416484380ed0eda00140b386c5191104c600a803b00061e2c18784d90f120c0c266876b0262055c2c581cd0a86175c8cf913b0aba1a2c34b820f082e053c0b1818d053a104c6f8429d80060a7415fc4131b0d0a760fd8afb171a06f41fa83fd19ee037c68d418d8826370a0b1c077031a058c87481c5a0e236fa0c6c0150f121e2c0ab85430a8a125c0c68de51bd237ac3528de7000600d40a683450bba15e43ef88c1103223541bc8d1b037a037c67b418d874a01dc0b18165882633f20b1c303099a459406f814a82c307f4688414f802a04c42c581cd00761dac2eb830f0d160c2411d928700e21a5c83887890f16055c2a1855d082637cc0e280031bc2374c6c38cfd1b8600fc0de920a826300ec3c5830f06121e1c0988163029e05820b1c58905121a2c11a866282c316243b5841302c2467c8c091bd061e0c2411b80030606083c0c68df302c637841d28cfc82c7059433881fb02c62f046d0416595f6058c338416188261e143c381d702c237cc0018d871b3a33f40b28df0831b000c6cb8dc719e636046e4816583f600aa098c03b082604c20b1c1b1037a33ba098c03b0ed61e143c381310d161f4a0a7c697133504c601d813102c61dac0b281d70f0e1e141878309046e1f4c00a878b0f121e1c34b85b30b7e2f0c2a189cd1386053c4ca416589ae134c2508003061e0c0c18485d70d161a4411b820f1b3a05940c68215043e2c3c5898377162908560018d8d03f6381a0c6c003031905960018165031b06c46c3416595fe2bec1bb8b0082c704c43b58003061e0c0c1848d831b3237742c081630bae1a2c34882371bb2083c6eb821f03f606c457b41638006360c3c587850f0e06bc0eb8cf5006201740b08dd70aa207ec86888190cd206341c982191bb21a2c9f341618ed61a443e941318ed6134c26b83cf02620afc20984a2807737ec01d84f11c0904c63c487870b0e1cca076c03f20b2421c00286c902cd00ee6fd81311bbe15d40018d930a9a166c6de830f0f120c0c3c2878702ca00ec3ad84971b5203b4684816107320e746e78ded229a0dbc70d8e11041e19f40fd821511a60a946c288250cd2421c45881630b4a1b0c3628ba8842b000c6c98e1103f60c3c181820f1b520c2470b82370d32087c5b941619b7a00ec3ad84971b5205940018d930a9a04c46ef957f0b1a4aa470b40ed9b7a00ec3ad84971b5205940988ddf0aea000c6c98031074255fc293858d1c2e03b447292a481db000c6c9878b0f0a21ac4379087117222b40bb81f30cda19bc3158e10807704c46ef803b1a120e840018d930062387c0b285750a9a166c1a3814d0f0a1e1c0b08da901da44a439f8911053a0a9410a8d851e66384441291d90df21bcc8438525191a17cc456429d8262377c1d080031b2600c42ba854d0f0e0a741b086ff05aa4a9486a90d086c33ccc37c8c2a85ab07cc2cd89110e7e0e840018d93006215d42a68347029a1e1437f86f5254a21ac4379087115222e40b385f302ee09bc708866d20d50a763c28787191a1bec61442158f121e140ffc5610dc505860988ddf002a0e842ba80031b2615342cd878901da44a40bb89110cee19f470b93091c2103b61d080031b26017c01891c88077387c0b28dbd053a00ec0e582bb225e44fa01dc1311bbe36a40358dbd02ca000c6c9854d0f160c3c18181ff0a42385c01d8dcf079a37b40768d29041a085495e81610d120fb440c81ab221900ee03780031b2615342cd914d1c36244496c879d116603f4843803b1abd07fe6d481650262377c2ba859b0006364c1cc839d1b9e37b48a6836f01da24447088d2901ce07fc33e8d45043a20ba14ece1f0262377c0018d93061e0c0c2698309061a135c6bd84ab090e0a746d482d7117e0aac1cc839d1b9e37b41b7820f1c2207ec5c3429d8262377c6de81cb00e22ce404a8399008e373a0b2c003037e364a098c0031b2605940988e05036a0f4a098c1650796357c0d784231c3e36f40018d9306060c243c3830d0b1244ec70d82a104e60a746e78471182e37ec857876f18261bec0988bf6853b48ec6fd41659b7a37ec14e81651c0a16248579177247635ec6af81d7026634220b2c29d1bf6108c70f8dbd0006364c2cd854d0ae60d840b28d5f0076421c45982d51bda0ea4684914d12221a042d242d59b7a37ec14e80031b2615340b28d5f0076421c459881d118a108c70f81211c2e0ee420882d51a510ee62b980031b2615342cd878b0f0a4acc48885a52ada19b48998e1085ab000c6c9854d07da103c70881ff05a905960018d93053a37ec28e85270ac620b470883ed077234a401b81ff02ca0a8c40e8d45100e4a4a1dcc29d105a0d842088ded075203ac68443618006) (ReplayFast.packedGroup 6 0x37f467f867f0aa206f401890d1103a23144198257043243ac1f691852ac637fa02cc03d000e1364266841d01da01646f18dfd1a3e19fc1fc8b9f255a1a6a02cc03d01da133426c841d000e000c02c813f037e01fc6808ce507f202cc57e89810ace180c0ee407f8d020ea403f40b38d0203b426684d9083a000c03f83a91a02341467e83f901661db45d0413f8006362c6768d1107f20ea45c640ed800603b40b08d8a81db07ec0fc8d2080ff4ab402b405986ea000c01a8de519ee346c2a881bf0cfa490c1d88819210e086433488b30092366c0ab807f0b2e3a0c837860305ba159c1a28de90ae640d2024c05d1aed00f600380030f161e243c285630a2e18ac318866d0d0e53340ee803d009200d468d8de70a3e366a024c30f061208dc02c81b9009101660018cef1afa368ca708d128093000c2bb804900b233b46c68d110752087c016813e80b315340fc829d19c9012657d8af70752087c681403d8006362467f8d1f1bfe367c1a881f921e1001e001830f0606083428b8604800b04c4002818d0075001601e803b00061e2c3c28005006a370401f8557037e001c6f385710cee01240a49145028a22cc1f690870c62059c2b08de918ee03b402c8de08293000c01a81bf000e379c33b85711b82155c01f8309061a55c478383a70afa1db467b80730292490c0b38d1b04de010404a81cb216a12549144149800600d42ab87890f0a421c45985a5001207fc6f440498cee000c01a81bf1b8200fc187830303e60834456881d210e20cc4599145074e33dc0be8d9b043e095a003cdc1000600d43c587850f0e1a1c0248cf7074e001c0f9862f193a50f41f682191bd2488c42e90590cd222cc2108148800f0e9c3438003006a00fc3c587850f0e4bbc45683ed1032421c00386290cd222cc10c8561084237a40a4d2d9023f37843b683448093047c001830f09b20c0c26687850291001601e803b00060c3c26c8303099a1e140a78049000a1a1c08f814988324ad208fc0df032100161d18003000a36340df80eb02c500160028003057d00162b883a30d021e2c3c281bf029205140bb83ed1166421c97881f30c621584075854b007e421c0b39059000a136426984cd0f0a135c69280ed0d8a016498e4049807600f40a783a30a961a04001830f09b20c0c266878500921064106862f0d0e047c01981c301f2058c2b8920b212e34648388d1282c7000c6c681491a45047e0b18d02809300ec098803d029e0e8c340878b0f0e047c02481631a061a1ca0c4163800633b40df803f0a961e2c3c28571228a051445983ed20b2421c00292f102ce07cc31885611a0a03b43628cfd00b31db46444049807604c401e814f023e0e8c00184d909a6133426b80330386012402c86871b1a451490588b9215245042cb80870ce2016c1c88d6080b31e14363803a809300ec098811f07461a043c5878704020124a0c907118e2376421480e11a69012600a86810402070c01981570746152c3438163228a22cc45c9059210e4504002816700b2021c085805b20e234d46b48d4f013601247074163a0e2376208fc3a30d02000c18783090f0e07740b18d7d19de06fc59e8b4304021a1c6cc811f1b45058e1d1854b0d02000c187830903722cf43438237161e087c6c68d03007e03e20a7c681000636042a6814f03f2345c0b18d97038a33cc14ec3a9006203e20e2cd97000636042a681c52a8e037c69941c59b2e15dc0018d810a9a06fc3c295711e0e01cc3b6857d1b9a037c69987830cd222c42d287411b9652a483b4163800636040a781f91a2e058c0758cf282c7000c6c08681040207120a7c0031b021534340814f19e60ea401880f9040207146cb414f861e0c0c001814f041a1a040b18dc902fa365c06f8ea91a6505f600a8041061a135c0ab81cb02fa01c489f8105200d058e00a830f0606000c106804109ae1a1c50281630b22072c922817d00e202e487041639b2e000c6c0854d061e0c2410c8235051236fcab8954a829f000c6c081bf0d02053c679829d061e0c245c88afb0d0e072c6e48d97046e087c5b6414f800636041d48031172222b434390871b9222cc2b88176807b04c401d8003061e136418184cd0f0a1e1c1078417007a37046c08dc51b8e1a040a6855103f606fc0b1856d0ec20b545ca8b97171a25fc57d8b930be20fe468b814f03ba33cc24b80311b9a22b42b986f12535053e0e5814e85ab0a746e241639b8a058c14ec4131e0d058e00a8dc5000636040df8dc703f615446e08681099a136420b830f0606083c3c58789171a2e444be8afb07f21a6c2a195411a2e44040a7c0df1b2e551c699403d899a136420b81310076000c0a7854f007a15b414e82d50cfa0d8401a8de90ca200fc0df8163115a55c4843800928290d8600a82d50cfa000c3c5878907ea0e8c6358163137e1a6c6c785430b1a361c6c8876d0e8231b216ac01500060c3c181820f0f161e246c48de303f60fd433f8b8d173e26041cb869b178a150a14ec015099a136420b8003061e0c0c107878b0f1215bc2a1829d1b12378c0fd83f513010a760ab85730aee0b546cd83f5137d00f601d8131029e133426c841700060c3c181820f0ec20a7401e85730aee0b541a283f5171a07ec6c884971af90d166f584971b350b561d195711e0e15f46f5429d807604c40c6c4131bdd)) (q (ReplayFast.packedGroup 6 0x18404d859b0076000c187878906061e14186806d03b6459414c8b2301661d7c3728561041e2bec06f80ec805f03ac0a5400580fe166c0008003005e078ca6e8005143100be0388005005e000403f809b20e20c241868041026206bc02b80eb01e2000c0348dd91b1a348c6f3814500a501a60018069006a43cc68d40698006136426984cd09ae01a48548d1122fe039469640698a9a43cc68c8d0f00d241fa02bc02f023d010608f82cb20e201040d780e5027e015c6db41459166421c9214057800619dc0a288b300ae421c6c1924302f5051600181771afd015e00188b31162421c86982c91a5a490c0758d0a808301c40d4913f08de0104078830f0606000c106859b09b213343c28419253a0df4076867d00ad001e6dc87411b750016003802f007601fc07890710f0a1e1c3eb859b000a011c08f8f8f0d35047e3c587870a45001e017803b000201fc04d90710b36000c18187850f0e0c34a6e81e3179211a4003814f0ebe0a6c3eb811f16122c841218af8823f02cc229882c805f026c01784b880b3139c8a8402f802a016404d803b0ebe1d4c000807f20e2166c001878b0f120c241868145220203dc017811f05a20644237916c805f026c01d800100fe166ca6e875f0322166c001830f06061a1c347820f0ada2f240178afa828b0164000807f20e2166c187830904760394a6e80e91792286202cc00100fe166c001830f0612078c94580150f121e2c0ab81970a86064c01d83af00b21a1c0c8405980fe166c000800303c6026c01d875f0f0e15b4820868f00b104fe2b985711c2904c68be82d103490486591901f166d03e618b934f27b9039e81082992249035e42d93de8167000c6bf8db904e6352a03fc07f0076026c3b484b8813700046d8407f9b66000601d8131031a00ec39d80f9000604c403f808303ba039c000803b0e7e1d843aa876d0166026c0a28df71b3a04842b98df30cee452406b409b81f2000c098807f0106077407380010f0a1e1c5a08149168501fe07c8001026200ec04d812101e20c3c184823701ce000c1818cef03ba340c33b821f16321a54107807f15ed026e07c80e7000200ec04d814f0e7e1d843aa876d0166053409f8d06829b10dcaad80e70006136426984cd09ae361c0a6867d0b4a22cc45890870cd2490caa780df2639053e39d803a829b554cab7409b81f2000401d873b0ec21d543b680b301ce026c67e40e7800606fc0dc8d7c81371cfc04d88b10cd2039caa740f9800200ec07880f902c904fe67a83470ae6000c676854d029a2fcc67e876d140e02dc34786951a0a340c68087410d4a55b42ee901881f300ec000907101e204fc07c8003029e2fcc1d080071ba6360c6ee876d140e02dc0a6854d0ae61a3c34a8ddb1bb2375c3a086a503f655b42ee898d2031053e0a7818502c2000421b803b00060c3c18187850f0e266c39d869505ba0b7c1078163191a30ac61d8c03062e0474422416382c60cc45c1834110a6216447e88750782142c613416397f620f461141618076000407c843709a61e143c384d70826128463f8c7d186e1cf463c414f8f0e00ec00080f1027e03e48388165028a2d0c3c28b41029310dc59d873d165d051609f800307422fcc6c18dd31bba001c3b68a07016e1a546ed8dd70e8207ec583413f800606fc0e18cec823f01c4187830905c903e63aa8496816f1e243c294b08167000c2a685491b1d026ea9f85a90ae6369a02fd4a510a90016ab888d08003001400080471f1e00140008059808e136426680eb083a0db2024cd37073a34d201ecd9f1b320e746cd400989b2134c26684d7043a4a12000c005000e04c401d8003001200bc0248001006a3c946c48d8b19da360c1d48b910a8e070c4018afb0d3622c40ee90d309ca00f4696400180061e1c02c8bc9037e15345cb8afb03ba017c45988b1210e434c4568001006233dc67a907f20fa13e4681405f837e017c6f28dd10cfa15d40bb405f837e1a0402985ab02ee1cfc37b84971bb901666f18dfd19fe37542a881bd073e05e2024c02f000e1e2c3c285630a2e18ac3188687009201646f18cff1a3e37546ff81bd243d016600a80490cda000c3c48787179206fc4be8b9715f62e3c93e81dd0ade065c0bb8b6d1166192c84392431a4501260018058805f001c001878b0f0a00bc2b185170c5619b4343804900b300d46c48ced1b0634446c681c3243d01260fc8d1f19ca080468c402f8006012403f802f1b1637f46eb8681040100be00a807f01da013400181fb0cfe36246c183a90386151c401857500be4a44458907f21c600bc10a84271a8e34b404d803d03ba35f44af90f71c1e358201ec78b0f0e1644118866a80130014098803b000600f4004807f00b236240fd8dfc80ff000c67681fb1a01016601d8131000a00f4004804900060ea402c8d8b0a9a00c407c80b680b301241d481c30d02000c2a381fb20e207746be8b3d2a8e1a6c1448d2c809319446f24009807a0dd4001805900fe00d46f28cf7037e1534018867d115a20648438669116601246cd81570c06159c6f480090b4a15cc08f407f80b2000c003803d016633b40df8681027e0a2434d807f160904fe02c8003000e02cc67681bf20e2339c001830f0612077411a92cb19dd02ce00183a903862bec03fd07103b9016602c803d00061e2c3c38d891bc6) (q (ReplayFast.packedGroup 6 0x63228dd4b32679145e2ac8c9e82ef0b6c0bb45158ab21e6a0bcc30f02f113e627f90ab07720e42278c4ff07221f0a272c2690d65135e3e593c089a7138c26f8b568997079c66b44b5818e4f1a254c4a91d9608747ac44698f0a51f20acc91b02ab05640aa842288530cf41884423864a1ada01bc037218e43421e7c1b1037e3d52184c25f04f10b3614982e284130ce416b415b8d1208e201dc4270075055e16c83ce804b139c36088e880434154a82401b88520bcc3f1401382ae055401280130d6a008416f82dd0eca07740758309129224b400d815b0682215480e8209059a2692184c329099500864a48021002614bc2a086e5004a0ca4171842306560cec496815b0d6a0d0442c887512a6256c18484f7020e0a34224893686130d0442b87f102ae0554242946f0e8d0a362708506804324b4012801305b21ad4010898f1292006c1a08855203a255c104c4e327b900860128013051a0a4c16c86b502ae0554277814b01d607742cd8021062a246a010c01b0682215c3f8874712a5006e1968926802711a4012892d12a6246c4a482090e760c544a0801312ae108c195834110b221d400d95350611006e3e5833d0969004e009815900360084a53832b05e607143f189228413254c92e895709c654dc4ad820905b2249c17289408413254c0ab82e312460cec1de82090dde523a266c4e30a0d11a6496802505ba249c166c02505be056c4a4832d27be214c42a88fd203a246c166815708d2256c26684f722e113360ab815501ca077449d85c91ce6253a234c15702b20cf411b84230cb6255c0a8894e82b70c4c18a8978804b0094a5b809312650096266891b02b624b4a5b801b01ca0564012812703ea0b36121891e82b752dc07280eb0106517c0ad892d02ae0b4c29b852f072a173c2cd831512a60b34121891f0cb608e2166c469059a269c2428107134654dc4d2842b89de10aa166c95b0df6134a0add45f0b36055c0ad86ef09ae0b34195892d12a60c54268c4d10681135e377892d12a60c54269c74511da216c9ef892689a33a743a244cda96e517c0ab81590b9212d4072823504720cf429e44cb8026009432644b5896a25dc4c98251133912d625a897b0496262225ac243048a26d2254c221043e3aba252cf0903723cb224bc3a3240911be78981f91d1111a6198895a8897097c3f1443b866210a680f842591f6216ca8344238f0a0ca481d44218fb2416a20bc609082e1f1426384d120b60c042f5441785fa0c1c82d84cb0bd5104e0b290a086fb1cac1b7423b8672079c11d83250622099c134807f06f9104621d88fe87a7196c3e343cf832642720a2c23b028a08d21e6c723292d0f2e3bf84e710950ee60f7921c8763156c41f43af89e60c321c8c72b0e4a01021c7d07508ed0df60f3837c8703079c834837d846a40e41c7820c86df13fc3df436d89de496492e835129310d861bb8eee84131b0c47441b3806206cc02e88a71c55080e1018209062106de0db8392824314c416d82610a66149c0904351864e51fc658905b0c2201021a3c58d20b6178c024407980f241e21a2c5e30b1e0102186c4df0a0d0c2656b84df10b221d428384f515950b9618b86a305ab408c1e442cb8ed61a5c2eb404d809a4bac1b985670f4d005600a8e0e85930054a5e42bf802a540214ec01526c5095e00a93fe842b00549dc4201802a52820ffc01526f9071600a94aa834b00549cb4191802a1e920c6c015284905f600a935482f700549bc4179802a45ba0bbc01527a1059600a935282c700548424161802a4dba0a7c01511e9053600a8514829300549924145802a4a8a09fc015261504c600a9080824300549a0411f802a4cc2076c015266d039e00a9276816f005493840b3802a49f204dc01524dd01fe00a900680db00548e64069802a12a2030c015221d015e00a91008093005485c4041802a150a014c015005100f627f871b0f7d00ee1ce844b09c900260048ebf084e3f0a004c42508523ada003c2db21390016022838080030014020800100fe001c0728cf1075236ba003c0e9000b015c0208005013601fc2cd80010076000c18787890612076c11a81d1000e01840048d2f0442368c3478891092600f2004c789043a0024347889109260122030c6ef000201fc002806100060c0c3c28787061a2c7c58e8b1b00d2039c14d8b090d8601b2034c00100fe01a4020406d962e138c27b90ad0a0e0baca6040699b560e9c1d18c6119e1001e0e8830f061208d4001859b03b601843c28787061a0b3c00380b71b2a01a458b8b1f163a2c6c58584e324d901a610e80091a661a3c1d18d36800f0c2418782350006166c0ed8061000e2c6c6ca821d1a61015e000807f000a018404d859b0076000c187830306121e143c3830d0ea61d7c167829b03b608d46ca8d31043a2c7c58e8b1716122c2c58684e3063654ea020c00500fe166c000800303b6000403f800500c22cec3c3800100fe00140308b430f0a2d0404d803b00060c0c184830d09c613dc283889b203a010437782cf165649b459f875f05360482020c787000201fc0028061168613dc3c28b4109c6141c44c88fd00820c3c184948d0f5e515458740418f0e000403f800500c2166c001804103be2d0c3c28b41061e0c0c070820d15f603b418e85ed1676014e27184f70ccd0106000807f000a) (ReplayFast.packedGroup 6 0xcbc5ef47a78f4e1dda43cc4eb04ad10ce27a83e1087210ca27cc17d09f121c639782d290df13fc3e492008dcb13fc372486d81f60842435c55f0b9d1b9e5328a9500b22a7a36dc3270db61b9a3d3c3270b6a1d743d687a690cb07ac10944298f0e079c21445578b02155c0d944698f8e11a42c881e70cc9053e0bd814e8147179c05148638d1e0ef2430ca65153e225c54e485f824a048c014484d94aa297c9898a5c908b329c6058059192d18c627a870a86a313bc38f863106a109b6136853310c920fe26491fa906b0c2c99d483384c20b5a418c6250c26010220fc3e7083d20be36e837090571064988841c88ef1b0423b4715a7620a72141c0030505141672d82250a0a3e6a236c4c908c611b2318c7150e9220aa02cc10b00b1086e318821a90571eb42a1481d85ba076240dc4610d6505660078158901f1c145294809aa0e29ca403d25d0a8618743ec480389be1384558480195ea146457747ff9576146455b47fd9536146454f42ad830e0ab23fdc6c90d8229ca3f7c65b06fd08ce10682110ab208ca3f5c16526191fa600c800d02211f9e0998ed48fc3161411c40ff83ce191407f84688fbf007c07f920e8fbb06949c581e908d108260cf82088c0f1b143a345118f9e0c9c30e851119621b5430344178cb6105c92684c7261a1c6438987d3016e4f6a3e9c14d2a1d1f1613380288f7b0ca43e4925d28a6064436a87bc8f7f1f24658835128fe1ef60be87192a1d1ece08581368f5f1b1408592fc8f5b188c30880408f57080c14d47a985ba1b7499f47a58d8a042c13c47a1a656196c19e85c90f9a4d1c3e0871302611e7619c91e88d630b0c35894368f3714ac7674799975a1bec5c3436989ea2b0202ac36900a91e3e27e89068efb1e2484f474186622b821a4c70f112a1d0215ec3490579002e1a4800a8ef70d243f5474f86921f723a6c349111d14961a485248e830d24446473d86921f7a39dc32f14ad191e2ce87448b57187c2d54109869211e422e81090fcd15fe32387af0afe10c239bc65b274e30b239ac32d15051cce9c383bf0d6a04f4a3887908b3f167c8ae92108583079ca3381f50c6a033c208412d8582040409647118c96241a0aac4e300a60554780470b8d464154186412d80f604b2383c4390c96538a382c4410c76538a381c4412a5d1c0637680408def16f435046f58e3a480426786f5025e1c3432b8653016e4f6c02046f584d24ae2379c71f0e2a0102376c46127091bae32984168dcf188c3d346e58e5e0f4a369c10708550f5619283d4884b10941b146d18f9a00f2366c7c9007a49642c783290f9200f40c880e70bc60db235bc3290d9a498435b842a868f1edc1a346cfa17a0f221d6c45307591b3602890211f1e150a363c0ef0d361e6434f46b7a5d6150a1a4c94b0692137c4a146918cae0df2338c62720710d261a4892e878f13d41e34349927a13d41a4434b8cae00f21a4c34b0692141c338889905e20bbc427402189c6008444b467186960d2401382f505ee463a026c32909de01342158051260e0dcc2b185428cdf1d9c3b687a28ccf042c33342a7854e46b2333c6c508f119469f985ce8b27164c151464f8d6a150a326c2ed056111e623c84bd08f507de09b81f70e8506ce15581b28c8b04f4a428110894b05b42df81e285230a44252420584c23fa415082d9040918c63188fb307363f3a318c3a707423e82303c1e7023e4eec36946058c3a1f2c92c4059a03e016447c84bf10ea0c32301cc11183a33043648cd88be71a4c2ec43ad818a0ca4277861b281614dc7e8841d24ce13547dd83ad0955062685081888bd707b405345dd809e512a2d5c0c71fa106261b7812a80c70874031818887031acc26484d5083a4902009c013070113c600984f089f3004c27c44138026104a1a2c01306890e460098390868f004c1a3435180260d421b6c01306d904860098120817b004c05e40158026005215fc013057d095e00982568403004c10041a580260692291c0130a4506460098190831b004c0c6417d802605f20bbc01302ed0596009816482c7004c0b1414d802605320a4c013029104c60098130823f004c08f40ed802603b2073c01301cd02de00980b68167004c059409b8026026a03fc01300fd01b6009806c80d3004c03445a980262332024c0130091010600980408053004c014406780ce460a2d2c33d0676069a0acc111085505562f693ae802724b4009824d02b1004e48b8155002515462e59282806f025c2a880368b2f025c01b41b59f1a3d040da8f148afb05b4999457989d61e9a2bac69f0bc61a8210ac173042915b62e4854f83c201140ed42c7858e0b04188454d84ce48b22a4c71704d20b422a3c7750eae1dea2a1c32929c90ace2ad85590f3d041615d82b302090c0e8eb841a84770ce493a81e7046a067411d83390f121e1c834878b03ce08d402b83030c3241021c0c33903ce08d40ce8785064e0e04a26807e87030c9c3c2833903ce427c1c0454189fe1c6c3e4833d0f8514fe06693750a7b189c1b8853ba37e084229bc61b0a6b114ca92418d85b60632101c003040508961d18224836f01740db44178f96105a297c68519850f4e19e83d287e70b6c1f94179860e05e2002c55f00090c0e18186048a5b184c9a845238f0a4f12290c3252911147e1908a008a3b0cf4a1c418d8672)))) (q (q (ReplayFast.packedGroup 6 0x216c00e8ac882731b3c19786fd048e090ca71864b015e1d3427b8509114a216ca838a69147204e450e474d865e13dc28488a510b6541c1238243113a1fc440a889911fa1ae45208aeb144a29c417d8169150e108c403826105b20c1c1df86b5020e07da37ec6cf015e0cbc37e871f919a2bd237ec6d315960cbc27a8509114a216c12182472a0e291c53b8a2b0273187409c46d384962bba367c6cf09c22a42145c28b08550d6618c86c50216199c3a1874704fa04ec908803f06b20d5c2b9911c8d9f02bc7d28509113223f455086658aaa2a4a1bac113024604dc05e86d28273030c9e740af815e04e4528832f06ea233455d43758496090c55b8605146d04e605784e102720dd452f83170cca296c37e87cd14a60ef427a85a30d9e292a37ec50b113640744264665aa8a148e27a8a5286eb148c52e83750a161f2c30288a5077a28b442d88b31495148e4378a4b0a162294a0f885b0bc229221baca5b09fe142c1288899113a28b440a852305ea0bdc1968a4b23461cbc31a832710ee138452984f507c210c4427837508b212ac27780c3022640940a5452394b6094451683270a16229442d889d0fe2094c50984ff2a0e29240b484ef0186193c211814b060e07ac3ee87c7011255043324139815e04e429146a3862e226c452901d10b60d8c3ca9507079217b435a8a63262a28522f8c13f14e9148e21a832f0a46233c292c8cd1489148e1978247119a13fc514949f062629d40b480c30422108c30c860d060e0e443e386870f85132627a8ac4886b0cbc125837d919a2bb209cc0af02720d6c37587cb06de195c197949f04860c4c517809b24b90dbe37587cb09fe0dbc1be949086b7092c12cc243148104e60578605027213d41258ac482730cbc2708509114a216ca8382471132092c5628a2507c2527c17882ef109e13bc22c8259027210bc538413983d207ac1f540af815e2932069ca9f0bee2a74285889b203a436c3608a94815f02bc27f80d3077a468c39781098c6a31044698509113a205444d901d113221dc27f8a9115262a7c45583e1086a148c5198431019e2a6c1ba87cd0d1e218418f80c301e6020c09c84c881a702bc62088d30a1222743f8889910ee226c27f878714f22a445498a9f11560f84519852315361b4431a86570ca610d406980d102121c6c89a86e7060e4ff4098804102ea406a084ca9f0efe24ac80e887f153a2a5435193770d8249ac17786fd21b6212c2fe85f108ba14943a6877b06b60422368c4ff0da22a7c80e8861153a0c7c0618a9526ee1b0437790db0f8e17b48ea45238efe0f84284889b203a21cc2fb92071eae436c177884b08ce2a52057c0af14990df61be82fd0a451b6e3e4803c8c9f1bbc39587250e861eb432740af815e1b6c1de87cb0c211b6e54886110dd61f2c46984ff09c2142444d8873152613bc92c925d0bda18548bd8893072202a429986d9218a0dbc215871f0146469c46846119536091451940af952213fc30280af234618d4397886f064e234c27085091132226c44e887710fe205427780c30296041c157846991a62a4c5328a9d07c210c409b837502261842157c33b0e5e13fc8d1878704c238a4087810d2a5201842c88125106502be54888d309c2142444c887715262a6c31f8663019e234c2708509113229e4549887707c22a6c31f843106ea0c9c27f84ef01860abc54e871b0f9202bc36d947f04da4974806876708ae3dea157c0c3064e13bc0a5810711a613842848899152621dc1f08a9b0c7e10c41ba8663113a205444d887f108204dc09d81130106030c54d833309fe092410e80f3142e115c2348a6504be0abc3778611895611643d78a9488d3030c19384ef029613fc087810d27164f3c81886110c460c1c030839108d22302469c4f51525234675e821d1e95233e18a949e919b0c5ca4f48cb87922a1a464c31528b522ce18a93de878b11541e246af89ee1aba2dad3fd0dbe01021c1c76d0ed2076a0c1c1a50855012e0c1804f009610aa022c04500860efc9f441b19ea606c479841c3870616d40e143b78c7a0eda38fc7e920dd11b6236866483871c7c2cc41b38b0206ca0dec1c3037a3cd2066d375019a22ca0d3c1a71e72162c34c47e78fce3bb244bc61f28ad198e27a88fe894f178c2c286850cc512862b082a088db07ac9c6426d894e1284897846c82d72a945548aad14f639ca008c01102d609b213dc89714ea2b5408586c504f5225e44b90db0d8229aa12cc78704b1231e2ac944690cb468443244c9895613240a581070275231627f91a29187084c34d81eb2ac12196432866489cb1184272408d8332049404688c1870a02022a6c1230a99139639484e490d7078443581d8917f2b4c44b8ad482db05b40ee48bd8a4e458a45dd3bd094119de45c8fe30cee3f9a45cc6730cfa3f9212dc25b042122de0b49387206122d65158a130d722892459c20d138e22b61098565041922a60ce812522d1029e014807f014d229e27184e117b1128e2558753094522862df947691271bac1c880410cae0dba200c3e109c2100481f83fe9123111c35c488f8d2a4994098488d89fe49321b5c36b29d51a4627f86110c4605ec1c890aa8c171bac348809a8acf015c07a451b83d6182a1b5c36b0ace146a3d3c83f0f4d22261c8836e910f0cc41968a8c90fb20c49b0487b8662) (ReplayFast.packedGroup 6 0x236200ec6e503ea291400e88c083eb0ce419281e7018640e4456877d0262047c9da40a58026229442d889d102a226c80e88731072226427080af08ba1e142778683062a095c562834128b613d41f0824d05ea0bdc577884f144a13fc462845909b6197405183eb014a07d212bc31509c21b9412b834105e609dca2d8a77159645ec05481f928d610aa13bc31506820bcc2f685430d6a1a9c27b827684af23fc12b46a7862a009ca2d82f304ef29dc0fd82768d0723fc52086e504ae291c2bfd463145d1176270827b114e1b9446084f706621ba41a4c135148909ee19c832503ce030c211903902ba000c10185ed205209741b1827b15e1004e44d901d10e602bc009834908ba2a7c47f8a33152a2a4c2fd844709c23d5c1ab824f151e242c50b445da35a481c519831b02ee29921a4c0af0026226c439889911fa034c47f8a33152617ec8bd824f015202ac0568a1708560d240ab86ef0e5e40f45504349820e2a74495889d102a226c43f8a65026e04ec02d8a9506921ebc043845d08c31d3c3fb40d3888e034a0e1d1ad1465004e44d901d10fe138454d801306ea039c32c819f03861d345474375953e46b451981770dcd004e54d889d102a226c80e84e1002628cc8d68a9f04ae29942bf8a9284af0ca4277833904c208148c3837504ae02dc23087290fb90dd619c86590e6208e441980db06e915fe54d86e515420f847d28439113223f443b857f113640742708013146646b454f8a9d113a1fc440a887f10e620e42fa917b015210ac08381370276016c1ac8a948bff036406d80288beb226c80e91ad153e24ac44e87f110fe20e42f685ff0bea150c35a87430e8e1bc439e88b1152a042c1a4866724224182009c33903ce15ec009842304060984430467d8bda19f435385428c5b18b406c80db040118b611c9273032a0802140c33d0f0a18d432e865f0d06095c2cd862d02e24d140ee822b050103fe19e869101fd242e16e81930126513a484c4ef24b206ac30548ff86521e1419c80c3205223d607f842a8f8b036406d87c4840b1e14194833904c20c440f6918709de067c0ce82570136060c0d28615040923c6098857a91db067411c48eb83ce4c8414184228deb030c37a48e985b647f2472ca9b11a64ca2471cfa50b462a4a348c33d27460cf40f3869123ea406c05f814f82ea053a470c7cb1119153654f88ab1465004e3c2833903ce0c9c37a8013017e02e406d802920f6153241ac835159523765628a41078e2bb246cca7115da016456848d189c22bb454588d115e1235e31a866291ab298c17d8a7291a3111c35743e587ca0bea467cab708822aba466ca430d5e28c2460caf5235a291a284c509117313d427b8aca914f2bb48d68a4091272bd453b946115dd21ee30c9360906b29fc3578ac6824f01ec093480f8b224e6a400d4d514591f7604d93848f5b13d42d14707862a0c5c5d140cd864a0332053c061014d004600680108cff138438345a389c2168a331c4390cc50a5633f88b885070a54141474b863e20d2381c4f50e0517ce2ac85f28deb0c9c82f4511a632144220bc7c9082d0d2e3e6834a8a971f2c37a43b18e960ec20abc33902ad048619c8120892f152c24b436d81ce0db23bdc803157a13dc0138315062628dc1458a668bfb0cbc5284443865e297221ec32f066229821b7c0e10305055609a8c92815f0dbc557836f015e055421e8aa286df02bc221815508722a920aac155155e17f40aa836f09ea294464c8abb0c930cbc2ed436f82aa2abc0aa80af086e0dbc25686490ad3110455b436f89ea02bc22081550bfa10dc5288ab7065e0dbc1218569146d0dbe3028a37062a200c01341558ef617f4057836f095a13842238439086e294c5648ac5065e171c3d6815515951eb638d87cd0ee20ef435a80f914fd1dee05785fd06de10e45298ac9158e0cbca538abe86df0dbc25680af088e10e421b864915890dbe2fe80af08720dbc43d84370da615a4565877b062a28e23bdc4f70dfb138401346e9862a009a2b4c61d0186201c145842b042246fc2b485cb0d361244374436f815e10e452980af087217f427786d306de181437587cb0cae0ef492e92590c16158434282e30096503c123824315fd1b4e22384391589055618b81548d9f0c4c01346498b8e039c02692628c170c8c04d87a28bfb02bc54984391521089e305925c827304e461f8439188d04e62208447187902be05781390bfa089c32446bd8bee0d8a324c8a714c2545c52f46438626241a145c0c3100e187414542278bfa04e40578a5114c2138419884f72a3a142444e88a5102a1fc442d95071492089c9ec880f14b5089e1918a6106622974a4f86fb062a292c51682610186201c21586b5020e0a4c14b822703ed17f609c8a4c86930d5c333413990061b3c1978139015e1b4c37e94e30d72192c32186490486091c27b8509114a216ca83889b203a1dec53484f70a12229442d889b203a547439f847d069204fc51c4349943628a450f891506c64f741e486bd0bfa0d223bdcaed14e2290445a836327ba05a416f93a48da71b3c09c80af065e1b4c27b94e30d72142432588a510b6090ca838ac527b2146451746d38f1a1b4c33682431002291a332c89911fa19923a6ca9506ae4f64532810b27ae1ad423d413990061b3c37e94e30c9604e427b8509114a)) (q (ReplayFast.packedGroup 6 0xa6c0f6828281ff02bc01c80ff0a821fbc032837e81ff02bc061803908ce002c0aa80ff11fe081c189800b157a002c23380af03ce299c8188aaf156e1c1412994ee840f14943c6834110a623f455e8a7d0ffe47fc55740ff82aa079c0618325042617b43eb80ff03ce030c192821306a2178c298811500060ce439194670622411414281bb0ee61dd425692c082ab079c0618325042617b40fa851101ff149428440b5877a1b943ed4087862a0c4c5bb403988ce002c0578155010e0bec01c80b501fb0c5451b40b58a4a0d7201cc3290f0a079c0618115085603fc061842b03e613bc3ec8807059a14849838e8b1eca3e1c0d78039104212e405a80fd072a024c4028eed1c8a1fe410342fb810e002c0aa80af0dea0bec4708abc85f7002c2338ab9146e0bec53e40878016119c0aa80af09b62af4268808708d210ca268c4ff0a4a0f4c32d86ef0e4a1cac478870709a22ae2292c32d14f91346a4f84d1086e166c34d85ed0a1349ec55d44db89ee0cc4161c13515750556233800b015e055447f82c3098328dc234c251156d0d76467949e858702bc00586e5157a02bc372815508ce002c198877a82ab119c00584690fb60ef455e84f706620b0c383835d0ad205521aec00b08ce1f6c1de950b15790b0e3ed80af0672002c0f383250186045405683510426000c9d985e320521ab48229467058606eca00835d108911a6233800b015e07d43728707157a32641dd446780162a42219cb9917462e1427a8401865a04d217dc31505f6405ca2d416f82de078a178c09301e5033e06d88ec819302f40c140878fb648f4032c65d06a1007632c942680270ce4881400b815e004c0058065003a033c27f83d3111a1c9439587cb11e2142c21c8a7f1592527451c401d89c20072032c00b00261384057889b114a407442d8065010e03241bf85410da619741a882f102121af427a8ac886a30c940619039015a18a2064c6d3114a216c44e881511364074439889911fa0322178ca8711662902140ca7102d7094451740d595da29d412981691451032627080d527be032418a8a41148e510c51c40c9910e541c14093fd09c20c940619039022a17b41b180c909de0d44215810702d21b742f7828f02d6094c50e8705145505ae2708ac515a23d5c09b8357022605ac25687a6850329dc538944314d103565438a8d0e0a29fa064caf51592510c576408780ca229442d889d0fe2227c3f9889b203a21cc44c88fd0016004c27080af0da6021c27f80c909de035412b840127be0bc417783151476290c5208a3904a619f427a83e122f63d5c508884f01520d5c233842b146a1d0c04986ef050242aa200c5e1079b4f7c1bec315145d095e54381c384a228c206ac329067a1e1c061869111e9032619e84ff0fb648f43e1872500d20354056c32503ce030c45640878da61f6444380ad2a0e021a056c4e10192496492e85ed106a45ec054842b052e04540568aef02330944523411583ce108a064c88709c20df438f86bd11a101960058013015e0194452885b0fde221ca8380c9087229fc53483c927b22b22064c7ef1172229442d88872a0e19b4064810904ae4f6418a945b14ed042608483c929864f7a084ca3111562a2a064c7ef1172226c80e8873113223f4270832503ce14640619039115a17b41b18af514ea2b243da93fd0192100431a8ad506e60d5c55584ad111e19d2032c8a510b6019427f83d3111a1c9439587cb11e2035606983c9159210e4069832d27be0c5429240d394622a2c1e38a7e80cb1384032843914fe2b1c9368aca80cb22e4452885b110e138403280ad0dd2291a056c8c91199021e46a8a7680cb221c44d901d064a030c37a90390e3e17b41b18af10d5e2a2a005c06511ca019400580af0fde238a032c00b002629e4057889911fa019454d8447010e494c1bf871b0a820422043ca9b154247fc5494065913620e453c866d00ca2a7c3fe93d927ae28cc54a8a650d6a1302032c7ef15423e943c0889b203a13848d68a33064a030c81c85ed0f2e436c1778a95152610e444d8873113213841f085df0801002e0578013001613844698506801729e454e889911fa0bec550889d0fe2226c0328a9b1136034c2238a9d113223f417d8aa1113a1fc440a887f10e621dc49584e104322a4c1f081c3146617ec12783ff22f602a405580ad0856041c09b813b023204543a7800b0fee203404380d5073610ca0e1c4ff0f0e2a7406186910c9e10ac85581070c6a11a2032d01d09c2223432d87cb0da2070c54f4013815e004c03280cf851a13d456284470a15019627086e5003b142421c8acb09ee0c3455f401389c202bc44c889b114a21dc80e885b0026007435e825300ca1c8c06788ff10de09445088a4702ae15fa067c72314520b741e6924b019e235c56440658026229442d801d1136407427086bd113a1fc440a88731072226443b80af09b623fc1288253088e13845218a11147213d41f087050cfa100c1ff8a4701521cbc462842b02ae18d40838a2f0cc610c409d83132a0e01941cd92d705e609d226dc27b014b0944522401d8026229442d889b203a02bc052801d11fe21bc12b831508b2516c577445d82ae504a22cc0e70f9e19642d7819f04ef08e4074869e84af290452393d90afd007600e81f3062a229c372945b1181007600e8a4102ee) (q (ReplayFast.packedGroup 6 0x2a5c19280c301a213842798507113621fc53280d527961ad40aa40d581aa045e27084f30a0e226c80e8a9b28c22a7a06ac71d09c213cc283889d102a226443b93a70f9a18d4097814b020e04dc54f8a930efe0f8421c8431090e120470e884e81a3030c27084f30a0e22743f88815113621cc44c887701aa18142158107026e04ec54d8a9d149a24ac08d81171526111c27983e10c7e0924208843101a2121c1bb87430d6a150c2f6917b005a118491c40d589e6141c44d901d10c102ae3629380807300e405584e1001603541428ae109e6141c452885b06bb291c4598a8c850b1384142835d03ce030c57084f323ea40c428385ed113640741b18a2b15ea094c37a8aee86bb030c57084f30a0e229442d8a61151a119c1e493cf04962bd430e8aee850b221c270828509e6009c1898a76850b306ca7b828481ab00e405584e100160d741df850301aa13cc2838899110a291c130824d14560b640ab93270dde044c8158ad681ab2ec4a7b854110b221d406a4541862a1d041a0450386ba11fa1dfc00b015600e41ae84e1077e13cc283889b114a20e480e885b08fe291c53b88c12a0e0bcc1288aef08b22bcc3d28ad688ff291c1218a60877f0d745d8874129ee0c5437e435d89c20d742798507113620e480e847f077d130613082d902d20a64a0d8e0a88ff0664233817711fe09ea233ca61048e28aa1dfc35d09c213cc283889b203a0efc0fa88ff11250efe1ae84e109e6141c452885b14ee0df621e950686bb53dc3a08285183606645af824704a62fac0fa8cd28333030c16c816920620efc0f481a5011206647fd4285aa0e216443a85a3196d03561868cbe807302ac27080d52646226c80e83b30e121be401c837d050a0d7412891ad150e2a2c9ec8a8886bb13841d9870914610a1605584e12646229442d88c906fa0984055803901aa0c842709323114a216c1d986f90dde0cc4142835d08ce13bc516833902ae461c260890886bb0d742709323114a216c198846786820c5c522428589c24c8c44c88fd0d962904142835da7b2290a142c33109ee0d2206ac03906fa02ac27b800b01aa0a1428188c914790a16270846709c223245c383c9175e4f643cc83b281ab0df4055800b050a0df4055800b04c20c8406a847f0672461c27083b306ba1bbc277890902ae13063ec86dd05b6504a142c4c106420cc42708f010c6a0d743c2828516de144618a83ba86bb1384991889b203a0ecc377835d02ae14448d6824d16b9144619884f70bb62eba1aec35d16dd13061218a3c88ff2dbc1288be481ab13841218891175500e61be80ab0662138400580d508fe13041d993231e021be4384889911fa00e454382530d96142618f80c3149628540b488da80734c6430e857b0071130614580c30982226447e8adb04a61b2c52b81e720622882281c85910ea134699485a3196511fe06a878506fa02ac270800b08fe0ecc99186f9113223f4268902909c2136c28184470d9622d43d48a5c8a072bac3d48a2489b7091c1298a5a89a313841d986f906623c043c29319205200e223fc28b11fe130423f889889831384991447f94ae23f43658ada85174c6414540d58156002c23f80d509ee138426083b326461c24452885b08662a2a260c4e108ce13dc56f8433862e551446540d586fa0984055847f063e138400584c107661be4061843315e20b6c9d8825b04de0352260c4e1086613846688705196911fe1be80ab001611fc26084e107661c2419884f70bb62a2a260c4e108fe0cc41d986f909ee07d42ed8af1027e297c33f824716a111fe27b847f10b221d42d1830d195511fe1988341062e2b7a234ccd5027e2d72233c85910ea4c8a22fc13515bd0e563828b7886fb02ac005845f072a119c1be828109c20ecc3848a7114c6111c35c88ff14910df627083b30df229cc28c837d0775119e1ca8a6c88bf02ac2709323114a216ca318a7509c210ce1989514872b13841bac31307750aa638482a886df28b44558a5e815702ac55042cda7ee2262055c0ab001613dc2708a9b088e2a5c2818899113623f443b82cd15250d768d68be8859b1e041f0863b207a39cc218847f05ea212a055c4e1001602ac1668c59152e141c44c889b11fa407455083c114f211641ba42cd80160b3217dcc4b235a2e22166cc5909c22a84283866514990af65328155a7022a5207fc08b01e502ae270800b01fe31642838a9702aa2a8427085071136407444c88fd07822a745198a79114646b431a8a9f0f0a0ca40558285802608140f682738472036c1b740ab89c2141c44d901d146646b454f889911fa228c70682f50df222743f8881510e619b453287450e8615c435a86bb0bea49742a186950c2a012c549878109c20f8421c917b0c823d5c42780350156117c13982bd023604da0aac89911fa07d4a7c40ff89c2002c62c8507113223f45508a97149a4fb454e40af8ef20b4416785c90b5e4e6a01cca5d0c962b1a005c03908ce002c05780ff02aa15043838207050a149464c8026850b15040908abb1562006c533420789ea2aba0aac00b08ce03fc260800b08ce055407f8039040e4f640438abd09ee2ac4141c4df004d081e005846702aa2aec55e84e3001603fc23387072a2505561988abc82431c8c19c832105b6048413093fd11d222a48c3804102460634a0b943b0052) (ReplayFast.packedGroup 6 0xd4408a90390cba404c2f6804f01b603641b1821514ea1784545411794b61af452f40ab89c213cc283889b203a21fc19782472a0e02ac219824b15d902ae05586bd14e2066451240d581860c94270836909a2226c80e815501aa40e42f6836315bd013e3c3833b0e3a08ec06d804e81ab2f9435e8be881530044068803900161384054885910ea54141b48506815304e43e6860509c202a452b84f30a0e226444d8877203a294c52f83e108720f241b18a4b0bda1c341e286350b72293a054c60509c20cbc1239507015213cc28380d50d4617c451440d589e6141c44d887f2a0e181478280ab9452045c53a40a9865e541c12386050e7e3c142348c188023004419484ef01a200e4270800b030213cc2838899113a229442087f110b60354101817b015228c412b82430f96292c3d183e3261902a606884e1001600e4008818109e6141c452885b113621cc44c80d5040622743f8881510fe20e419d827b0da60d6c14c80a9062a09440138ac505ea0bdc1f0884f08b62b42054ca3914820f84129867d08060ffc50880a9032610ac083813b026e044c1568a2f0626541c05582f305ea0bdc13a8285109d0ab616c93fa8533296c1288a2c84f70cec19484ef0dd61f2c0ff905b0c2a104c32b8689016e0134259877d1f623f848b083f71d31080e19484ef14860c5412193df14ba2a240ff825115d50356005803901a200440c084e109e6141c44c88a510b6226c41c884106521814101827b01aa05ec5438a4b04a6079c214842304ba030c284815d0856298c083831304e90356068803911fe0cec270860509e6141c44c86d304f6229442d889d0fe2205444d887f10e620e426d8a5b1426294c33e80d507c23d5c8bd8a4901860c4ca8380ab08560bcc17a82f7020e213c09d813704ea0a16241864723c909ee27985071132229442d8841065e091c12580272a0e28941768a7105620664543420389c2141c452885b113221dc5638aeb04a6289c1258a5d03ce0b04544832d085e20220c0c32909de13841b48181147a0c5412880270e761cd456d81ff8dd61f2c3f5861520b506061b483290c0a030c268842b114a216c0c088ff08521cd49c58197aa0e29b20c0ca5702ab092c56d401181a2002c008831509c205542798507113640748d68ac907c2009c17a82f71096116c56a415595820f1c56f4011802203440058a3d09e6290c1a48a4505d61c2c51d40118022034427084f30a0e226c80e88390072002c0aa87db0da610d4426827b06a2197439c950e82ab13cc283889b203a0c943c38155109a079c214865b067a3cac22690450d62013e85584c703ce0c94061811501b2052c027907b0051055627985071132229442d889b10fe210419782472a0e0554013813505da28a453a811705622a2a08bc325022d05560aa8af08023034401c800b06d20c943c380110fb607fc10181e706a210a432e84150d62543a008c369064a1e1c0ff820303ce0cf408a80ad03ea01fc214865b1e5608dc226801103021ab4358819701b200a413588f084072fa439d813483ff0cbc1b4845e81ab0c9c06a417b865a19349ef40d584c24ecc06a41738cae01020aac4f30c9104e63e6865b0f424e9c9db411789822b52068c4e10072055409c941f022e13cc283889d102a226c4398899110a13bc068817302f62a6c2238a330bf629e454e811d27121bfc08384890856130c91b417b89c200e409c8155283e13bc08b817309e6141c44c888501a209845198a9b152a116c1278a1705b21844526815721fa4c9a0b9c4f30a0e226444286eb0f96182c2938657082605ca09cc4e10072045c2798507113621fc09c817b0f92497435a82bc82f713842798507113621fc54e8a6501562a5209cc17b022e034427981390a9905ee08b803909c205543e5832909de1e8c35a84f30a0e226c43f82bc82ab045c06884e109e6141c44d901d05f610e42a6411780162a5a068c0d1022e002c061803909c204ac0aa8a9709e6141c44c889b108240740ff941f153e080c0f3833d015a0d44818817b0a624da2101c4e114f204745268a9b0bee481c3c882ed0d6a080c50b82df116d080e19982ac83ff13842798507113222140b9ca79152a047497d86ff153905562708605152e2a7c2798a79152a141c08e845b1132226c44292fb0dfe2a743e68d7902a901fe3c3833d2746079c18f844d1e56036403f92a103fd045e068803900162a5c06184e109e6141c44e881514ca05cc08b842b020e05d69c48a7882e729943028a9f0b2a2a5208dc36909a1034601c878701a240a406884e100162a5c2798507113600e40cc811b0c0a293454d8249142d046e0618a95033200e419d8787063e098418881e9153e046c0b9817505b60fcc1d582992736068c0d2417588b613cc00584b30fb637e474c83cb07c20fbc2398c4882e70664061833b0f0e0c7c130831103d24ecc0ba816502e6486c84e939b034616440d293930f8d05ce16d828f0fb64ea208dc4e1153e030c54a845b203a13cc01c800b023608442f6879705de05561e583e11525046e19d831f04c24ecc061887b02ca06643c3831103d205cc10192410236486c84e939b0346164429982c9274e1b8a08dc33b05b60a3c259814b069a131c097868f0f8d0356130833b05b2382c04d872d03364272068c0d111fe1b9a068c0390016))))) (q (q (q (ReplayFast.packedGroup 6 0x2a64159814b0092039c2d787cf0cb21a7c33a93d70652144c27791c702a6013c07880e9003a060417083f1049a2cea0a5ca6f00920acc07385af238e18249eb804b065213bc0278785030a0cfc0f8814b01d61b1c07385af0f9e0624aa082e083e308bc3ef831103e204420c4c22703c609dc0ed4185a7ae1ad407385af238e18242b087cf029a0d2c32b8189287e1f0419586750d3e12c421681070fd241e42cc81850612311462b836118710c26542825f106e0c22024ca3f0092089e1998a98835b04ac776404994de0acc0278329035a0124572831915d22a1454c832d27be1bec42988fd27a9012617187cb0092089c072801c835b06b45374277a35203c434f41ad8566012c02782e3035a497492c9269281e172c34284b91e1e3e040fc8e87027a03847688eb1021608845f041ad95ca0acc3e5831915d22a64027827710a62a140d68a58809f2a6451f804f06670934511404f95320ccc159804f2936116419c8193068e0db451f835914dd0db619485370892502c028909b080a49a488d82670b520b5a1acc66d15ca0c54a31885510ae2ad4567883910fe20543f8810b090a0d6402d8136868f0acc0278ae886672a6452c8243147d034615980d115d10bee473841a81a31f2c06842f78406010217ac72303260b74a4b80e503b10b06275815705b20b04162890485672a641598ae285df114417842cd85b60b32176c15f14450bae191951108410b16191833d0dc20b12166c6dd04c203b422e42c58db20b0c0be909d0772067c04d42c389d60d1c1dc81648583183c31081648567094451f42b1867a13fc15882b30f8d0af6188822b05ad0ace32f865d10f2026c31086ed09f10ac619484ef0e4a1cac1a384f907720aa63108878851b29640098a6e8517464416b404b865213bc8f0804a850b0c140a2c30b04ca0512140d3d3208d089e3e5930d0092161ca1a40498dd64c3492684c70091083e3e58226829f0c9c0f3820f20720cf43c393a3029d09f619d909d2436203c3e3427b84a6092c58b4277a71e0d0212bc45b08ed085632d930d0e324da2103c7cd240107c600781f084070ce40c982dd01da51a20ffc5bb0c321a820cbc1970715013e3e5804e837f40bc13e41ab85d2004c173419780f206062c790710471058600680dc82b3096c18584a0823b0c9421440fd858a0582068d2590c2a181427786eb06521e1c19d819703fe034206bc5bb00810136043815903020134008800b156613cca0f811d14fa2a440d580c315721bfc07e84bd091228dc445831501ad03f619680fd004d06ae2158107026e2ae455888110dfe22148154181809a00440058ab309e62a4429282c282b3056402680870022002c095832909de06043e48ab3023a3bec3378eec83030044026800b1566299c54885252a0e29f455c885304be2104158411d823a29f20bdc4e306c5013602680870f0e00440bd84ef032e2a4455b82510301065e3e586eb0c160556293815482f7013404387870022002c0bd8ab315222aec64c8ab72a0a226c80e81510303092c51b902914a105ee02680870022002c054820715222ae455d83170e162ac2026c01102b201345338a91156e05ec42c8875119e142a0bdd5070bfa094447f8a36809b13bc19480870022002c33687cb0dd618142a581ff24b249742b081650826012c3449193009a12cc7fb8fb120063f847988573037e00fc24b4159801600445598abb14ce165455841558cae104a054c7cd0151021e04380111579021e043801100160554559410989ee0cd43848109097a42b2043c08700222a441988159156e200c1d98f010dde18f4528825302ae286a0acc011156e004453384f700220c4c483863b155d055600884f702aa12f40848a7c82ab54141668a7c823719cc78040879006021a084c3c1023a0aa2043c011157a046c0088109010e4f640aa83b30df22ae20aac11b010e0424008800b07760c541458b9a810f0424008800b02aa146404383ba82ab0554a8283b3114a1be442d9463181505561ba8c068237004455e8109066213dc00885db157504260088a9081ab1c341d5880f07e5034e0d2814a81a3104c32b840d016e1df48b0815903e102be2c382768157047453c40a984c20cec38e939505b64c3425880ae809f1bac32d924d0fd6131c30a82b30d3100e636493808023002c01c80d10022013c05480ab001600e40688011009e02a427080d32a0a226c43f901d01aa13bc194941f0f92416c92e81ab0d6a0db42f1870d02120cb4531938115010426a83828081ab035405288dc81ab13843c686bd11b9034e0548adb04a228f2054c4e10152216443a87ad2a0a2b02054c4e1015213cca82889b203a034c08d8ac901aa10e432d93a70211046e3e680e7283e152c38c86570f820caca8383cd14c5035652282431001034e3e6878d062e0f248d680d314721c7421c930d21be0dba054c0a901aa105c32d8baf274e0c549ef8c3281ab1ceca8380d5283e2df41218bbc81ab2ebc1218be881530da41e480a90e6e196c21c93a711562e1a054c3170e760d02027c3250022034401c84e1001602a405580c3009e10ac277941f0f92041c3df87a30d6a03542798507113621fc92d811795a2092c52a40d581561cec0cb40ab90b221d408d84f30519013e061832509c2035427985071136407405581170852) (ReplayFast.packedGroup 6 0x21fc1078a950c3e138c22d9375020e114c9f191f2841f28cc27195051136407418e87970bda01342798a950e162a7412484ed08b611f403087cd025602ac6bc8efb079612c4062827682eb0134139847d041d02be005802f067e02bc0ba831f055e541444d88a510fe216c123824b15a22bb451283c909822a1a0bac04d08fa4dd462981072a0a2a7c54a80531136227443f881504ae2a740ba83f329ea0eaa057c33f015e0132029ca9b152a014c550433f86b600ba008c3ed00210c0e34e869f0b5e02ca12cca1f0c622872005c00b0099083e191940b09d6186c2298449018a12cc086841d24ce0fa41f3808b030621e41c385b107b502de18382fd10a1002e005802f016e096454b40b7801600bc05b820f005d0a369fe87cd0e360d2c01e86530b6a01042dd8770841f0cfc1078273055e0a3445c8507113223f4181433f818a0c8422484530c3e214443d82ed042207ac9ab84ad0b8e0a5c37987768607090c23f855514710a3622993fd0f9a0d2c01e80b30483194c02085bb0d41083e54a88d31526114c9fe830d113223f42aa8aa10f9a0d2c18180b31466501c1208a16816f02dc54b8add041e2b3212cc2470486288413a8a3c841f137c56083690a0e226444d88fd203a15549898ae115be0c8c26b40b78642083c05b8453018a112412c861f10a221ec3a5830303d61f54146866b0b0a1a8212cc2590486290a12cc2af065e096413d430389fe1e1c1908449018a114c28d861f10a212d48f9887b0e960e44183829707020a7432b87c684f72b5413d8abe84b30cbc12c850709ea529c56442599136407498982431489083e05b820f153d0926550833704923c02107ca9d152a1b0419084e308a611244698107061a1c2c44d831d10fe28cc23d861f06aa47ca068c31d11a61c2a05bc3232816083c275861b08a614dc06880c5089240847e8841d050e13541f483e70606060c43c833f070a1cc405b84aa8493192c549400b80162b6c005836f005d014e26f83b68017002c017824900a62a6c197825915da09ec5624259905e0962029c02f0496014a157c4e309be2b520c3d4c70eed014e01782490642002c54a8449018a137c08383b71542507c54f861111a60db4157830d1136227480e8815030e0b7c029418794f2285c2628187151e12b422892311e910926017824915b60dbe1258a9684930dbc124824b065e2bac56894a715d909261ad800b01861f6c54e8a9b18a6092450b9031279e066418381eb0c4a29e4278926d15410dd618684cd19910dbe190800b089203141ad8627279e14f21adc35b0c210db654d844115250d8632985b485070c54141411b89fe081a017c02f1491014e0b48733206100be0178053009a293408d8a61087a13dc5268273026a297a08dc04d04e6297c0308375149502a61868a5480c31f341de80a880a70134017806106c20db45268a5b14be298418b843d0236014a1b0c82f06c10186026802f0642112408683fb0196293452d8a5f06ea292c1f98e29075601ec030836f14590dd6196852302690dbe3818a5286db138c26f8be2805f0134526802f064211240838a5f14ba295442684e3062e068e36088f70e1622048b3402f86da034419184d72816186c2758453018a1124933841d021a0a1c149925507d20f9c1818183011621e419f802f0b62068c0e08a1286db0db43ed8a4d14be297452a9537062e0b94530870b294e292c1de84f30e750db60268361015f031c31380ae86c30a64526435983b6153ca494347889e1bda184c30918850cce22d93e286131104627430389b24dc2176c0c70c3e533c25a42eb89d6189c17542b390fa0102146c0c708a6187c20d84b52a6246d43ea85af0ea21d741c08040804b1bfc01242818df242b213dc4f5026909de1ef937e84eb187c9f042738f9e13ac2f7425f89e61002117c4530c3e501a113c453018e187c18184b48203064c19c82dd0e3a450ca4b924f249651ec0be80d901b604042e1854f005108163e6865b0d3d07c60bc8236837f4684293904883133f44103418580ea42649794181a9fe39620b0d373248d054e51f82ed14dd003e0078160811702440458028829b180c7cb40d18a7e13ac1ea84b502d2189c22991f3064e21440f480c720720dc43f4902101ba0bba057d3cf0a7d007600e80af03ce034406186f520622a64511825315c502be0a980af003a0534068415d860e07ac278415382a602bc00e84ef0a1e039a0a9c0af003a030c21581530fb2201c30e853a82a702bc3e580e6815f007406880c3279e1874057414da632039e54c827b17da091c5b040d19532034400e88ff150a29bc00e80c303ce108c0ae842b020e0c4c12f827510725112068c0af003a146454c80af003a1874061842b0c0a201c5378211020e526c35a815d01930c4c0df8340815f2a64571824b14b1007651f82b3015e4f6400e40af815e2a6205bc12502460322057c0d1048602bc9b6831506822b9442988fd01cd02be00e82b314b2053492e92590dc21b6405b811f15d24c3428e80ae829b0acc3e58ae881a3090c06882b3003a0c54191826f0f0a0a345618a5903da13f410289070c6a09ca017c4ef06460b640cd85b303b6078492a802e829713ac3e7861b0f3e1b549e082fd28a61bac0a694050081039e54286fb0501013e06c927280934bac079401d947e)) (q (ReplayFast.packedGroup 6 0xf4c446865b26961a6c2de81bc80e34ff438d837f274205f2034c1c906ed00de26f83af08b6451a016c33911d5004e3c3833d274600b2003c00700261e1c137800b067a4e8c026802d823a0c7c0f380c7017609dc10988ad00e200a2009c04d000e0c7c137800b03ce2144003804d04de002c18f81e7018e084c30988ad206202ec016882f0fae13b49ba80cd0a42004c0d285470962036c9fe86f305661dcc0d087e0805b0134003831f04de002c0f3885104de002c003804d05d61f4418f81e7018e083400190310356004c0a24007800e0132009c0bb041e03140d280db01fd001e009826f001602042718069005a00dc003833d0cb6026c3f787cd00c2005498690b10a0e1c6445280b310b64eec1e48a15049a28c204dc01304de002c0038069005a00dc10781070102138c56990150a0e226c452901d10b605ec1e485ed15121b9456e834306aa14d2003c26f0016004c034802d006e083c08680cb0102138c56b8af3000e22e42834007948e0c84271826f0016226444d88a5110a407442d94fd06ba1ad419c826105b604841c28ae103da001c0144037953a2a843e6833d0cb600da016c20f020e01a404084e3002609bc00580d1062e00b419e809b0162141c385889d14762a0440a824d026e02bc12c402d89c62b5c0d1802c81a328cc0688a94816313d400a86e514fd026e3c682e5065a09ea034c0810026138c0344007833a4294003811303c901a6107810709ee141c44e881504de002c09d808301760314229806901e5020600983210136020426f82af09ae2b5a040c09b041e041c137800b01022a7c5228af5062a0cf456484f50a0e009c44e824d065a20545148a8b026e02be0c9811305590206107801304de0204005409b802602bc04d84df055e4f6456940af841e041c190801304de002c04d84df055e2a5451d940b062a1ad4149828728b60f9442b8a81102a1fc419c81f68137004c137800b01362a7c2888a448137083c040c0bb013601a606d81a4806f42c42298302805b2b5ca088a46802701341908037002609bc005820f055e041c0168aed15362b4418b8069002a2b6c1ba825f11362a1c43f833904c20b6c92d86b5070a07b40d2819d214a001c08986ef02e901a6137800b02422a1c19684c9004d00b61078107006e0abc190801304de002c0348081002a00b444d887f203a05440578a3d1466097c92d825314621ad4508833904c20b6c0ab9187053605c4076408184de002c0908081146628c418b832d004e13d451c408182a21c0c47d885b15260f2453f4069806e029454f4037809a13ac00982a904de002c19186dd0af2183c16683fb006e221c0348aef14822b4427b828280d309445238a3b09be1c1451c403794f22a6c5508a95066a137c780863b152500b618695051599004e026801304de002c05d80370642032c0628449034a067406d826107da03fc11c84b900023a647618f53012e01a404085d71fee15dc83981b9032e0f0c4128275100a03c4058802d1cd902060ce80db0472055c16c80890b1a21aa034c339230e02ec1de885f0cc21cc415e4037802600dc095826f001602ec1908449034a036c06280ff02fe036c040403784de002c05d832108920694062801300d20cf4a4884ff0cba1f0c278826f0016036c00983ed01fe12e40c18089032a05c407981dd0be600da0c1c4b9049101a6137800b01760c8422481a501b6031400983ed030606bc044819505de08e425c9043208201a474c8ec31cda3d4c8018097005a16043c188270161060e137800b01760c8422481a501b60314009817f85ce03fc0a2c4b91f0d03fe22880fe80ab02ec045845101e6036c02a8028817707b406c80ba80e3036c0a2401589e60da2009c2b104de002c3ec833d00e2004c1608193055a0b641a791e30029004e3ed807104de002c3ec833d056212cc0e8832305520b1416180cb018a1124009817f052607b42bc82bf01b60674419911300fa0cf4a5d823901e61ee42288273143101c6137800b0fb20ac409580710fb60cf419182a901960314316817d26ca07b4050818305de02060cb808080e309bc00587d905621f6c19e84b303a213ac15482e70196031415b940100e2036406d8229038901c68d880c5019604ac1a48071299603cc22886b729d2286215bc323067a0ccca0983110db207b40be818301b608e2158c26f00161f6415887da837b0cf43db872503790aa629385290551005619e8261056e38a40c98157055a07b400a86a88687137c186845b06850e1e1e7846a870b0984009800305350206044819501010b2685982c887030e7c7df41bd82f24da20d8c1bd1c6100de0d88f311d863ff474c81fd006d05be047816e86ef08e411a858502f10dbe3f38e448183531c9c1404781e203ac7da80c101e2011a1a4d1e7061607b428f8200867f032c0e242c589d60984162941286670c2c132817d046d026e22983230c36502c37086d9023e0ee411c869b0b16026a13bc1e7063e4a8213acec31f92109c7f04047808e1062139c621081e1944a74424985ce3e1a0bac4f31132226c442901d20562b54057cad102a228ea005c0af001605d4017420f864211220bac175041e01341579505113621fc12382490c3e09d49ba8a1f020e114c19991f2849305d41078243065e13cc1a4420f809a2a7c27195051136) (q (ReplayFast.packedGroup 6 0x29a2026c4f700b2026a00ac057066e002c026805314ea29ac53284df076e3c04538864b00a20052029c33709ee0134008809b09be1b3c036805300a22a7a04dcabf152a192c321406d866e13dc03686cf152d01b619b84f700220084367805280af004445c8ad70016004453b82a90619014622980c50c3614dc19485130856502c3f4805124d2101403685a907590056010800b1956303426f80148023001c00840278f9a1c7402b4011804e004401080a5015e026c53a8a6d14d21b9427a840114c502be008802f014a29d404d832f026a13d453440a584ee009e00380a5004e0044026805b01a902960088a71004e013401b809b002205aa04dc01114c9016e19e878709da011a013c011005e009c005824b14e1009e008800b14c9004602d80590136013400880270f9a09bc11381a11476090c52a405b80220134013814b034209ec04d4027804e016402684ed04de1e1c02d833d008e02bc51d405b8136009c02c8116804f026c02684ed04de1e1c084802704f60cf402380a515d9011e19283d503ce41ec32240278136013427683ed018a0c4c008826f0f920ca43de819128a6416c23a804b085614c438c81070fd2009c26f8acd09fe21bc36d86cd09e241b48c9859104da0cac25584ad0cde135424286b7008e06d47b283f11dda016c1af402784de0134062842b0fd2041c00887c90652064438c85310ade11d402584ed20b6514c3de809b0626005427f886f0db61b34278906d23261644136832b095612b433784d5004e121435b8047036a3dc478a83f109ea00c487640158626005439d80268213026c189801109e6042457682af004e07140a2810104a628a2084c09b009a00443de847502fd03e626f83af08b60e3a05ac33b0a91026e04d80b180b22a5204dca9f0022026c38d84ff009a13b413787c9065221bc36d86cd0322416c23a85910b0a070204dc0110136314c0e885071136407454f901f1529026e02687c9065205040c48a968023013404d81bd00222bac05880110136013419480c5016a19c41288a42816b4054221950710b221d41868ad281632a74008c09b009a0ca40de8449020e004418980b10d8a02d425f87af1106216c3fa85a6816b137c189830d004e226c179883904f102c655f8ad10882527c197832d04a2295454088ff14750046026809b0652112408381bd0022234c058889b113a21fc40a87f1026e04ec02d8a9515361b143338607242e00cc2ce921325cd02c618683090a15026e058810900b2026c62880f9065a110c05a8a8881f3405409a409b8162042402c831b009a2a7407c809b09c6541465e409b89c6226c80e87970bda2b74010809b2692290a07cc4e308860d0442c88752a0a2b72058c10909c648bc47c88750a0e13d428586c311ee1fc43a38a9304b203e4197868114a602c4562410995e2042454f827b016a0514a83885510b221fc80e8875050212ec25f87af117d0a061868ad484f707141898ac909ea0a62039c07301e504260848ade83471f6c1de40d5834628ba02bc33b274e03541d590b10ca617249bd805684bf162c16941df80de04a20e0c4eb018a012c224826d0fd241b4256866f0956135402381df0382285a120c2ff29f506ae05982410d39035e32980d683130ca4224810724ba1ad454a836d22e502ae38c9404806f031c313832720710086010800714ca0134062802109e602ac27185071136407401b800708a6097c18b8a63031229aa055c03704ee00840038a74806f0084003803714ca138c0038317077629da01bc021000e29940108007009a00dc2898a74806f00840038a770042001c198803709be29aa01bc007050229ca010c04d08a613cc23e826f006e138c18d8021018a141c44d901d0f2e17b47e881ab0f9a06841139407040e0b84095939901563bb20d5c0370b2a09bc0d54021806e1654271804d09e6008428388a510b60a1c57982ad18aa132c137835d148e093413d8a2a855b13cc28382a9914a216c1be8aa0850f00dc2ca84e309e6141c452885b28c62a5201bc04d006e09dc14381a1153e13cc1898a5f065e0a661578026850f00dc13b8af102130a1456a4037809a00dc2898af5009a00dc2898a9f0212013414384cb006e144c137831307762a2c522827b049a134a143c037009a144c57a8037009a144c54f8037009a144c2798313120e297c3258ac8850b13cc18684df0d8a41d49c04037806e2bd454f83d115e100de026861b0a6e150c1aa86b5006e2b5c54a828387a22b4a113c4530c3e501c113427b899617240c982dd03b60d64473853484ef06f40264275a47a19742784273912e089a12cd507204648ba0a7c787067a02fc9d1814f0bfe188c142902680d3157c0344071895a01c212bc339249109262738256847f114c17642298c2e0d1a101c52b040500e62738038817f02fc13b41558a6205520fbc02f177d002e137800a83db40e446141e583ca07f474241e5847e3cba0eecfad1db211c47fc41d189e62a5a0e2c32f14bd06f619484d683572b4c0108a6a8137026c57841a394e229a43818a74831305ec3ca85ed03121fea0d0c7cd08a6196c98687130605060e32d82050f9a03342ac87d282ff0d6c14c417586760b5a0a8c1fb1eed05161968a8a81a31f3492640cd8cb61f3434e40af95a21c0c55f409b95d61c0c563408189fe) (ReplayFast.packedGroup 6 0x1dcc14b836127ca039a15bd4c726f50a6e14d823d05fa0c14929803d04b24ff438d82b70ee640841ae436186960d8215bc259003a1d8c2c29177298e464c02085e70ca607142e98e0b29720ada14dc23d05fa0c1401e8259003a1c6c14687790eea07142c294c7204216d4a9385d30bc6489414d883f0a1a0ada17dc07524ad01360f982fb00990db69b382e286d31a6c14a81c4803f126c24f840a8033007c00c80dc805f00bc1ee825885cb42d4172435f9de219e477c435d9ef63d941d18f8c86b7111412c4359803a19b43eb80e7002604ea14dc169060a0c1c98d93b10535086e345910904f506c612c821b06f606c2042c08504b109ee1ed827a844b0f5c112825886af53a412c435386ae0962069c32101a50d2647790b507161624a624347825612dc77d43438c1a194c34e416182c24d72037c12b069e01bc16e8094865317a42b342f58b5e1c8432c819f0b310bc607d8f5080bf0cc402f427b86520962132c45505e1053e00d827a817f046400194a704f501fe08482b30aaa02a2032c16904c9004e03f80bf0f0e0cf49d185ff029e004c03290688573070415c8280846b0c5c18e818082b7079c07480ef02b6014411a41aba16206aa14dc5a1018e40c2115c33d02fa07c203dc32104c20cec71483bd0e5e231407a87db05a2164411585e900f606a42da82f505350cae1859120865352d4194832b1ca50cde40d826b025108ae11580f485170ce41454335837a0164140844b055102be21e8119066e02ba199c5af0b76015a18ac4b91f050836274842480bf0c5402f834082b30c7c1088159041903e60da878f01f1099618f82650dae0a6a195c39d1cc50ca61d48380864f05941674323803a02c218dc2b305cf092c0e242a185420984173424f869e44fa112c24f0a0a089431b424f8a0a093c1d283971ca9093e726839f1f3d00960128226827704ec129824f03010c4e02c824b05610ade3368312848b091415b824b03010916122825102310c660e7837686270afc31784571fd60abe21f8445055d0c36a59886c834300740d043098ac20a6a181c527284105ee0d086c102f503f6130865b03264c9c0ab86e501fa08e4a81941685ff172c0f0414d803a1f6a09dc145029a094409d42f582e21c02179c55d0ac61a82177c4b31df50bb615e834080431f6c0104295852a19dc33c868120090bae17f93f085cb0e2c47789a081831c4c36b90b104ca1dcc17e85c90181016e009805a859b031c30f84530835000e001938e81cf000c073401d80060072162c0030c0500ee001803a8587000ca1f42c18006526a15fc00317650af6001936c856f000c5b842b380062962158c00317e10abe0018c8e855b000c5fc42a98006309214cc00318690a1e0018c94850b000c5674283800630c2140c003189909ee0018be084f3000c662427780062b62136c00318ad09660018aa684ab000c55a422780062a120f2c00314dd07460018ae4838b000c57141c18006316a0dec00317f906d60018c208343000c5db4191800628fa0c4c003173906060018b8a82ff000c5d3417b80062ed20b5c00316b1054e0018b28829b000c581414b8006288a0a2c003166105060018b528277000c5b04137800632b209ac00317a904660018bca822f000c5f7410980062b0a07cc003181d03560018cb88163000c57340af8006317a054c00315d1029616f933480fb01f403783d681371864a3c408783ce51d481c406d8e564f3202cc00318b9015e3c4878b0081014e2af92b680a30bf48ea404d88de07ec0fe8e808097161412b404780062dfc5db901f174d00de01b932d1f1100de35a88af265a3e2a017c181005e3f5c1d28faa805f0ea4a6f4021800618cc0a640158006054a008c4fd0e21002e0018a98800f1c8c9df4003805e000c00380210096002c5ba83bb006d002e00380030042012c0088087018a002c00a85ed008e00da025c4df09c63052023c02f0006001c991889b203a05ec53a40378006001c02340218022021c0628003000e002c01b804b009a008430d851300a212cc0f28b7c809b000c0038047009a00bc001800704a229c2026c011010e002c01b802f0006001c5bd8b8109be0e52023c01114ed00be0038a65000700bc0018313055e0eec0088af500b22b5a017c04709ee000ca31885910ea0c340178011010e144c003828300a22b32023c0070022021c0178051002200bc0108ae0805f011c27b800328c6216443a830d10a623f4017404780060044043800b15ae2bbc02c8af5006e0462017cad128862afa001c0b100050056192903880072a7c00180210022021c0038051152d000e001802f14f22a6c54a836d152618ec26f83528007002c19c8015005e13dc008808709da001c0238003153e2a6c54a8a971466012c085830d0632226444d8a9311fa20e473982f305ea488450b404780160ce401784f70022021c276800704321f640628003153e2a6c54a8a9d1466012c92e810b0d8a0c3420292690b3e226c549866110fe18ec79d847904aa3a7a00ac02f107a29e454a847d000e0044043800b050a005454e86b5153e2a6c1b88543065228cc310860f0892093c07687e9142e447c2a9402f80222a82001c1150006011a00ac10b01f1002e008800b14c213dc0178a4d06fa216443a80a88017015c005801509c60cdc0268f010c96)))) (q (q (ReplayFast.packedGroup 6 0x4894000950d08fa062c01f8033012e0d9442e88670cd21fb43c18581002e237c79784652562027c76c40978b8617142ac80310366489404b84b91ded025e02e81af0a8a17142ad85590abe075c01881b3244a0004a86847d0b86018c0c5803f0aba025c04c84b91e5d025e40c866925aa019c04b801711be077404fc13d1d2d0266019847d0a52151495881670d7e1b140db8017093a237c24c8df103ba3a5c04f8098836f1604146403f9c5e389c7388e65007e237c00b85810d4a019c155882510524164843889506ca059c362870e83670bfc2df85c3029a06cc0eb8e6c8367157c798805d039a3d4c2ad90010066018c01883b50ab216fc2e18545035e0de40fd881f211200ac7ff919700020a5c00e817b06c9062e0318031076a16fc2e1818b029a3b0a0c5c5c30b8a16fc0318031036e062c0e690af076a157c2a2814d096e3aac7578ea7092607ec0d98ecc836f0ed42ac814d1d91062e0318031076a075c2e285c30972388a02ec5c30b7e018c018814d035e0ed42af855d0ab215147db8f191d6a07ec00e80ef118e3a3c15f83ed0b2d00c600e85bf0062170c3ed40318b8617142ac855d0abe018c02e81b703ae06bc1738fa11c9e3c64018818b103203a433492e51d6906de0e684b91e85017617f85c5053a06fc0e681d70abe15642df85c3035e0adc7a28f1d06f2017440c8669036e3f0c7e48f1b232e1edc10c822d1f8d0a760eb829d05fe394a14ec1cd03ae17142e182a5053a12e471a42a59032075c2af85590b8a170c0d782a506f212e473242a583ae12e4716429d835e01ac334880b072608640eb85bf0b8a170c8cb84b91ccd018e17f855f05fa075c2ae82af006a07342ac85c50b8614ac0d78e59061a3d247ec818b103219a40db8fdb05123aec0318783054a16047ef911505390c367d18e59037e3ee2182c80b0432465a17fc5c30b8a12e214bc2970af900062e185c50b7e0c140008559003a0bfc1f682fd0abe1f6c22b83ed1fd617dc15f831326364c5a182c2fd0ab616fc2e18305003a0b1400e87db1fdd0c162e283ed0b7e115a15bc2b71cc90bfe2df81c485fb16fc0e284370aba1564a9285c506b6095217dc09328810a8615082e884070d5c79382fa838738940df8eb882fb080c0be81c31c9d080e72b82031f410bee7f88fc103ee3992173ce751fa606fc7db42cd9f5a08547f842b7837e3f02157c035286600fc724429d9f623f841018e6c85370c84930882d295901fe47e807e84c7218c462422f848a07120d1c72704c20cec05340b78052068a055c0b70155009e16d8026824f098c09341ab9cc206fc7de40ab859a12d43e680ab08a608bc0d591d6852f0bf48c5429581521e3c0844117823e1e7204fc09f052902fe05f8116852b10241f5428d80ce0aac853428b89ce0a120afc31d02be042c3648edd007109fe161827f04420874772427f9d42087c752425d9dce3da42438f8483970cec0ba82d103960ba212cc12b069e447c2c1423d838a08c62fc8190842b0e9c12c4203874a09620fbc3a104b1070e1cf8258837f0e6c12c4187873209620bec39704b102061d4825880db01b404041418f9a0502060c7cd018105c619d8326800f0ce4003416fa1d60c320a9c09305fd014e2c5805281571f34055414f8a72080a036c4ff00d90206372808082830cf410a40a780ae0a72014c323014e0dfc3f7865d005205040e2801d066a053c02d8350829f079403981c282830c8c0538029020205040de814505021b2480f810b0fc623dc12e883b023a48440c04141814e040419187ef0052049412981c4824b050400d81528237049406d819d051503462ff8848814f0c8c00582b3014e046c17340a780520794113807388960a12038c60104a900f60a781f6805313fc9fe802905be01c41a587cd01a20a3401e823d0ede12b432982fd060e0104039807ba732002a039c85102620daa038c02905be002c0e28253029500a6014800b00e20c6a014c071038a00a49fe925306fe05f49e4835880e300a43e6803d047a0d849d64029805212b414680710636002a014c07306fe4ff40be827f0f9a0714053807306fe05c4118827f0f9a007483884ff0e36071403d835902de065483684ab09aa118c01480bd0bd505c603984ff00da0dfc32e85b527fa05f438d827f0f9a07140c3877706b205c41c14187838a029e2e1835880e709fc3e6829504b2007427f871b0f0e01ec190810d09da031405381bf060a0c1c3dd807301e2061c17881c507e21d741228e0b01cd061e2768321038a4ff41c482970916061c020852d0489061e36f8186852f101c423824480e720ac26a82fb00e613548ca84a30ed21d7c9fa94e701f608920dfc295018a13b4087832104fe1f3400e93fd09fe1c6c3e3919723560a5c20d882b037e0d148ca938b0ebe1eaa14bd197018a13b412c93fd01e20a5c1f88769232622ea14bc58f25c2107c02040a7818a13b4087810d038a06941f4882b01d2029c122429584fe1f3422b8259052e20b414d845704b20714157801d20e20a5415b8ffb01cd0ade31782bf1f4e3f8c1d38e5c853707141578638852b21a445e858f05290a5e13f87cd038a115c12c82af0ed23dca13fd3fd0e3600f4929823d060a0bf415b829b052e16148c980410bce1a3422b827f01de13b49e19464852f00f438d9253077a) (q (ReplayFast.packedGroup 6 0x3a425482b2806b03c4074845520e21a5c0f082390086063c01a82dd009f09fc159404383c2007402187d5118a0db2021c23903c21db475682b2806b11548388695003a1f5420a8025006a038c03c859300a250ba01ac45520e21a5475688df01de01443e3848f22b5005e0f981af08aa06fc10a8035003a1a5c2e48017076a41c411c84a90049005e34b81f3035e11540df8215006a020c336801721e23d1c0e68f70805707cc0d78455037e085401a808306aa0074229866d00861a543ea802b20e23f347e580ef01d2008c74881c307fa088409a402b810607843b682cd1e9a00ac7f94043a0123f3c87890711ea900d622a866d0d1e1a347fb8fcf1046237c83882891dfa402c7aa8ec500ce08748c44025817e0ac200cc281037a165402c400f88a60c8c18b80c5041e032c08480a9021a13f448386350c960acc05d85ff034a4b3411c40098086000c22a80090f9a003c03084b1058604ac77d4009800603c40018453001e002422a84af0086009413082d90536052c042834906ae0b2c73640098086000c22a8453053e003c2578f5f1f0e1a5c7be8187042a3da485a8e3c8007010c00c8003012e00243e680c10d3a1a8432b80d680130094001804300320c8c3c6800905b201ec32d869b019e0c84130833b230e196c02782d900c2069401a83d3099e131c06980e1017a041411c403582ca0ec42af82a08013003c02180610642098419d801906461e34004807b0cb6013ca188259034a53ca004c04300c2003c2598f7306420984001800905e2024c2e5815320c609ea004cf7f0a6a3d7c1fa82548007010c00c8323001e025c050806d0602179403084b31ee6028c07e800b000602749ac82651f0e0b9434380090069028e00c80948143025c00782c3025602842598ee68143025c0218019018202843e685c9040a1a7c2ba851702e502860508099828217940c140978086025c16f83210132028419e91870305028600c807a8133010c00c809705b60b7c185814100f5025e012801900860b6404ac00b011b0644040c24d02950096007802480db0c847144043864600ee0058039850a006c0f24027850209b40de818102be051200cc02702720acc00c8037848e002a00cc00f0646009c00c8285058609dc0a5813f03ca00e440987b2804f003c00c802586460a1400581d1004a09da00cc00b001e07d4061801902aa00dc103871d004e131c1ea87e91086447c06e803b078a099409881a904d205d201dc01903ea00dc0138207098e0f543f4884301ba003c88f815520ce4e9c32980ab018605bc258803b03fe03cc0208043012a0b7405a403b8d1a03c41ab40378032003c259803708a6115412a816f1f620d4c14240378032055406181f5006e00ec1399375096a225c11485ab051e068c13e403b8686003c259815504aa00ec92082f304220dcc209919326e500ee1a1815526ba0d344638685082500de00c8343001e12cc19d8155018607d411f816f071609541a6861902c604c420987c3025e09a48c984cf07aa09ec359911303960a4c1684019801e1f340fa83230032041c00183170682215443f828503a2092413b401980060c5c1ea84dd0682215480e80190f29003e19180290032003a01ac137294e0352007c00f0016000c18b834110aa40741458794801f00a400784ff00260f4c11a86ef05721b940148285057a529c0e84019850a1b040e8400f8f1a00a41628633001e1b941718335062a0c5c22a806d0bda1e4c47d885b05d9003e3c68029058a18cc01a82e3062a11540078eb3017e08741108f3f1f2646a479c838d01e60bec2e580c5006d003e00780190222088c7698eeb026603947214037a482089201ac3bd118a195c345826306761e3401482c50c661e1c3368097006a00dc25c8ec11fba3fd401d80811f8a21a4734403784ca02340a180bd0186103201ac72f005218cc16282e91f120c547bc8eb300763dbc74188711e7e125401b8034812f00a43c682c50c66098c46283bd0d161a1c32b84e50ca6010419d8787001e006407281110132025c17480f71c66027e0928144813312e4144827a812f038404d809706ce082a04bc0a101ca0384051813b012e04cc04c809f02a63e0c16381470919025e76b8edb012e39e209dce211cbe025c738409f85760ad42a883112482051c017848b0449026673e8ef31dfe025e0fe83f9031101ae0b7835680c703b416b405d82161b2440b9210807f38e47ad81f71ec100d683981b90b5900c609d81c4802f3f540df8e76800300042df85c3029900062af82fd002e00d4000855d0ab216fc2e28527035e00fc0ec88691fd63ea47a58fbd006207ec03588192b0e19a41828fec807f0bf400b855d0b8a073c838803383563ea2018c15125e1005e07880010aba15642e2803320e2005c7208f6d037e3d8a00bc5bf000215742e18017003a1f6c7b240178ab2157c2e285bf08ae546c1f6801d006641c42ae855b0b8615140d782ff002e00fc0188e2c807f07ec0bd905106f100ce00085bf0b8a170c293886a806306fc78e40179f5e3f140df8e688003062c00b821d0001005e2ac81b3039a0bfc7a74001835e17142ad85590abe075c031803100ba06cca869225000211f42a2803f00663fe477f8f3711be005c2ab81f901de3a6a019c05d035e15142e2855b0ab2157c0eb80310366) (ReplayFast.packedGroup 6 0x24066818d064606f418b802a802b1ad400f81f5002a042c142402f809a002434e875d06d10056026826f000e00bc0288015019100be00380270645007e0268009001a0334007400d809a003400480070132003a006c04d0646002c18b80510bda003493c832309ce07d40bf400d809a0c8c005831700a2007c006819d033e0ce42f6903306c643748d684e70d6a0a1c0a480b304d20cdc2a4401f8016013416d801980720c8a006c04d001a0b6c00380190cb2010434286870bc600fc017811b24fe007c3b384e50262480c1c38323000e027a00fc04d05b6001c004827b2892007a017c041009a003400c85e30d0a00fc16d833900120074256805904d20b5c0918047005e0244068808a808f013416d8007003a426c97591d700aa07d49554041809a467400680190d0e178c342803f0cb20ce40048501008e017c020805704d20b5c02486ab0ece0584205935c809309ac19b81df00ea012403e405f800e15941c3814a808f013400680190d0e178c342803f0cb20ce4004819709621dc413d856100de01041348062807f0134003875b01da159400fc29102950066006804d001200643ac87550d3d006600c8239067208dc185804d001a002416b801f007e1a7c3b6876109ca05e42b1805e807f0ce43b284e5007d007e11c80db046e0c2c02691c50252040c00f87650d6600fa00fc30b009a002434f876d0ec209ec359806f26be05e200cc23901b60ce411b830f06020c2c822804d001a007439082f5253a082400c911f0891006602680090b5e1a7c3b6801f00bd0036026800d0e42196412b400d809a0ce400d803f003200343918256807f16ec34281f0801b013419c801b0012006434f823704ae00340bc875326bd006e38b94688033001c08f85650cf6052a006c1970672001c02680090d3e08dc11c825706561d4c127827a800f01342e48019001a0b7400d890b029e064c003819703b60bd42b2803e8037002c00d804d001a011c0cd800b0646014400c85ed0c3e0be412a820d03c9011e0058323009a003416e8019006e04c40328038806f002c00dc06d0321003600580090006003200cc00b009a0024a0387cd001e006400d80078e460b740038193292e099c2b685fe8037013400494070f9a17241b4800f05ba0acc24880368033013400494070b920da43e6800b01520c8c02880190c6a09dc27d87b51202407414583628033013400494070016006400d804d0f9a003c16e826102264c9c159813f00e5006e0268009280e1f342e483690c6a002c02880a90fca1ed44819053003209dc02687cd001e04fc142819120561bbc0ab806c80330064089800b009a0024a0387cd001e0b7419185c906d218d402880a9062e1f943da8901203a006c35a87490ebe1e54120806709d2024c12a80c524cd006e0268009280e1f342e48369001e0b74191801b0ea6154c24880468037013400494070f9a17241b4800f05ba0c8c0338777011e1c5c00d8047807a00de01b807280374c9c3e291168033013400494070f9a003c16e83230b920da431a801d00d601e419c86550cb2064c17b81db03c215ac45081df04ce51ec377801900a2006c3d889010022407406f8047083601c200cc01d003209b203cc06b009a0024a0387cd030a002c008c011015100de00480c3064a026c0f6803680d7013400494070f9a003c16e85c906d201ac3a9855304820b4c2c8866b0bd201e4061821280f3002c191803d00e7090c0c8406b809a0024a0387cd001e0b747734067a502086a030c6c304e24332026c00b0012013400180a8809b0c8c19881d1294e0a1200dc1b5003609e2008c323062e004408482b30c960a52008c00f06460c5c00886350529004611d819124be0202007c00b001b0184007800d0295003e1268247032215ec159400d821202a40308323062e00340c8857b00220aca006c323062e003c0068254801f02a4030806700120c8c18b8109018a003c026878f05c618d42e4836880c30184035406d84860aca030c0a90646003c03082ad08760a0a030c00f00c20c8a007c00f00cd01ae2f6832304aa13a4113831705aa1e5a033c323062e04240e290370151018603981e480bf039401740598d0e522c3b8405185820cbc19682b3233a089a01fc179022d00de1948212806b092c00540338046097c2e740238bae00042ec401782fa00ca006d1ad001a0aa402f8298801b23ec42d93df00150026004819108aa114c00e843701620a1412a810906a613a430083e1054d0026004845308aa03bc028821106f603c401b9071002e007400686970faa0d5c3b6814b010a38ec71f8187007d00360778051042203a401b801708aa052c02c868d0b16157c01185d5034e06a4006944b05b600d202cc45308aa03c401b9071036101462298455002e00dc83880f10d261a540d8814a808707ac07680f4806f056c1598037002e052a01ac2610d26162c19980512736152438a40178012005c31a800b06460c5c14a402b81f206f200bc0f10012005c2e4803508a611540358453002e1724005802b05ba1db419188870d320c5c2f6834110aa40743cb84e904a900ae00b85c9006a114c22a8043007e00ac71d81871c7d010e252845506f6085c0e381e2802f007400487d5006a114c22a816f01e212e47d88357002e39b201ac03508aa41c40ad845520e2))) (q (ReplayFast.packedGroup 5 0x9407284a8802b000400180090126173c2c2853103ae00d425b802f006600540b8402f80060714161812b01e20d7a00dc0090006071400e801b005e025400080930b9e14c42c28303001e00d4161812b096e3bdc3398ef8806b000c0a688888067000c00081d7012600ca017c01b006e0254011c009000600040eb80930b9e008c025401b805e000c00d8339045d006e004809503ae00bc000801b006e039418c40178e3a0cec014801705a500be0178009012a075c0078029058606b2017c009012a075c3a88035000600743eb802902560b0c01740358006007416987d7067600a400bc2cf002b099c0ef4009800600240188009000f000c00380e68023000c0734007800e000c19c80270af63c5c8224009802a001c00082dd002e0c9406180430426002401380108013005c0618325000e005400082dd0086084c7fd85b70b9a000c00e80350fae129c01e8009023100f61918003007a071201fc32300060714005803d849600f201ac003003a02dc38e914305a620c40c2845701e5005e01b8007002a20742db85cd0006007419c814f020201a43eb80e9054603ec00b40158006071400a8035048900e60018251038900d60038339002a166c001801d006a00040c88039060614bc3cd81f08073000c0e28323029a00e41288003038a0c8c2fc81bd00c2070201cc003038a0b641188f90806b025400ac0070006030c46380150672009c2bd9045002223ca00ac003003a071401a8024800f000c00c814d000e0b0c09582ee800f0064001814d002a003c0e28245064a030c463815d0846084c003861323262222003c003003a001c2d081d30012009200cc00f00520b0c095802f0ed61dbc77d4015801e009c00c802b0ab20052015c00f005204ac1618003003a00ac15f80c5005e1dac73f81fd032100be77687691dcd00ae781876b1dd1009e001801d0af6016c20a80ad0b410066001814d001e009c00c80010061009e001814d001e0b0c0958eed006200040e980151dc63c0c11e81fb0341007e1618019867a09d200ac003003a0c0c3cd822a8023000c78b946680133e5410f8f40800f000c00e88bd22ad000e0048003000e0c8c057800b062e422c003807e801b010c2114007809a002400680cd0022001c090800e800f013400a85c700120034066800f000e0c8c00c8145037a0214140805d03ea060200ac04d001200340668323001e0da431a81f5046a0a540054011809a002400680cd001e013400680150012033400f82db04c2002c00880d901b60c84164401f803e07d4003808c803f0c8c0fa8007004d0056006804d0012033400a800f001a00bc32a8635009a) (q (ReplayFast.packedGroup 4 0xb40074005801600e40c840018002001c00281cd0006007401080090031000600480070b16001400080570006071400e800f001a00541228195067a00ac317862b017607bc19f4015800e00140e48009039a0c84093800d001e000400181c5029a3bb400f8244801b001c2c58009001e004c8378077063e00140e481cd0002000c00e80c308460bac11980ff060e029c03285ce8013002400280070326000c0e28199048900260028007032600fa002c0070b16000c00880050ba202b401840058022001c2c58003003a1d5c00a8031064a030c002805b010e16943e04005801a00440018009006204542ee8005064a079c6de8007001e0b1c1b7401580061d5c0088009000e00743b487d70052418c018801504ba04b408e401580060714136825302d500360018015001a039a00ac009000e162c00185d10a2a00c2006c003006205dc009800e8013000c0048011001a0b6c00780130061003600880090006001c2c5805322ae4d0c0184009800602540738009000e162c00192c10af50026170800703ce0ba42c585c100ae0c940dd40078012001c00d40098012075c00a800d002e00a4095801b000616dc07280eb004e0c94432804e801b005400481d503ae000400d800d001d005600480930002000c00e85cf0b0a00543e8800f0046) (ReplayFast.packedGroup 3 0xc8c01d8003000e039c0048005000205a499a80eb00210026006800b000e001418f8001000600740618013001205a416c82df20624f3c0ac825b001e0c1c2f688bd021e06942b1808902da0e3400a83d908da52442594015800212e41014013800e000c0a682df01cd00460068005063e000c00e821105d60c2412d400d801200140068199001d003600280c7001240c4a36800b0002003400880a505be00a4022808902560802008c0050002000c0e2814d02ba0b0c09583471dfa11443408ef4801b0664002400b800a07a405c903100130044003c0050026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38101 : (runProg 6 (evenMask 217) (s38101,get4 s38101 0) p38101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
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
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h24 h28 h44 h64 h72 h76 h78 h80 h88 h103 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s38101 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3366,(R (R Z7831 u44 44) u64 64),(R u1 Z3 1)⟩,⟨Z1127,(R Z4708 u112 112),Z1127,Z1127⟩,⟨Z1946,Z5613,Z1946,Z1946⟩,⟨Z2754,Z6664,Z2754,Z2754⟩⟩,⟨⟨Z139,Z3710,Z139,Z139⟩,⟨Z1336,(R (R (R Z5251 u15 15) u79 79) u106 106),Z1336,Z1336⟩,⟨Z2204,(R Z5779 u112 112),Z2204,Z2204⟩,⟨(R u24 Z2859 24),(R Z6948 u28 28),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1486 93),Z5321,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z6012,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3011,Z7390,Z3011,Z3011⟩⟩,⟨⟨Z933,Z4334,Z933,Z933⟩,⟨Z1789,Z5439,Z1789,Z1789⟩,⟨(R u49 Z2590 49),Z6364,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7714 u28 28) u44 44),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1158 24),(R (R Z5202 u15 15) u79 79),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1976,(R Z5646 u112 112),Z1976,Z1976⟩,⟨Z2777,Z6728,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z232 65),Z3762,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1358,(R (R (R Z5267 u15 15) u79 79) u96 96),Z1358,Z1358⟩,⟨Z2236,Z5811,Z2236,Z2236⟩,⟨(R Z2892 u88 88),Z7055,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z538 u15 15),(R (R Z4200 u15 15) u79 79),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5341 u96 96),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2501 49),Z6084,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3034,Z7540,Z3034,Z3034⟩⟩,⟨⟨Z981,Z4420,Z981,Z981⟩,⟨Z1828,Z5478,Z1828,Z1828⟩,⟨Z2648,Z6432,Z2648,Z2648⟩,⟨Z3206,(R Z7740 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1202 24),(R (R Z5218 u15 15) u79 79),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2038,(R Z5723 u96 96),Z2038,Z2038⟩,⟨Z2801,(R Z6834 u28 28),Z2801,Z2801⟩⟩,⟨⟨(R u72 Z286 72),Z3810,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1400,(R (R (R Z5286 u15 15) u79 79) u103 103),Z1400,Z1400⟩,⟨(R u45 Z2305 45),(R (R Z5844 u106 106) u112 112),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2958,(R Z7155 u44 44),Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R (R Z4226 u15 15) u79 79) u106 106),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5380,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2519 113),Z6160,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3054,(R (R Z7587 u28 28) u64 64),Z3054,Z3054⟩⟩,⟨⟨Z1005,Z4556,Z1005,Z1005⟩,⟨Z1856,(R Z5524 u103 103),Z1856,Z1856⟩,⟨Z2668,Z6540,Z2668,Z2668⟩,⟨Z3259,(R Z7777 u44 44),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3635,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1281 93),(R (R Z5234 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),(R Z5747 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2834 u103 103),(R Z6862 u64 64),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3854,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R (R Z1460 u76 76) u96 96),(R (R Z5302 u15 15) u79 79),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u45 Z2331 45),Z5922,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2990,Z7312,Z2990,Z2990⟩⟩,⟨⟨Z904,Z4276,Z904,Z904⟩,⟨Z1735,(R Z5408 u112 112),Z1735,Z1735⟩,⟨(R u113 Z2553 113),Z6240,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3091,(R Z7691 u28 28),Z3091,Z3091⟩⟩,⟨⟨(R Z1040 u88 88),(R (R Z4632 u103 103) u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 Z1873 45),(R (R Z5567 u106 106) u112 112),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2705,(R Z6604 u44 44),Z2705,Z2705⟩,⟨Z3319,(R (R Z7802 u44 44) u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3382,(R Z7839 u64 64),(R u1 Z10 1)⟩,⟨Z1139,Z4716,Z1139,Z1139⟩,⟨Z1954,Z5621,Z1954,Z1954⟩,⟨Z2762,Z6680,Z2762,Z2762⟩⟩,⟨⟨(R u72 Z173 72),Z3722,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1344,(R (R Z5255 u15 15) u79 79),Z1344,Z1344⟩,⟨(R Z2212 u44 44),Z5786,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2869,(R Z6987 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u12 Z474 12),Z3910,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u93 Z1492 93),Z5327,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6028 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3018,(R Z7494 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z957,Z4354,Z957,Z957⟩,⟨Z1811,(R (R Z5456 u96 96) u103 103),Z1811,Z1811⟩,⟨(R u113 Z2604 113),Z6380,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7720 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1186,(R (R Z5206 u15 15) u79 79),Z1186,Z1186⟩,⟨Z1987,Z5670,Z1987,Z1987⟩,⟨Z2781,(R Z6795 u28 28),Z2781,Z2781⟩⟩,⟨⟨Z247,Z3767,Z247,Z247⟩,⟨Z1377,(R (R Z5273 u15 15) u79 79),Z1377,Z1377⟩,⟨Z2240,Z5815,Z2240,Z2240⟩,⟨(R u113 Z2921 113),Z7087,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4208 u15 15) u79 79),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5347 u112 112),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2507 113),(R Z6100 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3041,Z7544,Z3041,Z3041⟩⟩,⟨⟨Z985,(R Z4513 u96 96),Z985,Z985⟩,⟨Z1837,(R Z5492 u106 106),Z1837,Z1837⟩,⟨Z2652,(R Z6448 u64 64),Z2652,Z2652⟩,⟨Z3211,(R Z7747 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1208 24),(R (R Z5222 u15 15) u79 79),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2053 u8 8),(R (R Z5729 u96 96) u103 103),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2805,Z6840,Z2805,Z2805⟩⟩,⟨⟨(R u78 Z290 78),Z3818,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1404,(R (R (R Z5290 u15 15) u79 79) u103 103),Z1404,Z1404⟩,⟨(R u109 Z2314 109),(R Z5848 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2965,(R Z7166 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u78 Z715 78),(R (R (R Z4234 u15 15) u79 79) u112 112),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5387,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6184,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3079,(R Z7605 u44 44),Z3079,Z3079⟩⟩,⟨⟨Z1019,Z4576,Z1019,Z1019⟩,⟨Z1860,Z5531,Z1860,Z1860⟩,⟨Z2672,Z6556,Z2672,Z2672⟩,⟨Z3291,(R (R Z7781 u44 44) u64 64),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1293 93),(R (R (R Z5239 u15 15) u79 79) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2145,(R Z5754 u106 106),Z2145,Z2145⟩,⟨(R Z2838 u103 103),(R Z6866 u44 44),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3860,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R (R Z1465 u76 76) u96 96),(R (R (R Z5306 u15 15) u79 79) u112 112),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u45 Z2337 45),Z5964,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z2996 u106 106),(R Z7348 u28 28),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z920,(R Z4284 u103 103),Z920,Z920⟩,⟨Z1751,Z5414,Z1751,Z1751⟩,⟨(R u113 Z2557 113),Z6260,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3095,(R (R Z7698 u28 28) u44 44),Z3095,Z3095⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4648 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z5575,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z6620,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3326,Z7810,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,(R Z7847 u64 64),(R u65 Z21 65)⟩,⟨(R Z1144 u88 88),(R (R Z5193 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1963,(R (R Z5633 u106 106) u112 112),Z1963,Z1963⟩,⟨Z2769,(R Z6688 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u72 Z180 72),Z3737,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1348,(R (R (R Z5259 u15 15) u79 79) u96 96),Z1348,Z1348⟩,⟨Z2222,(R Z5792 u103 103),Z2222,Z2222⟩,⟨Z2877,Z7003,Z2877,Z2877⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3958,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5331,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2491 49),Z6048,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3025,(R Z7516 u28 28),Z3025,Z3025⟩⟩,⟨⟨Z962,Z4364,Z962,Z962⟩,⟨Z1815,Z5469,Z1815,Z1815⟩,⟨(R u113 Z2614 113),Z6396,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R Z3179 u64 64),(R (R Z7726 u28 28) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1193,(R (R Z5210 u15 15) u79 79),Z1193,Z1193⟩,⟨Z1998,(R (R Z5688 u106 106) u112 112),Z1998,Z1998⟩,⟨Z2785,(R Z6805 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3793,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1383 u28 28),(R (R (R Z5278 u15 15) u79 79) u106 106),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z5823 u103 103) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u113 Z2934 113),(R (R Z7121 u28 28) u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z564 u79 79),(R (R (R Z4212 u15 15) u79 79) u96 96),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1557 29),(R (R Z5368 u96 96) u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),(R Z6128 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3045,(R (R Z7551 u44 44) u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z4528 u96 96) u106 106),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1848,Z5498,Z1848,Z1848⟩,⟨Z2660,(R (R Z6508 u28 28) u44 44),Z2660,Z2660⟩,⟨(R Z3233 u64 64),(R (R Z7753 u44 44) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1216 24),(R (R Z5226 u15 15) u79 79),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u72 Z2069 72),(R (R Z5735 u96 96) u106 106),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2810,Z6848,Z2810,Z2810⟩⟩,⟨⟨Z316,Z3825,Z316,Z316⟩,⟨Z1409,(R (R (R Z5294 u15 15) u79 79) u106 106),Z1409,Z1409⟩,⟨(R u109 Z2319 109),Z5858,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2970,(R (R Z7241 u28 28) u44 44),Z2970,Z2970⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4240 u15 15) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5395 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),Z6204,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3083,(R Z7614 u44 44),Z3083,Z3083⟩⟩,⟨⟨Z1029,(R Z4596 u106 106),Z1029,Z1029⟩,⟨Z1864,Z5547,Z1864,Z1864⟩,⟨Z2676,Z6572,Z2676,Z2676⟩,⟨(R Z3311 u112 112),Z7789,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1315,(R (R Z5243 u15 15) u79 79),Z1315,Z1315⟩,⟨Z2156,(R Z5764 u103 103),Z2156,Z2156⟩,⟨Z2843,Z6875,Z2843,Z2843⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3868,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1472 29),(R (R Z5310 u15 15) u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2382,(R Z5988 u28 28),Z2382,Z2382⟩,⟨Z3000,(R Z7370 u44 44),Z3000,Z3000⟩⟩,⟨⟨Z924,Z4300,Z924,Z924⟩,⟨(R Z1762 u106 106),(R Z5426 u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2576 49),Z6276,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3099,(R (R Z7704 u28 28) u64 64),Z3099,Z3099⟩⟩,⟨⟨Z1091,(R Z4668 u106 106),Z1091,Z1091⟩,⟨Z1930,(R Z5579 u112 112),Z1930,Z1930⟩,⟨Z2742,(R Z6636 u44 44),Z2742,Z2742⟩,⟨Z3333,(R Z7818 u44 44),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,(R (R Z5198 u15 15) u79 79),Z1148,Z1148⟩,⟨Z1972,Z5641,Z1972,Z1972⟩,⟨Z2773,Z6704,Z2773,Z2773⟩⟩,⟨⟨Z218,Z3758,Z218,Z218⟩,⟨Z1354,(R (R (R (R Z5263 u15 15) u79 79) u96 96) u112 112),Z1354,Z1354⟩,⟨Z2229,(R Z5800 u106 106),Z2229,Z2229⟩,⟨(R Z2888 u88 88),(R (R Z7021 u44 44) u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u12 Z520 12),(R (R Z4192 u15 15) u79 79),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1505 29),Z5336,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2495 49),Z6068,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3030,(R Z7530 u64 64),Z3030,Z3030⟩⟩,⟨⟨Z970,(R Z4392 u103 103),Z970,Z970⟩,⟨Z1821,(R Z5473 u103 103),Z1821,Z1821⟩,⟨Z2626,Z6416,Z2626,Z2626⟩,⟨Z3195,(R (R Z7732 u28 28) u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1197 u88 88),(R (R (R Z5214 u15 15) u79 79) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2032,(R (R Z5712 u96 96) u112 112),Z2032,Z2032⟩,⟨Z2790,(R Z6829 u28 28),Z2790,Z2790⟩⟩,⟨⟨(R u72 Z276 72),Z3799,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1392,(R (R Z5282 u15 15) u79 79),Z1392,Z1392⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z5829 u103 103) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z2949,Z7139,Z2949,Z2949⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z4220 u15 15) u79 79),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1590 93),Z5376,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R Z6144 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3049,Z7559,Z3049,Z3049⟩⟩,⟨⟨(R u24 Z996 24),(R Z4544 u96 96),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1852,Z5503,Z1852,Z1852⟩,⟨Z2664,(R Z6524 u28 28),Z2664,Z2664⟩,⟨Z3245,(R Z7769 u44 44),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R (R (R Z5230 u15 15) u79 79) u112 112),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2083,(R Z5742 u96 96),Z2083,Z2083⟩,⟨Z2820,(R Z6856 u44 44),Z2820,Z2820⟩⟩,⟨⟨(R u72 Z329 72),Z3847,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1441,(R (R (R Z5298 u15 15) u79 79) u112 112),Z1441,Z1441⟩,⟨(R u109 Z2325 109),(R Z5866 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2979,(R Z7273 u44 44),Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4248 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1729,(R Z5403 u112 112),Z1729,Z1729⟩,⟨(R u113 Z2549 113),Z6220,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3087,(R Z7629 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R Z1036 u88 88),Z4616,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1868,Z5557,Z1868,Z1868⟩,⟨Z2680,Z6588,Z2680,Z2680⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7798 u44 44),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3689,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1330 u28 28),(R (R (R Z5247 u15 15) u79 79) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2160 u44 44),(R Z5774 u112 112),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u24 Z2850 24),Z6914,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u1 Z414 1),Z3878,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1477 29),Z5314,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2393 45),(R Z6001 u44 44),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3005,(R Z7379 u44 44),Z3005,Z3005⟩⟩,⟨⟨Z929,Z4318,Z929,Z929⟩,⟨Z1771,(R Z5435 u103 103),Z1771,Z1771⟩,⟨(R u49 Z2586 49),(R Z6289 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3103,(R Z7709 u28 28),Z3103,Z3103⟩⟩,⟨⟨(R u24 Z1107 24),Z4688,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1940,(R Z5593 u112 112),Z1940,Z1940⟩,⟨Z2749,(R (R Z6649 u44 44) u64 64),Z2749,Z2749⟩,⟨Z3352,(R Z7824 u44 44),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,(R (R Z7832 u44 44) u64 64),(R u1 Z4 1)⟩,⟨Z1128,Z4709,Z1128,Z1128⟩,⟨Z1948,Z5616,Z1948,Z1948⟩,⟨Z2755,Z6668,Z2755,Z2755⟩⟩,⟨⟨Z141,Z3715,Z141,Z141⟩,⟨Z1341,(R (R Z5252 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2205,(R Z5780 u112 112),Z2205,Z2205⟩,⟨(R Z2861 u64 64),Z6951,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z3883,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1488 93),(R Z5322 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6016,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3012,(R Z7391 u64 64),Z3012,Z3012⟩⟩,⟨⟨Z934,Z4336,Z934,Z934⟩,⟨Z1799,Z5441,Z1799,Z1799⟩,⟨(R u49 Z2591 49),Z6368,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7715 u28 28) u44 44),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1161,(R (R (R Z5203 u15 15) u79 79) u112 112),Z1161,Z1161⟩,⟨Z1978,(R Z5653 u96 96),Z1978,Z1978⟩,⟨Z2778,(R Z6741 u44 44),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z233 65),Z3763,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1359,(R (R Z5268 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2237,Z5812,Z2237,Z2237⟩,⟨Z2893,(R Z7061 u44 44),Z2893,Z2893⟩⟩,⟨⟨Z554,(R (R Z4202 u15 15) u79 79),Z554,Z554⟩,⟨(R u93 Z1533 93),Z5342,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2502 49),Z6088,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3035,Z7541,Z3035,Z3035⟩⟩,⟨⟨Z982,(R Z4494 u112 112),Z982,Z982⟩,⟨Z1830,Z5479,Z1830,Z1830⟩,⟨Z2649,Z6436,Z2649,Z2649⟩,⟨Z3207,(R Z7741 u44 44),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1203 24),(R (R Z5219 u15 15) u79 79),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2041,(R (R (R Z5725 u96 96) u103 103) u106 106),Z2041,Z2041⟩,⟨Z2802,(R Z6836 u28 28),Z2802,Z2802⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z3811,(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1401,(R (R (R (R Z5287 u15 15) u79 79) u103 103) u112 112),Z1401,Z1401⟩,⟨(R u45 Z2306 45),(R (R Z5845 u106 106) u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2959,(R (R Z7157 u44 44) u64 64),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R (R Z4227 u15 15) u79 79) u106 106),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1659,Z5381,Z1659,Z1659⟩,⟨(R u113 Z2521 113),Z6164,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z7590 u44 44),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4558 u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1857,Z5526,Z1857,Z1857⟩,⟨Z2669,(R Z6544 u44 44),Z2669,Z2669⟩,⟨Z3260,(R Z7778 u44 44),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1286 93),(R (R Z5235 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R Z5751 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2835,(R Z6863 u44 44),Z2835,Z2835⟩⟩,⟨⟨(R u72 Z383 72),Z3855,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R Z1462 u76 76) u96 96),(R (R (R Z5303 u15 15) u79 79) u112 112),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u45 Z2332 45),(R Z5926 u44 44),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z2993 u106 106),(R Z7319 u64 64),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z905,Z4277,Z905,Z905⟩,⟨Z1736,(R Z5411 u112 112),Z1736,Z1736⟩,⟨(R u113 Z2554 113),Z6244,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3092,(R Z7692 u28 28),Z3092,Z3092⟩⟩,⟨⟨(R Z1041 u88 88),(R Z4636 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z1879 45),(R Z5570 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2708 113),Z6608,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3320,Z7803,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3384,(R Z7842 u64 64),(R u1 Z18 1)⟩,⟨Z1140,Z4717,Z1140,Z1140⟩,⟨Z1956,Z5622,Z1956,Z1956⟩,⟨Z2763,Z6681,Z2763,Z2763⟩⟩,⟨⟨(R u72 Z174 72),Z3724,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1345,(R (R Z5256 u15 15) u79 79),Z1345,Z1345⟩,⟨Z2217,Z5787,Z2217,Z2217⟩,⟨Z2871,(R (R Z6991 u28 28) u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u12 Z475 12),(R Z3942 u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1493 93),Z5328,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6032,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3020,(R Z7500 u64 64),Z3020,Z3020⟩⟩,⟨⟨Z958,Z4356,Z958,Z958⟩,⟨(R Z1812 u103 103),(R (R Z5459 u96 96) u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2605 113),Z6384,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7721 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3505,Z35,Z35⟩,⟨Z1187,(R (R Z5207 u15 15) u79 79),Z1187,Z1187⟩,⟨Z1989,Z5671,Z1989,Z1989⟩,⟨Z2782,Z6798,Z2782,Z2782⟩⟩,⟨⟨Z257,Z3771,Z257,Z257⟩,⟨Z1380,(R (R Z5275 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2241,(R (R Z5817 u103 103) u106 106),Z2241,Z2241⟩,⟨(R u113 Z2927 113),(R Z7094 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R (R Z4209 u15 15) u79 79) u96 96),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1553,Z5353,Z1553,Z1553⟩,⟨(R u113 Z2508 113),Z6108,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3042,(R Z7545 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z986,(R Z4516 u96 96),Z986,Z986⟩,⟨Z1845,Z5495,Z1845,Z1845⟩,⟨Z2653,(R Z6496 u28 28),Z2653,Z2653⟩,⟨Z3228,(R Z7748 u44 44),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1210 24),(R (R Z5223 u15 15) u79 79),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2055 u8 8),(R (R Z5730 u96 96) u103 103),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2807,(R Z6841 u44 44),Z2807,Z2807⟩⟩,⟨⟨(R u78 Z291 78),Z3821,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1406,(R (R (R Z5291 u15 15) u79 79) u103 103),Z1406,Z1406⟩,⟨(R u109 Z2315 109),(R Z5849 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2967,(R Z7169 u64 64),Z2967,Z2967⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R (R Z4235 u15 15) u79 79) u112 112),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5388,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6192 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3080,(R Z7611 u64 64),Z3080,Z3080⟩⟩,⟨⟨Z1023,Z4584,Z1023,Z1023⟩,⟨Z1861,(R (R Z5537 u96 96) u112 112),Z1861,Z1861⟩,⟨Z2673,Z6560,Z2673,Z2673⟩,⟨Z3292,Z7782,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1299 93),(R (R (R Z5240 u15 15) u79 79) u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2146,Z5757,Z2146,Z2146⟩,⟨(R Z2839 u103 103),(R Z6867 u44 44),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3861,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1468 29),(R (R Z5307 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),Z5968,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z2997 u106 106),(R Z7350 u28 28),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z921,(R Z4288 u106 106),Z921,Z921⟩,⟨(R Z1759 u106 106),Z5417,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2558 113),Z6264,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3096,(R Z7699 u28 28),Z3096,Z3096⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4652 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1920 u103 103),Z5576,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2731,Z6624,Z2731,Z2731⟩,⟨Z3327,(R Z7811 u64 64),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,(R Z7848 u64 64),(R u65 Z22 65)⟩,⟨(R Z1145 u88 88),(R (R Z5194 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1967,(R Z5635 u106 106),Z1967,Z1967⟩,⟨Z2770,Z6692,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z186 72),Z3738,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1349,(R (R (R (R Z5260 u15 15) u79 79) u96 96) u103 103),Z1349,Z1349⟩,⟨Z2223,(R Z5794 u103 103),Z2223,Z2223⟩,⟨Z2878,(R Z7009 u44 44),Z2878,Z2878⟩⟩,⟨⟨Z512,Z3970,Z512,Z512⟩,⟨(R u29 Z1501 29),(R Z5332 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2492 49),Z6052,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3026,(R Z7517 u28 28),Z3026,Z3026⟩⟩,⟨⟨Z967,(R Z4378 u96 96),Z967,Z967⟩,⟨(R Z1817 u103 103),Z5470,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),(R Z6400 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨(R Z3180 u64 64),(R Z7727 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1194,(R (R (R Z5211 u15 15) u79 79) u96 96),Z1194,Z1194⟩,⟨Z1999,Z5696,Z1999,Z1999⟩,⟨Z2786,(R Z6807 u28 28),Z2786,Z2786⟩⟩,⟨⟨(R Z270 u8 8),Z3794,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1388,(R (R Z5279 u15 15) u79 79),Z1388,Z1388⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5824 u103 103),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z2942,(R Z7125 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4214 u15 15) u79 79),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1564 29),Z5373,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z6132,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3046,Z7552,Z3046,Z3046⟩⟩,⟨⟨Z992,(R Z4532 u96 96),Z992,Z992⟩,⟨Z1849,(R Z5499 u112 112),Z1849,Z1849⟩,⟨Z2661,(R Z6512 u28 28),Z2661,Z2661⟩,⟨(R Z3234 u64 64),(R Z7758 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1219 24),(R (R (R Z5227 u15 15) u79 79) u103 103),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u72 Z2072 72),(R (R Z5736 u96 96) u106 106),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2815,(R Z6849 u44 44),Z2815,Z2815⟩⟩,⟨⟨Z319,Z3829,Z319,Z319⟩,⟨Z1410,(R (R (R Z5295 u15 15) u79 79) u106 106),Z1410,Z1410⟩,⟨(R u109 Z2320 109),Z5859,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2972,(R Z7245 u28 28),Z2972,Z2972⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4242 u15 15) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5398 u106 106) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6208 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3084,(R (R Z7617 u44 44) u64 64),Z3084,Z3084⟩⟩,⟨⟨Z1030,Z4600,Z1030,Z1030⟩,⟨Z1865,Z5550,Z1865,Z1865⟩,⟨Z2677,(R Z6576 u44 44),Z2677,Z2677⟩,⟨(R Z3312 u96 96),(R Z7790 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1327,(R (R Z5244 u15 15) u79 79),Z1327,Z1327⟩,⟨(R Z2157 u44 44),(R Z5767 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u24 Z2844 24),Z6876,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3874,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1473 29),(R (R Z5311 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),Z5992,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3002,Z7374,Z3002,Z3002⟩⟩,⟨⟨Z926,Z4304,Z926,Z926⟩,⟨(R Z1763 u106 106),Z5427,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2577 49),Z6280,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3100,(R (R Z7705 u28 28) u44 44),Z3100,Z3100⟩⟩,⟨⟨Z1095,(R Z4672 u106 106),Z1095,Z1095⟩,⟨Z1935,Z5581,Z1935,Z1935⟩,⟨Z2743,(R Z6640 u44 44),Z2743,Z2743⟩,⟨Z3335,(R Z7819 u44 44),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1149 24),(R (R Z5199 u15 15) u79 79),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1973,Z5642,Z1973,Z1973⟩,⟨Z2774,(R Z6708 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1355,(R (R (R Z5264 u15 15) u79 79) u96 96),Z1355,Z1355⟩,⟨Z2230,Z5803,Z2230,Z2230⟩,⟨(R Z2889 u88 88),Z7028,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u12 Z521 12),(R (R Z4194 u15 15) u79 79),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1507 29),Z5337,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2496 49),Z6072,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3031,Z7531,Z3031,Z3031⟩⟩,⟨⟨Z971,Z4405,Z971,Z971⟩,⟨Z1822,Z5475,Z1822,Z1822⟩,⟨Z2628,Z6420,Z2628,Z2628⟩,⟨Z3196,Z7733,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1198 u88 88),(R (R (R Z5215 u15 15) u79 79) u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2033,(R Z5716 u96 96),Z2033,Z2033⟩,⟨Z2795,(R Z6830 u28 28),Z2795,Z2795⟩⟩,⟨⟨(R u78 Z282 78),Z3800,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1394,(R (R Z5283 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u45 Z2297 45),(R Z5834 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2950,(R Z7145 u44 44),Z2950,Z2950⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R Z4222 u15 15) u79 79) u103 103),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1592 93),(R Z5377 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),Z6148,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3050,(R Z7563 u64 64),Z3050,Z3050⟩⟩,⟨⟨Z999,(R Z4548 u96 96),Z999,Z999⟩,⟨Z1853,Z5507,Z1853,Z1853⟩,⟨Z2665,(R Z6528 u28 28),Z2665,Z2665⟩,⟨Z3246,Z7770,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3619,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 (R Z1227 u8 8) 24),(R (R Z5231 u15 15) u79 79),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u45 Z2084 45),(R (R Z5744 u96 96) u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2822,Z6857,Z2822,Z2822⟩⟩,⟨⟨(R u72 Z332 72),Z3848,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1443,(R (R Z5299 u15 15) u79 79),Z1443,Z1443⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5869,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z2983,Z7284,Z2983,Z2983⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4250 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1730,Z5404,Z1730,Z1730⟩,⟨(R u113 Z2550 113),Z6224,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3088,(R Z7688 u28 28),Z3088,Z3088⟩⟩,⟨⟨(R Z1037 u88 88),Z4620,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1869,(R (R Z5559 u103 103) u106 106),Z1869,Z1869⟩,⟨Z2681,Z6592,Z2681,Z2681⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7799 u44 44),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3690,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1331 u28 28),(R (R Z5248 u15 15) u79 79),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R Z2162 u44 44),Z5775,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2852,(R Z6925 u44 44),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z415 1),Z3879,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1483 29),Z5317,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),(R Z6003 u44 44),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3006,(R (R Z7382 u44 44) u64 64),Z3006,Z3006⟩⟩,⟨⟨Z930,(R Z4326 u96 96),Z930,Z930⟩,⟨Z1786,(R Z5436 u106 106),Z1786,Z1786⟩,⟨(R u49 Z2587 49),(R Z6292 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3104,(R (R Z7711 u28 28) u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u24 Z1108 24),Z4692,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1941,(R Z5598 u96 96),Z1941,Z1941⟩,⟨Z2750,(R (R Z6652 u44 44) u64 64),Z2750,Z2750⟩,⟨Z3353,(R Z7825 u44 44),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3373,Z7833,(R u1 Z6 1)⟩,⟨Z1131,Z4712,Z1131,Z1131⟩,⟨Z1951,(R Z5618 u106 106),Z1951,Z1951⟩,⟨Z2756,(R Z6672 u64 64),Z2756,Z2756⟩⟩,⟨⟨(R u12 Z161 12),Z3716,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1342,(R (R (R Z5253 u15 15) u79 79) u112 112),Z1342,Z1342⟩,⟨Z2206,Z5784,Z2206,Z2206⟩,⟨Z2867,(R Z6952 u44 44),Z2867,Z2867⟩⟩,⟨⟨(R Z455 u77 77),Z3885,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1489 93),Z5323,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6020,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3015,(R Z7490 u28 28),Z3015,Z3015⟩⟩,⟨⟨Z936,(R Z4344 u106 106),Z936,Z936⟩,⟨Z1800,Z5445,Z1800,Z1800⟩,⟨(R u113 Z2602 113),Z6372,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7716 u28 28) u44 44),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1165,(R (R Z5204 u15 15) u79 79),Z1165,Z1165⟩,⟨Z1983,(R (R Z5658 u96 96) u112 112),Z1983,Z1983⟩,⟨Z2779,Z6742,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z239 65),Z3764,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1360,(R (R (R Z5269 u15 15) u79 79) u103 103),Z1360,Z1360⟩,⟨Z2238,Z5813,Z2238,Z2238⟩,⟨(R u49 Z2895 49),Z7064,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z558,(R (R Z4204 u15 15) u79 79),Z558,Z558⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5343,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2505 49),Z6092,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3037,Z7542,Z3037,Z3037⟩⟩,⟨⟨Z983,Z4506,Z983,Z983⟩,⟨Z1831,Z5480,Z1831,Z1831⟩,⟨Z2650,Z6440,Z2650,Z2650⟩,⟨Z3208,Z7742,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1205 24),(R (R Z5220 u15 15) u79 79),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2042,(R (R (R Z5727 u96 96) u103 103) u112 112),Z2042,Z2042⟩,⟨Z2803,(R (R Z6838 u28 28) u64 64),Z2803,Z2803⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z3813,(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1402,(R (R (R Z5288 u15 15) u79 79) u103 103),Z1402,Z1402⟩,⟨(R u45 Z2312 45),(R (R Z5846 u106 106) u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2962,(R Z7162 u64 64),Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R (R Z4228 u15 15) u79 79) u106 106),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5383 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,(R Z6168 u64 64),Z2522,Z2522⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z7598 u44 44),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z1017,(R Z4560 u103 103),Z1017,Z1017⟩,⟨Z1858,Z5528,Z1858,Z1858⟩,⟨Z2670,Z6548,Z2670,Z2670⟩,⟨Z3261,(R Z7779 u44 44),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1287 93),(R (R (R Z5236 u15 15) u79 79) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),(R Z5752 u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2836 u103 103),(R Z6864 u44 44),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3856,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1463 u76 76),(R (R (R Z5304 u15 15) u79 79) u112 112),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2334 45),Z5956,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2994,Z7328,Z2994,Z2994⟩⟩,⟨⟨Z906,Z4280,Z906,Z906⟩,⟨Z1737,Z5412,Z1737,Z1737⟩,⟨(R u113 Z2555 113),(R Z6252 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3093,(R (R Z7696 u28 28) u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4640 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1886 45),Z5573,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2714 113),Z6612,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3321,Z7804,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3385,Z7844,(R u65 Z19 65)⟩,⟨(R Z1142 u88 88),Z4720,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1961,(R Z5626 u103 103),Z1961,Z1961⟩,⟨Z2764,Z6683,Z2764,Z2764⟩⟩,⟨⟨Z177,Z3733,Z177,Z177⟩,⟨Z1346,(R (R Z5257 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2219,Z5788,Z2219,Z2219⟩,⟨Z2872,(R Z6994 u44 44),Z2872,Z2872⟩⟩,⟨⟨(R u78 Z491 78),(R Z3946 u106 106),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1495 93),(R Z5329 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6036,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3021,(R Z7514 u28 28),Z3021,Z3021⟩⟩,⟨⟨Z959,Z4359,Z959,Z959⟩,⟨(R Z1813 u103 103),Z5464,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2612 113),Z6388,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3158,(R (R Z7722 u28 28) u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1190,(R (R Z5208 u15 15) u79 79),Z1190,Z1190⟩,⟨Z1995,(R Z5681 u103 103),Z1995,Z1995⟩,⟨Z2783,(R Z6799 u44 44),Z2783,Z2783⟩⟩,⟨⟨Z266,Z3773,Z266,Z266⟩,⟨(R Z1381 u28 28),(R (R Z5276 u15 15) u79 79),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2276,(R (R (R Z5818 u103 103) u106 106) u112 112),Z2276,Z2276⟩,⟨(R u113 Z2928 113),(R Z7100 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4210 u15 15) u79 79) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1554 29),Z5359,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),Z6116,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3043,(R Z7546 u44 44),Z3043,Z3043⟩⟩,⟨⟨Z988,(R Z4520 u96 96),Z988,Z988⟩,⟨Z1846,Z5496,Z1846,Z1846⟩,⟨Z2654,(R Z6500 u28 28),Z2654,Z2654⟩,⟨Z3229,(R Z7749 u44 44),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3594,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1212 24),(R (R (R Z5224 u15 15) u79 79) u96 96),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2056 u8 8),(R (R (R Z5733 u96 96) u106 106) u112 112),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2808,Z6842,Z2808,Z2808⟩⟩,⟨⟨(R u78 Z293 78),Z3823,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1407,(R (R (R Z5292 u15 15) u79 79) u106 106),Z1407,Z1407⟩,⟨(R u109 Z2316 109),(R Z5851 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2968,(R Z7172 u64 64),Z2968,Z2968⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4236 u15 15) u79 79) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5389,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),Z6196,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3081,(R Z7612 u44 44),Z3081,Z3081⟩⟩,⟨⟨Z1024,Z4586,Z1024,Z1024⟩,⟨Z1862,Z5542,Z1862,Z1862⟩,⟨Z2674,Z6564,Z2674,Z2674⟩,⟨Z3295,Z7783,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1304,(R (R Z5241 u15 15) u79 79),Z1304,Z1304⟩,⟨Z2153,Z5758,Z2153,Z2153⟩,⟨Z2840,(R (R Z6868 u44 44) u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z392 72),Z3864,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u29 Z1469 29),(R (R Z5308 u15 15) u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5976,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z2998 u106 106),(R (R Z7352 u28 28) u64 64),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z922,(R Z4293 u112 112),Z922,Z922⟩,⟨(R Z1760 u106 106),Z5421,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2574,(R Z6268 u44 44),Z2574,Z2574⟩,⟨Z3097,(R Z7700 u28 28),Z3097,Z3097⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4660 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,(R Z5577 u112 112),Z1924,Z1924⟩,⟨Z2734,(R Z6628 u64 64),Z2734,Z2734⟩,⟨Z3328,(R Z7814 u64 64),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1146,(R (R Z5196 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1969,(R Z5636 u106 106),Z1969,Z1969⟩,⟨Z2771,Z6696,Z2771,Z2771⟩⟩,⟨⟨(R Z191 u76 76),Z3739,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1350,(R (R (R (R Z5261 u15 15) u79 79) u96 96) u106 106),Z1350,Z1350⟩,⟨Z2224,(R (R Z5797 u106 106) u112 112),Z2224,Z2224⟩,⟨Z2880,(R Z7015 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4189 u15 15) u79 79),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1502 29),Z5334,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2493 49),(R Z6060 u28 28),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3028,(R (R Z7521 u28 28) u64 64),Z3028,Z3028⟩⟩,⟨⟨Z968,Z4382,Z968,Z968⟩,⟨Z1818,Z5471,Z1818,Z1818⟩,⟨(R u113 Z2616 113),(R Z6408 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R Z3181 u64 64),(R (R Z7729 u28 28) u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3550,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1195 u88 88),(R (R Z5212 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2001,(R Z5701 u112 112),Z2001,Z2001⟩,⟨Z2787,(R Z6811 u44 44),Z2787,Z2787⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3795,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1389,(R (R (R Z5280 u15 15) u79 79) u112 112),Z1389,Z1389⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5826 u103 103),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2946,(R Z7136 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z4216 u15 15) u79 79),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1566 29),(R Z5374 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2513 113),Z6136,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3047,(R Z7556 u64 64),Z3047,Z3047⟩⟩,⟨⟨Z993,(R Z4538 u96 96),Z993,Z993⟩,⟨Z1850,(R Z5500 u112 112),Z1850,Z1850⟩,⟨Z2662,(R Z6516 u28 28),Z2662,Z2662⟩,⟨(R Z3235 u64 64),Z7761,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3615,Z87,Z87⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R (R Z5228 u15 15) u79 79) u106 106),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u72 Z2075 72),(R (R Z5737 u96 96) u106 106),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2817,Z6850,Z2817,Z2817⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3830,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1411,(R (R (R Z5296 u15 15) u79 79) u106 106),Z1411,Z1411⟩,⟨(R u109 Z2322 109),Z5860,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2973,(R (R Z7247 u28 28) u64 64),Z2973,Z2973⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4244 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,(R Z5399 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2531 49),Z6212,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3085,(R Z7622 u64 64),Z3085,Z3085⟩⟩,⟨⟨Z1031,Z4608,Z1031,Z1031⟩,⟨Z1866,(R Z5554 u112 112),Z1866,Z1866⟩,⟨Z2678,Z6580,Z2678,Z2678⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7793 u64 64),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3677,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1328 u28 28),(R (R Z5245 u15 15) u79 79),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2158 u44 44),(R Z5770 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2846,(R Z6877 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z406,Z3875,Z406,Z406⟩,⟨(R u29 Z1475 29),(R (R Z5312 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2384 45),Z5996,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3003,(R Z7376 u64 64),Z3003,Z3003⟩⟩,⟨⟨Z927,Z4308,Z927,Z927⟩,⟨Z1765,(R Z5432 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z6284,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3101,(R Z7706 u28 28),Z3101,Z3101⟩⟩,⟨⟨(R u24 Z1096 24),(R Z4676 u112 112),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1936,Z5585,Z1936,Z1936⟩,⟨Z2744,(R Z6644 u44 44),Z2744,Z2744⟩,⟨Z3339,(R Z7820 u44 44),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1154 24),(R (R (R Z5200 u15 15) u79 79) u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1974,(R Z5644 u112 112),Z1974,Z1974⟩,⟨Z2775,(R Z6709 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z226 65),Z3760,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1356,(R (R (R Z5265 u15 15) u79 79) u96 96),Z1356,Z1356⟩,⟨Z2232,(R Z5807 u112 112),Z2232,Z2232⟩,⟨(R Z2890 u88 88),Z7029,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4196 u15 15) u79 79),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1509 29),Z5338,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2498 49),(R Z6076 u44 44),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3032,(R Z7532 u44 44),Z3032,Z3032⟩⟩,⟨⟨Z979,Z4406,Z979,Z979⟩,⟨Z1824,(R Z5476 u112 112),Z1824,Z1824⟩,⟨Z2645,(R Z6424 u44 44),Z2645,Z2645⟩,⟨Z3199,(R Z7734 u44 44),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3569,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1199 u88 88),(R (R Z5216 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2035,(R (R Z5717 u96 96) u103 103),Z2035,Z2035⟩,⟨Z2796,(R (R Z6832 u28 28) u44 44),Z2796,Z2796⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z3803,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1395,(R (R Z5284 u15 15) u79 79),Z1395,Z1395⟩,⟨(R u45 Z2298 45),(R Z5840 u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2952,(R Z7151 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R (R Z4223 u15 15) u79 79) u103 103),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1594 93),Z5378,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2517 113),Z6152,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3051,(R Z7582 u28 28),Z3051,Z3051⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4552 u96 96),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1854,Z5515,Z1854,Z1854⟩,⟨Z2666,(R (R Z6532 u28 28) u64 64),Z2666,Z2666⟩,⟨Z3254,(R Z7775 u64 64),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,(R (R Z5232 u15 15) u79 79),Z1254,Z1254⟩,⟨(R u45 Z2090 45),(R (R Z5745 u96 96) u112 112),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2828,Z6858,Z2828,Z2828⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3850,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1448,(R (R Z5300 u15 15) u79 79),Z1448,Z1448⟩,⟨Z2329,Z5874,Z2329,Z2329⟩,⟨Z2985,Z7285,Z2985,Z2985⟩⟩,⟨⟨Z883,(R (R Z4252 u15 15) u79 79),Z883,Z883⟩,⟨Z1733,Z5406,Z1733,Z1733⟩,⟨(R u113 Z2551 113),Z6228,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3089,(R Z7689 u28 28),Z3089,Z3089⟩⟩,⟨⟨(R Z1038 u88 88),(R (R Z4624 u103 103) u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1870,(R Z5562 u103 103),Z1870,Z1870⟩,⟨(R u49 Z2682 49),Z6596,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3317,(R Z7800 u44 44),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1333 u28 28),(R (R Z5249 u15 15) u79 79),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2189,Z5777,Z2189,Z2189⟩,⟨(R u24 Z2853 24),Z6929,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1484 93),Z5318,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2396 45),(R Z6004 u44 44),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3008,(R Z7387 u64 64),Z3008,Z3008⟩⟩,⟨⟨Z931,Z4330,Z931,Z931⟩,⟨Z1787,Z5437,Z1787,Z1787⟩,⟨(R u49 Z2588 49),Z6352,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3105,(R (R Z7712 u28 28) u44 44),Z3105,Z3105⟩⟩,⟨⟨(R u24 Z1111 24),(R Z4694 u112 112),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1943,(R (R Z5603 u96 96) u112 112),Z1943,Z1943⟩,⟨Z2751,Z6656,Z2751,Z2751⟩,⟨Z3357,(R (R Z7826 u44 44) u64 64),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3375,Z7835,(R u1 Z8 1)⟩,⟨Z1138,Z4713,Z1138,Z1138⟩,⟨Z1953,Z5619,Z1953,Z1953⟩,⟨Z2757,Z6676,Z2757,Z2757⟩⟩,⟨⟨(R Z164 u8 8),Z3719,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1343,(R (R Z5254 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2209,Z5785,Z2209,Z2209⟩,⟨Z2868,(R (R Z6985 u28 28) u44 44),Z2868,Z2868⟩⟩,⟨⟨Z459,Z3886,Z459,Z459⟩,⟨(R u93 Z1490 93),Z5324,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6024,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3017,Z7493,Z3017,Z3017⟩⟩,⟨⟨Z941,Z4353,Z941,Z941⟩,⟨Z1801,Z5448,Z1801,Z1801⟩,⟨(R u113 Z2603 113),(R Z6376 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7717 u28 28) u44 44) u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,(R (R Z5205 u15 15) u79 79),Z1167,Z1167⟩,⟨Z1984,(R Z5667 u112 112),Z1984,Z1984⟩,⟨Z2780,Z6774,Z2780,Z2780⟩⟩,⟨⟨(R Z244 u77 77),Z3765,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1374,(R (R (R Z5272 u15 15) u79 79) u112 112),Z1374,Z1374⟩,⟨Z2239,Z5814,Z2239,Z2239⟩,⟨(R u49 Z2901 49),(R Z7067 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4206 u15 15) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1535 93),(R Z5345 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),Z6096,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3038,Z7543,Z3038,Z3038⟩⟩,⟨⟨Z984,Z4510,Z984,Z984⟩,⟨Z1834,(R (R Z5489 u106 106) u112 112),Z1834,Z1834⟩,⟨Z2651,Z6444,Z2651,Z2651⟩,⟨Z3209,Z7743,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3578,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1206 24),(R (R Z5221 u15 15) u79 79),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2044,(R (R Z5728 u96 96) u103 103),Z2044,Z2044⟩,⟨Z2804,Z6839,Z2804,Z2804⟩⟩,⟨⟨(R u72 Z289 72),Z3816,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1403,(R (R (R Z5289 u15 15) u79 79) u103 103),Z1403,Z1403⟩,⟨(R u109 Z2313 109),(R Z5847 u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2963,Z7165,Z2963,Z2963⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R Z4232 u15 15) u79 79),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5386,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z6180,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R Z7604 u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z1018,Z4573,Z1018,Z1018⟩,⟨Z1859,Z5529,Z1859,Z1859⟩,⟨Z2671,Z6552,Z2671,Z2671⟩,⟨Z3263,(R Z7780 u44 44),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3641,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1292 93),(R (R Z5238 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2144,(R Z5753 u103 103),Z2144,Z2144⟩,⟨(R Z2837 u103 103),(R Z6865 u44 44),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u72 Z386 72),Z3857,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R Z1464 u76 76) u96 96),(R (R (R Z5305 u15 15) u79 79) u112 112),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u45 Z2335 45),Z5960,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z2995 u106 106),(R (R Z7346 u28 28) u44 44),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z907,(R Z4281 u103 103),Z907,Z907⟩,⟨Z1750,Z5413,Z1750,Z1750⟩,⟨(R u113 Z2556 113),Z6256,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3094,(R Z7697 u28 28),Z3094,Z3094⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4644 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),Z5574,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),Z6616,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3325,Z7808,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3427,Z7846,(R u65 Z20 65)⟩,⟨(R Z1143 u88 88),Z4732,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1962,(R (R Z5627 u103 103) u112 112),Z1962,Z1962⟩,⟨Z2768,Z6684,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z179 72),Z3735,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1347,(R (R (R Z5258 u15 15) u79 79) u96 96),Z1347,Z1347⟩,⟨Z2220,(R (R Z5791 u103 103) u112 112),Z2220,Z2220⟩,⟨Z2874,(R Z7000 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u78 Z502 78),Z3950,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1497 93),Z5330,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),Z6040,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3023,(R (R Z7515 u28 28) u44 44),Z3023,Z3023⟩⟩,⟨⟨Z960,Z4362,Z960,Z960⟩,⟨(R Z1814 u103 103),(R Z5465 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2613 113),Z6392,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3176,(R Z7725 u28 28),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3545,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1192,(R (R Z5209 u15 15) u79 79),Z1192,Z1192⟩,⟨Z1996,(R Z5683 u103 103),Z1996,Z1996⟩,⟨Z2784,Z6801,Z2784,Z2784⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3774,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R Z1382 u28 28),(R (R (R Z5277 u15 15) u79 79) u103 103),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z5819 u103 103) u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u113 Z2933 113),(R Z7106 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R (R Z4211 u15 15) u79 79) u96 96),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1555 29),(R Z5363 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),Z6120,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3044,(R Z7547 u44 44),Z3044,Z3044⟩⟩,⟨⟨Z989,(R (R Z4524 u96 96) u103 103),Z989,Z989⟩,⟨Z1847,Z5497,Z1847,Z1847⟩,⟨Z2659,(R Z6504 u28 28),Z2659,Z2659⟩,⟨(R Z3232 u64 64),(R Z7751 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1214 24),(R (R Z5225 u15 15) u79 79),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2068,(R (R Z5734 u96 96) u106 106),Z2068,Z2068⟩,⟨Z2809,(R Z6847 u64 64),Z2809,Z2809⟩⟩,⟨⟨Z300,Z3824,Z300,Z300⟩,⟨Z1408,(R (R (R (R Z5293 u15 15) u79 79) u106 106) u112 112),Z1408,Z1408⟩,⟨(R u109 Z2318 109),(R Z5852 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2969,Z7207,Z2969,Z2969⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4238 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5393 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z6200,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3082,(R Z7613 u44 44),Z3082,Z3082⟩⟩,⟨⟨Z1025,(R Z4592 u103 103),Z1025,Z1025⟩,⟨Z1863,(R Z5543 u103 103),Z1863,Z1863⟩,⟨Z2675,(R Z6568 u64 64),Z2675,Z2675⟩,⟨Z3301,(R Z7786 u64 64),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1307,(R (R (R Z5242 u15 15) u79 79) u112 112),Z1307,Z1307⟩,⟨Z2154,Z5760,Z2154,Z2154⟩,⟨Z2841,(R Z6873 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3866,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1471 29),(R (R Z5309 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5980,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z2999,(R Z7363 u44 44),Z2999,Z2999⟩⟩,⟨⟨Z923,Z4297,Z923,Z923⟩,⟨Z1761,Z5425,Z1761,Z1761⟩,⟨Z2575,Z6272,Z2575,Z2575⟩,⟨Z3098,(R Z7702 u28 28),Z3098,Z3098⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4664 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1928,(R Z5578 u112 112),Z1928,Z1928⟩,⟨Z2736,(R Z6632 u44 44),Z2736,Z2736⟩,⟨Z3331,(R Z7816 u64 64),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3437,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z5197 u15 15) u79 79) u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1971,(R Z5637 u106 106),Z1971,Z1971⟩,⟨Z2772,(R Z6700 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z195 1),Z3756,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1353,(R (R (R Z5262 u15 15) u79 79) u96 96),Z1353,Z1353⟩,⟨Z2225,(R Z5799 u106 106),Z2225,Z2225⟩,⟨Z2883,(R Z7017 u44 44),Z2883,Z2883⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4190 u15 15) u79 79),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1504 29),(R Z5335 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2494 49),Z6064,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3029,Z7523,Z3029,Z3029⟩⟩,⟨⟨Z969,Z4384,Z969,Z969⟩,⟨Z1819,Z5472,Z1819,Z1819⟩,⟨(R u113 Z2617 113),Z6412,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R Z3182 u64 64),(R (R Z7731 u28 28) u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1196 u88 88),(R (R Z5213 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2030,(R Z5711 u96 96),Z2030,Z2030⟩,⟨Z2789,Z6812,Z2789,Z2789⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z3797,(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1391,(R (R Z5281 u15 15) u79 79),Z1391,Z1391⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5827 u103 103),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z2947,(R Z7138 u44 44),Z2947,Z2947⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z4218 u15 15) u79 79),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1568 29),(R Z5375 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),Z6140,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3048,Z7558,Z3048,Z3048⟩⟩,⟨⟨(R u24 Z995 24),(R Z4540 u96 96),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1851,(R Z5501 u112 112),Z1851,Z1851⟩,⟨Z2663,(R Z6520 u28 28),Z2663,Z2663⟩,⟨Z3242,(R Z7762 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z88,Z3616,Z88,Z88⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R Z5229 u15 15) u79 79),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R (R Z2077 u103 103) u112 112),(R (R Z5738 u96 96) u112 112),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2818,(R Z6855 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R Z323 u8 8),Z3843,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1412,(R (R (R Z5297 u15 15) u79 79) u106 106),Z1412,Z1412⟩,⟨(R u109 Z2323 109),(R Z5864 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2976,Z7269,Z2976,Z2976⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4246 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1723,(R Z5401 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2532 49),Z6216,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3086,Z7625,Z3086,Z3086⟩⟩,⟨⟨Z1035,Z4612,Z1035,Z1035⟩,⟨Z1867,Z5555,Z1867,Z1867⟩,⟨Z2679,Z6584,Z2679,Z2679⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7797 u44 44),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1329 u28 28),(R (R Z5246 u15 15) u79 79),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R Z2159 u44 44),(R Z5772 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u24 Z2847 24),(R Z6880 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u1 Z408 1),Z3876,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1476 29),Z5313,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2385 45),Z6000,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3004,(R Z7378 u44 44),Z3004,Z3004⟩⟩,⟨⟨Z928,Z4314,Z928,Z928⟩,⟨Z1770,Z5434,Z1770,Z1770⟩,⟨(R u49 Z2579 49),Z6288,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3102,(R Z7707 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u24 Z1106 24),Z4680,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1937,(R Z5591 u106 106),Z1937,Z1937⟩,⟨Z2748,(R Z6648 u44 44),Z2748,Z2748⟩,⟨Z3351,(R (R Z7822 u44 44) u64 64),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1155 24),(R (R (R Z5201 u15 15) u79 79) u106 106),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1975,(R Z5645 u112 112),Z1975,Z1975⟩,⟨Z2776,(R Z6712 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z227 65),Z3761,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1357,(R (R (R Z5266 u15 15) u79 79) u96 96),Z1357,Z1357⟩,⟨Z2233,(R Z5809 u112 112),Z2233,Z2233⟩,⟨(R Z2891 u88 88),(R Z7033 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z528,(R (R Z4198 u15 15) u79 79),Z528,Z528⟩,⟨(R u93 Z1531 93),Z5339,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2499 49),Z6080,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3033,(R Z7539 u44 44),Z3033,Z3033⟩⟩,⟨⟨Z980,Z4408,Z980,Z980⟩,⟨Z1825,Z5477,Z1825,Z1825⟩,⟨Z2646,Z6428,Z2646,Z2646⟩,⟨Z3205,Z7735,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3570,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1200,(R (R (R Z5217 u15 15) u79 79) u112 112),Z1200,Z1200⟩,⟨Z2036,(R Z5721 u96 96),Z2036,Z2036⟩,⟨Z2797,(R Z6833 u28 28),Z2797,Z2797⟩⟩,⟨⟨(R u72 Z285 72),Z3806,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1396,(R (R (R (R Z5285 u15 15) u79 79) u103 103) u106 106),Z1396,Z1396⟩,⟨(R u45 Z2302 45),(R Z5842 u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2956,(R Z7154 u44 44),Z2956,Z2956⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R (R Z4224 u15 15) u79 79) u103 103),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5379,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2518 113),Z6156,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3052,(R Z7585 u28 28),Z3052,Z3052⟩⟩,⟨⟨(R u24 Z1002 24),Z4554,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1855,(R Z5516 u112 112),Z1855,Z1855⟩,⟨Z2667,Z6536,Z2667,Z2667⟩,⟨Z3258,(R Z7776 u44 44),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1255 29),(R (R Z5233 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2096 45),(R (R Z5746 u96 96) u112 112),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2831,Z6860,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z380 72),Z3852,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1454,(R (R Z5301 u15 15) u79 79),Z1454,Z1454⟩,⟨(R u45 Z2330 45),(R Z5910 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2987,(R Z7286 u64 64),Z2987,Z2987⟩⟩,⟨⟨Z894,Z4274,Z894,Z894⟩,⟨Z1734,Z5407,Z1734,Z1734⟩,⟨(R u113 Z2552 113),(R Z6232 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3090,(R (R Z7690 u28 28) u44 44),Z3090,Z3090⟩⟩,⟨⟨Z1039,(R Z4628 u103 103),Z1039,Z1039⟩,⟨Z1871,(R Z5565 u103 103),Z1871,Z1871⟩,⟨(R u49 Z2687 49),(R Z6600 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3318,(R Z7801 u44 44),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1335,(R (R (R Z5250 u15 15) u79 79) u103 103),Z1335,Z1335⟩,⟨Z2203,Z5778,Z2203,Z2203⟩,⟨(R u24 Z2856 24),(R Z6931 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1485 93),(R Z5319 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2420 109),Z6008,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3009,Z7389,Z3009,Z3009⟩⟩,⟨⟨Z932,Z4331,Z932,Z932⟩,⟨Z1788,(R Z5438 u112 112),Z1788,Z1788⟩,⟨(R u49 Z2589 49),(R Z6360 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7713 u28 28) u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1114,(R Z4696 u112 112),Z1114,Z1114⟩,⟨Z1945,(R Z5606 u96 96),Z1945,Z1945⟩,⟨Z2753,Z6660,Z2753,Z2753⟩,⟨Z3359,(R (R Z7829 u44 44) u64 64),Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38101 ok38101)
