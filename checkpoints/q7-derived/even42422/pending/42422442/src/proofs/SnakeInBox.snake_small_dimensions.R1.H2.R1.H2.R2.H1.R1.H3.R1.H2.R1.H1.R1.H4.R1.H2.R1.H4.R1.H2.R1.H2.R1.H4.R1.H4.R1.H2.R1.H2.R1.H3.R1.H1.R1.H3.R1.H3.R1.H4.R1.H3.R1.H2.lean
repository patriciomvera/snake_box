import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s41184 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 7305658325498614562824) (lf 57349)) (node (lf 90673421238057828838834188) (lf 7895918118056491204636) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449731087) (lf 864786797509853228) (lf 7449731087) (lf 7449731087)) (node (lf 15772246187) (lf 8855401037858544992332) (lf 15772246187) (lf 15772246187))) (node (node (lf 42334217805837) (lf 1080953531236483100) (lf 8781316789903305113614) (lf 42334217805837)) (node (lf 12148170899) (lf 7822338307344378200092) (lf 12148170899) (lf 12148170899)) (node (lf 103366625961301253300994070) (lf 105565331505198) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584210993) (lf 1130531058946473992) (lf 7584210993) (lf 7584210993))) (node (node (lf 963857191810515078) (lf 1008900885470511148) (lf 7305658333195195957270) (lf 963857191810515078)) (node (lf 16980123837) (lf 1080962877219536926) (lf 16980123837) (lf 16980123837)) (node (lf 6510321749) (lf 963880283500363848) (lf 6510321749) (lf 6510321749)) (node (lf 7986815065) (lf 1130494776001740822) (lf 7986815065) (lf 7986815065))) (node (node (lf 1351717) (lf 138551351017539) (lf 9003074054247129382960) (lf 1351717)) (node (lf 48933166964805) (lf 900815594260594734) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852597349) (lf 1135030263614505056) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 972885279906660420) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 8707836055084459556872) (lf 2483134469)) (node (lf 26941189316623) (lf 810742501396021276) (lf 26941189316623) (lf 26941189316623)) (node (lf 925773) (lf 900819992575541292) (lf 925773) (lf 925773)) (node (lf 132507057873069) (lf 1080987063388209230) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 96217938911371) (lf 105563720015902) (lf 9076536752677232869390) (lf 96217938911371)) (node (lf 1098977826827436180) (lf 8855446047466539712540) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076770979996205891734) (lf 1080969475363045422) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913395) (lf 792718755963994124) (lf 7986913395) (lf 7986913395))) (node (node (lf 253979) (lf 1080971124630487086) (lf 9076545771971115532324) (lf 253979)) (node (lf 12819292319) (lf 954868684722700318) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 139650057355342) (lf 14832803997) (lf 14832803997)) (node (lf 14020088513050675347516) (lf 1130494776941264932) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1324114368157466630) (lf 112163272900684) (lf 8781695132953935151192) (lf 1324114368157466630)) (node (lf 5973286921) (lf 117659959361622) (lf 5973286921) (lf 5973286921)) (node (lf 16443547845) (lf 1008918479602712652) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 1130533262130511942) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 6051207673089068548108) (lf 11208302727)) (node (lf 131403384971431) (lf 8264925057125391384604) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 9298059827641410191404) (lf 1744981) (lf 1744981)) (node (lf 9298240007368015970476) (lf 9298239994716249522262) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 401421) (lf 94569275613228) (lf 8560262105793049591822) (lf 401421)) (node (lf 516157) (lf 1134999475678314526) (lf 516157) (lf 516157)) (node (lf 794713) (lf 1080959575597367342) (lf 794713) (lf 794713)) (node (lf 134706483601589) (lf 738675560569667598) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12684861581) (lf 139650057658494) (lf 8560181053094384680996) (lf 12684861581)) (node (lf 1663171) (lf 8855355976573503766558) (lf 1663171) (lf 1663171)) (node (lf 17114603743) (lf 12886392910) (lf 17114603743) (lf 17114603743)) (node (lf 17114783967) (lf 1130522264866586662) (lf 17114783967) (lf 17114783967))) (node (node (lf 128104447402149) (lf 138546787237955) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262138234951729288) (lf 954873083440300104) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577798375) (lf 1080981571198910550) (lf 16577798375) (lf 16577798375)) (node (lf 3506491) (lf 1130538761970434152) (lf 3506491) (lf 3506491)))) (node (node (node (lf 109962438189190) (lf 98966516031516) (lf 8781442889593360089100) (lf 109962438189190)) (node (lf 97318524526761) (lf 1008906382558887964) (lf 97318524526761) (lf 97318524526761)) (node (lf 134705007206597) (lf 8855401020266358947884) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192058031) (lf 738675560167014408) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 98966516703378) (lf 138549740724348) (lf 9002749779680795328532) (lf 98966516703378)) (node (lf 1564843) (lf 7379481342685233922078) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 9372080992216517935150) (lf 1827037) (lf 1827037)) (node (lf 140204310421719) (lf 1130537656418992142) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15100797085) (lf 109964250579016) (lf 7305793455477668479024) (lf 15100797085)) (node (lf 1630279) (lf 9371909846634584522782) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 1008918478931624012) (lf 1925349) (lf 1925349)) (node (lf 138554573062336) (lf 1130522265537675312) (lf 138554573062336) (lf 138554573062336))) (node (node (lf 11745468587) (lf 1135039058432458864) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 131952670539854) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388489) (lf 9298113886230101524552) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375445) (lf 6051171642093026263048) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335431) (lf 3228003) (lf 7305793433487435923464) (lf 1335431)) (node (lf 97318390243469) (lf 9371657643955939688476) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510207053) (lf 8264925065921484406828) (lf 6510207053) (lf 6510207053)) (node (lf 68726792478797) (lf 9371954907919625748556) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552966797) (lf 1135014318951071772) (lf 7305586271203111387150) (lf 112711552966797)) (node (lf 16308920467) (lf 9298077833243826683932) (lf 16308920467) (lf 16308920467)) (node (lf 135804653084887) (lf 954863188238303278) (lf 135804653084887) (lf 135804653084887)) (node (lf 7584161841) (lf 1130534357481406472) (lf 7584161841) (lf 7584161841))) (node (node (lf 1543675913) (lf 1135014320024813612) (lf 8781442895090918227990) (lf 1543675913)) (node (lf 12684992669) (lf 900819991636017182) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 1144024268595511368) (lf 6241820749) (lf 6241820749)) (node (lf 958569) (lf 891797948437413910) (lf 958569) (lf 958569))) (node (node (lf 10773348923200854310916) (lf 918844288233209928) (lf 7969885260326791331908) (lf 10773348923200854310916)) (node (lf 7047028807) (lf 1080959579355742254) (lf 7047028807) (lf 7047028807)) (node (lf 7315693637) (lf 1144052856032051324) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 1062957274601717828) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3309943) (lf 6051171644292049518604) (lf 1105927)) (node (lf 91276186993368266130636814) (lf 7822194192156302082076) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12396716473472877428808) (lf 1008906383632629804) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 132507057823949) (lf 1144046255204073550) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 95667109314694) (lf 86866653634590) (lf 7231916388498450808846) (lf 95667109314694)) (node (lf 135801968418983) (lf 9372026939125384740892) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348821) (lf 7822320302841473335342) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662547) (lf 891797947766325260) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269907) (lf 12886376611) (lf 8560081973902582349860) (lf 1269907)) (node (lf 17114325151) (lf 1135012669817847838) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 1008923976355545174) (lf 1826911) (lf 1826911)) (node (lf 16980549869) (lf 1130512369127571492) (lf 16980549869) (lf 16980549869))) (node (node (lf 100616656707719) (lf 1080976073842098252) (lf 9076861052532334362712) (lf 100616656707719)) (node (lf 128106595147973) (lf 139650191917182) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 116561118134350) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 1130538759688732742) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3506559) (lf 9076473701182937939980) (lf 13355835527)) (node (lf 7010555477762724118670) (lf 100067639001116) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762974726248130400632900) (lf 8265060173910305767468) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826572574799) (lf 9372026976508780085344) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10134659219) (lf 13087801512) (lf 8781695092272004923406) (lf 10134659219)) (node (lf 516147) (lf 864785697058684958) (lf 516147) (lf 516147)) (node (lf 123709622509769) (lf 8855392014166615818286) (lf 123709622509769) (lf 123709622509769)) (node (lf 134705544077493) (lf 1130500273023090702) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1302559) (lf 13087801526) (lf 9076689887159191650340) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 963857187447881758) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587295) (lf 131954281726064) (lf 17114587295) (lf 17114587295)) (node (lf 17114833089) (lf 1130533259983028262) (lf 17114833089) (lf 17114833089))) (node (node (lf 97318121808009) (lf 1008922877850550356) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772262603) (lf 1135017068535447624) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 1135030264285593696) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 1130537662861443182) (lf 3195205) (lf 3195205)))) (node (node (node (lf 80396297311661228071944203) (lf 105563585798172) (lf 8781541968785162420236) (lf 80396297311661228071944203)) (node (lf 132503030849705) (lf 918839887569453084) (lf 132503030849705) (lf 132503030849705)) (node (lf 9003002018649834406084) (lf 9298167914032467279916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144046262788374758) (lf 792718755695558664) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 116560313417877) (lf 98967590559788) (lf 8781623037976501747732) (lf 116560313417877)) (node (lf 1466523) (lf 8264925058224903012382) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 138550680387708) (lf 1810587) (lf 1810587)) (node (lf 140204310323383) (lf 1130494775867523092) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15033680028) (lf 12885540899) (lf 8707755012281399296048) (lf 15033680028)) (node (lf 98531217821735768159698950) (lf 9298239963929923944478) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925351) (lf 116560447045710) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 1130533260654116912) (lf 3219847) (lf 3219847))) (node (node (lf 15772016811) (lf 1144046255204073539) (lf 15772016811) (lf 15772016811)) (node (lf 130305886822541) (lf 1080980470076670036) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080992019110461640) (lf 9371954905720602493000) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3359063) (lf 6493920521460625080328) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597579) (lf 3211625) (lf 8781532959386884407304) (lf 1597579)) (node (lf 130303739076749) (lf 105564391833628) (lf 130303739076749) (lf 130303739076749)) (node (lf 647241) (lf 900818893063913516) (lf 647241) (lf 647241)) (node (lf 68727060930605) (lf 1008922871206674510) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828892453707914) (lf 774708756708950046) (lf 6125057700878335901710) (lf 918828892453707914)) (node (lf 134702322573461) (lf 1080949679992717340) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164807) (lf 1135007173333450798) (lf 135804116164807) (lf 135804116164807)) (node (lf 16175194345) (lf 1130538755527983112) (lf 16175194345) (lf 16175194345))) (node (node (lf 5972877321) (lf 900827139535339566) (lf 9076861016248450646038) (lf 5972877321)) (node (lf 4228243487) (lf 963870386419318814) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 1008918478797406284) (lf 6241755165) (lf 6241755165)) (node (lf 1024123) (lf 1130531059885998102) (lf 1024123) (lf 1024123))) (node (node (lf 125906229502117) (lf 954873085252239432) (lf 8560262135479863541828) (lf 125906229502117)) (node (lf 57729259986953) (lf 109963243749448) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 963880284305670216) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 1130537660042870852) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543626759) (lf 3375485) (lf 8559928838321111941132) (lf 1543626759)) (node (lf 97318524510375) (lf 9297933718055750565916) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839151123) (lf 105564659630124) (lf 5839151123) (lf 5839151123)) (node (lf 132507057627309) (lf 8855446078252865290324) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1006739465) (lf 1008893184392585246) (lf 8781442890692871716878) (lf 1006739465)) (node (lf 135802505322647) (lf 100066833711134) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288983) (lf 918829986730311726) (lf 6510288983) (lf 6510288983)) (node (lf 16309182643) (lf 1130531059214909452) (lf 16309182643) (lf 16309182643))) (node (node (lf 51129237020685) (lf 112163273736268) (lf 9076590807967389319204) (lf 51129237020685)) (node (lf 1581245) (lf 7896107270340352737310) (lf 1581245) (lf 1581245)) (node (lf 6510338079) (lf 1080987067951743072) (lf 6510338079) (lf 6510338079)) (node (lf 9335178535360133824700) (lf 1130533259848810532) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 127005875364007) (lf 117653516173347) (lf 9076861061328427384936) (lf 127005875364007)) (node (lf 128106595147913) (lf 116561118822484) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 138551351017550) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 1130533263338471512) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7305658333200028598407) (lf 878288799225069596) (lf 7305649320498383061004) (lf 7305658333200028598407)) (node (lf 8781505959783715618958) (lf 1008905283047260188) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400518164) (lf 1008900880974069804) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826438324271) (lf 698134917183275016) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161207443) (lf 112161461657676) (lf 6051207677487115059220) (lf 14161207443)) (node (lf 417835) (lf 7822194193255813709854) (lf 417835) (lf 417835)) (node (lf 123159866687688) (lf 8855401021365870575662) (lf 123159866687688) (lf 123159866687688)) (node (lf 1103514964915290292) (lf 1130512367651176462) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10551960982613777399822) (lf 117660831891542) (lf 9002983975657512042532) (lf 10551960982613777399822)) (node (lf 117111747322053) (lf 1144001175227056158) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843423) (lf 109963377229896) (lf 1843423) (lf 1843423)) (node (lf 16980517089) (lf 1130538757541249062) (lf 16980517089) (lf 16980517089))) (node (node (lf 792726454291169416) (lf 1080987066810892384) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1679437) (lf 963882481718313036) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 1144052856703139964) (lf 15503777959) (lf 15503777959)) (node (lf 3162439) (lf 5460866824533992112136) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11476787339) (lf 85767142006812) (lf 9076770938758344933388) (lf 11476787339)) (node (lf 132504104607917) (lf 1080969474155085852) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002017000365523092) (lf 100067639148590) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144046262788341934) (lf 1130511267736879112) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 100615985488019) (lf 105564659540012) (lf 6493992586751244533782) (lf 100615985488019)) (node (lf 2056347) (lf 100067639017502) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 116561118920788) (lf 1826971) (lf 1826971)) (node (lf 1144050111280365750) (lf 1130512368053829652) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 303139) (lf 116561118134339) (lf 8781623053369664536624) (lf 303139)) (node (lf 127008023044231) (lf 105564660367404) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990891) (lf 1008922876978135124) (lf 1990891) (lf 1990891)) (node (lf 3449251) (lf 1130537658700693552) (lf 3449251) (lf 3449251))) (node (node (lf 59926672416811) (lf 1144052856904466556) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062962225558880396) (lf 1135024765116842070) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1080992019110232232) (lf 963882476215320652) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3539287) (lf 6493929528659879837704) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1409359877) (lf 3309933) (lf 8707754990291166740488) (lf 1409359877)) (node (lf 8707709976289488486540) (lf 1008898685977493532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510190665) (lf 1008905284121002028) (lf 6510190665) (lf 6510190665)) (node (lf 68726792233005) (lf 1008923970718318670) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3154370575) (lf 783713201077731358) (lf 7969732108252646506510) (lf 3154370575)) (node (lf 134702322458773) (lf 9298113862040845713436) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 105564793847854) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175177905) (lf 1130484879725854732) (lf 16175177905) (lf 16175177905))) (node (node (lf 729109) (lf 1008901980485435427) (lf 7969741127546529169444) (lf 729109)) (node (lf 12953575599) (lf 1144014371514466334) (lf 12953575599) (lf 12953575599)) (node (lf 16980386013) (lf 116560312827982) (lf 16980386013) (lf 16980386013)) (node (lf 2056435) (lf 1130534358420930582) (lf 2056435) (lf 2056435))) (node (node (lf 1368103) (lf 1135017070347386952) (lf 8707836089169320017990) (lf 1368103)) (node (lf 57730333745221) (lf 12886393000) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241445) (lf 1144024269400817736) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 1130522267014070342) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764917767) (lf 3473789) (lf 6051198665889813790732) (lf 4764917767)) (node (lf 97318524477583) (lf 7379481341585722294300) (lf 97318524477583) (lf 97318524477583)) (node (lf 16309215443) (lf 1080969475228827692) (lf 16309215443) (lf 16309215443)) (node (lf 139104127393965) (lf 9372026969911710318676) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 122889) (lf 1134996726899245086) (lf 9076680867865308987406) (lf 122889)) (node (lf 1107989974220161174) (lf 92369580572702) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973385289) (lf 9298077843139431333934) (lf 5973385289) (lf 5973385289)) (node (lf 8389566565) (lf 1130537656284774412) (lf 8389566565) (lf 8389566565))) (node (node (lf 10478164998020038606860) (lf 123157382692931) (lf 8781532974780047196196) (lf 10478164998020038606860)) (node (lf 614467) (lf 918821190637289502) (lf 614467) (lf 614467)) (node (lf 8523604047) (lf 1144046258828066928) (lf 8523604047) (lf 8523604047)) (node (lf 14093884496544902398014) (lf 1130500274633703462) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8486322021408760414342) (lf 123158389325902) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668906121) (lf 138551351378044) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798663) (lf 1080980471687282772) (lf 7986798663) (lf 7986798663)) (node (lf 3211569) (lf 1062977065811017832) (lf 3211569) (lf 3211569)))) (node (node (node (lf 598025) (lf 878296495806578716) (lf 7305703363693911605260) (lf 598025)) (node (lf 62125695688749) (lf 105565331357724) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510599237781) (lf 8265096202707324796972) (lf 121510599237781) (lf 121510599237781)) (node (lf 110620845065368920025317422) (lf 698139315229851656) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516339626131) (lf 123156577935456) (lf 6493992585651732906004) (lf 99516339626131)) (node (lf 1548459) (lf 9297933719155262193694) (lf 1548459) (lf 1548459)) (node (lf 1007709) (lf 9298167915131978907694) (lf 1007709) (lf 1007709)) (node (lf 8523800691) (lf 1062934733740933134) (lf 8523800691) (lf 8523800691))) (node (node (lf 12819095695) (lf 139650191573059) (lf 9076861023945032040484) (lf 12819095695)) (node (lf 8412670172896167502018) (lf 9298113863140357341214) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876645) (lf 1135017069474971720) (lf 876645) (lf 876645)) (node (lf 139654890127584) (lf 1130512369932877872) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 1044931881915957384) (lf 1135030264486920288) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5167947789) (lf 1144026466813460556) (lf 5167947789) (lf 5167947789)) (node (lf 13282160193960349040712) (lf 1008916274136858696) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3342663) (lf 7305541231908302716936) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1155085) (lf 963856087936163868) (lf 5534689832924518449166) (lf 1155085)) (node (lf 1080969475564863656) (lf 8265042150715703230492) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 48934106488855) (lf 98967724081198) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584211053) (lf 972852292208517128) (lf 7584211053) (lf 7584211053))) (node (node (lf 118208171532423) (lf 918841537910636588) (lf 8560027923010472411158) (lf 118208171532423)) (node (lf 8389107757) (lf 98966650339358) (lf 8389107757) (lf 8389107757)) (node (lf 2056395) (lf 139650863104126) (lf 2056395) (lf 2056395)) (node (lf 9372058511608756486326) (lf 1130534358286712852) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1351843) (lf 123158390112352) (lf 8781695110963702595632) (lf 1351843)) (node (lf 8486466154191170060422) (lf 1008900885806055468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 1080981570527821910) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 891820488761327684) (lf 3375377) (lf 3375377))) (node (node (lf 59926403915789) (lf 819742004069253148) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214727) (lf 1135039058768003184) (lf 5302214727) (lf 5302214727)) (node (lf 15906726091) (lf 1144026463994495052) (lf 15906726091) (lf 15906726091)) (node (lf 3539291) (lf 9076473698983914684424) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 7305703361494888349704) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 8264852999531353325596) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197556295) (lf 7527055302971760164908) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224444023324234301610) (lf 9298122895628379537484) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049483) (lf 1080949679992627228) (lf 6051207674188580175886) (lf 95118293049483)) (node (lf 16308936883) (lf 7896125283639350624284) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151126) (lf 900819992709759022) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584194665) (lf 1062934733338279944) (lf 7584194665) (lf 7584194665))) (node (node (lf 963870386419851410) (lf 1008913530458210348) (lf 8781397859094644441110) (lf 963870386419851410)) (node (lf 12685058221) (lf 1135006072748081182) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 1008916279774150728) (lf 6510321741) (lf 6510321741)) (node (lf 974953) (lf 792718756635082774) (lf 974953) (lf 974953))) (node (node (lf 1315106069726666786) (lf 138551552901244) (lf 9076861030542101807152) (lf 1315106069726666786)) (node (lf 57729259987013) (lf 918829992770109486) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 1144037462869262432) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 1130522266879852612) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 8781623031379431981064) (lf 4630618117)) (node (lf 61026184060967) (lf 864785696924467228) (lf 61026184060967) (lf 61026184060967)) (node (lf 794697) (lf 918834391085056044) (lf 794697) (lf 794697)) (node (lf 139104127639757) (lf 1135030259721961550) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96217938911367) (lf 900806791725080606) (lf 6494001589552452780046) (lf 96217938911367)) (node (lf 9002857884217955877012) (lf 9298167905236374257692) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 1135012670891589678) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852679251) (lf 1130500272888872972) (lf 7852679251) (lf 7852679251))) (node (node (lf 221195) (lf 1135002774548742190) (lf 7231916400593078714404) (lf 221195)) (node (lf 17114325175) (lf 963875883977457694) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 1008922876843917396) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675216444) (lf 792723704772952100) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 100617059377319) (lf 954875284275494988) (lf 9003056061838852423768) (lf 100617059377319)) (node (lf 7047028745) (lf 123157517500512) (lf 7047028745) (lf 7047028745)) (node (lf 16443547813) (lf 1080976073640771660) (lf 16443547813) (lf 16443547813)) (node (lf 3162407) (lf 1071965573368102982) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3408255) (lf 6493929530858903093260) (lf 13355786375)) (node (lf 131403384971407) (lf 8855220867485170778140) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610181) (lf 9371846803936382615596) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298226494919463764140) (lf 9372026971011221946454) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 401417) (lf 12080971939) (lf 8781623034677966864398) (lf 401417)) (node (lf 499755) (lf 6420241643651337650206) (lf 499755) (lf 499755)) (node (lf 729161) (lf 1135002771931119662) (lf 729161) (lf 729161)) (node (lf 139104664461525) (lf 747682759824424974) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14832345229) (lf 139650057355331) (lf 8707755005684329529380) (lf 14832345229)) (node (lf 1728707) (lf 9298077834343338311710) (lf 1728707) (lf 1728707)) (node (lf 15101321375) (lf 116561118937172) (lf 15101321375) (lf 15101321375)) (node (lf 9408965512754617893054) (lf 1044926383417786406) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 97318121824393) (lf 138551552344142) (lf 97318121824393) (lf 97318121824393)) (node (lf 1044953874296258696) (lf 963880282695057480) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257863) (lf 1135024766727454806) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 1071986464089030764) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109962438189190) (lf 100066027659292) (lf 9002803818478277361676) (lf 109962438189190)) (node (lf 106114751783085) (lf 1080963976596946972) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330671253) (lf 9298122878036193493036) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203907735727) (lf 1130493675550572552) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 116558702747794) (lf 138551552704636) (lf 7969786154746709934100) (lf 116558702747794)) (node (lf 1564827) (lf 783713201815928862) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 12886393012) (lf 1810643) (lf 1810643)) (node (lf 140204310421687) (lf 1107970730014720014) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15101075615) (lf 112163072270412) (lf 7969876242132420296752) (lf 15101075615)) (node (lf 98531217821735768226848834) (lf 8855446048566051340318) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990885) (lf 1080976072969683020) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 1044931880975925296) (lf 3162371) (lf 3162371))) (node (node (lf 11611234443) (lf 1135039055815114819) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871693) (lf 138549740404814) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789388457) (lf 9371900862525073948744) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391829) (lf 6493893499862860808200) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597575) (lf 3260771) (lf 7969876220142187741192) (lf 1597575)) (node (lf 130304007577765) (lf 774711505353801756) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583948877) (lf 9297942734051098345516) (lf 7583948877) (lf 7583948877)) (node (lf 68726792478765) (lf 9298239989218691383372) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 94568470126730) (lf 1144003926019784732) (lf 7969669057857863204878) (lf 94568470126730)) (node (lf 8929043885775664726162) (lf 9371864809538799108124) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415303) (lf 963870387493060654) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192107241) (lf 1098963530357309448) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 188437) (lf 1144021519279570988) (lf 9076590800270807924758) (lf 188437)) (node (lf 16980091053) (lf 918834390145531934) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 112162266267724) (lf 8389369941) (lf 8389369941)) (node (lf 958553) (lf 1130512368188047382) (lf 958553) (lf 958553))) (node (node (lf 99517413531813) (lf 109962102161480) (lf 8560181070686570725444) (lf 99517413531813)) (node (lf 4899528713) (lf 1135002774884286510) (lf 4899528713) (lf 4899528713)) (node (lf 7315693605) (lf 918844288031883336) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 1130533261996294212) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 6493893502061884063756) (lf 1543577607)) (node (lf 91277957943850287122169894) (lf 7895981168451274506268) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 1144014372453990444) (lf 1728595) (lf 1728595)) (node (lf 132507057823917) (lf 1144052852273938510) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95668115988618) (lf 107212987547678) (lf 7305703364793423233038) (lf 95668115988618)) (node (lf 135801968418967) (lf 9372080982320913285148) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401685) (lf 8855337970971087274030) (lf 5973401685) (lf 5973401685)) (node (lf 16443662515) (lf 1130512367516958732) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269899) (lf 12886376515) (lf 8707655926492527198244) (lf 1269899)) (node (lf 9371810785588483047582) (lf 1144019869072605214) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510338135) (lf 1080981570393604182) (lf 6510338135) (lf 6510338135)) (node (lf 16980549853) (lf 1130522264732368932) (lf 16980549853) (lf 16980549853))) (node (node (lf 127005875314855) (lf 1135019267223158860) (lf 9076870059731589120088) (lf 127005875314855)) (node (lf 110514274869385) (lf 109964049055816) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 117660629778510) (lf 7449944167) (lf 7449944167)) (node (lf 3375405) (lf 1044953871208480856) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208417415) (lf 13087604771) (lf 6125057699778824273932) (lf 11208417415)) (node (lf 8781505959783715651750) (lf 105565197139996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762089264516544363790356) (lf 9298077842039919706156) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826572574767) (lf 9372081019704308629600) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013707411) (lf 109962438402120) (lf 9003056021156922195982) (lf 12013707411)) (node (lf 516139) (lf 7379472335485979164702) (lf 516139) (lf 516139)) (node (lf 123709622493385) (lf 9298113871936450363438) (lf 123709622493385) (lf 123709622493385)) (node (lf 1135041812513980628) (lf 882790748645785614) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10551816850382935736334) (lf 109963377926216) (lf 8560262117887677497380) (lf 10551816850382935736334)) (node (lf 97926681079912863791333380) (lf 1008893184392675358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1144037465621446814) (lf 138551351492732) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 17114734817) (lf 1071947981182058534) (lf 17114734817) (lf 17114734817))) (node (node (lf 128104984289445) (lf 1080980471888609364) (lf 128104984289445) (lf 128104984289445)) (node (lf 13758980235) (lf 1144024267790205000) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 1144037463540351072) (lf 16040911015) (lf 16040911015)) (node (lf 3227973) (lf 1130538762373087342) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597722763) (lf 107215269888028) (lf 8560262104693537964044) (lf 9597722763)) (node (lf 132504104607919) (lf 105563585888284) (lf 132504104607919) (lf 132504104607919)) (node (lf 8117540287063797563540) (lf 9371954890327439704108) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9372026984762366017710) (lf 1130500272620437512) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1237015) (lf 107214464712748) (lf 9002983966861419020308) (lf 1237015)) (node (lf 2056371) (lf 8855220868584682405918) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 109964049154120) (lf 1827027) (lf 1827027)) (node (lf 140204310192311) (lf 792718756500865044) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 123158188507292) (lf 12886237262) (lf 8781541988576371720240) (lf 123158188507292)) (node (lf 127008023060679) (lf 9372026940224896368670) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 123157516910670) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 1071953478740197424) (lf 3326211) (lf 3326211))) (node (node (lf 15771984011) (lf 1144046259834699888) (lf 15771984011) (lf 15771984011)) (node (lf 130306960629901) (lf 1144030864859971668) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080992019110461608) (lf 9298239987019668127816) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3408215) (lf 7969660047360073564168) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335443) (lf 3309929) (lf 9002893888271801679880) (lf 1335443)) (node (lf 6936768500368374268044) (lf 900812294920405020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7584096335) (lf 918833291573428268) (lf 7584096335) (lf 7584096335)) (node (lf 62129722466349) (lf 1080980466318344270) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112161730035853) (lf 774706001822973982) (lf 6493992582353198022670) (lf 112161730035853)) (node (lf 103915996881045) (lf 1134992876326469660) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 1144014372588208174) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192074417) (lf 698136016963354636) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 729111) (lf 95668451000366) (lf 6494001601647080685604) (lf 729111)) (node (lf 8523341871) (lf 1008906382693105694) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 1080976072835465292) (lf 8389369885) (lf 8389369885)) (node (lf 1040507) (lf 1062934734277804054) (lf 1040507) (lf 1040507))) (node (node (lf 1026915284316102818) (lf 963880284506996808) (lf 8707836088069808390212) (lf 1026915284316102818)) (node (lf 5973286981) (lf 112162267005004) (lf 5973286981) (lf 5973286981)) (node (lf 15906709733) (lf 1008916280579457096) (lf 15906709733) (lf 15906709733)) (node (lf 3473695) (lf 1130538759554515012) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617368583) (lf 3391869) (lf 8707502790911056789516) (lf 2617368583)) (node (lf 97318524510351) (lf 9371720694350722990108) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430150867) (lf 954868685662224428) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590605) (lf 9298167936022699835476) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3288457229) (lf 1008913529518686238) (lf 9002803819577788989454) (lf 3288457229)) (node (lf 135801968320663) (lf 105564391850014) (lf 135801968320663) (lf 135801968320663)) (node (lf 729175) (lf 7896125293534955274286) (lf 729175) (lf 729175)) (node (lf 9224480056519836713138) (lf 1062934733606715404) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478020865789331144716) (lf 116560313475156) (lf 7305793448880598712356) (lf 10478020865789331144716)) (node (lf 1581233) (lf 8855337962174994251806) (lf 1581233) (lf 1581233)) (node (lf 6376054863) (lf 1135030263480287328) (lf 6376054863) (lf 6376054863)) (node (lf 2089087) (lf 1130534359360454692) (lf 2089087) (lf 2089087))) (node (node (lf 127005338427527) (lf 117660831105102) (lf 9076897090125446414440) (lf 127005338427527)) (node (lf 128107668906181) (lf 117660630450262) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986864231) (lf 139650862661710) (lf 7986864231) (lf 7986864231)) (node (lf 3408175) (lf 1130534362850115672) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1122313) (lf 92369916755996) (lf 7969732107153134878732) (lf 1122313)) (node (lf 8781505959233624260750) (lf 1080962877085319196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307530389) (lf 1080958476085739564) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826438291535) (lf 1130480481410842632) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7748434236364146507923) (lf 112163273637964) (lf 6493929535256949604372) (lf 7748434236364146507923)) (node (lf 94905178124558540946620442) (lf 7895981169550786134046) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123159866671304) (lf 9298122879135705120814) (lf 123159866671304) (lf 123159866671304)) (node (lf 9298262528114529304756) (lf 1130522263255973902) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671546511) (lf 123157517459552) (lf 9076770951952484466724) (lf 10671546511)) (node (lf 125907840344261) (lf 7896161313535881281566) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843421) (lf 963880283634581576) (lf 1843421) (lf 1843421)) (node (lf 16980517057) (lf 882802294390292528) (lf 16980517057) (lf 16980517057))) (node (node (lf 1044931881915957412) (lf 1080987068958376032) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5167996997) (lf 1008918477992099916) (lf 5167996997) (lf 5167996997)) (node (lf 9076870068535266164902) (lf 918844280381472840) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211591) (lf 5534653800828964536328) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13624270987) (lf 107212853329948) (lf 9003056020057410568204) (lf 13624270987)) (node (lf 132504104607913) (lf 1135012669683630108) (lf 132504104607913) (lf 132504104607913)) (node (lf 9003002018649834291348) (lf 105565197287470) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1144045712696983726) (lf 891787497707888648) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118208171532435) (lf 107215270019116) (lf 7231862349700968775702) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 105565197156382) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 123158188687456) (lf 1728715) (lf 1728715)) (node (lf 1144050111280234678) (lf 1130522263658627092) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 319523) (lf 117660629778499) (lf 9002983982254581809200) (lf 319523)) (node (lf 1035945575462789314) (lf 900814494748966956) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925315) (lf 1135023666544738388) (lf 1925315) (lf 1925315)) (node (lf 3482023) (lf 1107982275759226928) (lf 3482023) (lf 3482023))) (node (node (lf 26941055082509) (lf 756691609286066204) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097464460) (lf 1080987067146436704) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1080992018976014504) (lf 1008918473160114252) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3359067) (lf 7305586267904576503816) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 2483101701) (lf 3162479) (lf 8781541966586139164680) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 1080956280015552540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 630857) (lf 1080962878159061036) (lf 630857) (lf 630857)) (node (lf 110016824881924623630630988) (lf 1080981565829988430) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5301854223) (lf 98966986539038) (lf 8560027918612425900046) (lf 5301854223)) (node (lf 846776247694688404) (lf 8265105201110486532124) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076798002144061571270) (lf 954868685796442158) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16175145137) (lf 738675560435449868) (lf 16175145137) (lf 16175145137))) (node (node (lf 729097) (lf 1008901984982138926) (lf 8560036937906308562980) (lf 729097)) (node (lf 12953575583) (lf 900825489194156062) (lf 12953575583) (lf 12953575583)) (node (lf 15101304989) (lf 123157382692942) (lf 15101304989) (lf 15101304989)) (node (lf 2056427) (lf 1130537656955863062) (lf 2056427) (lf 2056427))) (node (node (lf 1324083581831888902) (lf 1144024264971190339) (lf 8781695123058330501190) (lf 1324083581831888902)) (node (lf 48933166948361) (lf 109963377967176) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 112163071574092) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 1044943975603830854) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3506557) (lf 6493920523659648335884) (lf 4765048839)) (node (lf 131403519221927) (lf 7527055294175667142684) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134419) (lf 1135012670757371948) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007368016167116) (lf 9372081013107238862932) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 401423) (lf 1134993975838007326) (lf 7969885230639977381902) (lf 401423)) (node (lf 1107986125593821334) (lf 954855490583167006) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 729173) (lf 954858784151945262) (lf 729173) (lf 729173)) (node (lf 8389566549) (lf 1130538755796418572) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537312397) (lf 123158390014048) (lf 9002893903664964468772) (lf 10537312397)) (node (lf 680003) (lf 7822338308443889827870) (lf 680003) (lf 680003)) (node (lf 6375989279) (lf 1144052855897833596) (lf 6375989279) (lf 6375989279)) (node (lf 14093884496544365527102) (lf 882796796832153638) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8486322024707295297670) (lf 131948912164931) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044953874296258756) (lf 139650863005822) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7986798631) (lf 1135023667215827028) (lf 7986798631) (lf 7986798631)) (node (lf 3277107) (lf 1130533264412213352) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110512261111943) (lf 783715955829489692) (lf 7969786150348663422988) (lf 110512261111943)) (node (lf 7583703087) (lf 900819991501799452) (lf 7583703087) (lf 7583703087)) (node (lf 134704738771141) (lf 9298113870836938735660) (lf 134704738771141) (lf 134704738771141)) (node (lf 110621361578709332299202606) (lf 1130484879457419272) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117108525670547) (lf 123158389915744) (lf 7305649324896429572116) (lf 117108525670547)) (node (lf 1548443) (lf 9371720695450234617886) (lf 1548443) (lf 1548443)) (node (lf 778323) (lf 9371954891426951331886) (lf 778323) (lf 778323)) (node (lf 8523800679) (lf 1130533258372415502) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966579343) (lf 139651064447102) (lf 7969786164642314584102) (lf 14966579343)) (node (lf 1026932878649893058) (lf 9371900839435329765406) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 876647) (lf 1144024268729729096) (lf 876647) (lf 876647)) (node (lf 139654890127552) (lf 972874282441244699) (lf 139654890127552) (lf 139654890127552))) (node (node (lf 1044931881915941000) (lf 1144037461594194016) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7315496973) (lf 116559507521614) (lf 7315496973) (lf 7315496973)) (node (lf 132506789404873) (lf 1080973869248528456) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359055) (lf 7969624018563054534664) (lf 3359055) (lf 3359055)))) (node (node (node (lf 3020136461) (lf 1008895937198424092) (lf 6051198666989325418510) (lf 3020136461)) (node (lf 1466419) (lf 8855337961075482624028) (lf 1466419) (lf 1466419)) (node (lf 65426915254295) (lf 963869287981432878) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856946225) (lf 972862740790706184) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118209782210711) (lf 94568939372588) (lf 8707601875600417259542) (lf 118209782210711)) (node (lf 8389107741) (lf 954862087652933662) (lf 8389107741) (lf 8389107741)) (node (lf 1663131) (lf 918844287226576968) (lf 1663131) (lf 1663131)) (node (lf 7986913385) (lf 1130537656821645332) (lf 7986913385) (lf 7986913385))) (node (node (lf 1368227) (lf 131954281570416) (lf 9003056039848619868208) (lf 1368227)) (node (lf 1035945575395639430) (lf 1135001675372658732) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8929278100447367282850) (lf 1135024766056366166) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 1130512371275055172) (lf 3408145) (lf 3408145))) (node (node (lf 90671650296583557193433100) (lf 7379409283991684235292) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6375989319) (lf 1144046258022760560) (lf 6375989319) (lf 6375989319)) (node (lf 15906726059) (lf 8855392030659290234956) (lf 15906726059) (lf 15906726059)) (node (lf 3318163) (lf 6493992579054663139336) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 1138823) (lf 3162467) (lf 7969786148149640167432) (lf 1138823)) (node (lf 130303739125925) (lf 8855148809891132719132) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197523471) (lf 7822203208151649861676) (lf 61028197523471) (lf 61028197523471)) (node (lf 1941613) (lf 9371909871923351961676) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093899) (lf 1080971123422527516) (lf 6124994650483552600078) (lf 112710479093899)) (node (lf 12282388627) (lf 8265060165114212745244) (lf 12282388627) (lf 12282388627)) (node (lf 103367511405016791359471638) (lf 918834391219273774) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 62129722695729) (lf 1130533257969762312) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 963870385950048390) (lf 1080971124496269356) (lf 7231916392896497319958) (lf 963870385950048390)) (node (lf 12685058205) (lf 1144013272002838558) (lf 12685058205) (lf 12685058205)) (node (lf 8389402717) (lf 1080973873812209736) (lf 8389402717) (lf 8389402717)) (node (lf 974937) (lf 1130500273559961622) (lf 974937) (lf 974937))) (node (node (lf 10773348923200854310916) (lf 139650862964862) (lf 9003083061446384140336) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 95668786544686) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 1135039059707527280) (lf 7047258149) (lf 7047258149)) (node (lf 3440925) (lf 1044942876092203076) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 9076861008551869251592) (lf 4630683653)) (node (lf 61026184060943) (lf 7527046286976412385308) (lf 61026184060943) (lf 61026184060943)) (node (lf 925769) (lf 100067101491244) (lf 925769) (lf 925769)) (node (lf 139104127639725) (lf 1144037459110920270) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 783713206178758790) (lf 918821190502998046) (lf 7969741115451901263886) (lf 783713206178758790)) (node (lf 1098981675319459988) (lf 9371954881531346681884) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9076798001593970114710) (lf 1144019870146347054) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896947) (lf 882790748511567884) (lf 7986896947) (lf 7986896947))) (node (node (lf 1286299) (lf 1135014320159031342) (lf 7305703376888051138596) (lf 1286299)) (node (lf 12819226783) (lf 1008911880251244574) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 1080980470881976404) (lf 14832738461) (lf 14832738461)) (node (lf 14020088513050138345532) (lf 1130500274499485732) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 96218610196615) (lf 1008918479804039244) (lf 9076843038133824847960) (lf 96218610196615)) (node (lf 57730333745161) (lf 131953610522736) (lf 57730333745161) (lf 57730333745161)) (node (lf 15369543845) (lf 1135019269169315916) (lf 15369543845) (lf 15369543845)) (node (lf 3211559) (lf 1130534361642156102) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3441023) (lf 7969669056758351577100) (lf 10134610055)) (node (lf 131404458746023) (lf 9297942725255005323292) (lf 131404458746023) (lf 131404458746023)) (node (lf 48933972254741) (lf 918828887218683948) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298240007367613317292) (lf 9372081014206750490710) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1225005487863463944) (lf 13087719592) (lf 9002983963562884136974) (lf 1225005487863463944)) (node (lf 499739) (lf 810742501530239006) (lf 499739) (lf 499739)) (node (lf 123709622509781) (lf 1144009971320078382) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664461493) (lf 1130494775464869902) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 121506572181645) (lf 12886392995) (lf 8781541981979301953572) (lf 121506572181645)) (node (lf 1613893) (lf 9371864810638310735902) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 117660630564950) (lf 17114587351) (lf 17114587351)) (node (lf 17114833137) (lf 1130531060959739942) (lf 17114833137) (lf 17114833137))) (node (node (lf 128104984289447) (lf 139646433083459) (lf 128104984289447) (lf 128104984289447)) (node (lf 1044953874296242312) (lf 1008916278968844360) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15638257831) (lf 1144031965982212182) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 1130534364192292972) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13423149193) (lf 107214598799388) (lf 9076590794773249785868) (lf 13423149193)) (node (lf 132503030849709) (lf 1144014371380248604) (lf 132503030849709) (lf 132503030849709)) (node (lf 134705007206549) (lf 9371909854331165917228) (lf 134705007206549) (lf 134705007206549)) (node (lf 140203773485231) (lf 747682759421771784) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 116560313360530) (lf 783720904101576748) (lf 8781442893991406600212) (lf 116560313360530)) (node (lf 2056383) (lf 7822203200455068467230) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 123157517598816) (lf 1810635) (lf 1810635)) (node (lf 135805995245751) (lf 1130538755930636302) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15101075613) (lf 112163071557699) (lf 9002893910262034235440) (lf 15101075613)) (node (lf 98531217785703672605851654) (lf 9298167906335885885470) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876163) (lf 1135019268498227276) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 1130531061630828592) (lf 3187075) (lf 3187075))) (node (node (lf 15772000427) (lf 1135039060579942512) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629957) (lf 139649252048974) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108474212521) (lf 8855401035659521736776) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424597) (lf 7969633025762309292040) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 8560172030501967134728) (lf 1204363)) (node (lf 130304007577741) (lf 783718704608559132) (lf 130304007577741) (lf 130304007577741)) (node (lf 647245) (lf 9371729710346070769708) (lf 647245) (lf 647245)) (node (lf 62129722662957) (lf 9372026965513663807564) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 112160656171146) (lf 1144000075715338268) (lf 8781325797102559870990) (lf 112160656171146)) (node (lf 99517816152213) (lf 963856087936253980) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 1008906383766847534) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175194349) (lf 1130537656016338952) (lf 16175194349) (lf 16175194349))) (node (node (lf 5972877333) (lf 107214598946862) (lf 8560172038198548529174) (lf 5972877333)) (node (lf 16980091037) (lf 100066161967134) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 954875283268862028) (lf 6241820701) (lf 6241820701)) (node (lf 860249) (lf 972862741730230294) (lf 860249) (lf 860249))) (node (node (lf 125905692598437) (lf 109956397858883) (lf 8707755023276515573828) (lf 125905692598437)) (node (lf 57730333745223) (lf 1144009974139043886) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564549) (lf 109964048318536) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 1071964473856475204) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 7305550241306580729868) (lf 2617319431)) (node (lf 91277957943850287122169870) (lf 8264916049926136627228) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839167571) (lf 900825490133680172) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091597) (lf 8855401042256591503444) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95668115988614) (lf 954849988058832926) (lf 7969786151448175050766) (lf 95668115988614)) (node (lf 105015642742935) (lf 774711505488019486) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401685) (lf 9298059828740921819182) (lf 5973401685) (lf 5973401685)) (node (lf 16577880275) (lf 1130522263121756172) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286173) (lf 13087801524) (lf 8781442902787499622436) (lf 1286173)) (node (lf 12953575601) (lf 900806792127774750) (lf 12953575601) (lf 12953575601)) (node (lf 6510338127) (lf 1135024765922148438) (lf 6510338127) (lf 6510338127)) (node (lf 16980484317) (lf 1130531060825522212) (lf 16980484317) (lf 16980484317))) (node (node (lf 127004935774343) (lf 1135019269370642508) (lf 9076897081329353392216) (lf 127004935774343)) (node (lf 128107668906183) (lf 112163072311372) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986815079) (lf 123158187999310) (lf 7986815079) (lf 7986815079)) (node (lf 3391789) (lf 1130531064315183192) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 734173611149213724) (lf 6493992581253686394892) (lf 13355901063)) (node (lf 8781442908838841073806) (lf 918833290499686428) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762974726248130400632852) (lf 954857684640317484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856700463) (lf 9372081028500401651824) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14161191059) (lf 109964250382408) (lf 9076842997451894620174) (lf 14161191059)) (node (lf 516123) (lf 7527046288075924013086) (lf 516123) (lf 516123)) (node (lf 1008925627905638600) (lf 9371900848231422787630) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1135041812513980596) (lf 1130511268139532302) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10551960965571011592206) (lf 109964250497096) (lf 8707836070477622345764) (lf 10551960965571011592206)) (node (lf 97926681115941660810297348) (lf 1080950779504345118) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 139650863120510) (lf 1843297) (lf 1843297)) (node (lf 17114734785) (lf 1130534359494672422) (lf 17114734785) (lf 17114734785))) (node (node (lf 128104447385737) (lf 1135023667417153620) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772246155) (lf 112161460961356) (lf 15772246155) (lf 15772246155)) (node (lf 16577781959) (lf 1135039060378615920) (lf 16577781959) (lf 16577781959)) (node (lf 3293509) (lf 1130538762775740532) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11476770955) (lf 900827138327379996) (lf 8707836057283482812428) (lf 11476770955)) (node (lf 106114751766697) (lf 954868684588482588) (lf 106114751766697) (lf 106114751766697)) (node (lf 9003002018649834406036) (lf 9372026947921477763116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1080995317913796782) (lf 882780298318929928) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 2080563219) (lf 107214598930476) (lf 9076861015148939018260) (lf 2080563219)) (node (lf 1400987) (lf 9297942726354516951070) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 112163072409676) (lf 1827019) (lf 1827019)) (node (lf 135805189939383) (lf 1130500273425743892) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15033958558) (lf 12885540931) (lf 8560262124484747264048) (lf 15033958558)) (node (lf 118210990497927) (lf 9372080983420424912926) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 131953610063950) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 1130534360165761072) (lf 3350935) (lf 3350935))) (node (node (lf 8633859947400709554314) (lf 1144052854756982908) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970472097464516) (lf 1008923975550238806) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8855486620552901755048) (lf 9372026963314640552008) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424599) (lf 8781316786604770230280) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 7969885227341442498568) (lf 1597587)) (node (lf 8707709976289488486564) (lf 918826693429919772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 794703) (lf 98967589863468) (lf 794703) (lf 794703)) (node (lf 68726792429645) (lf 1135023662652096590) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1171471) (lf 878296495940796446) (lf 7231862345302922264590) (lf 1171471)) (node (lf 134702859460773) (lf 1144000075715428380) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116164759) (lf 900825490267897902) (lf 135804116164759) (lf 135804116164759)) (node (lf 16175194289) (lf 1130481581190922252) (lf 16175194289) (lf 16175194289))) (node (node (lf 172041) (lf 95662746656814) (lf 7231871364596804927524) (lf 172041)) (node (lf 8523341855) (lf 1080963976731164702) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 1135019268364009548) (lf 15101305045) (lf 15101305045)) (node (lf 2072827) (lf 1130533258909286422) (lf 2072827) (lf 2072827))) (node (node (lf 1026919682362613922) (lf 1008916280780783688) (lf 9076861041537218084932) (lf 1026919682362613922)) (node (lf 7047028805) (lf 123157383282784) (lf 7047028805) (lf 7047028805)) (node (lf 16443580645) (lf 1080973874617516104) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 972886377069330459) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3416479) (lf 8781289767206029213708) (lf 4764852231)) (node (lf 131403519221931) (lf 819750800162406428) (lf 131403519221931) (lf 131403519221931)) (node (lf 16309199059) (lf 963875884916981804) (lf 16309199059) (lf 16309199059)) (node (lf 139104127590573) (lf 9371954912317672259668) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 122893) (lf 1080950779504255006) (lf 9076590795872761413646) (lf 122893)) (node (lf 855784546461073558) (lf 900812295054622750) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288981) (lf 8265060175009817395246) (lf 6510288981) (lf 6510288981)) (node (lf 2007157) (lf 1130533258238197772) (lf 2007157) (lf 2007157))) (node (node (lf 10478164980977407000588) (lf 117659825102934) (lf 7969876235535350530084) (lf 10478164980977407000588)) (node (lf 565315) (lf 9298059819944828796958) (lf 565315) (lf 565315)) (node (lf 8523604055) (lf 1144037462735044704) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902529118) (lf 1130537657895387172) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6715398561535624495238) (lf 123156241842254) (lf 9076870070726705397868) (lf 6715398561535624495238)) (node (lf 119310502109321) (lf 123158188589152) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927751) (lf 963886881375436884) (lf 7449927751) (lf 7449927751)) (node (lf 3457327) (lf 1130537661385048152) (lf 3457327) (lf 3457327)))) (node (node (node (lf 73735) (lf 107213659275292) (lf 8560027917512914272268) (lf 73735)) (node (lf 1450033) (lf 1135006072613863452) (lf 1450033) (lf 1450033)) (node (lf 134704470319301) (lf 1135001672419491884) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826438291503) (lf 698136016694919176) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 13087604814) (lf 7969669061156398088212) (lf 1220629)) (node (lf 1564861) (lf 8264916051025648255006) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 9371909855430677545006) (lf 778333) (lf 778333)) (node (lf 1135041811574325428) (lf 1044920335231418382) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12819095703) (lf 123158390030432) (lf 8707908128071660404772) (lf 12819095703)) (node (lf 125908377215173) (lf 8265096195010743402526) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843417) (lf 1008916279908368456) (lf 1843417) (lf 1843417)) (node (lf 16980385985) (lf 1130511270421233712) (lf 16980385985) (lf 16980385985))) (node (node (lf 8560081976655523119240) (lf 1135030262339436640) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7315497035) (lf 1080976072030158924) (lf 7315497035) (lf 7315497035)) (node (lf 1908841) (lf 8855355999663247949896) (lf 1908841) (lf 1908841)) (node (lf 3227975) (lf 6493884492663606050824) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13624500363) (lf 954848888547205148) (lf 9076842996352382992396) (lf 13624500363)) (node (lf 1080969475564880044) (lf 1144019868938387484) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1761367) (lf 900818893198131246) (lf 1761367) (lf 1761367)) (node (lf 1974385) (lf 891797947497889800) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145171) (lf 900827139401121836) (lf 7305649325995941199894) (lf 118209782145171)) (node (lf 1548349) (lf 900818892124389406) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 131954281709680) (lf 2056403) (lf 2056403)) (node (lf 1112522164304265398) (lf 1130531059751780372) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 352291) (lf 123158188548192) (lf 9076770958549554233392) (lf 352291)) (node (lf 963880284776317062) (lf 918828893258481708) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925283) (lf 1144030865799495764) (lf 1925283) (lf 1925283)) (node (lf 3514795) (lf 1130538758212337712) (lf 3514795) (lf 3514795))) (node (node (lf 59926672416805) (lf 6346391615862070296604) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854107422429315212) (lf 1135030262674980960) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 1080976068271784012) (lf 7449976939) (lf 7449976939)) (node (lf 3391835) (lf 7969669054559328321544) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 4630585349) (lf 3211631) (lf 9002902895471056437256) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 1144006674798854172) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7584096333) (lf 1135006073687605292) (lf 7584096333) (lf 7584096333)) (node (lf 110016382146554406048989228) (lf 1135024762163740750) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5301985295) (lf 98966650249246) (lf 8781388847497343172622) (lf 5301985295)) (node (lf 1098981675319574692) (lf 8855401011470265925660) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8191327264458147414166) (lf 963875885051199534) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367919587504) (lf 1130493675819008012) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1261056275651919880) (lf 1008901980485607470) (lf 8781397866791225835556) (lf 1261056275651919880)) (node (lf 17114341567) (lf 918839887703670814) (lf 17114341567) (lf 17114341567)) (node (lf 14832804045) (lf 131953475846222) (lf 14832804045) (lf 14832804045)) (node (lf 2072701) (lf 1107970730551590934) (lf 2072701) (lf 2072701))) (node (node (lf 1324114368627269666) (lf 1144024269602144328) (lf 9076861042636729712710) (lf 1324114368627269666)) (node (lf 57729259970569) (lf 112162401222732) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 954875284074168396) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 1130531063107223622) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3539325) (lf 7969660049559096819724) (lf 9597689991)) (node (lf 131403519221903) (lf 783712102304301084) (lf 131403519221903) (lf 131403519221903)) (node (lf 16309182611) (lf 1144019870012129324) (lf 16309182611) (lf 16309182611)) (node (lf 9298240007368016167084) (lf 8855446079352376918102) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3288440841) (lf 1144001175226966046) (lf 8781541969884674048014) (lf 3288440841)) (node (lf 1107989974220062870) (lf 1008898686111711262) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510288969) (lf 963865983540903982) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576213) (lf 698140415144149006) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12684861589) (lf 131953476264048) (lf 9076680879959936892964) (lf 12684861589)) (node (lf 1614019) (lf 7896125284738862252062) (lf 1614019) (lf 1614019)) (node (lf 8523603999) (lf 109964049170504) (lf 8523603999) (lf 8523603999)) (node (lf 115457101795695841518534718) (lf 1130511269750145062) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 97318121824421) (lf 131954482479182) (lf 97318121824421) (lf 97318121824421)) (node (lf 972888033719779464) (lf 918844286421270600) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 6912794663) (lf 1144030866470584404) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 1130534363923857512) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11275411590) (lf 878297595318222876) (lf 8560081960708442816524) (lf 11275411590)) (node (lf 7583703085) (lf 918834390011314204) (lf 7583703085) (lf 7583703085)) (node (lf 119311307415701) (lf 9371900847131911159852) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203907735787) (lf 698140414741495816) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117110136283283) (lf 131952670957680) (lf 7969732111551181389844) (lf 117110136283283)) (node (lf 2056381) (lf 819750800296624158) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 9298239972726016966702) (lf 680011) (lf 680011)) (node (lf 8523800663) (lf 1071941932995690510) (lf 8523800663) (lf 8523800663))) (node (node (lf 8191210140077751713934) (lf 109964049014856) (lf 8781623047872106397734) (lf 8191210140077751713934)) (node (lf 1026937276696404162) (lf 8855401012569777553438) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 106994141370981130044981282) (lf 112162400485452) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139654889996480) (lf 972874286937866288) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 1400875) (lf 1144037459110920259) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 117659019165774) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404841) (lf 1135017065582280776) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457359) (lf 5460875831733246869512) (lf 3457359) (lf 3457359)))) (node (node (node (lf 5167620109) (lf 1008892084880957468) (lf 6493920524759159963662) (lf 5167620109)) (node (lf 1378164161560985618) (lf 9371846795140289593372) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 65426780905495) (lf 1008905284255219758) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584211049) (lf 1130522262853320712) (lf 7584211049) (lf 7584211049))) (node (node (lf 118209782145159) (lf 107213927071788) (lf 9076536757075279380502) (lf 118209782145159)) (node (lf 12953559221) (lf 963869286907691038) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956932425629850) (lf 109963243012168) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 7986913369) (lf 1130538756333289492) (lf 7986913369) (lf 7986913369))) (node (node (lf 1400995) (lf 131954281152579) (lf 9076843016143592292400) (lf 1400995)) (node (lf 1646665) (lf 100067236446254) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 1144031965311123542) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 972885277557686299) (lf 3457297) (lf 3457297))) (node (node (lf 90673421238059478307651620) (lf 7526983236581629083676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449731143) (lf 1144052855092527228) (lf 7449731143) (lf 7449731143)) (node (lf 16040943819) (lf 9298113888429124780108) (lf 16040943819) (lf 16040943819)) (node (lf 3375457) (lf 7231862342004387381256) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 1204359) (lf 3195235) (lf 8560081958509419560968) (lf 1204359)) (node (lf 130303739125901) (lf 9297870667660967264284) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644899552838074382) (lf 7895990184446622285868) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930667) (lf 8855446073854818779212) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112711552835723) (lf 1134992876326379548) (lf 6493929531958414721038) (lf 112711552835723)) (node (lf 16308953267) (lf 8855355975473992138780) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215052822) (lf 100067235708974) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7584194609) (lf 1071941932593037320) (lf 7584194609) (lf 7584194609))) (node (node (lf 963870386419851398) (lf 1135001675037114412) (lf 7969786155846221561878) (lf 963870386419851398)) (node (lf 16980091061) (lf 105565331374110) (lf 16980091061) (lf 16980091061)) (node (lf 6510321693) (lf 1135017069340753992) (lf 6510321693) (lf 6510321693)) (node (lf 7852597337) (lf 1130511268676403222) (lf 7852597337) (lf 7852597337))) (node (node (lf 1315106069256880132) (lf 139650862661699) (lf 9076870037741356564528) (lf 1315106069256880132)) (node (lf 5973286983) (lf 1008901985317683246) (lf 5973286983) (lf 5973286983)) (node (lf 7852630117) (lf 1144046258962284656) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 1130531062973005892) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 5534662810227242549260) (lf 4630814725)) (node (lf 61026049777679) (lf 774704903049543708) (lf 61026049777679) (lf 61026049777679)) (node (lf 925793) (lf 963870387358842924) (lf 925793) (lf 925793)) (node (lf 130307900154029) (lf 1135039055815114830) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 86871016292486) (lf 89620801503262) (lf 8781397854696597929998) (lf 86871016292486)) (node (lf 100617327796375) (lf 9298239962830412316700) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 900815588220796974) (lf 1777753) (lf 1777753)) (node (lf 16577896691) (lf 1130511268005314572) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302683) (lf 1144021519413788718) (lf 7969786163542802956324) (lf 1302683)) (node (lf 17114325167) (lf 1080969474289303582) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 1144030865665278036) (lf 16980353181) (lf 16980353181)) (node (lf 114852565098911132447113276) (lf 1130511269615927332) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 127005338443943) (lf 1080976071694614604) (lf 8781713147352444665944) (lf 127005338443943)) (node (lf 119310502125765) (lf 138550680289404) (lf 119310502125765) (lf 119310502125765)) (node (lf 9003074085041038983332) (lf 1144026468424073292) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309863) (lf 1130537660177088582) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3473791) (lf 8707538819708075819020) (lf 11208351879)) (node (lf 131403384938639) (lf 9371729701549977747484) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 7896125292435443646508) (lf 64327135043605) (lf 64327135043605)) (node (lf 1957999) (lf 9298240000213807661152) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 12886278307) (lf 9076770939857856561166) (lf 1543675923)) (node (lf 1007677) (lf 819749700784979998) (lf 1007677) (lf 1007677)) (node (lf 119311441764553) (lf 8265096203806836424750) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664330421) (lf 792718756098211854) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8117414155484147122316) (lf 12886392899) (lf 9002902910864219226148) (lf 8117414155484147122316)) (node (lf 97926681115943860034904130) (lf 954849988058923038) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 14967038111) (lf 123158188703840) (lf 14967038111) (lf 14967038111)) (node (lf 17114833121) (lf 1062940781927301158) (lf 17114833121) (lf 17114833121))) (node (node (lf 128104447402121) (lf 139651063988302) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 1080973873006903368) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 1080987068757049440) (lf 16577847527) (lf 16577847527)) (node (lf 3178821) (lf 1130537662727225452) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138699) (lf 105564056289308) (lf 8707754992490189996044) (lf 1138699)) (node (lf 106114751783081) (lf 900825489059938332) (lf 106114751783081) (lf 106114751783081)) (node (lf 134704470204565) (lf 8855446056262632734764) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203773452463) (lf 1130494775062216712) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954862087519248530) (lf 878297596391964716) (lf 9002893894868871446548) (lf 954862087519248530)) (node (lf 1466539) (lf 7895990176750040891422) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 131953610621040) (lf 2056413) (lf 2056413)) (node (lf 140204310323415) (lf 1130485979774369812) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12886196380) (lf 112163273834572) (lf 7969885249331675054128) (lf 12886196380)) (node (lf 98531217821732469624815622) (lf 9371954882630858309662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876131) (lf 1144026467752984652) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 1062946279485440048) (lf 3195139) (lf 3195139))) (node (node (lf 11745452171) (lf 1144046257687216240) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 1008922876038611028) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789159081) (lf 9371909869724328706120) (lf 132506789159081) (lf 132506789159081)) (node (lf 3539285) (lf 5534689829625983565832) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335435) (lf 3178857) (lf 8707745983091911983112) (lf 1335435)) (node (lf 130304812884133) (lf 100066833694748) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510207049) (lf 105565197271084) (lf 6510207049) (lf 6510207049)) (node (lf 68727060930637) (lf 9372081008709192351820) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112161729912970) (lf 1144021518205829148) (lf 9076473702282449567758) (lf 112161729912970)) (node (lf 134702322573477) (lf 1008892084881047580) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415255) (lf 1080963977804906542) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192107185) (lf 1107970729612066824) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 188425) (lf 105564794544174) (lf 8560181045397803286550) (lf 188425)) (node (lf 1564735) (lf 954863187164561438) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 963882482523619404) (lf 8389369933) (lf 8389369933)) (node (lf 2056315) (lf 1130522263792844822) (lf 2056315) (lf 2056315))) (node (node (lf 125906229469349) (lf 109964249645128) (lf 9002902928456405270596) (lf 125906229469349)) (node (lf 48933166964745) (lf 12886376616) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564517) (lf 954873085050912840) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 1130534361507938372) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 7969633027961332547596) (lf 4764803079)) (node (lf 91277957943849737030778894) (lf 8855211860285916020764) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5704933395) (lf 918839888643194924) (lf 5704933395) (lf 5704933395)) (node (lf 139104396091565) (lf 9371909876321398472788) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 783713206178758790) (lf 963857187447791646) (lf 8560081961807954444302) (lf 783713206178758790)) (node (lf 135802505322663) (lf 783718704742776862) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288983) (lf 9371846805035894243374) (lf 6510288983) (lf 6510288983)) (node (lf 16577880243) (lf 1044920335097200652) (lf 16577880243) (lf 16577880243))) (node (node (lf 33537050976269) (lf 112162266964044) (lf 9002803831672416895012) (lf 33537050976269)) (node (lf 1581247) (lf 7822320294045380313118) (lf 1581247) (lf 1581247)) (node (lf 8523620447) (lf 1144031965176905814) (lf 8523620447) (lf 8523620447)) (node (lf 16980484285) (lf 1062939682415673380) (lf 16980484285) (lf 16980484285))) (node (node (lf 100617059360903) (lf 116561319460942) (lf 8781713156148537688168) (lf 100617059360903)) (node (lf 119310502125705) (lf 12886278222) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274567) (lf 131954281152590) (lf 7047274567) (lf 7047274567)) (node (lf 3457325) (lf 1062968269717995608) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13356032135) (lf 711654507528044572) (lf 7231862344203410636812) (lf 13356032135)) (node (lf 8781505959783715651726) (lf 98966516121628) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974726246480931749908) (lf 963864884029276204) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826438324303) (lf 138005084799003) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013723795) (lf 112161460944931) (lf 9076861011850404134926) (lf 12013723795)) (node (lf 1007679) (lf 774706002561171486) (lf 1007679) (lf 1007679)) (node (lf 123159866687700) (lf 8265105211006091182126) (lf 123159866687700) (lf 123159866687700)) (node (lf 1135041812513849524) (lf 891797947900542990) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10551960982613777399830) (lf 12214452291) (lf 8781623046772594769956) (lf 10551960982613777399830)) (node (lf 97926681115943859833552900) (lf 1134993975838097438) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348696) (lf 918844287360794696) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114603713) (lf 1130537658029604902) (lf 17114603713) (lf 17114603713))) (node (node (lf 128104984289417) (lf 1080981571400237142) (lf 128104984289417) (lf 128104984289417)) (node (lf 1053954476615417994) (lf 954875282463555660) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781927) (lf 1144046259633373296) (lf 16577781927) (lf 16577781927)) (node (lf 3342661) (lf 5239505895649074839560) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13624254603) (lf 918841536836894748) (lf 9002983962463372509196) (lf 13624254603)) (node (lf 132503030833321) (lf 963875883843239964) (lf 132503030833321) (lf 132503030833321)) (node (lf 9002984002601856041108) (lf 9372080991117006307372) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144046262788374702) (lf 882790748243132424) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5838725143) (lf 105564660326444) (lf 6125057705276382412822) (lf 5838725143)) (node (lf 2056363) (lf 9371729702649489375262) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 12886376526) (lf 2056415) (lf 2056415)) (node (lf 1144050111280365782) (lf 1130511268542185492) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 15033958556) (lf 13087801422) (lf 8707836077074692112432) (lf 15033958556)) (node (lf 127007083520135) (lf 98967590600748) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892515) (lf 138550679928910) (lf 1892515) (lf 1892515)) (node (lf 3416479) (lf 1098975076504469552) (lf 3416479) (lf 3416479))) (node (node (lf 1417261) (lf 1144052852273938499) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 1080981569588297814) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1049465172316979368) (lf 9372081006510169096264) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490135) (lf 6124994647185017716744) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 873787397950750854) (lf 3244397) (lf 8560181037701221892104) (lf 873787397950750854)) (node (lf 8707655931444491223180) (lf 92369446354972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 925775) (lf 954862088592457772) (lf 925775) (lf 925775)) (node (lf 68726792429613) (lf 1144030862041055310) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3154239499) (lf 783715955963707422) (lf 7305649321597894688782) (lf 3154239499)) (node (lf 134702859460757) (lf 8265096193911231774748) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804653068487) (lf 918839888777412654) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175177961) (lf 698139315498287116) (lf 16175177961) (lf 16175177961))) (node (node (lf 5972860937) (lf 963865983540641827) (lf 7305658340891777351716) (lf 5972860937)) (node (lf 12953575607) (lf 1135007172259708958) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 1144026467618766924) (lf 15101305037) (lf 15101305037)) (node (lf 2089211) (lf 1071941933532561430) (lf 2089211) (lf 2089211))) (node (node (lf 1026919682631049378) (lf 1080973874818842696) (lf 8560262136579375169606) (lf 1026919682631049378)) (node (lf 4899512329) (lf 131953476305008) (lf 4899512329) (lf 4899512329)) (node (lf 15638241477) (lf 1135017070146060360) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 972886381565771846) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617434119) (lf 3441021) (lf 5534689831825006821388) (lf 2617434119)) (node (lf 105015240155303) (lf 864786796436111388) (lf 105015240155303) (lf 105015240155303)) (node (lf 14295916691) (lf 1008911881190768684) (lf 14295916691) (lf 14295916691)) (node (lf 130307497500845) (lf 9298239993616737894484) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3288457225) (lf 1080971123556745246) (lf 7969876223440722624526) (lf 3288457225)) (node (lf 1107989974220161190) (lf 918826693564137502) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288981) (lf 8855355985369596788782) (lf 6510288981) (lf 6510288981)) (node (lf 8389566579) (lf 1130534357749841932) (lf 8389566579) (lf 8389566579))) (node (node (lf 10478164998020038606868) (lf 123157383241824) (lf 8560172045895129923620) (lf 10478164998020038606868)) (node (lf 581699) (lf 9371846796239801221150) (lf 581699) (lf 581699)) (node (lf 6376054815) (lf 1135039059573309552) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902529086) (lf 792724804284579878) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8486285992611741450374) (lf 123151745400899) (lf 9076897092324469669996) (lf 8486285992611741450374)) (node (lf 128106595131529) (lf 131954281611376) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 1008922877649223764) (lf 7449927719) (lf 7449927719)) (node (lf 3506479) (lf 1130538760896692312) (lf 3506479) (lf 3506479)))) (node (node (node (lf 73733) (lf 774708756574732316) (lf 9076536751577721241612) (lf 73733)) (node (lf 3288719405) (lf 1144013271868620828) (lf 3288719405) (lf 3288719405)) (node (lf 117112149942421) (lf 1144008871808450604) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826438094895) (lf 1130481580922486792) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5704491029) (lf 116561320149076) (lf 6125057704176870785044) (lf 5704491029)) (node (lf 1548467) (lf 8855211861385427648542) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 8855446057362144362542) (lf 761939) (lf 761939)) (node (lf 2023543) (lf 1130531059349127182) (lf 2023543) (lf 2023543))) (node (node (lf 14966579351) (lf 138551552819324) (lf 8781695104366632828964) (lf 14966579351)) (node (lf 125908377247941) (lf 8855392005370522796062) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 1080973873946427464) (lf 843877) (lf 843877)) (node (lf 16175079617) (lf 891809493645049904) (lf 16175079617) (lf 16175079617))) (node (node (lf 1044928033423917192) (lf 1135030259721961539) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7315497029) (lf 1135019267558703180) (lf 7315497029) (lf 7315497029)) (node (lf 7584161865) (lf 963880277192065096) (lf 7584161865) (lf 7584161865)) (node (lf 3293511) (lf 7231754255613330292744) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7453250302387237781643) (lf 954870333855924252) (lf 9076861010750892507148) (lf 7453250302387237781643)) (node (lf 1080969475564880040) (lf 900805692616146972) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 65426915254343) (lf 918833291707645998) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856946281) (lf 1130512367248523272) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985488007) (lf 918828892922937388) (lf 7969732112650693017622) (lf 100615985488007)) (node (lf 4094009373) (lf 918833290633904158) (lf 4094009373) (lf 4094009373)) (node (lf 1728667) (lf 138551351476348) (lf 1728667) (lf 1728667)) (node (lf 1144050110474928310) (lf 1130533258775068692) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 417827) (lf 123158187999299) (lf 8707908134668730171440) (lf 417827)) (node (lf 1035937878814244998) (lf 954857690277511212) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990851) (lf 1008923976489762902) (lf 1990851) (lf 1990851)) (node (lf 3358987) (lf 891820483057057819) (lf 3358987) (lf 3358987))) (node (node (lf 59926672416781) (lf 810734804814512156) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097415308) (lf 1144037461929738336) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040960235) (lf 1135019264605536332) (lf 16040960235) (lf 16040960235)) (node (lf 3440987) (lf 8559964864919107715080) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1409392645) (lf 3244399) (lf 8560262102494514708488) (lf 1409392645)) (node (lf 1433647) (lf 6420241642551826022428) (lf 1433647) (lf 1433647)) (node (lf 794701) (lf 105565331488812) (lf 794701) (lf 794701)) (node (lf 132507057873101) (lf 1144031961552699470) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43433863667727) (lf 105564056305694) (lf 9002749776382260445198) (lf 43433863667727)) (node (lf 1098981675319574676) (lf 9371909845535072895004) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798002144061571222) (lf 1008911881324986414) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1990771) (lf 1130494775330652172) (lf 1990771) (lf 1990771))) (node (node (lf 237595) (lf 1008913530592428078) (lf 9002758795676143108132) (lf 237595)) (node (lf 12819292335) (lf 105563720106014) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 138550545711182) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675347548) (lf 1130538756467507222) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10847144907794593103878) (lf 112155421147171) (lf 8707908156658962727000) (lf 10847144907794593103878)) (node (lf 7047159881) (lf 12215189582) (lf 7047159881) (lf 7047159881)) (node (lf 15906676901) (lf 963882483328925772) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 1062958374113345606) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3359103) (lf 8707529812508821061644) (lf 10134560903)) (node (lf 96218744414351) (lf 7822203199355556839452) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 900814488709169196) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8855504637150434525356) (lf 9298167937122211463254) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 106505) (lf 1144021518340046878) (lf 9076689875064563744782) (lf 106505)) (node (lf 9076653868811560468630) (lf 1080956280149770270) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 1008901980485697582) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576181) (lf 1130485979371716622) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14832345237) (lf 138550546030716) (lf 7969885242734605287460) (lf 14832345237)) (node (lf 1630403) (lf 8265060166213724373022) (lf 1630403) (lf 1630403)) (node (lf 15101321431) (lf 112163072426060) (lf 15101321431) (lf 15101321431)) (node (lf 17114783983) (lf 1130512369261789222) (lf 17114783983) (lf 17114783983))) (node (node (lf 92919941079177) (lf 138549404860494) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044945627757707400) (lf 109962437705800) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040927463) (lf 1008923977160851542) (lf 16040927463) (lf 16040927463)) (node (lf 3391803) (lf 1130537662458789992) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13422895238) (lf 98966986522652) (lf 8707655913298387664908) (lf 13422895238)) (node (lf 1369155862660497452) (lf 100066027749404) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 134704738771093) (lf 8265105209906579554348) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192090799) (lf 1130485978969063432) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136348821) (lf 131954482937968) (lf 8560027921910960783380) (lf 117110136348821)) (node (lf 1564851) (lf 864786796570329118) (lf 1564851) (lf 1564851)) (node (lf 104576584825608356753915930) (lf 9372026949020989390894) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13798732086116386390102) (lf 1130534357884059662) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 12953313437) (lf 109964048269379) (lf 9076861025044543668262) (lf 12953313437)) (node (lf 1026937276964839618) (lf 9298122870339612098590) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892581) (lf 963882482657837132) (lf 1892581) (lf 1892581)) (node (lf 139654084690112) (lf 972874284790382640) (lf 139654084690112) (lf 139654084690112))) (node (node (lf 3154485291) (lf 1144037463741677664) (lf 3154485291) (lf 3154485291)) (node (lf 130305886871749) (lf 123156577386574) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108608430249) (lf 1144024264971239496) (lf 128108608430249) (lf 128108608430249)) (node (lf 3244369) (lf 5534662808028219293704) (lf 3244369) (lf 3244369)))) (node (node (node (lf 5167751181) (lf 1008913529384468508) (lf 7969660050658608447502) (lf 5167751181)) (node (lf 12282405043) (lf 918820091125661724) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 1080962878293278766) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856913457) (lf 1044920334828765192) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 819742003734659206) (lf 954870334929666092) (lf 6494001593950499291158) (lf 819742003734659206)) (node (lf 12953559213) (lf 1008905283181477918) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 954873084245606472) (lf 1810525) (lf 1810525)) (node (lf 974965) (lf 747682760361295894) (lf 974965) (lf 974965))) (node (node (lf 1466531) (lf 138551351337084) (lf 8781713125362212110384) (lf 1466531)) (node (lf 4899528773) (lf 105564794585134) (lf 4899528773) (lf 4899528773)) (node (lf 7315726437) (lf 1080987068085960800) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 972885282054144068) (lf 3424537) (lf 3424537))) (node (node (lf 90673421238059478307651596) (lf 7822131141761518780444) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302181903) (lf 819750801236148268) (lf 5302181903) (lf 5302181903)) (node (lf 16040943787) (lf 9371900864724097204300) (lf 16040943787) (lf 16040943787)) (node (lf 3408225) (lf 7305649318299359805448) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p41184 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cfe19b85b908ee0d9a99ec26f0ec14cee09d800708ba038a99cc555099d4cde2aa84d0a66b1f243e953338e9e1bca998c7fb0f4d4cbe27683eca65b15c4339532b8fa2203a994c223033d4c9e31e93258ae21b2a991c3350b1a110c1a653218de219942bd44a3867e0eac1ae44a1894213ac2515253809e494a98fc433093d4c7635385a10af54b162d0845b25891e8e19e87a2a63704ec97253198b7211f41b35317807e018a15ec5cd00860de215dc2bb05be0af298ac6cb05061912988c17326214c4e2468378a62316c401b81a086e70cfc1b9530f87720192152c04906ed0a8615282d7054148ae027922aa0bb33dc17c8c0e820f0174002808e8207041c0038102955f026c04e8aae8dab032407046cfa0ba19f483046458daa158c36746418c8a1584320530d8a2e0fda985c7110a1e01fc950861903fe4c2641c87af904a1eba983c5a5032d4c1615981d2a607115c27e530180d6022a97fc6a70d994bf635385a10d994bee18f82b4a197032408050c1a1821c3438490c4a183430438590ca9be7105c21384211be5475e116871323ad484e14880e0a0e71674909506fa0e641bc384906aa0e71c343859072830b05c401081f903094be635392eaa5ef032407252f581be0a7a979c06b01494bc6035808e8def1c5c38a875c8de71bcc2b586f6a5df05ec0ddc5cf03754a7e18c929ea5db02a40f1806b04354bae2e3873f0de14ba610a821d03c60232973c6f10dde0acc24e52e580d60232971c12b024a0232970c4350d654a5603580a6a2fb4a548be52df82fa078c00b52dd801215ea96dc5bd06cb0cdc1b251ad8e121c348d652d9866e00ec1b352d784fe0bca96ac17b0b9615ea969c5d9033e4b46338880e907f20fc42087e0a507001c94152cf87460e2473b52cd83c20922965c4151bb54b2622492c7906e1f9641587e4a58b0cf41da835ca58715ec38c86ad09f920ce2df85ea831305c490f81888edf20cc3b792c18ffe153a95fc5050e3d0d2e19a834a86c70cdc1b147d1905a1f4295ec4e909f60fba95dc17103091c863888720a57300fc02f52b783a6076c0d2805ea56b092433652b38b7e17a2957c719255d4ac619a8583072a0d2a957c6a909f94ab60f0807101494aae06480e2a55314741a883eea54f0484188809f02a14a9636186bd0af54a8e38986dd0e694a8617c86190e494a7e0f08263049d4a7629b812101de053494dc4830ee21e423b4c00d000e151c053476780061da43b352998bfa0f3a1bdc04d06f54a5e8e087fc8eff20ac3bf437b867e12642e6837aa2fb45b4382917ca52b1c343819174a5270c9c3a152918b3207042f6528f8b0a0612946c45f099d1186245837888ab115423084fca51705ec2e281c5036d4a261599268a50f01c411f80a4a50b054c0809283801a029a940c28705e549fe28e83f2a4fb09fc15b527b82a602940068100a4430494910527981920412866d277219a1c3486352778e0a1c0c86047438e2e1d0a93ac33d24e705e400b5271886613f240dc80f105a206a76ecedf1dba13f2937c5a506b51f363fd87cca4db054c07f800d01491e6e417879aa4d7054c05552698d4e1bd2933c5c324bd499606582f2a4c703248eac29901c91e860a991d48edb1db43d04077825601da11bc23704620bca930c073014d488627e82dd028d1e36910878c86eb0cfc1ba525f867e0dda92ec5c90ba2092a929c33f24a5496e90b8ec6a48f491c3c652598c8e093a92bc7730f251c7e388871ea3ab029c00680fe8fbb47543ee52558e2e06ec2e585cf0e85494e2e88376a4a3173c0dc524f82f606ea926c0cf01fd492e06480fea49304b40b7524790821ff2922c0db002d490e2b886cca4830784127523f8a3a11aa91ec5cd24770cfc1bd5239867e17441bd523782f617440dd52358c620fc2919c7450e9a3722918d2310e9e1d2c6d152319c0e1d346d047db90821f6a40bc827102d48be35386caa45b145c1f747c9905e1f22915c5d1037148a63fe87e990821fa2913c7830ffd1dce3b987dc8f5b20d43d65225a3921ffa911c7e92443210441847ef90061fba3b8c7710fd9487e3e687fb0f3d487629183f4a4370bfc8fa52198f9220bc4085217824e04ac053521586263252909c5f70c7948462e38668a41f0784125520d8b8217a2905c1e10c6e063410a45f38abe1bc22f8c5f10abe17ca904c56b0ae219a2903c55f0ac219a2902c7751075480e03c860523e948062e386f0a3ff0c5458451e185ee47828fec7130a72192439a51fb857e47e61738252a3ef05f40bf82f2a3eb078410c51f3879613f28f8c715061618e439851d98e2247623c1c8350f0547be0c591ed8606084a8f5c341068613f28f4c4ab085a11328f3c42d0905479606a86b508d9478e30881fea3c3144c3088724a3bf09fc8eec1e106060bca8edc11f0a2604da8ecc5130e451e8e2d0835c8ce320b43d1466f8cde15a433851c5963602b604d91c4815702ac00280ac900b1c4c29c873a8ecb1d94402855ca3af474439d51d5904a211a8e9c22d23a3211c3dac8250f691ec642087b0a39f032400b51cd810a005a8e5c43308d9472641a8832a38b1c4c8e251c790821e328e2c53b0242192418a873b02a2470e424879590061e528e0c841107d46fe03c8218a37b0c0c10a47758eea1e228ddc783106a1dea8dcc3c907d9) (q (ReplayFast.packedGroup 6 0x4fe2968d2d127f1500e03783e1253150069fc8583004a20443e4834ca5a7450484b9117224a4b4c2d893b70ce2203c9ffc5d927f215fc899937722854ff62d78364a76f00cc9db53fb8b62067a9fcc5830bb14f3684c839f2135455e344868122ad4ef696d93a7a6624d1a9cdc6a727714d2e1ec92b0a6874fbc84c91272642446200fc01f088a0f641a453218b7a0884985d30b25b54c7618f82b6a633427484b840122894c4e9fa85bd04424c2a904d209277142761ff83fd21394a8e951913f0712452a985c7d90f52067a973c5cb036d4b4e892868922814a8e1cf838722814a862e88378a51f170c1bc527ba3d64ef2936c5c7264149562e792e6a46716c4969522b8afe4c4a909c5b526851b7e01c86dea417130c9cd51e3807648aa8f0c2f926152106022926c906b011493d47a1808a1e82416c17b24a9209e17c91e2904b012c9e648218cf64e9a406c33d2639202e01d934a90130cdc98c47fb8196484a0b8c171251d1fe638892a08fef14d495147f58e9648ca09bc11f026d052e090814a82a304840a847278e221c9a0c1c1710305061e0b881868273047c09c4133823e04ca09ac11f02690d1e19a834686930cd41a4434f866a0d3a0a7c121029d0536090814c833705cc0cd4367866e0d9a0cfc173033d06760b9819c8e6f1c4c39b473d8e261cf239cc7130e711cd638987348f8b098490547c38e224782391c7110e450da619b83688e4b1c44392473b8e261cea3cbc7c50f2d1e2e3e2878a8ed71f0c3b547d78ff61f5a3bec8250ef91d8e41a876285a720d4169477790821dda034c84100d109f6410827c8fbf209c3ef4003905a000a2aec80d0ab91fce405855c8f7f20242ae44df8ff2137a3ddc7f709bd1dde3f984de8ec71fd426f42d38f7e0b4a13ec7bb04f901a63bb806880071d8c001476b8ed6000a993c7290b364c9a9fbc5710c794fd62de803b27e70ffc1b253f18b920dca9cfc035273d4d1e01d9346857b0cfc15e42a5867e0a92983c179260d4b8638c92e0830b162c0c252db80764b6a94cc34125314a9e29d92a6a52317149485287808e4a1a069c12901a51ace38c86b283db05f40f641b782f606da1e7c341079d051e0928146832f05e40cb419582f206520c9c179032506d60bd81b486bf0cf41af46038e36180a1bcc33f06f10a2e0bf828a887f0d0c21f415d824e0572398c7150e61476617d91d886b70cf41ad4359867a0d62928c04b24a120762e6881ca517011c9455237809e48da937c33d24dd47c629191f0a7df00d401d9090a7db0b9c17082b6a7d703ec0d180aaa7d310cc24d53e78cea19a210ec29105e5085e10b82d904394f961d5925ea7c7010c92f53e182760384006808aa7bf0ebc9eec04327b7172492f53d9875e0cfc24582bca7af4cd41b253c980824f229eac45f26ad0ac6158815501fd4dde2ce9376a7a709dc8ee8278900700fc02e47c1863e477a3c4c78905a6200c3e053cd81924f329e8c15301491ea63e187a8a79f0c940b653cd856604129e5c3cb07e54f260e1805ca78f00f402f53b98b8e4ee2969c173044619fc96953c5a5a217629e1c3b5262d49460bd82b324a14a1601f9284a6574cac2ec4d5388fa354a9e0c3c524bd4efe3ff87e3906a1f8a9ded2af09fa034421f530382760ccc0b7446388c64c0a1a6c335069906860b985b103414eee18382f2a68705cc9cf822726854ee639f86ee8377012c0bd82b303754d5e2cd9356a65304ec070482b82e64ca23f6c47f09be1fb441587f6a76f16c49a4533988be4ce29dac04924754ece2c185ab0cfe17629d8c5f70e7e19a29d7c5f909f94eb61a884cea6eb013c91c53138d0a176224bc49726e920be026931288a7114c27e481d867e013424c8378900f19642ae881d105e201a9d5c51d08d94ea634885e8903f209c40f53a783ee16241ee9382a74b0df402f536b839e4daa9a6c59726994e8e0a98100a69b11749a647bd90821ef416953618b864d829a4c17326914e8635386eea45711e4915539f8b6a10141b253998ae219b2915c3370b7a4e621bbc33f0b860ec41bb447382f648aa237c46f09c611ca9c2c03b27094e7617f821286bb0cf41ae539b8b7a00ec19b84b327334d1c9988366a72f158433653958d364e4e2ca93918b8217aa9c7c4f309da126a9c6c27f27170bf414d538985ce09229c3c5630ddd4dde19e9376a70b4cfc998934ea70717d430e538182e606829bfc13b02cd4c4e2e1833f075a4c4a9bec48d21954a2e11c928aa6f715b42b78016a6970cdc9a59318a6634cc43eb534ba6961f5a9bcc33f0b260ea49bbc3e906b50f9e1f383e109f94d862cb9360a6eb124427e5373843e02a2230c33f0b820eb4230537182760232157c2a9055e0bca414c7290c7917b61d485ec8dbf16e419b931908fa1f5c36f87fb105106e60bd81b8a6df170c1d4936d8b2e17ba411c7d70cb21fec411536b8d3617c29b4c06b01514d9e09d80e2a6cb0ccc0b645bb82e600b42dd53638e5219129b0c3a90bd14d7e19a801d06994d762fb866ca6b71a2c2df866ca69b0cf49a65359a64a18ea9abc6a70e521b2a9aac73f0cdd4d4e3c1878ea6a307a4179534f82e616ee2dd81a0838b17140e2869b0bd54d361d9835ca6971fec3d39346a69308840cf534782e616f40d05345843e02ba9a1c7d72662067a9a0c13b2555) (ReplayFast.packedGroup 6 0xdf40b993f50fb21ea42de803526920af41be817327ea1f643d48035003e0684894420d8a9a05b20b9c01f0062510c05d9124812f11a4072401f80620af41be801f212205cc04b9099077250a484d4173875e0ec4021909921361c0491e90a0818f1c0c38493d52141025e386870b0e0a426c84f93952141007e01882bd20960ee487782bd20960edc1d883b900620df400f913f226a0cdc2de93f50fa61f643e487a9016a414c02e8803000a001c87b9151012e434486e4097806605cc06380250ece025c0cf401f857a0edc1be9055016a435c401801f00ba001400393f50fa61f2481c813b26e2022c07183d1041a11041a38589022643ea81cc1132081007e9fa87d30f92200c00f81132071007e05a93f50fa61f2400f50d79006044c8795055857a0ec43858705228e4e548a4504b80620af41be90db07fe00d482a911b0b5e0d943e987c921be44641da91150b0602d482585552606133c86b8441004a0d3286fc4a7287541561ff82bd06fa4fd43e987d50f921f7c87c911722960ed489b80b520aa0174002800726ce4554106810701160f4409d90df004a0d2422084cf0a9a0594214867504f1445e1be93f50fb21ea401a81a0a1f3200c386811321f1436e01890db2886445a86dc2bd0062511486d9141075e452a86dd133068a0df4a2383af0b6200cc0d0870921b64ce48a35447a88644faa22c70d2282510e021805ca87750ec88d544187ae4ac2899d441075e44caa20d13f075644d2a1fc70d228143be88c8803022643ba868c13b01c6022c220820d068e16248a65039a1a20094222834907a20f5c083820d21f5007e81c9041003e4342a1ec32305e54d9e1eb8589068e0d2c220802526ce437aa1cc54d02d150de1998278a86716741af5313807e432a890c5c9247540e6086903880630af41be803107720ec40e791212122453e05d9112a243448484c90970e161c1484f90a1273642749de51218066448489f9313224d448605d9125270a1c2c8a79120a8631454235542580664c4a968c51509f944ce1da9132a547203c9fc514f806644948979213273644b2890c03322924c4c898511fa76e1a24968504f8cfa1a248969131273644ba018c2bd06fa413c018909b223650c48a083af0226452a88ec13b01d143f617392fa80630af41be803121fa4242018d04f057a016c8a780310b5216bc91d911680634a8c88a858300620df438687030e124464890911f075e1a9c88b93b907fe44741b2867d26554a8e1da81132231453ea1285b100620df40d087a70ce21f5c40793f50226453c1d7913327f21c0c33e91490e124a8c8a2542586fa0eac1da803103421e9c3eb93f52849413e15e837d209e424484d90fda1fa50a684b870321424ef484e870927ab4e6c84f50fd875e43d63869098a09f0af41be904f21de43f4a1890f4a1fb016c91e90fca09f0af41be904f28660eeca1b93d5222e44541ff80350b5e0d943e8880f27f219f43818709223a44849cd911ea7ab50a401993810f4e19c486d87d7101e4fd489993f90e061a0c8a4870922864f548a350db8f4a1e9c33887c90fae203c9fa913321b6160c9fc80250e061a0c1a691490e12450c2209357228d50ce82794390579413e82782bd00b60df41d783ab2866452c08c90df0192432c09d80e1020a055413f837b056d50cea19943b8e1a4462a19c0330e1a453e8a79134a7af145c1f6515187a20f5c047820d2299453e38191530b624e04384867122a2203c35393f9277219f48a7504f857a0df48279437287250eca19911727ae4452a1dd0512862412aa19c033285250c4a199132a8730df4a1b83b50e1a44fca189118a86f4504a18911aa09f0af41d783ab209e50dc88c9053229600cc2d89432a86f02d43869054a09f02d48275433a6421f1ca17c671270150b62ec93f90b021c3484a909f258a426215ec2bd2817010402f534b81ba034a990c02326954a8e9cd9146857b4a8c95c82bd26424a3c84b90910b7a420c01b93470f4e1f5c1b3847928154c8615e92a3257250b499053438b1a0d32990d42f07fe4c840899342a85f4a3c87a9337284950b69b582bca82348641a352d3a7024cc41b342bda5a6426c95c92a32106424415e90970b6200dc0d093bd0f4e19c43eb880f06ce11e484c810b20f6105c9fc85d9212a15f4a03c45d06b90af615e93ff8e064282969c06528224a8c9ff940707fe4b4ca045407817644949de9112a6874cdc9a153ffa8224a8c95c94330062501c1ff9141222e16c40d08671101e02d420b93ff20a1501e95192b9280e017c0028d51285a0c8415a827f19f950b6a1a813b285e4ef4a16543582ce09b40455407816a501c9de9050a86743d4877943187fe4ef2a17c10b21b550b608590d6a857165c1ad52a3a66e4a8aa14c5b10b7a45029e6c27f05394a8e95193cd21324a3c1c39096a83f17042f752a3a8464a8c9b580bb283d509e3eb80ef06d15096089913ea847010c02f5321806a43bc99090f0a8430a04069541fa24e0e1c892541d838e0104030541b8b824e82a0cd33506cd505e23584f307dd4f5e2d783ff006a008c9eb934aa1fb43e438190fca82b10041ff9144a827119c3d1541180860dd2947c043251d503e2a4815ca81b0f2c03b51fb863e47eaa05d3372131502605d80b52099501e05d80b5209a070c8255405a432))) (q (ReplayFast.packedGroup 6 0x1149d153f58b7e1a442f553ef882e10849f753db80924f6a9a1c44726854b4e23a92d288b3011c22c53f3811203a29ccc56b27314fbe1a59335a66a4b6a9efc5a506b94f76246923aa7ab07040ca53d185e64c5e355828aa533169489e51b5836e1f040dc51b18b460a640ca51a9874e501a8afc5a506bd45660379298a27316bc9f950cf8ae2158436850778b0a16ac33f9139262d0066877902520ee457c8d890ef204a0e8c8af91b1219e45642c28019236a16ac33e9115a22a176288cd341088244641a650cfa1de409486791a8a1db089c9fd4019a1de409400d801922b243b4867d0ef204a02e406190cf230604ec1049300a753433c87780b9204946de2d5867d07fa46da8afd0ef204a457c0619182a28307048a0482b8b6e20aa9cac13b26014dce2ca85e8a4cf0134933532b8b220d2a2c7c58f030d44469359110a0ef02fc83b515fa2be41dc87780bf20494a2e1e48602a32b09fc15c515fa2be43bc81280b9232a433a8cec04527a1465603590ef204a043c08a911121da054c09d9434a2bf43bc812919522be4a2c8ce51a9822a43b28cad0ef204a46548cec0b9219d46568779025232a4cac9b9919d075a46a29b9d1b507fa4ef2995d32b26d3054c9b3c04525294ce610f930aa657066415d8b9aa32b43bc812838b232a46728d4c11b23514656877902526de0e5c8ca52a38096450287dc5d1036d43ce34483890bb143be87790f307724ae488890fb232a4d3499550fba1e64a8c0e69159004e164487783b9283a457c99c928921f61e92995c10b21d94c3e1bf9424a54743bc98790f2a36f4cac1b250f5869648642ec50f3a36243bc38491b7258a4654879918326721a241ca93f908a6203c83b9367075e467487a915f07ee433c84dc03d00d6426a87ac39521e6460c344845320ee4fe440787d100824a8c87a8364a6cf4d9ca05915ea6cf43cc8c190ef0e1246dc9629195072a0fdc9e390cea67343bc99c91b10b5616bc8da93df23394ce687783b92672457c2de85b7233a4f748da5339a1de0ee4a0e5317804207cc95d5303804a061a973c3b9039a4c5a944c037270143d601a90cf21ea4a2402e52a3a1e6460c34485af00820ff41ff91b5219e43d422c9289837e456291cc7e50f75487e2d18194a2ab0c0c8fa51518b32064a89cc79b1022176288dc0270b22487a877d1a9227243bc8ce911b0e1a46c48ac803f22aa16448a8521fa232487a8aac70d236245548ac521f888a0d328aac03f00ba017c0e383b722be46540138187213e1e628a8d195076e017a88dd1a9223644e40e68802a29f04ec0b4514b861208528a4c479070e0d9a8a3c5bf275145162c892bb243e0d328a0c5c50b3244f60dc81b7032a1f040c9513b8b4a065289cd1a90226444289bc1c300c944d62d28192a26708240c9437780860dda88fc04324cd43ce879919d0086447c8d49117875e017a879d3c922be43cc02f8065007e073c15d91b107120ccc69e50f3a23e46a41dc91b121e6445c867511f8226444401f805d039e446e38691b0a1df010c02f83b121de46c2879d11f21e6073c8d893c7076a43ba879c03d223643cc8ca83b500c1446e01e90ef2362446c88fd0f32329446e1db8060a1e700f402e81cf236243cc83b81c922b200842c2932122331f3c3b68186a22b204487dc79b030d43e600680e4a1e701ac87990f7038607248af91590b6243e48ca839521e943e601e93a50b0a16c401e85d9101e426c8ce83ab00bd43de01e805ca1eb009c2c285d910221f243cd834b25760f440f792f0a1e700f433e8689236a460c11e9368a1df1c348d443f78b62447a1f8c3f109ca0fda86ec73f2411427e3389346a13b16f401d822307fa4c2a84dc5bd007619c49b9819ea12f18c434e5083848e41ee2e5924e88b3091c9734453a80a4c8215ec3210571031e21e86af01a500c622c8452803f007c0208031018e48e484b40c7803e010402e8031003e071c84d90f5057a0df4018801f038e426c2d781c321261a24a16880f0fa220443e480c120520ed484a8583018e42741b2800100720d348418441268241ec223909f27fe206e2e79288818f071c063909a8ab31a249fc4031803e00c40e39038806300c415e837d103643741da8559017644a286fc20720ab17ec32d504f8a9e1d8c3ff4559806a0ffc2d783650faa1f4440f880f21be413c9fc85d921de44e42ac9054a1df4fe42ec85810e0644ec9cd913ca1bf1a2482750dd903602ec89490db8e1a449a86bc6890cfa44b2868c27f0535206e9e4801e82e7173c0db4031857a206c1d784a7006244cc2c1801f06fa4f240b99124a1430a1c970481b903650fc89f509983d215ea848c7032261413e89491230b5e1c0c3848365209e1f449515055844a1962825c46706bd41062b4863aa073010402e481b803e010491c41738d121c0c3849149228e173c353939b0dde50540b991448ecf17fc32dc06d03d905ce39985ab044a196c40d85d8806300c48a083b9227d00c61d783b12295007e15e837d0062007c0b990912126510c84b85bd1006420c3b3909907720ed484d90950d124fe4407867126211d9e0b980311006420c84882bd2886425c2de93ef06fa11e496941a1a85e203a0b9c01f229e05cc01a82bd06fa4fd43ec87a90b7a4d2415e81a10772007c0188803224e044c87841a1857a) (q (ReplayFast.packedGroup 6 0x1a2c9d854df81820082959c5930d164acaa57c5c50bd505ae092812702d54dee75485e8a693092c0575345824a049c0b45243a48618f295ec5bf0cd149ce73a83831cdd44561d183951cdd3dbe2b886429d5f04a4095927291f71a342e393b0919700bc1b341858bee4b52010c8fb1ec61c347ae88fb1ec63a840c282ed02520b6c0958eaf002e05e40bd85670aea084c7918f37004216142d892bd119644542b3837d07460e241ae8e691eae116c9ec8f6f0df63dca465c18511f63d8c09581291d5e005c2b3857505b60bb40bc821302f63cdc2d892bd0bae3a84797817902f60ed40e988caa57b3a8427d84e91ea60fbc1ca84530cea18fa757c8fb1ec63a840c284fb09d20cf419f85650ae63d4c1f78f571d5e19d431d87290e123dba757d3210f9220442d7839527f123ee750818509f604a4274812b11f6005c19e833f1ea63d5c1f783d906fe26247578f5d07723cba757c33d1ea615cc2c984e909ee129c34b863b0e523dbc2348443134523ee750817905b60bb410985751d5206142c98eaf11f6179c31f92bd076e3cbe05f8e6891f7164c47d4eaf9d4205e416d82ed04260494460807b10a53aa6094812b26f53a6e1138cb09d2f15a432148fb8d2e17a247cc02d270106260c4834a91ef0e2c1d08f96903320643e6834a91cb141444ac531295d224624582b890df088c76e40af8256049c057418585b60bb410c84fb025213a40958127112a3d9c750886f1e4607e447283f5067a005c0bd856f11223cdc4609345030a3d5c3cc85bd007619c40cf821f015e23ec04f8ec691cb3c8c0fc83db11c921be7508f6705b60bb410c84fb02520494274812b02f249d400b83f51ea60f7447c807b10dd239e094812b11cd225674b84fb025213a4095889503ea07dc74d817924ea005c1fa833f1d523abc4d083ff29bd239e0c981790aca005a44ac2db05da08644738e971e5e13a427d83f5242e2252472c129025623dc47c8016912b0bb409482e30256049c12488e5112a005c47d8891269223da44ac12711fa23e444a9349813e3b2c1ee8e929e5f0b6c176821909f604a4274812b067a005c47d83f3081a23da74bc12902563acc74b801702f23cbc0f98eb305b60bb410c84fb09d24d241f988f6a693049403e8856a68b497c7c4c3ab0752075274bc2db05da08644738f471d6604ac093833d067e3e247cf80230b7a00ec9a28f2f03e6164495d8e970f314d162b28193268a3ee40e694e09d2f19c49a48e96a68b3d1c19f8f9f067a3e249a287cd26414d1601d85bd0256049c3d393b71d2f067c9a28ed891cf13ec09484e9025605ec00b833d0aca0fd44738eb31d2e3cbc0c981bf29c302f47414e97824a07cc74b48e789d213ec19e83f511ce13a427d833d07ea07d447c8eaf87b60f5c75248e78aca0cfc19e812511ce07dc74bc8f900fa2162473c129024a3a947548e9b0b12064c0df81c11ca23abc00e839d0d0a16bc2ec88110f920d34220811501c63a5a472c1290256239c4728016a9bf485c74954dd81de0532a6dc05b0352076294cc5d1009e4a62040c0810271536630f86290af5535e1a1833f093953562ce859b08d1534e38d85fd09f953460be817b0491533e07980f9002d533625084a50866134aa65c433098e11aaa64c29904a1531e0f3824ea98b0cf41a083eca9871afc362857aa97b077c04e94bca98315ac2af86d0a97f0f141de85c3247552f612b83130cae475aa5dc507295952e628394ad244e153aa5bc14728260fc2a5ac5db29670dac1dd54b189e613b424f54af82a2491e923854ea95309a4a5454ad85ee01ec09c54ab86360ca43af54a983460932a53c5f9079d45668ac84fc84a3168c0cb424d84a20b8412654a58c5a0fb2a51c1a30575528636b82b6a93f068ca4ed3ed0495526e36e947ca933211439c54978cae08b2a4ac1df04ae4782a49c43b01a5524618a853d0e75523e2cf8192a88f0354a23548d8a1e1c92a45c6ad087d522635793faa4b3025492c5487845a1ede3ca87b6a90b1cfc15b548381aa1132a40c4b5089951fe0ef825903fd1fe628787f8a8fb10b42558482a8f7191c39d547989b61132a3bc6050e6151d60d792faa8e718ac310857aa8ab14d4a2a54578a72515aa38c83d27fd51be0c58281053520fe21684ab0dba113441f8738a8db14ec18a9456a8d7062c14d54698b8a17a2a33c64b0e75519613f829ea8c713b41f943d387a61122a30c59d06b9517e0d482b4a8bb13cc1f9545ba3821ceaa2cc78b0fcd515e324873aa8ab1b7439c54538b3e0652a28c2fb0a261814392544f8316512ca26c7290429512e0c5829ca89310cc24e54478d6a0a7aa22c047002d50fe026924aa8770c4c18a8ae0a86b0c5439c942fa3860542a16c5c70ddd50a62e68372a82b195c39d540785ce0852a02c50b0d761c8a9ffc6bb23b14eee18c824e8fdf1fbc42453a98b9a4f8a947c3cf09f9473e10981e50c75440607586d705713fce0d182489fdf01341ba402b80563fcc01d80391fdd3fce0159001006e3fca015c02b005a00bc880518387624a3a2f6c5970bd905162ca93f481cf039c092814509f9444602291cea1df16f40cf50258da21b2c13f93ba889f1ddc3f0844e803300649d493ff230608f49d490ef204a043c88853ffa1de030c81253fb81960a2a9f9d3f3032d420e0239082a747) (ReplayFast.packedGroup 6 0xcfc11e85ed1d15039e72c8171080a1db411e8e5126ee49cc73785831cea16bc73480e70d1243cc40787d102e2394411e898b00520d941ff8e55008e3a2e96e8f7303aa2f1a4c5c98b07fe3ee472a4e59880a396402f498b825204ac4c5898f002d39663b68405007a396474580bb1d9d3a2e202876d1cb20b8c02082ed007a092427884fb007e08f427484f71d163b0c75e8389213a202c7718edc9d1710143b680bb1cb30b8c02082ed007a09240938f571d8e0e241ff8ca701322cb23b6c0e71f3605c473f8f63080a017c01e8e8b0176539a202c0e706fa10143b683b51cb23d8c7cd8e8b242e02ec76a4e8b808200f47a194251da9396672c823d024a04ac7cf8e509cb339441be823d05da049427882e309ee04ac045808d03de0f4431381891cb200a4020803d007e3d2c1248ed9094a007c2c28e831cc33de479d94251d953966092812b011a0f4404581ef1cb2160c74192171d81396690b8f6a905300ec98541899e463d4c01381888f9f00ec909476d81ce08f4728925b077d101672892dd0479039e11e869702e210141dc83b31cd21db49b585bf047a17dc0b883b9076639bc728837d024a04ac3e78f9f01cd1f3e72885930bd6074410888288edb05c420283b9076639bc728837d047a3bac3b680e726ae131c22f881b1cb2042c72e40e79cc2009c2c882f109f604a416d84f105d213dc14e8e8b0b1e1e7c3e6834d268611040738e588edb0ee40b883b31cde08f47288eeb1cc20df42c98f370e523e343e7876d1e124c0c0f78e5908be4ce27c6c0270b224cac1a683d108824d6279bce8f0dfe3a2a202c23d0b264de4a34823d25663944092812b080a11860f7808a880b08f423081710b264de420280291e6e4ddc01e8f4b9e9608f4092812b011608449bd4f4b89f613c427484f71e963e347d1930f1db94dee7608f6b1e121e64338882b01763b0a7b5c0bb1d953b0605d8ec09e6f05c411e8e5126ee4daa784c0270b224aea230c23d26f2164c9bd440585da0b8c1258e691eae3cdc230937b1eae00ec7b58127007a00fc7638f091e06101411387a7284e2b8a9bcc69704794dae73a8e871cde39941bf909ca5bb0494095808b256b18c4046511b80923ee27d7c2ed05c64ad27b9c12502563e7a7a3c04725293bae0e08efe82e3030c0b8494b80164b72230c5b50b7a3d2a0c4c23d024a04ac046808b07a207bc1088f230b2206220b8c4611eae0e2c0b8894b0b823bac754494b82e20bb417181271e8e3ebc05c8ec7008e252c9d8823c9e8f11847ab838b1f5e3bae7b980b91d8e011c0228f3710163c0a4a5c24b01551186230804901723b1a230c33f0bda05c411e81290256008400b8f4726f23d4c1cb84611eba252c0888f0292973d747a981791e461644010911b22323baa230c2e305d2118441783ad057e252a985c5bd26154ce634b9326a6071644981417182e2030c7b1525f867e17b292dc3e925c53f0e01692329f73049c94a4faf8172496a0b8ce51018605c27cfc21101153d1e092812b1e8d05c611e812502563d1c11e81250256023404583d107d207bc1088f5325623c8c3e7876d02e13d9e2d7858321e53d1e00e801b1ea63c8c1f4821101213b8e7718f0d8b8e3c3278ec58306953c5e10f8f0d8bee1cfc346866a9e1316dc415819f044e3b1a77fc59f0422064a749c4f105da0b8c12984f7093a3c3475e8eff1e123c5c78e8477044e3a4a789c4f101d613dc25282e305da09247638f571e6e3dac7b994e5044e11f465e4ed98b8e19b2759c20b291d3a0e013818891bb0e141b2423d825204ac11e8ed929f20cf446e8e831f3e0ffc7598f131e8e005c030898b039e53c27a3cf1311ba3acc7a3936b1f713d1e46e80411e8e08f476c8e831f3e0ffc1c493bc9e2708f476c8e831f3e0ffc27888dd29f213dc1da8faf1ece537c01f805b1e26127423c8bdc9ecf0df411e8ed91d063e7c1ff803511ba53e41db8fb90b5e0d943ec87a9024e05ec4538f470132067a759d4eb1d6653d417682db29f93a0ea7c88dd0756010c754925e91bb08f476c80b91d0517b6094812b02f6013c00b423da9d63acc27d84e9047a17b4a79423da42e011c7a394ff1ece049c46e823d015523767cf85bd0076485c01e8e830716049c7e183fd267202aa2f6d4eb1d660cf4a7f8f6729f604a409581270092029400b8ea9047a09941308fc30bda3ee433e88dca9ff53d4a758eb305da0b6c12a94fd842a53ee092812b011553d6a758eb309f604a4274812b29ea53ac75994fb1db253f405d8f66a9fb049409594fca9f753ac7598125025653ec7b394fd8412022aa7dc03d01863a0aa7cd4eb1d6613a427d94f2a9ef0a7c0ca54f5a4ea53ce1f692e2a9d753ac05f8e82a9d702d4a758ed8a9e30e247dc54ef8a7a0542057c049015d53b62bf85d8a9d700f490b54e98a260bec39254e79daa0e2476754e588020ffc7d150fb809e43eaa71c5130e49478e0928f2f824e059a750c78b107a1c92749c405197939467498ea11e5e030c7284fab871e478a797c0c11d413a4e7508021007a02ec0608e929d4300847508f2f016a3b1a7c2c09919153cbe01e8f2e87333e147d5838307323e5a7c2cf791f0a0e347bf4fab9f360e047d554e187564f6a9adc5f726b5537e094812b067a005a010c021242e537c05d8e92a6930bb41719348a763)))) (q (q (ReplayFast.packedGroup 6 0x10346d0955917691976a868da1024e0c8c13f87172a8e19740b783050a4a0bcc34694eaaa8f54346d08127064609fc4ba89790e2e506437486e329b205bc182852505e653e4aa3555b8d360932aacd4d926f1536e6a3816d04fe1c5c1918303024e0bcc4bc816f176a179c137818b29b63962aabc18105354d6604c831126b1555602380a8aaa748148ec55518f5e1e1aaa7c4e5028d553635a8722aa970d44a65525b8606080c92d515984361a641094143828602248ac5549809606daaa3c3f307da04ec1a983512a8b1b2c14f554381523952aa0c0d9002d54fe28591e8aa7b0b9c12554358a3a50d2a9dc35107e154e635a92f5860a4bd2a9bc6050e4154d618182e7051a084aa99c1a925bd54c6181829d053e064409f91eb0af554be04c8b62aa5b037c0b7552b837620b40238e54a72f157c9cb5529a10620b4025815caa4f0774179552586a6512aa91c2e705b20bb484c552185ce0b6414e551f8142005aa8ec0a302ba093c12682e705b2209414f551b81460694129551983260a72a8bc9d113a615eaa8ac281002d544e3328667064e1c5c093854923d6544618191dd23ee0a0c2bd550f8a3a0d449958468a90f4a9c18894869d430be42898ea1256554362068dacaa1714940a3550985e653e427e55079dfe0a8a9f7c6e927dd54160f38016aa070694051824caa03092ca73824ea9ff0c14092827f29e153e61e483cb03d953d6194816ca9e7079c12954f1864e1c5c37486e3213347dc84c82f2a9db35ac04d8b12a9d71d9c0f6807507e5539e02381b8a9cb0a0c17954df81320542a6ec3550d92169aa5ec5630abe1bd294bd29705451e7640b879ca96f0bcc8fb81e50af55206a408cbf01362ba2a47cbd31cba2862a46c191042d520604c809d169551a617981e301512abe5578bdea8cf003408246ad8d5a15eaa30c03d1ca9512e1e283bb008648eaa23c0b5045951167038089154150d61a883eca85701c40f65427813614ec0a854198a920ca43a1540f81be051aa03c6670af54fbe371857aa7ab10d423453c583ca4a2a9d8c13b07e94dee8ec80d50d6a11ba9bcc6630bce4dae134869ca6b314dc0a853498612022410c53438cca4a2a99cc32105e54cae27983eca61f0c0c06f8089028d4c2e307948ca607063c0ed52dd81164c040f38ebca567144ca5652a386a6169a950c7c30a264814a56529b831e15ea94bc2e7043549e6146821aa4e7085c10d81e104ed496e09d829a857b09fc15e52138316076a8f3c30304ca06448dbc1e1042946b632f86610af5452629294b6a28b10949f7476d87061db211ec3890479446e2d894eca22f1404a405115871246da879c5af21e543be0e092a288a70e5422943f7872a0fda876c31328cd3b8e1328ee29d8314ac76048dd805e2372825c53929793fce29b94dc9f7314f4a1a4faf8606512a7d1c03922913e7e01690ec8247009c8a24069824601a213ec17704f9020617b80809e9714f47a54e8b85f63a2a7cdc02726553e5e01d90ee9f1b00949a1481b891e206a7bfc59927a9202601c88089ef31c0c8d640cb8522032a7b9c5a120953dae0e691509ec70edca154f5d809e4a827abc315238e470429e8f4b029e1b5c075849e810314440404f53835200f40ea4f4b862a1ce27a1c2fb0a261e0c8e48137288e476279dc50b01ae0bec09b4f3783464bea78bc50d295939762888e5c9e2714bc2a74f039dc615ec38c828323b93bae1408e929dc7069c330920e9dab14ac283854e9d9f4a6c0a74ecb8a6e03bc0a74ec38a9e4a5c39c4ec18952479a75ec31f1fe53aa617382d703160852749c24b049e01aca224e8f8606501c14e4e8b8a2604e2743c47721153a0e3a58e69882e3652732c04725dd398623194609cbb01f409c4e598536036496f4e558652503a1f2c3df07ca13f24c5c59b03091db62d7801d0b0612ec25994190699032e06593168bdb00fc93c439989161bca171c5c90cd108f601d91b682e308f4759802881cf0d441e240afa78a067a014c17101ce39a401480bb1ca900a60b880e705c6012473a80af1cf6011472e80471cca16f40148e69047a0e1c84e914910163a1c3ec8e8f0f52171c78b90ee85c73ee4728418983123e5c1c98f7883130dfc1c38f7e81cf0b8c0108127252a0b8c010823d1ee6039c1be92e307d206240958125011607bc1e88f6b080a3b02171c0e706fa02bc11e84f109ee010c020803d007e127472892e31ee60fa4171801e81cf3944057823d024a13c427b812b01163dcc9bb81ef01ce3aa40148043008200f401f849d003e0b8c1cc85bf0b823d2c7898e9285c704ac092808b03de4b8c1e8823d1ee606242028e6081cf08f49bb80e705c6017a202c5911d050b8e971823d02560494045862703de3dcc96e80af0052010c020803d07323ebc7a5818881cf08f40958125011607bc9bb80af283a4f8c02f8029256600f401f8f4b1e06044c7ae40af815e039c0219116815f039c19f817105c617b41d38e6f075a39fc734868906fa39942d883f727f2395440780490ce210142e480af2476087c246819f006e3972202c04926910b8e17181711ca208f49bb80e7080a445473f44059ca2164c2e192dd0bd10b8e0b88e5101ce08f42028e7f22363954734833f05da0b8c2f68e65049208849598e870802329a202c1711cd2039c2ea86891ca2) (q (ReplayFast.packedGroup 6 0x2540a982b90dae1a9c2bd859b29ba085c10a92e9152e01e40ee877904b62a843a69097154a191c189822f23a21cda3bcc0c50ef21dec3d891c904520b04a0247419fc602fc81541b7aa624cf42328b8702d22e8c13f81b700961d0415c41b786062e8c13f81b70b9e0ae40758169024a06645578abd0622052c3c987950f6a212405595f510f61d34ad48bf6abeb3b24a938228abe717acaf4c3032bd154c6a988b86abe33f8c05a8fd4aa6311941818dc9174609fc0af95f10572173c0db80471caa05742a39530abe311946e48303174609fc0af804b056603ec0db85cb283254c2acfc6cb053954c650c8bf717da3d0c42195dc90f7096c5f9446586064cf46e49531031607440e991bb02d2049cab8887f10f62904232827f056e3ebcab585c10d4e16542bd557183160c0c17d95711f5e0a6c35a80d523b248148ed55718a260bec1738ea923de1814ab851bb83160c0cacf8faf0536165409d80df01b247bc10b86cb02fa078c34b856b0aee46eaacfc17f05ce0a0475491ef0b261a5c04480830c7615cc2b491bb802e016c2f450a3807e03fa232d33d2a62062c0e881d30606049c0af846521463ebc14d956b0b2a46ec0058007001200f40718e550d821d64a34c5dd0af546ee1818127267a428c02f85e70eb21c5ca348e54a147049c0bf82e705d60a0475491ef0d2e1d642a48e55007a01ac972801707d647aa232c127267a062c0e881d3060600fc0a9815700be0ec42f285e7076e177c3ac871723ee428c7d7829b2ad64aac3608464a147062c0e880531b920b9c8f780792146451612d8d7ea147428c04e8d6aa147428c85591bb212642a48a28aa0aa632e1c5d1827f056e4cf46e495f102d21d06181827f024a55ac36b88db11b22abc55e8fb917ee1c5c9f786e90dc61d04acf81912be654c2af8c27f056a049c0af80f101f603dcaf855f38b36085aaf8c30304fe236c50c8bed1e86210caee8bf70e2e5582af7c5c10e8557b695692f304314c3e290930eabd7151c37955e98322165414e55e78b821bc2a38c2fb23b61e2ca3855e3abc63232af2c43f09f946ee74591bb0189578e6bf8b131b06578618895bc88cb1b2c2bd846523d5577ea2c91e8abbb0c4ca2a55738dfe120aa47c2fb025a523c9029572abb70a34179533d86664cf2aecc7751d154cf699e8bb4abaf03dc078816f024e0c0c96f801705e6020c27c95d582a601daae9d5a52ba300fc082533d84da4cf2ae7c7c129d604ac00b55bb83c2092490780950c8e56eca7755cd83223a3a6e4cdc917e954ce02081b89c67479c32f86612b9a46b26e4d5330eb254cc725818b0606360413f8dc9062e09b47198b6513b22754ad38cd901323ee436b82b9056e569402581ab02d2049496f95c0aa6736046e4826d13b238cc18b871703160c0c13f829b1f5e05a4092813b01be0364179821726ae54caae6c7192a21572e181813b0106545414d55c7a3de020c00b514f8536453c8f74e338316372413689d913aa0c0c093831b02be360413f8faf053655acae387591c6607440ed81ab0bc61a5c2bd95930d4e1b049a082b89c67392c4ea89d9024e1d64ad38cd90626062c181827f05360354a2f8faf1546017c2f381d3033206acae081dd25be03c406e82b91c661a9c9ab850d0dde564c974854700f2425c0ae81350c8e02543c087b1045d571e4ea89d9024e0c6c181827f2ad6062c14d8faf04da1c5c3a687c11c8e336412d95c703a2076c0d5859527de15ec15c86c101f620d47199341099e12ecae4d05b200a02c485655c7824e0c0c13f871705e62764a2f818b05363ebc96f80f101ba0ad415c8e33038e1bac39f93570976133cae2d17122da19dc8b755c3800a0232ae0c21505e61c64a3955bf83b6074c02092eea0f7010483d5119804e4462adec64b29be56ee8e19490ab7306ac15b545f81ee517a8a2c591004e4512ac8c3272b2156de29a90ecaa6754cc15b55b5864a47728f3c62b23cd56ce19286632b0e5402ad8c0fb057156be0449592a81f1484a0755ad87561272ad5c50f07b61c92ad4d41517bd569e18f81e10606062c0d18215241e1a2c0e955298a920ca4a9455a58502032414d55a38dd61d0aad0cad529be3022acfc12524b60bcaacecad51e2e2d52acdca2d2b33412c547547783624bea0b8c4e928ee05c2aa3c62f2a8d565e29c8cbeab2b14e439c5557aaae07eaac9c18b04de085aac8c6670cca5442ac7c631042d563620b8e22a88b37cca22958b881a3882151c59f054556263c79358a6a74d4ca135587864e199c12585cf28315616394821aaa57319c78b8e30aa5354aca949418ab071ca415054158a725052ac0cad516c64a84501557f9afe4a84530557d86da1282775c2df05ce3baaabdcf4b2af3470c0a751019e9644040a7557783020a82abac17f2a2955ce5f9930b17a54966a48925929dd55c603c956f8e4a55b69028e8aa8c71384a31556b8e3607941795569a90253baa6fc53d29bd559e01e8060aacb18440ef81fcaa5f54bc66b550b8112542aab1ca0301322902ab0c30325be0bcaaafcc0925662902aaec03d03a1556603c927eaa8f09bc754551f86220542a86d1c90e4953ae094828123b9536e28982fb2aa604da949c0a32a3d1976679875d29b6351c32e816c9b431bac15c465d8cba152433192930dc61ba44ba89791b5a) (ReplayFast.packedGroup 6 0x1ad48ec883123825706a0a8c50ab3b027462855698626360aa50ca8f290f1934a43422bab9655a40ef82570d8e06dcab787532b9e09fc18b95c114062d9cace8b630f02192c8e087b104561cdc0cc94a0ab83570404c81df04ae0bdc03d95d71c9238d478b87810f0e1ec43d7822d0cf207faaebd4df0f1e1e0caf0952aab9f55bc58995c12b9e1e0478b952b2bc238d2ae7d1c729be360aab4d5cb0d8e331c3a48a411e2e1e048e38ae919b60c54ab455cb836e2b54604875318ce57843a48c6aab8f1dd442455bb833208a2abdd5b92ade56ccabd95bb2b832a94af08aa0ab77077c03d92b30f021e1c8e387af29be209c72455b998d62b54af08c66ab67096c12b8c668f6f46eca6f81990f6d3b1e763827f2376537c0cc87930f6a57d2aa9d553256556a6aa881faab031ad40db9578aaff55fc61444658f161192abdd58116c955e666c8a412aa6557aab8ccbf081a32d2ab7c31106262d9a3dbc7b704515586634807b1545496e27a84e708d521ee3c08313238e537a395cb8704ae2de20dbc1b70e5621ec7d7827f1a8d06de92d81b72ac2049443d872b12f225d4ab7875f04fe0c0ca9883232ad555be3958d46aa8f16fcaf7525b90f6062c0db862f060609bc10a95932a8e496cab0c72b02dd54c6191827f0d8a530c9f795b89d9f14dc767551783c2098410a54618a1a5182a89d5c300b953d633785d2a91f176c34e546181ae04daa27c1b304a5485e25d8e10a30f00f40208248a29f0b9c147821490f72ed4395c1b7060621ec136818b0e560c640f0944f23de085414186350c721ca4150931b26e2093c124801103091cae18181b710f609b40c587530e2a453c3a4918704fe3ebc14d944f0d8e1afc362872b0e520bb40be81e5042e4d0485782b9035615eca8b86ef123e277c8f583130a8e56f44595187836e1d4c8c386391afe10846b05187836e1c54181887b229e09b49a291f70e92062c3a98ea9042a3a3c10b829b2ad61b1c35f86c524b6038c00a80070af6518490b92ef0b8a32346c18d7f04b6192c8c3870322f151860e981d10bbe017a8a7c18b04da0c0c16f82e10636453aa22ccc71482333c9abc0d723d121ee0db871510f64d143e08ba2a67b15b42b9866890f706dc3a4887aa3a30054071487b836e2e1c5fb83130ea62fccade8abd06360ccc5fb8b8706262fccade8abd024e192c43d88db036e1c541818ba304fe0bccab581dd267a066490b91d1045645e43da88470e061cda99ec12704fe42bc07880f72ac14ba602e92c7800e038a95accdb23762ba290bc5cb0cd547462e295f2a37714f418a827f056e42bc8dac6d701d655ea7f1caa10c96290272cc07d02691e3617d8e5c836f06dc3c6831d29e9372636e8fb8964b0bec8ed478d8eba0cbc0dbc1b71b922c9472c91b512f225d40b68717024e3f8c8ee81a50f1a05ba8dacdc90eb938ce9289418964b37240db8e59241e38cc59286630ec12c968da8b249c6706dc72c920f1b9225d44bc81271c661d828dad0b51b95451618a853d2af2524272ccdc9036e09943b04dc99cb205ec0db826303c237248a2818b034647bc0d2816912aa572a8a2cdc9036e39640bd8169024a2e8c0d781b10f821c5c3ac91e711b6573c38c871b0af537260db82631cb237240af91452ae2068c5305145836e049c18182631cb205ec7f1875923ce2e8c13f81b10f8255ac38c88db0af53f8e09381e10e2e561c3e091b529ce012c72a4e599cb206dc1318fe3031607440e991bb02d13f8e0db82631cb206dc90781e1049245147f181e1049201148578ba29fc7474490b8fe2a3a307841818717014e485c94a801104260644ac85145957a42d618a95ba9cb306dc131920f03c20c0c72c818b03a647bc10a86910b2617dc31d875907d6544a72cc1b703c2098c12481531cb242be13f82b49cb306dc13181e102be049c9078dc91cb23f8cad9871703c20c0c46d8a192b22523c0c8863704293f8e3ac89df13b638ca72cc1e106061ccc3ac868d042a05e44aa8e32955f00fca30478d85ce0a04ae3477b80f2576236fc2fb0a2655ba34fd5531d15119641e8726845f4ad410941b7a67a06dc4bc897508ca2ed434f81a9045e05ba34fc1b702da06dc23295290eb911960db8d4702da09fc15a897512f2575a117c18b06061dea0dbd33d1b920c0c23281b7031655c4117869f04fe06a47d7829b0d6a05a4092813b01be04fc06c91ef042e0bbc96f860526ae247c45991eb13920ae404c85290a1603ac0a6878d0e3d1a7e0c5817b060648dc55781db0b8a493c0058047009605a40928e591f5e0a6caf4956b0276037c2bd821726ae1a7c34b93730eb20df43999481191a451485a90ab0dbe421a72cc18b155e076c0b482e71d5247bc34b808928892abe0c5817b06060104927856d02d21deeae591ef05ce3962117cdc9267a0c0c0db9571031611940bd812702be21fc5208a6104fe06ac7d7956b05361ad406a822f03b657a42bd86a70d820ae49a08a9701f6085c2858a9b0c0a47a4244d2c70e3d08be181957102be05ec093887f031609fc14d8faf035606a40cc8053038e017c117848904b62a843a695c125be03c415c815d0d4e151c377448990fe12243bcc09d151d122613f812706063b2485782f30e061c3496f90b5215a03c406e84cf09120572117c303024e09fcab5815f10fe))) (q (ReplayFast.packedGroup 6 0x503a5a5c1df20961edc5a54c598666316248fc1b7191a336448f8b86991b32346148d83209635aa65ad1c9280911461a284508f6f02643db4c59aade09fc0018305036e2b5463595a1013246ec62887931d8e066441887b5008e08a497982c3281e501462c4c518a7a0c547044c0990625012395c1b70e56376465a8e11123e095cab78c6b18a256848e19414923f520413f8003060a06dc48d891f18122ba466d9571256a0be418a94ef1f7206a43c786d70dba472415c8ccf280a03d466391cd281d3846634825719b138268e391c12201376618b8cb59852095c6464c498536168c14f4aa5881a106c6ec4a97809a0412547c30500f204ecaab4a85a09636b20ffc2f903fe4c243934a038642517a48ec27f26712466a67815c80cf019c64f47b383be521a0fec29d05e606040ee81fc8eff037c97a82a105064a6a3b5c2f303ba1daa3becb651c8e077c04c94871c451daea438c508e7b0a742cf951889b30be4a02445790921cf2099c1d303b60104927411da9f20bca02ac79323761ed4add400382de000c52081b7145a01543a4813280af148c02b406784ae30da001c00302dd015e31687308007047c02a8307000606dc22b876b2b661d2408e82f700f6077c02b806704f609fcab487bd0e26136472494ad0f0e1ebca3f86050c261cc42918e08823b01543a481b708ae1dacad983070e2a000c6338c6b2bc22b543be87310efe0c6c093864b062630a413f82f303ba047442387b5288d1dfe0db8c6700aa1d2463595e115aa192cad983070e2a000c199831b024e30a413f82f320aa418c83086ff1e1a41923becc670a461084624476b80aa1d2402a81b71812115c66b825d00060c1c03d87150ed6049c18d877904fe32323bcd52700cd1dae66d845719ae2ba439bc0ad197d183642487951d95115e3a98054845b55440ff405580aa05ba115c199056d015602a8aa3036e28b417c8a4103be095c00182fd04562a84308822d0e2e0c7422b81270a924784542860d04fe0a7414f82f3030253e4ab287ab0f5e1fa441c87250e42501427f84d509ae2a5ca84846308662a6c259873700e24c040f685fb07e91cde72a80eb2ae5183602a8a60845b28b45518aa10c220be40ef8257154a55ec189864b0636183411687b30f6a472442395d90e4918360ef8257012a18348e095b714c2575c54d460d8f56572a22bc05504562a8452081b7145a077c12b8a032ac65282115c74d00aa06dc1158a2c886303ec857422b948204ceacc8aa480ab05bc00181b705fa015421895b3045631a4ab08132845706dc02a84312b660bf4001845700f6077c115827f00cd115e28982fb0862015417e8003036e319c3b5827f062e0a7c06a860d23b651c4635878b18b21c5c41e930b0e4a3124302851d02d2049c2a482f32a1253e422b87368ed706dc218957e8e6f0fd4036808a8863015417e8003036e10c4634956104ae04ce0ef95f300cd015e17b87810f5604cc02b81fa80cf0bdc14e829f03020354033443180aa0bf408f80030e220bec218807b04ae077c95987810f0e1ebc0fd8181053a09ec13f87bd0e9a55a2218c05505fa000c0db855d04fe0a7c218860d85f603548ed8781238206dc18995c08abb06dc61444318e9a31aa115c1df00f606dcad992b30f0e1ebc4138d7e823b515c6284067ab5204ca02bc0d52aed015617e8003036e3364604955f05f201ec3c087870f0a1e2c8e087e90f5e20f4115816906361d34abc8ea1280a1fe466d86b90d6e18143058c8d04fe0a740c0805503f60b2cacb860c80ab331c001827f053e037414e80d5196a14743bf891f123606dc395945f002e0f2c05d8cbf00aa4c041f940558a72019c48e89192bae333c25986dd0fee194c2ae873701d60474241805700aa10c43b5473784fe049c0ae82b9215e13bc157914100da1c24818460da8aa1ce466786d72b6110be2a3815c8457336460492a119ad000e001816e818b0c4c04e9496800710bc3a4842f036e08ac18d8003145a2904552825703be0c4c06287531fc62a8411687b5108e56dc39b8a6115361b5c26ec27f2b6103163bc8a40800710bc36386b5036e000c30684dd04ae077c3a980c51e2e52b4a958e3509aa192c18991d321d9031603d82f703be095c3c087870f0a1ec43be87af0fca03140ff81fb003601642c581870f3e1f347108a8f1c62384471a4a8f8a1a2a3a710c3d71f353846189864b04592a3e06b84bb08a113766358c590626143406b84bb0ea656cc633864b09ba5184161822d0f661ed43f18847089a136c876460d836e0274ace87531c423894708864b0626485c28680d71e2e13763c0878523821f94a3c873a800710bc115831b024e1b1435f86c70e2a1ad40db8919123a3024663850d1e2e1e043c287e5288a151c26e815d012a1d4c66b825d000607748128c8c89bb03ec646442fab0210bc5508417151d10beac0959b2b1a391a034c51d07d9000e03d82f70a1a035c78b84bb0f0e1e143be87af0fca03140ff81fb089a006c02a860d030e1374217879900d2000aaf9c27f1b0157be3bf811cab375604acd81b718ce105c62855e981ae51c2ac0c74d2b01572e05a8826ab371ad4aa95581ab02572c55281b72b35576626a873aabaf151c07d815cab975604ae586b52aa6392c8258e22ab9f173437855cb836e31a46358313036e) (q (ReplayFast.packedGroup 6 0x20e413f8169024e21fc55189d90aba1a7c0db891f151e391c3ac87b7283238fca7884b31892166c2ca928d2b892a3e43f8003063220e417e827f02d2049c0db869f0aba2a8c65f891e92331c6c9a8487f82d2049c41c827f00060c6417e891910fe29863ac87170e7e0bcc50cc241056d21fe48c8169024e20e413f855d00060c6417e869f036e1d6438b85490f6e506450c829d123e547443f8aa115362ba4a7886110966133c2cf916e943309fc00186b5151e554c308887f153653c42598c490b364a348b7491f80f61de41778ea32602093a48cc8391432157241ccd81107206dcabf48399b020bf43a68003063205a4093855d036e247c3488ba31072246459f8a6100f6327caa94b3f967e2fca48fc55d02d21a7c5d18c6914c20bf43a68003063206dcaa98c8d2602247a646c74d024e333a634c8390ab930de21984c70a3a0d442344bf386320bf40499301011653eca68801116962d8a48fce510d6a01ec7508ea30c0a1de4141869d0bba1bc437f90648abb000c0db855d123e32345bc49d181ee03c400b491f80060bf40db8a2d18d2157413f8f4310861d345f98c6a8d3f05bc00181b705fa1a7c13f8c37123e3cdc646825d151e274c4e886b5053e0324955934502d24a4c5018ebd05de2ba2646c31904fe068c15b8f3705fa240c3ac87170e7e1b8c37486eb04960934a918153031e312498981d0986f1a7c13f800306321d3461b8a1913aa27645fa8e4b03463cdc8dd8b651406054c07895051d79286617e800306321d3413f934502d232fc14f829d02f2335c66c86470cc2286450181a31e6e0adc0a980fb25563af437782ef0aee2ba250cc27f17ee236c50c8c8d1e86037442192930fee575c5f64cd984fe2d9c46d8c8d01ba4a4c12694c7035e005a66bc2fd04fe0a740bc829f02d24d140019553029621fc5018f3716ce063c95591ad0e322ba265fc6b50296068c79b8b67056e03ec9cd4c5f834646ea61bc27f00060bf40db8c6918d628b47a1884317e705a45f98f3716ce03ec32387f718bd2fce0db8b7896cf3cdc0a994a88d3f1a7c5b3855c95d30c6417e91f7053e0bcc06e95048d3f1a7c72882fd00060c643a6855d186e2fcc348816915d2327c48cc6f325d6151c2bb8b4b03ce15e41218918993f1bfc64f4bf38aba2fcc3a6869f02d22ba46c080031ca2333c17e8ba3197e0b9c0be829f0d7625546b880dd252532fe37f8cbf14c1333e18c82fd29a2093c12694c705ce0bbca90829f1746540c0d3818f12aa005c84c80c9019a0574af586b2997f394417e800306322d2c12581a70de23a840fa90570382327e3849074991b1aec5f34c67837e548261bc07b14c12fce2ae8d8110731ad4aa98a608d3f06dc04982fd00060c6434f9301011620e4a6880110256079ca638b4b16c630a45b3c25d1afd2d8e348868d235a063c95192b696971c64a72469f80f206dc35a8ae90d3d2cfe0f3808a95d32984aa98d80951f391caa98aa08d3f31a434f8a2c8297052c5fa491f96f209745f947ef8fde093a41cd301011600140f394c70fdf09242e581b88f5714749384741800a022a39bd5f101721d02395c079281d1356557805e8297554c50c40678d4e17cc36540038e5606dc0a587370e8a09d426a806700061eac13f84510f6e133c38a8329060a049417991f70a4e15248f58bb50fde1cc414e85fb031e4fbc15c82b721de45f23f7c27f176a280c22887b7099e1c541948305024a0bcc8fb85270a9247ac3a287292a6217fc30081eb24f6005c85780d9053607046e38db7097657123dbc32901f636823d5c72b1a8d1df63f7847e8ed710ec27e47378e6e1cac48f8c368e6f327c395cc8d09ab05b426a81b702961d4c3a495b92ade56cc197872b2bc61cdc5a58b668e6f077c0db95b3013256f4a438e248333066415a472b89aa06dc0a587530e9256e40ef956f2b6639245b187b72bc513560a5874919b62ba43a9873719ad114636392f48297333c3b081b7199e32fcad9800302be052c3be8c6883ff4abc365414b8006057c395831d036e333c65f95b30e2e0c14092876b03be0be48f087ab0c22052c59f8525162609fc17994f903fe20dc41c87e50f5e2a3c0fe940f028e1ad49938b5501aa0fd428584bb08a107fea0287212a722d520a5c61105f2077c3888305024a048404c831103fe13544188839238e1ec43de87af029608a413d80eb03322a3c857940f1ae1135609082f90e221c9439084d50d6a05443c787ad05a609ec0fe41ff8622048430882f903be1c441829405106220e48e387bd0f5e054413d956509b606040ff813f05351eae17c8cbf03be1c440db8ccf2b661cac001830516c654bc63387ab10625014718940f151e09fc6bf4c67862204848e387bd26b2052c6bf827b19b238f23b5c00302be1cac18e81b7199e32fcad98717060a04946338ad5013230a413f876a99b303ac6d04cbf999e335c20b8cbe83ff0be428586bb280a12ec0ff883700f21f94a418146999f1cac3a6865d0e9a364c2088dac986f06dc61b4cc78d6a03548f449a5824a47ac29289a4991b057c0014c599892064c14d472b8e56000c542c15f0eb91cae395816c923f2a146e5472b836e1cac1978c8d123e55bc62c8c691696392a62cd56f04fe0cbc001830518b20be40ef8b4b16ce3894953878f0f5a4724a028e35151e) (ReplayFast.packedGroup 6 0x57c4ef82671e6e068c15b88b316ca051c06c8017153603f486e4b658006068c459827f056e4d1409f83070e2a0bcc0f3891923ee04ec14f94c316ca171c003929504992d9613f80172986171c54d49df93b209fc09f81b700062a8450c8319268a0c1c38a82f303ce24648fb8b1306662d92459c8b32376277a5b2c13f036e09fc293873d00060c645b2473d860e1cf43984b65827e0c1c293814701b209fc00188db002e530c0d78a9b0b8e0ada574d2ab18b1286613f816909aa0c1c18c934515d23cdc0d18a1895d30c1c13f8c5916ca1cf4398852315d12d9613f83070e2a1b1c35f86c523a24aaca3b909896c74af40ec49d995422762589c13b18b12ba66f9958b1c0d2b56008808a957b14f418a814e954b0c1c363851f0e612a8e18a94ee95431d4c09f4a8f8a3a0fd4279847094c31e2c3f84a19856e054c07d80f1143215e42b786ee94331fd437785772a0a2d2a3fac56d0b8e53cc00b413f80061fd409f8a1904d21d8250cc7f5176926961b583c29207079c042940c8feb0ccc09f472b8b36190a37ac4c7086608061a8923e827f080409f875d0ec205b413f80030cc62d9c5da44d581ee51d209fc13f04021d820a5c59b0c7904fe09f82e70cea1cac100814b000605b448186630a92093c26a8dad081a48c226ac28105d605fc1e889a5252504fe395820102960c14092800312061c5c33191f705e6079c0b6854909aa0a7c06c813f23d64a4c00b8e550cbb012c12644d58006198ca0c8549060a049438b82f303ce47dc32e81b70d4e13542b2855f18921bd406c94cf2526057226ac6a70a921c5c18281250d96148443f84d523d61fd4aa385cf03b1240e100875c8feb24644ba857a8e5708049e780028403052c18281250006057c18c820104fe1cac3fa87590e2e0bcc48189d38e7e2862481c305024a09fc38b82f303ce2a6c053890304991fd6395814b00060c64100815f16ca1fd472591bb1207068c5fa472b8006052c1828319024a080413f8919036e1cac97a829f053a03640bc8a610eb21c5c17981e71206005c0d794851535240e2b2890313a6272431e825d0c221aec8c04a61860a09fc14e8179053e04ec09f80d925ea000c18c815f036e1d345478aa114c21a4455181a31e6e063c15b81d9235a1b949894aa385f22a8a530c27f053a05e454d8ae9002e1cf489a94c700e62a92395c20104fe000c18c814b060a04943958a610006052c0928305063208043958abd04fe24640af81b70e9a1a445898ad5235a1b2c96a817903a621fa56acaa10006168c3648ad50346074a56ac2f904fe2a8a55ec27f0d4e28645a54aa397ce2a8c604472b8d6a080413f80030632052c182815f024a06dc56a87590e2e0bcc0ee8abd0aee159448189d30d961cac4134abd860a049413f87590e2e0bcc0f38b3f1536029c12681a310fe2af256ac00306322cfc100814b02be06dc3a68b1315a92cfe0be817b04952c4e13f85770aca22cc4ef86cb2376068c43f4ad58296000c100827f15360c640af81b715d221fc56a4ae9834652a412581e7014d2b560a580030632080413f8a9b036e2af6182812518b2036409f813b002e079ca63807316961b2c2cd85a1154b0fd45ef840d17a52a8e5fb8c5115792a8600181b715aa31ac8dd81a316f12a6e0d79475008a0932547c27f0aca22cc4ef8c5f2a3108066c0820113b335fc20b8d6a904f0be412e8611104e4c2439049558a8a1d0a43fc30501be3162100c00302962554100887f13b23584547817f05062d8c5d14a8f860a000c18c887f13b2358429286910d1a255409292f5053e0a745d180d9027605e40c783f307e22d8c1ae83cb1696005c120805b03b121fe0af895500060c6443f817f05ce0a0c127824b008e2e8c0d3929524c227646b0852529b20fca4ecc40d1ad521fe182895500060c6409292f512320a7c14e80d9027605e45d1818f10fe079c00b81a5049a00f40ec86970bce0d741f88aa51ac108060a5815f0e9a08043238d83162653b43bcd491062a14f4a1742018296057c18281b71852000c18c820105ce0a44127824b13b2011c9268ba30ef22a3ca0793150b3640fc0859046951f093c7a3824a8ef30b9c127824b008e0a040bf89550c0a18646b0852525163bac54742018296057c1828955036e30a40018319024a24645d1820101be036409f813b29921de454d8aa10af2159c3654aa1860a049448c801703ce0bcc43f859b1ed23ad40f98f309537255430286191ac22a3c00780a729a12a3e00b81e7079621fc2d083f48ef30694aae824c8403052c18281b71852276414d818102f231240018319024a246435a82f910fe1de40ee8721261208024ecc07900fe051c2928d608ef3000c0a58319060a049448c8c49053605e443f81e705de1ad40db815f18520be430286191ac214940a389d90af61b0454788310ef21c8a547c6a90d4e05e45478017014e034c12690ef0d392a3e0d2824d012a1e8401e804903b2179c26984a11626471c7f98d7693b317740d3824d03b2247e01e929490ff0c140928b4b0496069c2bd48398b3e18f23bcc50b1ae11a7e0d3824c8297052c0b7455d8c8e1cd20a5c69f000606dc17e83190aba20e413f8169024e21fcab08aa3123e052c5fa877903463cdc38c82b701f64ee20a5c6b5029632fc0d194850eb1247e00182fd0632))))) (q (q (q (ReplayFast.packedGroup 6 0x27c3d955918e2e5642b02c2ff1431521618f9484a44f035c59292272c09581e1e483f2a5b3082489a48218b7a4b6240cc3dd00462064410560589523b52b01c51508d1139627984e508d1580629f94489bab108c20f8dd4abff147423455fd8a36051a8e5c515098a472a94bc30303164a5a5f3c7ff0f06472474594e900f22f9a9d7c71b275d4a2e311928a8d8718cc3618730abf70c54a2a55f98a5612bc2a755f786263b0a72cc5111cb1546e192951aab4f0994ad3476d805e1db29a1c1e92685505618994149c6b0a2471a55f585da00a430282db04313a4e59f8e92907f14d441f4e31825238c2af9d5e916b557362ca95cca8b714bca2d854ea6a3402c1ca901ea2bb4724af8515b853a504c14d50a5a2b6429486182232159456e8ae935122b557c617c8722abd7003407155e58a0a141c44455e385ee04e2aecc2d5057155c617b9570abaf117403455cb8f063ceaae4c5a106bd570622d829ea613026498455bd8096174aadcd2050ff156de02590caab671e0c7458079060608641738f42a37f3d0c74582e7237d56c614186c10d65547e04c951eab5353442f755a381761cda7e7c0c301823f3aad0c5d10af55666ae495991fca02f4817559f87d250caacec1eb0c05566e05d80c31fc95586aaf900b2ac2407a1bcc55f06f1566605980b71fb5565e27984e508d956361838730a8b7516c3fe558b84ae30f2ac0c2df05aa0a72abfc00d011d55ee14192e0819b0334071556382f2558aabcc5270e6107fe2d081feaaef0efc19e83530af555ce8af83beaae30bec61d556fa46e0762ab4c28101ba3162a07c305281d4d2e21b934aa9cb0a0ca72491d824e2472ab2c3430aee15b4378849aaabf557c8c88385232d558e0be8214aac30e0c80a555f87220e748c4555d8a0614046ce55578b3e190aaa8c605005155165118257146d4c962cd93250c8554f62ca8599053954c60608fdaaa5f165c1ae552ba44a1c8aa93cf431469453e181914eaa3b0c1ca6187309d8714bc7615515850254527b7c5631edd545617582832bc9542e1829575053e0a740bc9540aa1314941f654d182f25342a82c07d13e953fe13f832305694d2e140934a9d2f157c74b52478a62491c0a654f1a4a20932a77c6c9053953b628285070a062a22a72c6c125c1538ea6a8642a9bf167434e54b7860652da54cc5050a0e140454c54d182f60742a50c3230dc63b1aa4bc04300c5521e2989247029d27f603f807b13f952169f78742a87b1c5c13f943ca907054c06954818b421b2aa3fc5ab0bb151e62a6816ea8ef011402390aea8d301f451154678a0a140c5a1545f8a0a140c6d25447860a0494a22d1f72a2a0bcaa17cac904ae2b7aa03cb7f04ae2dc28aec225044245729a8c22722e14ce62b5855f0d954c560bc817f0af2159cacf530ba0b607e4893530986222252979c5050a0614046fe52c3a00a045487152b7853e1a9c95acc492a894a8e88390050212438a94dc52b08fd4a3660082f919454a1e0029466a3b7049c8ed815ca4e3012c24e525985f61e0c8e48e8b29c601e47a352438c9a42c291fc1ab03b1485e2d186cca0634a1c15740a5a06202942bd52038b3e065a8f0c4792155476e17991d38556474a356d1eb0d5a13f2052c94b002202928e9c0cf05171abc14551d18612542a8e6c31329bd46ee2a3931e98130c7c60451b5a38e3b2a8c0c43909f944062e692c29c13157c70447b58c624d223c9c55f0b3e04ca306c56b265909ee18a860d28a908ae18f81a3062a14f479b91b5056d08a63c7879305a61ed413d822b045141d618582f2a0cb063410b5063831a074a82bc5e328d1415610985f7208f167c31d5031801e002405242d180e60f3a0ccc2d104f606641145025801a001c0544fe38ac21b327cdc51d09fa0f842384f478c0a085a775c6ab0d992e8e17d8ba28d631ac421d828a836f0c2c31c81b723e12fd6131831905fe2fd2763c287056d392613081a31c7f0c7c9074e35887a1aca718c71905120bca712c56f0aea19a2711c00d01192f7e8e391c117bd38460bc817b03a538262b086729bb307943394dcb850a0ae26e3d1c128a936b612881d29b43026c7f94d838c8e094a6bbc6a70de135c619195a29ad7170c2bd4d61885a112a6a3c3212bad336e35394c10de133660d18ebd049a274e17389d299af0c7c0d1826719ae1e544248f4b29221b5c323949c99af099c18a853d1546053c04a80eb197f32fc75e4ccf829a03aca518f370e7e54f265fc2e71e6d327e13381a327da528c0a98ebc991b166c9214c6b835e0922634c2a70491317e2cc8194985308c49f64c09a38e470462882e717bd2fd60f08a1910861e3c5ef4bf38b2a17ac2b586cc97cf18141f845a786ae169a50cc2fb0a261e0c8e48a1897bf0c5492c4ba38f1a48149854b678abe1b3250cce8b24061c924efc5950d992766003805c88cb144c17d84651d1506de90f8214827f003c0464003827e0c1c38a8003036e2764092852702da0c948fb89df143209fc5018f3705e6055c07881e723d6005a5b2caaf03ad199633294069543049438a85270a9247ac183832504fe24648fb86c5298653fc3339418943306dc6a349df836e2ed24ecc16f036f04fc3a481b691674a54024803d077d06de0018319027e0c1c38a934523ee2a840db89d904fe0bcc0f38a190a4e) (q (ReplayFast.packedGroup 6 0x1b2c085845f1ddd31c617582e5056a1c6438a87171e16042c77887090de23e9c2af882b88be1b2a404c34d012e00cc1be8809105631c43818fa907063e4a638d3df08ba1c0c78f810b1df920ae415870d1f3120d62d291a890570e34b0f40978066025c0e681bf1e8a3c4417282ef039200cc1be82eb056a4f1c12487171eca3b5c1108c9309de057456e853d062a1c5464882dd10563efc37f86bb18e21ce464492f52a4e210a415c7190e2a485c14c810b1de9202601980432749156638d87172c5d0d36019809786fa4ae2019c1cd012e0d340198f9c869b025c0e6834d0ce206fc0cdd3471e8900ce04b81cd069a19c40df8f4503923d942ac8ed7044200cc0cd4559839a06fc0e480971eca0d343388f450ab23c441bd96348ab31c6c38b8037251220ac2d4819b2c3a3ef204bc34d0ce207240df82e505d64ecc2ac88110f92025c15a88090b624edc41a92890e3213bc38b84f51d7e3c3c01e8ed31e3e3b84785849d00761be441585c71e313b8638d84f905e213bc2738179067e173488096230b3e168c7838f152c323c6a769cf0f09de13d436b9385093e0674785822322423c6241ad3b70b624c4475f9347033a3c2c11183af27b63c62404c1bf05d60b9404b82b5069a1f4438c87171e023b4cb128f3f007220241b383651ea211d437c85c707fa3d3204bc1bf03920d349d9855910221f2441a85a90b62025cb124835869a19c441a9381106a06fc0e4834d27661f4417282eb1da63cfc1b384751dd24c8c15b8ee0a6471c6c17782e50e2e171cb1686729dd34e7c9428ec49dc306fc2f68ee91e7e07241a693b30ab220443e487d11ea24cfc7a0928725720ed479e80252642510478e8e9f1e920f44108808e9da706fc0e4834d2766156440887c91da6588204bc2eb05ca06fc76982b7067e1c6c38c84e709ea05e4b11857b1e7a168c0c78f4f1f1a3ba42f680c9091a025a769c33f0e3613e417884ef09ce05e42e693d92202588c7a0859f0b463cf47a496191e9d20d60df81c9069a4ecc2ac88110f9219c438d84f905e213bc2738179000258a4b19833f0b9a4f6424c91012c46168c41a8f411e7a4c8c7a74835a76e067410f88351da63b349918ee0ac6758a40df81c9069a4ecc338871b0e2e58cc01d9637033a088cb138fa4ac6f087c0ce5633837e58a400081c9069a4ecc2ac88110f920bbc17296330496171cb118f3d1e3a171cb118f3d1e7e00d4762803f0e361c6438b817902a64a5405386691d3e00448d683dd0b3e3d22b19cf3f006a49ac7625629837e07241a693b30ce258a4b1996371e7e00d47625637a76e00ec768563385d60b94b19563585d60b940df9633856e1e82b14c2e5037e00040e4834d276619c438d82ef0e2e58a412496332c6a4edc111962f1dbd58d638d87171d8a0894b178f4cac67067405d8ec4ac530cfc17582e5037e0adc0e4834d2766156440887c90ce21c6c177871902f258a40ce884104961724a70857b1e7a167ca208f48ac5f17243395629843e0bac17281bf056e21029d9c67127663ce29dec7031ee94ece3818f750e1a3d849ec93471eb10d360e481cd0e2a1f1c9d98f650e123dc42d187031eea1c347b092c51eaa48bc2c18441069a117c0128eeca767203c3e381bf039a0b9417585591e8a4ecc7ce803b2c521b5c405934f056e3c449de87a70fae208423a810302a60ffc76b5629839a06fc40785591e8a1f1c9d98f9d0b7a00ec7e09629033e1e9c3eb882108ea58cc2e3962eac673d14b18d09d1f7958be38c87170ddd58b69428248ac57157c3775629839a3f040df8f450e361c5c10f82231f7a589e2e38672ac471c6c38c8179067a16942bd56198b0e588a9d9c1cd037e072438d84f905e213bc2738179067e4ecc7c396191f8244049ec857d0b3e168c7d68fbb1f7e588e22183d7068d58660e681bf03920cfc38d871905ca0bac0bc86d7056e58642bd85a30dfe3efab0ec21f0ce558667a282ef05ca17241258fbd0446320c1b583af19163eb423d81191e2217b477a53b3867e3d1438d82ef09f21c6417884ef05ca139c17581790b4a0eac880857b056e17241258fbd0446320a2acc71b09f20bc427784e702f2156419f8f970b4a4404b0e4f97867e1c6c27c871905e213bc27381791f2e44042bd85c9276650b63818f92a7674ecc9f3c7031f953e5e2cf85a31ece16c43848f4e9ecf48ac786c7091f8d156638d87172c32588cb128f0d043e156479e962127f2171c9f345599ece15647bd4f678e321c5c7cb87a70fae208423a8f670e0650b47c94f0d9e1a58962d785b11e7d3c3638d8717245658942e3866b0cea4fe47868f8aac4b1c0c7c98f671f51588e38d871902f20cf42d2857b0b8e5872b10c7031ea1587638687092c3a587e3818fb6ac3b4b14b0dc7031f995866b0c8fa527661c243868f7b1f4e4b147cc5619ac321c247e48f671f1e4b143868fb2ac3316bc33f93b30bb21604b0c909d1e79586684e8f4f0e1a4b147a04829844620a29cfc7d10ce24edc7a6939f1e7d585e7a08f61276e3b4ab0acf9d1f0e0e1474056138b0616047c85611807602bab07c033044202ba829c1f520a5583602081bf00c1582e2df85cb03a94fee14693faac1300e423e836898d30dfc1eb858906ca00041a540af8b6202ba22bc53d06264a9c32b879508ad1ece1738c68813f) (ReplayFast.packedGroup 6 0x2c608b8ef480570e140d0802b0e361c6438b817901620da419f857b0b463efc3d384990ddd1e9e37f8fc086d30e140d080b12c463d140198f9d2c2a24343d340b186d206841c28f4500561c5c2b687a70b9a171c41486f30f9e3ac40588ed702a6232e94193a28f9f3ef47ce88cb1dae0e2c3e748cb82f20114035801713a24a0a414c48f1043046c7d647a783420e141b48fc10e321c5437f8fbf242e0a642c0c1151de90e1601584ef05ca0bac27a81790b3209cc1c285dd0b820adc46587150e2e1d643ad816302050e160bc859904e6072c1b4802b00661c6c38c96230af60e140618f58870b0b941758581070a1e9c15b882105d60b9415b8717105224842f3894c92431c147708f4091973b8424d482992b61b742dd482185de0b9438b8f751ea225342f38f0504963f2c1118829124e192449047a78b020e1438c87170dde11d424793230b774e9c41045818e321c5c79e85bd0b023e4c3778475091e0d349a393311195160679e85bd05ca0bac36b85bb056e1e9c3eb871712b600bc36e838b06cd0da60d0802b006605e474081cb0b3209cc73b83692c46160473843699cce16f401d8e6b05de0b9438b82eb0bba17042df82b71d22092c744934f04461e9c6478ee919261f5c23a864906d116061a282731cee399c38d87190e2e15ec2c08e91121a0d3424786ee921b16f401d87190e2e4b4c37745819cd6399c38d82e50e2e0bac36b82b70b02253448685e718e116061bf8e7684e71c6c38c833f1ad5068601580330baa07642c082731cce0684738480984124bc20d0c033034239dc3868e7d091a3c7c38c8717101106862d8803307061c0c74881a10e1a4fe43848e7d1cb63a34247939b1d11068601d85b103413c0638d84f905e213bc2738f931ef619de19f910084e700ac01985d503b2160438687030e1219dc38c8715242e0a642d186cb24b63c0413985550ded3c06770925a8cef1c6438b96131f6a3f347a7848f277200b43778fc90b9a44547d34581a622160433b8efb8e1a1c247da46778cee119c2d287190e2a1b4c14c86778236045477945818cee4c4477d85812c46171cb104581805e16947a6939f1e9e160488a4efba62219dcb1185a50e321c5478085c71f564ecc38481151df54ece2d2845d06be0e4484f880f0e123f2433e80bf22363ae41f48fc69e031c0c78093a98b4a4e7e38c87151f554c462d287190e2a4c447d5803327031c24746531180661c3473e46778b4a0cf4019871b09f20bc427784e702f219dc73b91011e3f1c0c7484677806617540ec867726223c7c7d053118cee00cc2ea81d90b4a0cf438d84f905e213bc273817922023c7c8d4c703003119de0158677009a46a427785a502f20cf4273871b09f20bc4880870326214c8e08d8f40a623046c7db4677806617540ec86772c4616a479f802d0342446c1be83a50e124f7c7cc845b1f4d19deb11867510724c447d086771f4a171c3818fa8a623588c2d2833d0e3613e417884ef09ce05e488085c90e063f2c33b8018a35312341d383749e3f1a6441c4cab995e19246554f058e2e4cf2486c2ef05ca191c111824b121920262e686ee87bb0f741a5402b9012072c0158f051e3e354a7d5c45b0d953c7e381802a9e331a547a648398e361c5441c4f05839600cc3818e809cb71c6c38a86750cee3a1441cc20b107131c63348e88805720240e582eb05ca0ad401987190e2e00ac63895cf1d2131c672d85cd18e1396e19f871b0e321c5c0bc857b0b46354c78086f90916396a780c7091f99396e38c84ef0e2e13d4378849e9aa7043c788402b85d60b9415a80330056354a6abc391073a3dea6a9c7190e2e354c3788e909aa7043c38c87170de23c7a015c0330056399c0878f00805700cc01585c71d2231c60878f1e805700cc015880903960bac17282b50ba616a40e5803309de13d49c087a70fae31c423a849d1aa63c2c0878e769aa700cc1b3837d1aa60e44788961502164f7c22e8ef49aa70df40198e811cbe0e0c0858e711cb611749ef4c718e2e1bca4a8cfad072239f2404c2eb05ca0ad401984ef09ea076404b88090b5217742ef85bf0b8612944a88e911ea23c7c7d48fab1dc23eda4a8c02b05de0b9412582eb056a3be463889511aae354c7804d578e2e202c6ad8d571dd2192c78c4ef985de0b9412587171eb23cfc7d282231dd131c617782e504961c5c6388f011e9a11f47748d7d0c9635e2638c717269e1e9c3eb8c711e323ba41118f049dd3322c36e8c9298e31c5c23e96091afa35e408587050c923be49a68fb292a33b841a6480982f20bac17282b5006607642cc80970e361c64b11857b03b231c427784f5067e129417582e5056a3ba440489511d223ea41c28f9292a31c5c4a84ee98bce3b824a8c95b0dba2542770c7150e2e15543ac4c7185d60b9415a84ef09ea0cfc2528c711e7e3d047a8847712a131c619f834d09de13d42528c711e3e3c3c9c28f0a98e31c5c4ad89510dba3a440888fb690130bac17282b512990d361a68e7d1f320e147c1434d869a39c41c78f7a869b0e041cd8e76812f1c6438b95e6806706fc019837d012e0d3440493a918e20bac17282b509de1c5c27a8ed3893a1bca638c37d27b231c49ef93d918e2117496287091df6042c78d4c7185d60b9415a8c7107063c1c38c87150e2e1c243788f910abe))) (q (ReplayFast.packedGroup 6 0x41fd83f906ce3bc6216923923d13bb601588d30e361c6417282eb02f216642bd85c50b820adc5ce4e999de23a641ce80b10056139c27a844108e2496c2d18ef91dda3bd274cc02b07ae0f6477b8eff1d313be638b8bbd17b2131c5e8941b0dba3bf2776c71b0e2a16bc7768e9908a619d4341863b1ded3bb62c180b100563bfc8998ef71dda0f5ca08922a9de30e7477887190e2a1b2c01582dd05d653da778c02b05ba0bac2cf8c491dee0f5c5c94ee98082376e015805c8723168c1c84ba18dae0d8427782e505d613d478884a5057211f45d04d578e063e1a686c2b7173533ee4868f3c98bf3f1c7d886fd00310e4601587190e2a46c41c84997932e193432b8dec932f377c3258dda9037088c5c04391a4b61b2a058c37d10360e4493780b112a30e2c1bf8e708163206c1be839124de02c473b83971ef50e461be839127be0e7601584f909ce0e721c8c02b09f2139c1c8839d87de3bfc1f64391873a0e4440d80b1269a17be4cb8e7707423e621cec39106fa00ac16e82eb0be20e748a88c5f0412254414f839106fa00ac2cc85ef0b7e17042e2881b016213bc17282eb09ea116c15b849b132e3be47d4499787160e1c73e4951872200ac1be85f1073a3bfc27c84e707d90e7601584f909ce0e7489a83ee873b13e4273863107e50e461c8881b01620df401582dd05d658547408f9d22764f7c1c78d6b12a10e0e6ab8e77070639c21c8c0b110360df401582dd05d60e4473b838d070639f44cb8e70872302c41be802b05ba0bac1ce8391074a3dec7cc89979e0a44ea41ac2b324dd20a61128cc090370df43d3c02b00c9155e2ab839306fe3e622abcf7b070e3e0a058c37d01621e9c2ab47cf84462e223d3c02b292d1be60e08384856700ac27c84e71d664b641f940b18f4e07041598f8709de0cfc0bc84e70e3613e417885a522023f0437c8fad01621bf47df40b1805646c405846f98f4e07041598f8706fa00ac16e93df22760bac37c47a785660df41d285ad27be1c0c277833f02f2139c38d84f905e21694880802b22760b741758fb70df320d4ae045ad8e321c5c7c1870310523e4a2abc2b31ce213bc19f817909ce1c6c27c82f10b4a4404748837d27be0704740839f1cfa116c37d8e8c80673a2473382ef05ca092c0198e6a85670e5401581c1072e3a041be9496838305e42cc82728067088c5be402b80560acc1be925305661be401581c1006639dc1d18f9c856705e401582b30b46156c37c81bd1eb2030c3d342b38f4e00ac0de81c1006605e415985570b5a17442ad96230afa1f3c1c286830bb220443e486db021e3c1a3e7c04f0ba24f742e8804f278116b62ab860505661e9c37c802b037a07047ce8f591ece20443e4810f1e16046c08a8f991de216b47bd86db803a51022d6c4f909ce11748af934107e5155e3d386f900560bbc27c81790aae0cf42d296230ab606ac0d6810f1e16046c08a8f991de2117495580c924964d0407295d52a15155e2ab82b30f4e00ac0de85ad0b3e063c7c58f691f8e3d9c40887c90f9e3e3408784411dee4bdc78a45ad8aae1be401581790ab61c247d3455b8e361c6419f95a08aaf1be401581c10e361c640bc8f9d1f760cfc2e8855a85671e9c37c802b037a0704019871b0e3205e42d496230566155c7ce8fbb067e156e2cf857a8aaf00ac0e081bd0df21e9c2d49623006605e415985570e361c642d58f0d0b3e15ec19f83bf1f4a1a344cb45578df200ac0de871b09f20bc427784e702f2155c34485ad1eb23dd47b4833f0b3e44022abc6f9005606f40e087191eca3e747dd8681067e167c0c28fbc85670acc34386831ec90ace27c84e70c0a0fb42d4871b0e320acc1eb8557260615ec19f83bf13110ace7c38f7b0b5a3e4c0878f0709320aca2abc4f909ce18141f685a90aae156c00e83d706961f2c40b861b103616b436d8fa71f9a256c386848b1f691b6e35d86da90373e74027811b021e3eb49ee8f108db7139c38b84f51a2e343467d86db08d2131c4ad87091f811e9e37c802b038200cc38d871902f23a0473b833f0ba2206c2bd46f980661be478d87a71ce1206e2d193808f4f00ac0e080330df23a042c18ee90b5e06f4735868921e6114c408880f1ca61f243e887a71d123c74634881b0b3e3a1278ec5cb0e361c5c1ff8673048e395a40dc5af0e361c549fe8c6900023a1440d8f1c8f4f00ac0e080330df23a042c181bd1cd643cc40787d110221f2434485af08a6394c774871b0e2a0ff488a8c6900023a143d38f1c9037084440d4f1b8056070401986f91d02588c2e78f1e9e0b35ac9ef4ee98056070401986f91d020d849674d6b88ba570237cc6f91ad5396e064815327464fac9254d6b805606f40e0838490370f4432146f980561be4b1185cf0e121c343818fb727523f323b6c6890cfa3db237cc70900561be43b6881b1f6a043c78d87031f9a31c6247895a903700ac63882990eda04540878ef31dce206c3818efc98e31c6438a92168df31c247c8811b022a043c7c18eef1e0e117c93142b38e321c5c2e782b30df1256e38c8717129b173c37749278e321c5c41449218e321c5cae74839873e39f2414c5cd09161bba3e7c583073a4d7a3d3c3d10b3e0844321468f9e8a3d9438d82ef05ca1c5c1248ed70ce650942e48f9c870b030c7b24369817a3d920d0c68f1071) (q (ReplayFast.packedGroup 6 0x1c6c177871905ca05e47dd8f871dfe167c0d08eb10ab615ec7b283d91e8a17247de824b1707088c5c14bc38056510c5e14bcf875e018a5e1cbc3067e1c6c38c81791d023a242e4857b0b463a3437d87071d22249c73e4bc38cf22b847408e710b562f0c7358bcf08a6394a5e7ce7107ae191c1ce802b05de0b9489988090abe168c72b8e8d08021c1c73e8bcf2476013c73382531d352f3e24586fb1d212f0e5708e7107ae19e43238605073a00ac12a869d17a92f0633c83db03ee4e0a570c0431bb5285617282eb0b82171468640af805a02ba46fc2b5173523562e693e680c3191c058802b05de13bc172960d2ace018479f8ed104a600fc1138ca702ba026c57048d3a57a3e92467c7031e01233638d87152aad212e00c86fb1f8d1a3e38d82ef05ca1c5c334866f0b960922303c13b25d116ee2e5867287f700f46ed423d8e361c54823420b87b22682104cdf51ba626842ed857a83431c6c38a859f0416190a01ac0352271066e0d0802b0336082477791b1047906860cd839d016200ac38d871502f216640d085bb1f160fec31d423d9f221c247c3420983360e74015871b0e2a08247c58eff0b3e190c753820b01823d52104c19b073a02c4015871b0e321c5430281a11f0e16bc2bf86830bb2203c11e88cd17922ef45e3861907b62dcc75382090d3a181c96a909f1e79181e058802b03222e4211ec19b034202c41b083bb047a157c3038f9319f631c40858f068c0f066c0d08d56847b06840cd8f87285a066c0d08f870afe1c6c38c81790c0e15ec2e785c71e7a08f47c7460786c206841dd819b1f0e15fc2d780b10d0617644078605073a0cdc01587190e2a238c42588d311be18243b283db1d4e44cc34e93b9098e1adc3658f908343066c1ce80b100561c6c38c871502f216642dd83fb03423e4c2e0857b11c6234c30788de8b771c6c38c88cd0af616fc7c783fd177d06860bc802b0162066c2cc83fb073a0d8438b81a107b63a9c8998f550d0e2feca5786dd0b763cf21fdc71b0e32176c2bd86911f1e0ff446a41a18dae1c6c38c84ef0e2a1c5c27a88d317a215ec24d84c91ded066e1ce8337016200ac38d87190e2a1c5c0bc83fb004a06842c4819b0b320f5c5de8bd711a6233c5ec834b0af61f1c2d485bf0b82176c5ea86790c0e3f2c36c8764833706841fd802501aa0e74058802b09ce13d40cd85a308e21a3c46bd44124323c2a347cfbf07ae111c5e7419b834216241fd8025073a02c4015871b0e321a3c46b83d711a60d2c5ea87c70cf219c47de92d50335235e34781a1073a00ac1eb868317a91a3e0d0858907f6009405886750d1e16bc2ec88110f925102347c6750342162430283fb004a0e741b080b100561c6c177871905ba0f5c5de88d306960efc3e387cb102e064c0f793831f7a1a5496a82190d1e426c7a241a183420e441fd80d50342496c1b080b10056235c2ea83bb178211142238fb491af0fec06a81a124b60e741b080b10056285475c84471782235c1de83bb17ba3bb20d0c3fb073a02c40158bc317a6068450a8eb9088e2f0446b8bdd1f763bb47274bdd80561c6c38c871502f23bfc2cf8eb10af6176c31d4a1581aa00ac16e84e700f20f640a38bcf01ae28520d0c39d17862f4c1fd802b0b5e2f741ec8453179e1a2433e84471ee23f240d08fc697bb0fec1ce8bc317a616bc058802b1d72111c5e7842128012f4e38c87150b461b2a5e1c3fb01aa0e74058802b09ce13d423885a317a62f0c26384c5177a2f142048bbe978702c401587171d322f445fb8bc309962fb42048bdc97ef1c5c36e8bcb09962fdc2048be497a32f6436e8bd09d33168c058802b0e361c5474c8eff0c86082c77c8ebb01823dd277cc7190e2e506c4ad86ef1eca3d142e396309d331c5c7dd941b00312f4e220871b0e2a1c5c2d794010cea1a2431d8f690e1f0ccc3ad43fb873a02c401584e70e2e13d474c91b107f61104234870f00460f645de88d317b20d2426384cb0f8e1f245e88bd30ce2204436e8ef91e0a3bf42d7845308262f32782c71b0e321c540bc85990af617042ed863b00313be60588f0b1df23bf67e0895b03351c3e0158e99236213d427383fb08d211041ce836101621c6438a87171dfa3c14387860507ae2ef45ec8347077e131c26587c917a2204436e8f0b1d623f04083875927721a72785c5af0d064fe2387c02b23623ae477e8f0b1dfe1c3a785c7091f753ae60158fc71dfe3ae2782c5830b1a3efa77ecef91c9e1664058802b05ca0bac1dc92e7283e0ae45cd4ef98b3202c4015871b0e321c5438b817907ae2ef446984cb0af63bde2ed875898d3166438d87151ded041e104810687bb008c1ee43fb80563a648d8839d0e361c541fd83d707b231a42cc8e4f1dda3bde34b863a9ddb1664058802b0e361c640bc8fc71d6a44cc7b48eed0af617142df8f49213a3f12776c8cd11ae0ee42218fb09c9f00ac2cc8e4f1dfe44cc74280c31ed1393e0158e531d6a3acc0618ea298d30f641eb802b236231a43d3870f00563bfc742810f26823c52634c02b06c20efc97483d9005646c409d870f9d721c2475843fb873a00ac5e7839d00561c545eb86bb1d3200ac1ce871517ae142c05891b10e361c3c7278eed1f7e16bc1fd8fc71dfe167c31d8eb90cea114a1fdc5830b5e1a0c2ec8811101e1f243e8944118d2) (ReplayFast.packedGroup 6 0x1a3c33a81a11da23e747ac8f3f0afe583a0d0c0610056006405783fb0d1e19d4b1185c70b960e442d480b103420ffc7628ee51dae00ec2bf85d91016203c75f86710fa24f0c99f961683430064b1180610b8e172c015880305ca0bac15f8b9e80c300ac30280af0722068434e806107f608f45f0406195c23e9405783910c0a1a740d0802b17c2006403083ab0d250186015949700c10e460158019015e014cb1185a9016217540e085bf0b8a0e4410482b3876e019211ec3ff07fa3b7a104ce771cd63a2473385f507fa088c41192da815f014c00c96230b4a02c4015871b0e3205e441a92d9056602bc1db81c10b7e39dc7298e8907b619e41fe8208815f0e14015801922764b64159915f281e20d489a8271015e132c0b740af803202bc41a83c32792006441a80af078600ac11e836989de0b9438b82eb09ea200c15a8ed2847b006405796230d2a174a057c019106a014c1d383ab1cfa1c3474040538c0a0064b11802b0b4a0cf438d84f905e213bc273817900a602bc11e8369106a4b642ed83c3220202fc75887031d750da600c962306d207042e4869c86d300ac00c9623016213bc38b84f506d216fc2e085c50bb6126c1ce8dd71bbe1b740618f74873b0bbc172824b0e2e2e045e580c30cae3db21b4c02b003244d417782dd043201e4029962301621c5438b83c30d3a49bc330934914262efc5c08bc91796144c17d81392b8e505211ec0af00a600ac00c962306d20e1437c8391073a0f0c11e439d89de13d42df85c109360e740618f611eb23dd41fe84771c350e7627784f509363e947e58fb308ee2fba1c8c6870cf23d942df8f6c870b1c5438b870e86d302bc029802b0032588c2d287150e2e05e42ea8683047a0f0c2ad870f0b920bbc172871704962fec5f08b890cae235211ec0b100562f1a083c41517c102be2aa8019020e02bc9d68019005644ec16e82eb1ad6457a0d0c6830cf23ef20cdc7170e2a1d62083c55509a202be00c80af005613e4302810727be0b7422d913b05d6575c14f41078056006489a80af09f2139c30283f30112021c15996232276169419e871909de1c5427a8179074e0d443658107033606842e78047094a533c05341a185de0b7417282eb049602a400380e3053d066e2e384a5299e4d9a083c019015e13241d383b3005644d427c84e70c0a0fcc04480870566588c19e84ef09ea05e4083819b0b8e1294a678168833713bc17285d3091e05740b441078032588c2d2833d00561c6c177871909de0b9427a92d50b9e093c252804b24ea03d40da40afa4de131c8af4019872200640158473009e17440e0810700a60b94175925324760f142468890803300641c881c1020e02c40cd83850d0615fc0d08f551e7a00b40579233043e15647c741a1803202c408383910382066c1c286830db61f24408911b1f2e3ce20cdc19b07220704083839d017202fc76b88091d61066e00c8107073a02c4015871b0e2e1a0c2bf819b1e7a446c057880f043e19c40d083db1d4e44cc404855f1d9a3e7c3398f8e83430e440e0810700a60e74058802b177a0f1425385ac833702c408380190d061b6c3e4881122360f5c1ce802b17aa4fe42d58f1880330e440e0833f0e361c640bc819b1f7600647e285c90af6168c786401983360e440e08fbb02f206847a4855b0b463f1c3838fb1009e174491d848b003106860cd83691f160f6475a839103823eec2c18107073a02c401680b924663b6c4048f6883370da41c881c1067e041c1ce80b100561c640bc8eff0b3e068411e88cd28e6156c2e4819b07b23ac475b8ea31d3e160c7e1419b82f20e442cf81c10336233c7c3436987220e7401582ef05ca05e41b48f8b179e167c0d086470ab63d541258b831e790da61fb839103820cfc083839d0b623eec0d0836917b916c6083801d00a60e440e083f7078a0e74058858325621f1c3e48671102216c411e8bd30cea51fa2d8c1070df63d242d888f88df70e440bc855b0b46249c42540198df600621fbc39d016200ac5de4391820e014c1ce819b016200ac7bd8391077e0fdc7d08eff1d560f645de43f783363dec1c8810700a60efc1ce80b100560f761eb8bbc8723041c0cd8f7b003a0e74058802b02f216641ee8fa10b120f5c1a587cb102e0e440f788d31f4a0fdc33a883291a719e49c1439180564542083c39d033602c438d871902f2041c2cc81c11ef639dc1c883dd1f420f5c1fb8fa504121a4e1fd845287ef1c6c38c85bf0af61a444d443dd873a31a21c8c19b020e07041c88f59073a19d4343823d1f410e46083819b038239dc7b581ef1ef616641ce80b100561c6c38b8179034244cc7d08eab0b120f5c1ee87cb102e0e4433a867911a50e4638d871927063e942df8693135215ea083c19b00560e4473b81071d5601740cd803d016a3b42083c10703363dec7ce802b1eb23ba479f83f721ee3b42229c4011da10e461ce802b17862f441c88e851ce23bfc11e8bd31ca619d42d58452820f0e74015810697a70cfc1ce802b0e361c640bc8eff0b3e08f42bd86750b5217242298eb6979f0cfc38d871902f23e2c7c7859f0b9215ea1c8cbcf067e0e7438c817907222f4c38387011f8e3f3411e88cd0b9a51ca5e9c33f0e3613e417884ef09ce05e47d88fb50b3e1bec8808fb6979f010c0158bce97a32f0c19f839d0056)))) (q (q (ReplayFast.packedGroup 6 0x3f1475a90771ed11f4619e833f07761f2e1ed896102ca21b43aa87ca8f9f14fc24d47cb802a26621fbc3f722cd1e9e29f849c8f3b45a489281f920b11c3e18c92cc8b6f07d478445b1864633621edc7a707b512f60f9906c874b4efc225439baabe0e3c1d2839b23150e362a284fc87030e041c6900c87b70f6c19f833d097a402c1bf9014897b0cfc19e838b072e4622230c0d706820cf4a30813505ee01e491a89088833145ca624189802a06742aa833f067a10640c4869288330cfc19e8556833b067400a84bd0df50f6e1d0833f067a1f2a0cec01506fa04b42b68565067e0f6c1cb85b106fe0e543d390170bd2451c33a869b0d2e406c80190190b1206747ff802703ea4aec3ce9382833b162419f8397072a0dfc80b8e771cea002c8a090010b6e106440a86710339106619f80111782234c2308fd887b700541be833f067a0f6c20c918b07461c3c8044419867e0cf41ed801506fa15b42b287a70bd2402434d80c322c10f6e00a838907160df419e83db0e1e40321edc0150f9e0e2c1be85130ada159419e85e9228e1a5c3d389511cde40441fe83db00f23a2c3c187ff13720df420c854f0a5247ac4d0851d09a50f6e19e900f07e23f5c1ed89a08f9f0e2c19e87a720151f2e1c98387201116b62d68b248f8f09fc181946a8f4f0df4387476dab720202387c00b00bd0b4e0ba817705a51c1e13291548df3026c551468f867e002c19e83bd0776179c02e447781c211ba222c27f1e850feeae587fe802b11dc1fd95e9002a1a3c4e44015802a0fec26586fa88131e143f2844a87f700542538513088a102436d87ff07f6131caf489ae888b005428986f90ffe57a422246f9a39253a419e87831d1601e430283f10ab310544d04445894e153c1fd852d098e26ba1fdc6f90a9d00561fd833f067a0eec00a85590d1e15dc38e85650d960bec19e86bb280a20ec3ba8e8b01821c1c222869b22e51c1e34d91648d1f04b40088465011a0cf44d1807d0b623a942a8868e87f70cf419f83bb002a179c1fd88da802b0fec19e833f07760ef42b685650bd6073437d812d0e3a159400a85770ab2038c36582a108ca24c45d1840d13791bee001893a8d1f0cf4753868e8d271544347c55323d50fee19e83fb0d261ffc3c191c90d1e1b6c74594e900f218141f88f3b13450fee19e833f07760d0c29485310a5e1be424d83fb0bce1bec37588c48df7535c19f956501f622fa1fdc41f084e26a41fd95e913951be6296852b13651b6e17d8783239256ac74546938a2613042a7441d8d26268420e89bc8d27102420989a88d1f1e0c8e4937b164917d620a88aa8aff10544c744778afe265423b85130bea1ffc4c7852d0812153c4c483fb096e26422fac2fb067a1e0c8e48e8b29d201e4ad5860507e226222d8c3d907ae1b7a2d6d20529d1156619e83430a2a15642d5846a8aff15fc4c484658a2e11922d5c6b501aa536a2bfc47705f639743c5883d23b21ad42ac94051321156619e83432c0511de17d84a708ee26242ac8e5d0f061ffc76a85551329150638b854123d5156625384771312156417d8513132615fc4ca854f0ffe1e0c72e45598b56264c2bf85588b5714cc4c7457f898a57a44c8447788ee119428b8559932a14b44c744778a260cf42328517132a2f9c2a7446586820cf4a6283ef0c0a116e03c86de888b110c22294da87f70d0419e83430a3a11a403483ef0d6a181403c846480c30ff403043f7a2ea11f4883439d8bee17ec127412382764dc4049800d03de038c2208122833b088c0ce439185f21844282872486d3098cb0242f18b361ca497f406186fe4cd471040538b9a2032015c01924be4a6200cc0190056018402983b500c9014e00c962300a6173c2e6806100560da2104c70d1f6107061b5849a81631c0c3868fb680a7014c386961f00a502be7ac8f7508ee3d82029c061003202bc1db802b00a63eec7598f65076a3eb45708f9d2c4602c40e08f450b9e1c147e041c1a70a42747e085c71f7902be3d3806180c20064b1185a5067a00ac38d84f905e213bc17284e705d605e40e080af1cee156c88085c900670adc01940af815e070603080530032169419e802b0e3613e417884ef09ce05e47598fa103824404104406180a60064015806125b23acc74280bf1d6908268d48fba80c302bc1b0871b00320cf438c85a500c24b54b1185c500a600ac89d913505ba0bac7428e811d121db41fe8be10c6249bc8af8d6b0785018600c962300c202bc73586890d023a042df8e88834315343ac406181620064b118061015e0bbc1728e6b1cce3a042df824b1d120ff41118ca70bb63302030c0b100c202bc7358e67213a3a22057c0530056030c05f8f691dfe3a8a030c0610032588c2e380c32779018600c96230b8e3c7a029c0192c46169401581790c0a014c057839100c23a043418209034239da104ce6b05de0b942ad85c91cce1a74744824b0f9d06860158019226a181417782dd015e0864058833d0b4a588c029839100c23a04341857f034201ac2d48361073a399c10496110b8e087c748880b233a397a1cec39100a6018474086830056006430280af0b4a0cf438d871925aa1a7474483fd17c106867358e810e360bbc38c82e51cae583c73385d125aa39dc34e8e89049e08f4414406187220064057962301622b8403085cb07f6) (q (ReplayFast.packedGroup 6 0xe5c73e441996e610640fa881b1e91106627a84e708d200647908419044632a23e8c01905de0b7410a8e891f661f441d08b7290ab030c73840619e723da47b680611ea9212e425885519a2192466a48558cae1934721484b9c3e32f43258e1a9047265c6558ca6815f13d4277849b1ec202bc7b6838707fa375a3e8c0191e6607d47e247cb8e321c5c2e086ee8edf092c40d45f580321c6416e871505d616542fa89de8df70b9417586938dae3432347c433098a11a22bbc0d7026915ce005821900d6005a2b6c00b063e07843e094eb0256005ca3b8c6a8acb0c744aa455985ce0b6414d45298016167c0c2440f80163aba040caa9010231b2205c00b2942199219ed41523864a9a00ac27f18a1004635d850b107d002e41184c10d1e15340058573002221ac09285290ab20c144a4827f081e0cf414e8faf00321a4c48e840b03da47ac79b89890029103e294800b129209fc347886b0a9a103c4c1884b02da102e2a6856d0aee102c19085470dde055c15c440f8d6a14a4005894904fe1a3c43583050ab215342b285770e3a1414365816d01be102c14d840f03161ffc8ae88f2868715343ae433d867a0d0c29088d28d271534005816c881f103c2a7468f8a9a002c924457f8ffe3c4a205c6fb1156102a2acc00b119114a6005892c8817002c3b0875f0a92212a005c40b0df6002c47c44b5862e46520cec52f21d9062618c8263241d002e20586fb1156002c0ce87530a52156425a888f098214bc2a787fd238221cca0a885d1c92238c005819d1c92062442a455988161bec00586930ab114a6005840b0df6233434995e4896b21940c4895688c30c54765441d81be1b321edc5052be10d0619981da84170264472400b88161bec005820b084e2412105c20b00160f6c20586fb06820cf43a988ab1212242c282852f03122164a8486050d1e129c2a787ff11da472495f88eb0d6a1aec13f92f511fd002e1ed820b08161bec1a0833d00160fbc1f892a90afe13fc29285230c0a22ac20787d1096a153c3ff878323921074230888880170f6c44887cb0d1e102c37d820b0ea60d0419e801101165424302800b118a14a425384150ede270a3e5c40b0f961bea47ac2f91969224633a840b12a115fe1a0833d07de24c41f8440f8a5e103a20ec72529d20be442c43db87b6102c21186fa87b7102c2bf86fa8417102c2ac86fa8017102c37d85730aca1c54105800b0c860f6c2608fb087b7102c37d89610017067420586fb083a082c1ed82e509ce0cf41a083ed0d1e1c5c4ce8715131e2664282860511ea0be4392883123825054488826b05de002c127441d89ce1c542b985650c7a531420e441980323cac79384431e69002e19e84e706820fbc00580110831082e273833d0682082c1f7800b002223f4448841988322b52448c19d047a224247ec71509ce0cf41a0820b07da1814253871708161bec4e389c311fa14bc3b7c50505f20cfe3b787248417067419f871508161bec2b98565067a0044321808f12c23e847e28f8b1d6a0ff410549618e2a10544e189a10c3223f220ec5730e2a159432184e7083924961778978917f0e241d19008916f3fdc1c5910e9123067419f845388a63e92415c2dd05de0064109419d833a208e37d840b8aaa102a0cec19d0ab11a2e07281468beb20ac14d441982be029a207c52d138d06764928341067a10640ce95091046062445f419d833a24943188605083222ac20788230bea210c8e485050e4a0be445b45f58c8e52442fa419d833a22fc0af8890881f10544e3419d924a1a2c31884190a9a067449288ab13e22424297812d067e0cf420789990776129ca5c440f881e21ca492c9610df6249499e49318ae61594498863e931303ec26749618aaa25824bcc01904290e0e1c1961492df0bdc0fb8138911f27c40c4888e92cf006417782dd04c608524b0c40b12a323e437d493b84c61c3a498c5230c79249e08a90d4883b0d0419e83ed0839249645588f9884e1f2a42ec85d0312249246dc4271ba9235625880ef290d234e06f847090e721cc0c489c2919f1d34a3c48cd8a0a140c4d648c5824a14948f548bf882a21ca45bc41511f922ae3a68891882a25ba2acc41f0ab1221600c913c8833148c20c469386820cf4318869290ef18bc8db486d861a051a428c2fd28c9212e38a81250a4e47aa41acea91f5d20a613f83170569208e20a89c290170c4ca2d47d1939a062443b47cb882a26f2349c52501120fd200ac40b12f2005443585250d250056205897907b600544c185230d27107c4b3440b8f961a3c205441986820cf4a5241cd839a0652205c33d081614641a0869307de004420c8639011605943e8841712dd1f461a0840b0a320d0c38a833d0d260fbc00884190c72022c09284fd0a7e002c0b080a70e8e26f445b809b139e27ac2b685770dde12cc36e90c68d2715b420587150fa2159419f833d0bd217ac1de81cf0d26002c97180208a830ff41ff90a68817102c2a087170e9e3cbc3494541824a146c2a0446584c6486a205c80b08ca0f6c41189ad0816270a411c0150eb6058c0b28851111e02b4439480b87b6279400a888502ca1d6a232c5730aca0d0419e851708320fbc31e8089101627942328884901710642b285730c7a0cf428b834107de02244058465082e270a405c41710e5202600c8f311f76) (ReplayFast.packedGroup 6 0xe162ea8719070a3b241138f6d2772122c43943858e32088443293b9091621ba1c1c01b0e2a2e2c38b8b8d0dae02c42538709067e15545c3433f8a0a14bc761854f058254aa139c2ef05ca092400c85d503a60bac15b8385112258845be93bd04420e547664173816e02c400d85d5003213bc172817304e6075c0e98555066605b495c815c84e702c413980b705ca0bac3498717016e2f2c29780b1094e1c545e485050a9e1ff48e0817305de0b94afb87351b062e020b9c01b016e175400c93c703ae05cc1998baa82e71c5c00d80b70baa00649e381d717961c545e480b1094e0bbc16e817304262dcc04b82f90c0a0824139c55517890826282852f067d05ce0b9801b016e175400c93c703ae1c5c5e58715179202c4253855502764e545e28a1324b214142bf41738036175405b8019278e09ca05bc0b7071e006c2ea80192816076c104817307061c5c0a987d0816f0e3c00d85d50032502c0ed820902e655242e580b118e20e0c38b8bcb170213e427784e709ea4ef45df86571d1202dc76e4173871e006c2ea80192816076c1c1820909de0b9438b82eb02e6011c0ae87d0871f06d405843858e12586a1c1d40b0036494c96742098036494ca0592cf0016006c05881b50baa0064a0581db02f61c6c38c82dd05d615545cd81b10af62e44a7784d2836b155419986f682e705cc15c81b483f3032499440b183f2006c104871909de1c5c27a92550161082692981f9803607e441c8209003607e43868e7d01863d82104c01b0baa00640fc81d707060e1434c820909f2139c77d870d28263e0c1f683dc8707006c2ea801903f209ce0eb82dd05d60a6c5c841f980364ae417282eb056a02c4277871709ea248476940af8e32139c38a84f50d9a19142d0846a806f191497e846a805b00b401b8c130c1e306a01bc6190c22344a016cd15183a184c69b401b803600b434d8384805b006c00c871b05de1c6416e802d04e600dc7708697042a0d340fc80af00320bbc16e821517222dbc1cb838b070607d4793936f1e510e0e7c5936f1f4107e60fc8e6a869b002ca68905683f32e441cb838b1eaa4dbc7ac40af90b22dba01bc7150e3209cc4ef801905de13e416e84e70e2e13d40fc85970b2611a410a80370bc61d6c3ac816507da024c04b8c1d182e57a4510403789ea1c5438c827313be139c0fc859708d2164c2f88691006e3d847b88f551cd6110c1d08cfe806f00dc9298418806f006417782dd042a1c64277871709ea0d3401b9255015e006462f83831cc6046c795438383ea304201bc019083200dc79241f98016006438d871903f109ce00580190e361c6416e82eb053a54f42fa81f983f209cc2bd85c5070607442f843838bde177450a41f98ade56a2057c0af1eb102f62c98186812f006440d8f251d4607e47b4402d805a006a030cdef14fa57a46f1402da57200b201bc0611eb100b627782e505d613d40169337283a0ad404b911f094900b627782e505d613d401680970f960ad4929849c805b0b9417582b9005a17140e39532805b4f1c17284ef09ea127c17582b9006e0bbc172824905ba00640168213017a017a0c3c6970c7902f6004800723061c6c27c871909ce1c5427a8065017a039400589df08d2165c7b1857b0bba18f41f940bd8016006438d871905ba1c5c175829d2a7a504c2bd91470bba155c4118d51047a3e92016c01905de0b7427782e50e2e0bac27a941d00be00140038043007e00f415a824902ba00b424e803702764dc4070874102ce05a41e8953d03de21543ab91470aae007c20288231f1d00de01b810b02263bca01bcee702323c3a016c4ef266e155404b94cc8037006401b801b005a502c0e9402d80ca006e00c8f2d05ba0bac74081db003602f414e8fbf0b1e2e443cc8671005a061c9298382830f3d9400c8f2d10aa2dbc0fa81f3115500b67408f45005a4d3c7e08821111102f600c81db1d0202f4447925310421bec7e040bd80323cb474081db1eca3e740c3838f0b023e1c2c88115017a3bd4758848d1f8244645d0448da4a2354a1c7cf6505de0b947a286fb1f8224342e3876f1f79061e7408f9d07060e3c4488fac806f006479680371d02006c0c38f45005a123444488211f824d3c3d2879b0b1e3efc447c3a1072e3eb44488f86904320746a9448d806e061c00c81d705ca0bac37d8fc1091a207446f448d806e061c00c81d70df63f0438d8717091a1a54908448d911e2efa0c3ce811aa63a040c38f5d091a20822c0c0190e320b7438a82eb2826168414d86cc830f3a040c3801905ba0bac464858128260a74072811b08ba3eb2464c0c90b01061e74080191e5a3e1c1c18591022a3bd405f91191d6100de95c80191e5a0b7417282eb1e22232414e829b28263e1c89b8591004e0ad47a28037030e1e64338934f268e3f044908f9c919344dc17282eb056a0ccc67148c5962a184458b48ab9d624ddc7dd48918e321c542d08faa90730e8c41c488f9f7a0ff47ce4889a59e3a041c58f9c90e73d941c48f5890df0e24768486b9e8a0e2479f486589f213bc27384f5044221ba42ec71b0e2e172c123867290b3006473181f51d09206e00c885910363cc242cc1f503e63ad242ac01905de0b7410993771249206e0fb8e9c8fa32ad45e58b81067a2efa20cc2ef05ca092c00c82dd042a21543e884190726))) (q (ReplayFast.packedGroup 6 0x24418c94eb03c2160417e86050bee00a45a5812307d2167498d87748247024430280290f820c6409d81e108ce157c31b931b0492048c0dc4381873655841c983812011048e2bd81e106320bf42338637263609242c9855f0122181401491dd05221f045a58211027653ac90981a500be038c1be87e102c6154c3a7868f0de203fc00f81231012206438187012321206605d90b88e03044c380910c9013441408991628fc3119c18c81e1012253ac2c0868d240e0c64233809129d6078431b85810d1a37cc3f08df5082a48c23f0c41f000515ee0f0831908ce18dc31a80910c0a00a4a7585810d1a04ec2aa80e3011a05a403787590a9200c20dcd5c3037113ae5e58bc917ea284a233c3190122181401487c103c20bf45a591f729d6160410885f70bea1a4c1c185bf0e1e074c37d88b307eb0c640988ab508222ae2098d0b51751024617e82eb0e2a1c6400c829d012224942cd86cb05fa0bac00c829b06320bbc048821302760a74492859b01aa1ad400d871b0e321c5438b845f08ce03742c0872707061d640b1812f0262536c45c90b513d904c642690b5111504be0da886b0b7e0eea048c2fd05d6006414d80d5053a1ad438d82ef09f21c6438a871706320fd40b281630eae052c04886cb08ce037403488ed012e04bc5178421144904bea6d8c6f15b2312c5ef87811cb1024638d82eb05fa006414e871506320fd43ab814b0aaa058c0b2829b01aa1ad400d837d05de13e427784e70e2e13d42be85a12a7a1b241f6812f0122074c0d192ab012e019c24f84eb02622f7c46087e10c8e15ec40494db1032316c2558c62826304c44fa48c197be45143f0857b29b603bc631457b945228c4a9f8a2a87eb0bf4175801905360a7438d82ef09f21c64273831907ea04ec9ca8093049e09241c1857b0b420fb21fac7150e2e1d6418c82fd05d6006414d80d5053a1c64277871507ea036406e80c902d21b2c0ae953d0b36025c46082470d3923060e9890487eb0c6417e82eb00320a7417787190e2a0fd4365940f02d223fc3468097118123fe1278b3f0df50fd618c82fd05d6006414d829d05de13e427385670b4254f4364859b01c6025c1fa815f1216461c00b805d00ee074c12388fe921700640ed8b75083e2de2482cb7b16ee51c450548ff85d6006414d829d0e321c540b480df0d9654f42cd869c90333d847568f8310323eca460c0190e361c641c1848d0d22074c46048eda72a16043bac38304911c9e00c82ef124a084c346858089d731bc62e95e9146504c656c947115a10246af58090825f006c77092e90789020609785430a7e2dac7218e290102035406f8aa902621d547264131964a1e048e38da0810304bc714853f1c86150c5b584f109de13b4275851502ca11b43638aa91c9a144c17d86b501021c9c302809b1fe61e3c3c18e8b0f1a01e409840819c9a2aa417e88311076471c3ba92a71d16361c66f8079062e09fc48c87c10102052c098c3f31c1904be28a875502ca393455488ed01aa04c43c68e8b1c1a01e447f94170c0a04bc482413182ca2aa428982fb0f1620f4aa6813091db059455487551c9a144c17d8333026e1e2c41e94e90e46181435a88ed1c1a1fe46368e8f03162fea476c781238e1d5472681651552144c17d878b107a1c8c35a813101ba53a4302816316d6279c48283cb1c52005c95388ed19be361c075890984fe51d2482c1651552144c17d851507e601a403c83510272006c3c5883d0e461ad4098846305d253ec7d78bfa82630bf409848ff8a2a059455487551c9a0ccc17e802929d220ec3ba8e8b164a01e406a88fd282e006c0978455026351946c3412f81aa0f7cacb8e29025e2aa40b28dce825f04bc09886b51a722a94726875b0e46058c4188b6b238e026c29d810b029923f628a8351245a132c279846a91f318e49a448f38e22142c3b148ed8a7623ae04d814c91cb07a4945488f911e3522284c595245d0f4e28483d30eed223e0b2888f1afd238e295886491bf10ec079849e91a7003400388208dcf1b9c37081b4919b12c476a48c98e260fe41fe876310861cd2455c5312a3d224603d822d2975223e20a8d6c9113078412491f50a52084a107c78323922c948f28722840b081410782f290e7170435781b490df0f2c054486b8bee17240da46d3a55e115436948658a02153a42cc53f27d12156acf835f0b421cc241cc5f900de0f3a005c00b2221208e00594849043002ca85481d801652da40dc00b2a391f4600595748f97002ca2247a58016511a3ccc00b2a811dfe00589d08ccb002c332476f80161dfa37dc00b25251a4e00595908beb002ca8845ef801642622eac00b2a45164600593ee8b03002c749457f80163c0a0c2c00b030915ee005898a8aaf002ca39448d801646b2221c00b299d106600594d887bb002ca614399801649121c7c00b24d90e1600592de8707002c96a427380164a920dac00b0af5005e005801682e70f3c22a40b780864f92058c1bd253100ce22e92f6803702c40da82eb0e2e0b9405880b7006609cc0b9801b0baa00640e98065259d09ce40e82b5073100ce1398173003602dc05885d5003206d40e98065259e4f6c1d180190baa074c17582e5006509ce05881b502e602dc058801b0baa0064177871905ca074c124827307060e1479c8ec5044a3d349dc848b10d5) (q (ReplayFast.packedGroup 6 0x21b606a91ca90bf14bc39d4857896e2192419c3052bf91dd638b832923ed17d62fa89328e6f384405e817b02fa004c0bf883312ba179c4a287750dae1cdc75e92fb012a4e8c0a986eb113e3ee44c24737817a1cda3bac7750e6d20cea6880092749123e24784d08e5b149c436418792f6097447740bd865e222c419818710ae003c05e808b012e1814750885e817b20cc00d888b0e5a061c27787150e2e13d40af80bd10ee24dc282894111361304297827b0a9e24d43fe84c71ead02f642b81870ace15e441987150d9a15d40bc8f351ee207d47e380bd1c22230a445c8330e5a1c544ea8415137d1cb642b81870ace15e441987150d9a13e427385750eae006c31e872d1166222c4f083ed06a21a1c43b8f708e5b159c2bc87150d9a139c27a8fc710ee132c396846c9117184449e485791d2061e45b883305ba1c542ba856702fe05e414e829b262a061c35a80d501be222c04b890729b6215a45bc83305ba1c5470888e102fe05e414e829b262a1ad406a80df29b6214a419c331106522ce45989e10c2626aa459c6190c22269a445c00f011520ce0be817f10660bca43bc93f0d7624ca426c39521e920ce004800f024a022c010481982fa05fc17f95632aa20bca404c6390616558a3f7c31b060247da117c2ff02fa05e40078271045e558a3f0c63b2ac51dd60bd817f26391cde4bd890f04b615d42b78009001e02a4336896b013a490a396c01302ca0382380c14902cd1a4e100813b255117d606b885e8adb099443b44eb824a1c5418691f688cf0b5415a43f5863e0784127812506120bcc14282871112020c00b439b8cc61d0a0dcc5c3276904c60d1927c82471cdcad18fce8123109c20a8c5281030204afa8091063253ac0f082fd05d21604091829b031605e42b681310e9a1d3c0dc800286d3109c5f741b9884e2e92098c1311751061627884f7093615549a24131824e2ac4323949110921e5437c8b9e8103024418c94eb03c20bf48fb8b4b23ba04c40408185237a3aa40c88581091a041e2138106830b02042a68131063202440f082fd1696048ca7582110542166c0b8858104220a842cd872923ee53ac2fb868d0c761bec044816882e3093c0c28248810304c4091808102e20844ac1417186320bf4040813101221f048ee81e11d52453c39891f10a4e0da2040c171063202448ee81e1037246f4754819108ce06e404080030262078418c809123ba3aa43e082fd02ca15541b480870f96461c1cd83c286d34b94ae187ee810307840dc91bd032204c4048831929d61604349864723ba3aa40b887c107ea49bc9ef80890006058c0408d89158252448e186f91add020604887c10632078417e8b4b026253ac8de858125d647742aa81910d26191c754807906d2020450e8e8b0f1620f4a74868722f90da60b1836913f2524442487950df2297a1b4cbf506d23a2c421878b107a476458a8ab90dfe47f21fac31905fa07845a580910f82477409881b91d5246f40c894eb0b021a4c00181e1063205940b1855307ea09243f783832372570a1fac24707e906e6098831903c20bf45a5809123ee048ca7582110542166c2758089010e0fa431387cb0b0217d48c3839b030a1a4c2df960b077e1c3c37d8003037215541c044eb824604c410882a10b3605c418c809103c253ac31d85f70b0113a613d8d8882e304c418c81e105fa2d2c04891f729d6479c2468580826302443e0831903c20bf48fb812329d645548f782130c0a04c43f780950df613a40b884a70aaa13ac3a687530c62000c29485310e0222542a782c1062a1ffca868d888e0313fc0a394ec8a53105458644eb81221f040f091ef063204c43f784eb29ce15a48aa82fd0426167c8fb84e902e21554a7586fb024614a40b4457b8c721d62294d1d1028e149c31d44eb86320bf40f091ef042604c404887c10fde47dc8aa84e902e253ac37d81890bee1a3438044e98b3e0c648a081890bee16fc2fa428d884e10545a6417183c247bc098805d01220c6417e91f703c2084ca7591ef0f8204c43f786fb23ba0a3c8aa859f1696048c0b8818529ce11cc2b485cf09d20f0c14644e98e9a1d243a7857b0c750a365cd828d06b60e02146c6310c7247440dc87a109420a347bc917d0d0222dc55f80ef17dd0a36146839f070e466a146d1a10746408a0b8c09106320bf48fb81e1042653ac8f787c102621fbc37d91550b3e2d2c0c4886b0d2605c2098c2fd03c2084c18c809122aa167c8f787c1169647dca759187073613ac44485f70d1a14a434986fb0bea16fc380828d078604c4274838115691c0617e812322aa0784109859f0aaa1c0431d872d028e05a2380c5550af747440b444eba53e011c0c444e9863207841cd918722aa0bf4109859f23de49bc1e1869708cf52bc4198188851b0c640f0839b230e0bf4109809122aa167c8f787c123ee53ac31385f503661c3c0c486fb0d2616fc0b8c3c307e9048e0f0809105fa0c6409195352bea0bca091c091063253ac0f08581024646f40c8818b27ea0c640f08123237a0bf4048828d05e6103c0b8839b8092013c124417183c2048c8de82fd0632024414682f3081e13a41cd84fb07da4cec8c3818b053205c409d83c3268a1d3c23388f71cf60e7c73f4467824e06e21cdc31903c2048c8de82fd01220a34179812b26e106e62758ab48247) (ReplayFast.packedGroup 6 0x5122411c2fd25ad206e40d809d01322d3240dccc101362baa406c5cd016d1fd6137818d0bc6076a3f0c6b52be11e66117815c8eff0584182827f01be503c3bf879902be04943f0877f04fe1fbea0780df060a21fc101829a8fc350f43ae477fa81e037c13f83050536006448e806d0efe0cb49a54799954a1b1ca83477f84fe280c009477b850a004a3bad1c723821dd23b7c26f031656fa39bc33906761d8a37dc6dd08fd1b9e28e94db23b2035441d877b282d1ab631180168cef098475e4665848e01acaaa45f5863e099ca4f455d862e099c79b94a303460b9c36b855d049516461d384a48af3000c681457583ce01da2b9c1191fd115be16f91f88acf072402e45578b3617e400b4009801221aa246c0090dcd04be004812e87eb00241fa4477801215ca205c0090815014e00480528017002400544438012208a20cc00910351016004957687bb0024356439980121e621c7c0090ced0cb6004877e860300243fa42c980121992139c0090edd08be00486fa836b00242c8418780120b220bfc0090aad05f6004848c82f700242214179801210620b5c00907b904fe0048398822f00241c740bd80122032052c00904e5005e00481b48027002400b400f821a045c7f84009801e1fbc05e873702f605f40bf817900120bfcab186050052220419788a703a61a5c3ac40098012003c0b740098fde05e40be80bd0e6e0c24109956302d60024052400f82d61fbc05e87370026003c0b2822e801f24a400987ef017a1cdc0be8179237a18c405e817d0fde1cdc00791ee80271fbc05e817b02f2004c0e840a58fde15d42b3830901121f82009c7ef017a1cdc2b7856702f605f40bc81d30bd20ee41db8013117247bc49440138ade159c05e87ef02f605e40e985e906fa1cdc2ba817d014a004c09f863b2295004e2b385790d9a1fbc05e873703de004c1e8808908ee17d2052c56f0ace02f43f7817b02f2074c2f4837d030e1cdc0f7857502fa15e48de88b30c7604ec1e8830102c60204052832d2126101485446df8626475a180c92912f605ac4bf88670fde05f40bc88ef174647bc8de89630c0a0c022fac5670af21b3400980e102f217d443b90e1080a439a05ec16b118e23843f7817d02f202f445c82ff00f2085430288d10dbe214a468c7ef017a22e40b2808911b2107c46848b98fde05f40bc939d01791fbe3f788b904d224ca477c86711de25ec950897e8fdf1fbc45cc33311711fbe3f7827104de231a3f7c7ef066609d4477890f12ea25ac825874b13091fbe19987ee92670ccc4634931860650f2497c433098a127a496c18d2a2d249672e94bb1895248e2918730910b01042d18884855b0ab415382f29237172c123935c92270a14a494911809e2412486c30d2af1242e19189d2840b006410240b1803202c22bbc50d0aed1ece09395b484b30b7c3d9409f84b2027a483c01921dd241600c914090e705fc4394859898a216246fc54711bd0e6e193839a92030c5c93e468f8a2a1a3a01ac38900691b0e29186c291ef165497f45d585c21752476c88f14c520e61f18838839b16640e648e985ba24922adc17b0ab5230e31393c48aff006479242c9a3ce15fa0ccc2c903311fd62e787f4828704940a148c1860a2c4a174c2e92a291e4e2c98792916f164cae645d585de175240cc1490a9a05b420a87b50ea62062359c2870d65216e18691f10c7202248e891b124e520662138be08f6b141420a8be28adb07843da4187903205f40bf8255030e15b417f95630c0a00a442d832f114d216e17f825502fa05e4109885b011222dc0b28937083e24ba45bc85b04aa05f40bc82ff04260224007c00f26e222ca440c17d02fe1c5c18e82f290b7216c491822f04b6278242dc25502fa05e417f821300f2558c30286df10b608bc12d88808adb20640be817904aa15b446048a78e2a41d2387c07d0dbd15b630288190aea159c387816b12fe0c0431d8255118e0026004856d00be179c708470f903205f40bc8255114d0c0603c80890dbe219a0c3c81902fa05e412a870f025a061c180897f116e1e2c41e94e90c0a23068de8928916f05f40bc8e8b00f2229e8f68928860305ec0c48301045e1c5c71241878e2a0c040c3470f82d620642ba856f02f605f4004817904aa229c0c4830105fe1c3c38b82130cd24a540af822e914f20642ba856702f605f40048179001e095443383092ac6084c044863b0d1a09341258325014d15b60bd81790d2e07520c3c179061615b40c34897864e0bca40cc255017a230a3bacaa3044a5242275c30b0ad90cb6196809d0136225a196c9130132229a180c31904c620620b5c8c10e2a0c04185832d23ee05ac1998818865b0cbc45b83210fde23044a943019182003c180808b028213ac19688e90eea05b2474c8e9118223b448089b51236412c4ed48ed801e0c0404584eb065a1fba474c00f0602022c275832d11824f3a196c32d0179230e12a8737118d0c0618088c112ea1fbe20a896a860323043f78301065a13ac0b448b7918205b2404c3071239061e0078255116e061c404808c91831d443aa88b992f6105c4b548b782fa05e412a8301030e0c2c109430182fa05e4180821301791fbe09387150fdd22ce0bf817906060a6a218c321086121b635a886c913f0a742d5829a8eeb049c3ba489b8a621304445c5050a9d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113c54247ed8a0a1e5a3ddc75302d90e9619b87db0e6e0e941bc815f0f761d4c3898797082a26ecaf08915129e335c40c437986f21f6a1d2c8ef0fb50cd619a833b0a020e9443244a38866148440086c7154a037ca07937708e10cde39b844f066e128c3f64853894a131c9ed44a38e6e0cdc1bc84a30e9210544e244a38946261a400c52708661b1c06f87dd898e11b219bc7db0fba0cdc45e815f130d1f763ed83370fb61f7445084270e9a22d23eec15f11dd137619486eb09b91f6e22788d88f2f0cec19c81210a62413a3b1c43b01e60364a10473790e2113c20a887c8dcf1f7420343378a620cda225c44f02dd0de620a89c0866f048419c833b0e2214143b187ff11150b3e22582cf01d60de443188690dce221c282852b06760cdc2a787fd10c21fa447884b48dcf1b9c3a4888c8dcf1cdc373437986f2112c16787970fb6214c4b847db88960b3c3cb844f02d91e5e077815f082a22a2167c37908961e5c1678337067614ac24087711002153c28287db0f7621540af897090ab057c429c9470efe24aa3f8c427082a26ea3ddc8a10ea6109c45a479790d20cdc19d852b09021dc4400854f0e6f141442942cf866e0cec29584810fe21e5c090814f059e1cdc28287ba90a7221c3a98883082621c23ddcabd029a1eec46889ef109f1d4c21389e88f771eec04d874913811eee4c084a38e8a25f4209896c8897113c43e844f0946112a266c6631c91128e227853710a61fc43cb8ff3013626da1bcc44f0f760de443e844b9162113c0af897688930c3429388550e5a3dcc1af859d12190de62248535088211d42278335066e140442783791efa3ddc26683af089639b21bcc449109e140429a844108ea113c19b84a3099a3e541bc844b1cf1128e224884f0a0214d419b84a30897153c19a833b066e1ff43ff87e90fc61204084844a8947128c7ca83b51ce5128e1d383ab1cf10de602183790945213e28085350e260cec19c904e8fb722ec0af898088931eec227833b066e0ce4224887d111a213c29588e111c61b5c3fe94190fb61fa4323848101d6395404a840710e111262248867089e21d446388b091e31b5c94d48ef882a25b2470c33b066e4a6c91488e290eb057c43a48d99272113c001487590ea231e295886b10c921d6227897690d71ffc3f184de90cf113c19d83370672275c4f788bb0a5621943fe87db0fd2120423f80eb0dae3954a0c80950c8e101c4e0444990ce14ac23a8501061a149c220844f066a0cec19c8865099e1ff43ff87e30896112406a86b5028e2434acf8f811efa1dda433c44f13ba1d244bb47bb889e0cec19c81210a6e03bc429886b0fe21dc43cb8875029e0b3c3dd85010fdb27744bb874913ad1b9e3f682cd0dcd1fb6389833b066e0ce429a86dd0fd9137e19a833b10cd113e26f896d089e10444af44df91b2231c38987570eaa278c0b18165116a220c29e83150a260bec26f48d98e9e113c46c8425133523660b18425089e228c056898c918f1d5c3a789e88e6f0cec19b873690db47243c18b2510da476245cc53f125d226636391f090f3006c27e477d8b9a0a92373c33b066e14d436e877d28a9116e1a886e70d6a543c272860508b64aa23f3c84328a91cde39b87eb0901113e43c874f089e21a43f387471302144c17d889912e21d2c4be842112ca23641a8878b0dce20f444ec6b50e4a1814a874899897622623f3c8790e9e113c43483350676129c26589710a1a035c22587e70f163cec3a38980889f21e4227874f02c22282449d45928c121e622788791172224c0b188ba9127231c0b188929133144c19a833b27fe1aec9644893889e0cd445e88e1115a132c1998757116a1084950889d114a224c1a880810dce226435a825b0d1e458c25988ae91c3113c289811f0e220cec19c8f3b0f021ddc29c88a8917321e42278981130e22844b688b90a722384206896491c3144c19d83390e22047c3bb878107a2236617d85131d1604dc03c80d501ae236243cc75512da1d543a88878918f113c0b18165109d22e60b08868916746e400b4881829221de0968166889f113c3a8875510ee21e620b897c90ef113c3aa896c90eb14f418a8ecb095a21d2435c53702420cec19c84ad11e622e2227c44f1382113c4c0875713c621ac05689ee90eb1e443b8885290d7113c3a78980889f22cc43b88b311e205943ab88ef118e0484435844f10ea220c2aa88e104f603ac43c853f263e1b5c4408f4a91e322cc47888c710d2261c090833b0672243c479897101be24aa478c8b3118e1c44090833b0672261c18a88f10ec6243e3c786f912d923c6434851b0aaa143c285896512e223c4aa58831236a25ca477c8c70e221554090833b0672035408588ef11a21e3c8e488f30e6e143c478c86912e223644b283510402022423784f311e21ad4a1a82f92a6d23be08588c70eae0594435888311c34514324887091b325c447e8964918f1c44090833b0672144c17d87770ec61e04418878f164a1c8c35a88c70216234655e8986918f03540858abd128621444ac48b98fd6214a459c74b0e9e25f420b896c889f1c4419a833b0672142c35d844e91031c4409088430e6e144c20b887089bf048419d833909be1e5c3c58151016a04e243bc53b0a7a2712435c8690e9e2232433c6bb0a161122429c33b066e03bc240483b8a8e) (q (ReplayFast.packedGroup 6 0x158c5a581948fe70494184808923a20bcc9fd821a8c3b18743dfc81705891dd672194151c350b1616287be8ecb0b143f94445858a1d921edc015113a22ec3ab801511e2212c0b1874f07b62d746958e4305fa35e4222833a87b71d3c0b192a10eea0f6c569477584c61dd45fa88a487b74a841ed80ad18c9212e45088f1002a058c055874f0cde212c48788d911a22452487c84b0cde245c468c8d1121e1e3c2aa91c921861c2c8ec491796ba10945984915abd22d4a487caa319aa4a9c70f48a1802a1d5c4788015122a058c487874f122e2fd418a88a126a60f6a48ac8f1002a2454494892b02c6243a495d1cd2bc21e3c36d8e00925323c400a874f122f390c5d18e04922b33445d18cb2921f2d745d18b3c91e300543ab8a9d002a23e45008a8d015a23c247cc163002923c63a78a9e9177227445d801491df0c940ae48bb94de22ecaf48db51b56104446c8d9091c30c9409386310606078413291e7169623a40be94eb11fd2366265845a913b00540b2889c91a3026404d8cbc913b227400a88b5117623446d588d916461d2c6e283151b56509c3ca88490f1e47242b68c3505f2524432394051a8a36d4265835117660c7c13485e72952068c125944b07764a0c0f3836f002523662088d9091a322d444e8015164632746d5833d0e963712463c3bb0b9a512a45dcd9f081a36aa45acdc1082e36aa44ec161002b005444e8dbe915b18c4044953a8adb09942b648a9850a08ba44ec01510fb10546d5487184ca07841848325024e479c5a5817d049e23fc06c94eb050213d4a4141f18112563a00ac1f1116a00521edc8ad151900564548871002a22ec0af83db04c621f21edc3db113922ee4548871002a057c135887c91434acc3c68c4690fb141445d84151c3e228429784c105fe21f2450c8a11c3d22f6297889e9177105454648a9915222d63a6887491631e0c8e48e8b164a4764a74807901aa1ad43028a8f24fe22be1a884d12b2d22b670d92a1189d22a6438801511521d62222ca9d088a35e2454c15f1152105470f48a9882a107c4548a8d197a1304162831305f607bc29786750a0a57dc2a7945b04121ffc32a865123921c8c2c386a1270620544d8876491532a34450c52f189e227e26094b8913b109c63043db87b614bc54f92a11c85005600a816c911722743914807858a0be43fe87ff23824724a488f4b2be21c9435085b30b0e182c403487d94324b021edc427153a554c750876d2972108c35a86051c02129c25b8de52a1e38b21b4ca190ffd00560f8801510fa228444583db113e0ccc1b484270a0a13046bc81a30b62025492380eb29fe34aa452c0811a5d228e0d185b1012a333a450c87d11160f6c44d87fd238e22ac2138cd0913f109c721488daa42156435a813b1e8e1c7a445c4271c8121f60b480151116223443e874d0a621414135889b1afa1ffc8e48d2f010209fc63282f92be2219435a92f51c5d22363a68e4491170054438887d11161d3466a488b8a0a221e04c83111107130444a487d8e9a2d8200ac1f1002a21d23bac2630ee921d620a84271c350f6e2138b5c802b00540b4827107b615b420f84151be11dd60408afc87b7082c1ed877510fa471c43a487da39a322a3bac89b0ffa471c8e091cd157a3d2c07586d7096a31ea1edc4151691082e5af8cd3067a387200ac01503e3000c6944015866605a400a83db062a015428281f1184e130444d8ec30ffe1bfc3ba41f1981221d202acd7b19ae2fc200ac1f107b60c5410580151af61414260887c802b0c5c02a82f90452226c3fe801518f508a618a81210e26473404c81df1f721b5c114420b8416301a02ac31518c6334c0ef91cd01320154696487d9f0a2252438c4151c390f6e2978b5f15a62bf4260850505f2153c43287ff16222d4c8e4827f25ea1ad41ed4775a3920f6a105cc630982082c56941f1858a1c4c4388121062a1dd448b8cd3180e226c260850505f21ff4a43945b1d86082407685b30db2182c0f886170fe609f43de477584ae1dd463188758ffa226a438cad304ae2b9a435c4b52b6e2402434c303031609fc44f486785fe50f40da81912a412186067886090cb5014912885690c7033c131893b04b22186025810490ab0bf413f8f43067508ae13f822a90a7078418f87c1216a2d2c47481b102fd213e2898781106225bca74481983c2216c13088f88fe3036c10047db829205a2225c26301010de61708c5086771e3c4218f4b157a1b5c07584b48673173440c42c5858a0ce4096844a867321543ed82c50a0e0cec19c884f06f21c4408f904f0a5a214c4e287db0e9a1fc2427c74910a6213c3ed485589821f6a429c7db0a5e0b14283833b06721c4c08f84c1209d206691d837b1003012472a47ed83ce0cb23cbc3230dc61d0a39bd4190866152472a8853093d137e0378012858b0b143ed444fa4ae101a1d2c54702f6057219bc1e503c64a3a19ac08500250b3e27283ee858b13041678737066e1f6c1d2844f0a0a14bc389833b06721e5c3f6904f0a0a0b142a787ff23921c8c35a87e3066a057c21188a30fba137c45647dd8a4210cc3ee433581aa0cd40af8423115a228c61b841f11491fb63f685050a5e21ac2a747ed92e21c4c282844f0a5e0cec19c904f0a9e0b143ff91c90e461ad420f8965186e108c4af444f8e261ccc38e87ed115e) (ReplayFast.packedGroup 6 0xe924d9d1cf042d26c60c5952123dd26be0b48153237526b691b92ef094126ae04e8b469353438c0859106934f079400983cd13451ac627a86b105e5268e009893f00ed268604d8cc4933b14142818cb893371054643499988721ac4ab58016902f178c40b4997a96a05fa1fdc3fb10ad25fe4cb897f163d265e04d809d15bd25564aa824c932b138c995499381fa03d4275499183ca005a4c7c0dd0401261e39f898690df1b24437498d8866126c026931e9317252ca4649898a4610624c3c8c3091916ae61b85ab0de925fe04c8c9885131bac1444447a1c6111c8b1497b8b3217a24bcc2e722b11dae094876a8287050ca3c44eb89d6021c009492987860ef42cb835e912f1c5c0f08896921b022431c83f090330e1410c4371884e2fa2144c28909410d0e213842325950a26a0c93db1ca905561449492828715340b6815512f60d0c38b85450866128c1b881431ae2338a1b8c371024a1c5c2a28527086613f425183090e5a25e4194854502a601cc2c88737079e35c4a44956a868715340b6815512f60d0c3a2881912e9189631290cf121920663a291d1103224a44bccd4719c50d0e2a6816d02aa25ec3a2834312fd16462fe82d086871d8c19485270a8a0c2404491d10c7247c42c8821b0d8a39540f28343091a25e24c2c0fd01ea004a4c1c18b04de46f24bdc54d12f605b24bec45912bd25ee0aa897b0a8a0c242a68ce31ae21bac6a387b701f60aec3b082e70cca25f434a8218930333dc35d8cf092ff109c20f8da292f725ec499497d8c4218ac246868d283125ee3b1815506521c5c18481250a9a02248e885911caa1d8431889632b260bcc1c28047215e2e624bcd45d094925be24684a492db0c2409282f32ad60784339496385ce49e24afc27f057d252e31b8627002d13ae2758012926f15b4055462f8dda1b944a54031824a134c018845f879604fa1f7c1e104c2084a1a1d1d101b20c2409283ee82ab0c242a6816d0a8e117c3b1815501124744987859106860574170875d043718e48f891d504350d0e22f81550a9a05b43b18547061204940ac834307df01241f7838516950d0e2a6816d08be1d8c0aa815901120d0c4b1875c868715340b6845f0ec605540ac8547011216443cc930f23a20c24092803d008e0d0c31c91f10ebe0a448ea86bf0d8a07c434d95932ad6252c34a91490ba60f0c36b84a7082a2f6c5c28be50a0257da1f7d1d101121494184812500920e641c283cb12c2086c31b8627002e0dac00d83ef1cc20fca0aac54d02da25e4317854d02da117c3b1896d0106004c2a3815512be04940ac8049007a128424e84f508720d0c22489370d8a25ec4b786f092f709fc376881c8c5f15340b6862f12f3351c4bbc415083e3572317c34308be153449b895f089205b43b1896d0106004c01e815909a60db4092862e92e31bb42e9462f8d8a1afc38a83bf084e105420f8df50c5e176c34d914f103925b64b6872d068525b64af854d12e2134c0b6845f0ec625b44bb8342889b1aec226497782da05640928715089224dc4b182910d7e1b1440e803d00920efc2ed875e92eb109c20a841f1be925c62a6816d02aa117c3b1895f12da05644b8834292e70e1402484a092e304942a68715089224dc4b182910d7e1b14024803d103a12844b7c5c10782255a4b6c3430a9a05b42a3815502ba0b8422f876312be0c2449b91d52b0925ae1b585df0775258600c95da82ab15340b6845f0ec603e40aa89610686258e09289630e5925961898c8092c724dc1c28291114d2586041817a92bf153422f84a30eb9257621184151bbd1a2e271843b0d15256620a841f1bf11e66192879892534094072445f9252153422f875c91a3534c461486f86ae57fa2c8c0f902a605ec275c3852819117e8e880890a4a05b42a3863923e20dc4468845f0ebe13ac437895909a60fcc279859107e121bea6090cf19b602f46a3886f2439256646f80e488bf47440b6837101e603921b8d1f10e2a47442928547024a10cc22f84fd07960f240bd813f014a0dc441d49578846105420f8dd292ab241434e4953a4a64f6c90749478a8e02844a3822e92a3039400980830e59253e14282b4929300344a3c43b251d2516072872c928715b440c4941882a2d1a49fc083002524be280892e927b0a144534939879e15c42b486f0926f2434317875e926b078413282129267105420f8d9a925f140c6ff492b8092004a494cced081a33ba48bc54d116a05a243ac6ab00aa1d4c3aa8874922b1564a2682a0921f062c8f782170e52548247cc17d049922d602a88b50ea61aaa468c00701c922d6355816510eb21d44688e3c8d5701543558751116923c61a884cb077921f643082488d5721f46df44eba3e213ac2d181e1024e2384192921f114e3b8c355817d1186005a468c4171c311fc621b87f091773954481832c861b0c3438a891d154209fc0f384d51041229619381e1024a229c18587151d5253ac5a58635059223fa450c6350c4a005a43dc18b04fe21ec48e489d824e062c13f943d10f7156450181e307311efe2c387be9097158c9fb47bf8f7e4e0a40fc783237d205e1379062841721ec3c6405587b6370c1ed88f916be205c72280550415205e3a780148cb3132ca8742c58cb2207c16247f38e324a020cac3270e2e07849a4826101120c2409287f30436))) (q (ReplayFast.packedGroup 6 0x409427789c503b20e140d584770fe605fa277c6970bba288410c446b808a054c95695ed055a1a5c0ec445d82be02aa108c793108212840e6ce6503b217044bd417382861534345821102e60734263805b09d600343f889b4839b050c0b981cd0c621a2c108854d13c2017c00289b523a211ac22e83f088d7518c27841cd82e6084434581430a9a006c28e8433268a27840e684fd11a20f2c4da8031839a080c00d843323a24ae422e8031121a0fc402187590c6e25ba101c4f100bd07362a2857b28c505ce108868b02860cbc13682ff0a9a05cc6a381cd0406016c2f3934502d2279c2908147027e036c40c81e3134e1a3431587f322b2005c0df835b86d625c2101c7531a8e10cc197826d05fe4ae40b4852100be06a485782b5102e0aec173835b0c5e3bac3108471027608620e6c1731a8e0844345843302860cbc13682ff0a9a236c263805b268a05a44f38521281e051c09f80db1032078c4d394d50fe6084c31d8017037e07343a4836b0dda53d20b9c68b0a9a050c108897502e6131c4e841858b9a35da0b9c753065e09b417f934508d6016c2f3817309c213b4277854702d206144d6881703a6062c101813b1321080e0a387dd127e3baca49418580b6428c925924d28de051ca6582f306aa080c0c281d282e711ac3a6843302e626ec24f94490a42255a0b9c26d086611ac2f3876f268a0cbc17f817302d226d407981e30daa02bc4db476f83161dbc0e99237093502be05793d0936f179c219846d08de139c1d589e90ede126a0b9c05b05fe14840af90a324964934006946f0fba532cab580af02e511ae3a9843300be001401f8041008613c44da8817094213841ad846b08d2037c97f4991827e25de0f1807692af17341d58d7708d113c601f8043289108460a1854d042209b44db42118d16050c197826d05fe153410889570ea613c42f381d90352153450944f1824625dc27889e703520aec245805089e3006c3fa89ef0356494ca2484a109e21b944c882ae93df1fd485782bb03b207444ed82b525fe1a5c937820310e61394301495784da0bfc4ab826d024625dc4f789e693bb06ac2e949578036048c4ab875912ee4b8c4e782bb0352279a4e7c51f0dca1bb4450897b0e620abc0f280a492ef03f44f349578a8a35c44f381a913b50846345843302860cbc13682ff0a9a255c26382110ea61fd42f3834103b2484c00c9237030a512425089ad09c24bfc002846d26e228a20c2d237086606ec02581850936493c4ee84e10ad6492c366846c84230cbc13682ff02464b8c4e787150e92147c3378a2b02764dc4ae18977001a078c0c5821105e64c5c3984a2b8a3e131c219846d08d61ca451583c30bbe02946bb81e5271e180a515d23726c207624e7c4c708661d6438b8545139e07640e885e50316080c1798eeb1456512498f9361291211ba515c43303f2474c2379361093528a6260959894430b9c0f282b9143b1b9400b46b388721aca4eec54713b927b60dd849c93bb03cc1c289e892ef0d040e885df249d1a2e0a1854d13da1a2c4bb47a384da1d648f885230c721e8c1f691b909e613b450584a50dca1bb400b9373031a0d0248ac423082a3542416c18b122906b62a2832f04da0bfc1a081d9242606344168987035a06144e64793a46e2772345c26d05fe134c4f08123076a016c1f883af09d618c431c800d0f261d644da89930d151e4e1368a01065e048c1da805b07e213ac3c98639001a10ec4e58759136a15144c391d124961292500c3ad1401285615d82b90b8a4a44173828711420852505d25313b925de4f68143065e09b417f854d09a625d43a685e712ee282c50a89f100b6279c4bc86e50dda05fc10c8dd90d3925e615d82b9037e25e250ac36d075e284e4f381229417351c0b4826d05fe03f407a89e7070a47bc072954f134528061d7956e93e355cc1a0468b8a8a1bac25284b50d1527b60a1854d13da27c41368631065e0bfc4f08123042e086450081bf05ce264c15a4a0184da18c4474874d065e0bfc0919593042e08641f89463039a0b9c0f193df212e0e944da805b12da474434585c72496127a4f8c9f10a9a25dc4f381a901fa280402d8956940301441b6895693e3050c1368e51024627b419782ff13e2016c4bb8a0105ce0e1407a82b9056a1b9437681bf02fe085a500d15904321fcc8af899693e3050c136812313da0cbc17f89d113e2017c0d48817056a0aec31782e70c4208624f8d2b9024527b60a1854d12ea27844f649ef86da06a402849ed92ea0d0c0a1826d0a9a048c02d84eb001a26d48e880d913d710542138d1c93d3476c358849a93cf351c0b489e5927e04ec4f1c0f5122527860438089136926de0918089136d277e0c6899093bb25ec2e181d88d671b94359497b83b225ec0e849db83b207442cc914693af0e1423b49d5882a107c6854037806e11b24e9c4a108724baa4e8c41f0846353a4e7c545105a48dc93849cd933212924dec099137926864e68099134127365a8809d15dd272e00690250749111e223917293931c644a588e8938f109c70549c5808e00f40ec48ff8f8a07840ec8247034e23fc4618e31002d15ce961811b0ae5270e2af9040938340140898ff0937f054c0b4488983c22224a068e31002526f604d8cc2937705a4197842e937304a493249b78246021c4dac169065e) (q (ReplayFast.packedGroup 6 0x22864ba8933083e228428284151151238e0af8b4291b714bc4328b0b16762bdc06f885091af1b5c468c0fb09692286450897491930be443248a19266107c464841511412326443841f1266232420a8b3891931304189852f0062516c32b8c452972057c53f48a98ea637da450c74d1bf1227603f9504912314b42978b5090f721ec1e746138c1e184c56c488993da126a442c75312e921ee30082f290e70e144d1484d861221ea420c30311390a4e1498960905b0c0c4b144a98952238a1edc71d07b51fbe17387ee90470c5c411481f837e221240cc03110e9205e1d594228cef078433b480ba4be2442098c31f02611b4e2d086d28feb14e4464472785ca1c9a2fbc583109904be2fb812e830f09a40c347dd85ee22423dbc37f11ad140e28185011bf51e8e18183a88f27035c678476f8ede328412e8c008edf096c12b8c388d63192c6d7468b9b460974617463bab163292317c3cd2b39189e61e94951b4d17ce1cc872c808f0784023457b898e4c7a1d4d1c90751020e2e1849a8083062c90981d30082208404189b089c33de48d143f589e201721d4d451103d0a26325880a836f1b947634189a15a02e4802414385121282065d2010b8e4cb2040c3170fe5011e0d7877b081e0bca018c143008e098c0f0854d0062032c1d4846512ce4d24040831903c20bfc9a289e102d222a417940818196050c023854d00620ea4232826303c24d2417f821512ce0c649a289e102d2020405181530a8e08bc35889b91c6206dc0c482471efe425a0c4c0cb0286011c13181e10a9a00c41d4934906320bfc10a8465268a278404081690146054c2a386b112ce08bc4dc8e31036e06240be87c5082a2e7a0dbc1e10eb247c429181b70b461b4446886f5002e254c02f94cd241a069c0ec41cd84c624ec0d783f4832b06c40e640cb8286011c131808113a900c60a180470a9a151427080311ae21bac333831904c6078417f934509de1fcc0b4894b269100c627081430e9a1c5c023831904c6078417f854d268a020444b86b10af605a40ca852523a202243138211019626e4a4480e504260f2c2b28c37027e514c01881a513b515ee0a182ff0a9a4d1402381e10632098c04086b109c21d342a295870af6054c2f985652a021f144c345f38a8a1cfc252849f12a60ebc1d688ff020d15ee18c826305fe4a7c4f0815d01f22222277cd4701f6091c15d44e182861d344ba43a98c6215ea1c6c1af1275084638b838c808f0ea4055814302be08440238415083e041c50b8bcd0ea62f8caf485ab17b511ae1b585c109411176270932e87530ea40238415083e2f343188b8502861d345f283130ea61ed4197833305fe15344f084c102460864761805d05ce2e7c36b8041056d0ea60238106868318e48f891b1042d0bc62a28d70851710e41f24211808e02ba102c073294d07962b185f282e7086434e81e52c4d02be20a8423177d011e0b980ab0a9a4d140b98047007a050c197826d05fe054c10280af204a02a41c289d700d61fcc0bf86ed12f108160b98153028615349a28047007a0cbc13682ff015e4094054838513ae084403582130fe61d640df88a1039b1bb415d40af82e6054c2a3854d268a011c01e8143065e09b417f93c7204a02a41c289d700d6084c8f786b1040a0a2c24f8a010949011e0b980ab0a9a050c0b98047015e4d1413682ff02be054c0e684c70bce26bc4e2834103b240941c28019055e26b20e6c17302a6050c2a3854d008e02bc3fa9345086609b417f81cd0a3a18c4468902513ae0124a66862f122907360b981530286057c2a68047015e1fd49a2832f04da0bfc27789d0815f07340559345086609b417f854702be054c05784c7186e26bc24e86a70b9a4094024894b13ad02be057846b141653320e6c0ab268a10cc197826d05fe151c0af8153039a131c24e89af009240944eb838525ca084c8f78019040a0384178828b08de0ea422e41cd82a6151c9a2832f04da0bfc00d80af08ba11ac50a81cc88d7006c37589cf0eb111760a9815f065e09b417f834103b206340d592e514421fcc10c82af1142073639b8758815f1e4c0e694cc808f05cc0a1854d0c7609b417f9345015e18c4474845d08d61a2c0af80470bce271490989d701d2244a345c93702d1011e17f826d015e18c4474934508ba11ac3fa902513ae011c4e28a0313b60aec461887288bb02bc136845d09a6179c84b908303b11176420826d015e18c43a682ff0156151c81289d700922714250849d0bba0a2621c86f0835b03a406340af815606b4057826d05fe03ec81282110eb219bc31c88c313ae011c4e28a0305761794439421181f6151c6b886eb0f6e0aec1738047123611da0d6c0af09a606b422e8168835b03ec14487a2815f02ac136821110824d1419782ff0a8e057c81280e3015e28040d6875923e220b498b94c11aee229c2528385133217944e241ad8a8e0cbc13682ff2a5206b40e885df0bca062c4c389cc815f1a2c3ac91f1105a336c4b980ae8d17151ca9481d903a2177c2f2818b1332261c24f421189a6084231dc63b02e6050c197826d05fe15349a289750fea179c4e2834103b20064345846b035628843f982f302fe0a1423b468b828618ec4ba85e704da076491b89f08c77006c0b981430a9a4d1446d89d101561fd417f826d08d60cbc0af84efa5ca) (ReplayFast.packedGroup 6 0x2754016841f29da57e43ff91c90f0612c42958d6514ba52e47458b2529d24764611807901aa181435a9297173904d62a68807002a00b420f8135096235945858505248e026c6ae413581de2c2a016c293005a04d420f88070a9a06440e6877f0c7e133c355877f0e8a140c3ff87e30ffa149c258852b060a1c5c48e827f0a9204946ce955d0e0e10b43458bad14060c3413a8f5b1ebe1ddc1e384fd0dc601b404746e38e5a17cc06a80d900e2445c21f95990d6a319ca50463f826a00b40e6877f25e6201c0c882930d5657e43ff91c9083e36944ac8c2f10822eb2281d5f9084e140a151c125112e0a144d141cd91c60646016815f026900b610682930e920a4c0168135060a0494a1e82a3083e27340c88b431682519cafc87ff0fc647241c88acd039a2cec4d38ab6839b1fbc136818b11190646151841f052604d401689cd039a06443fe91c71d960c44160852b024a0c14a1e863f11461fbc2138e0b10ca37ea31fccb9196e2284601419190ce112c35a8190839b57e428289c683231ff43ff91c723923b2c1608311133a1c8c65c402d841a221409a8293083e201c31f802d28be201c20f8293026a18fc0c8802d15ee57e43fe91c7083e36846cd41919b3e00b602a802d0a0a0642016d5f90ffe47243fe91c70a561c5c57b88d512c23fcc1608095005a32e44518bd6805b1c9401681cd18ed18fe20f8ced05471d341494191882a37da09ac293083e201c09a943903221d2453486e3119a1ffc3c185070e8a1d2438b8307123a09fc3838c2f05ee3c5c09b8d9d01aa2a9436385fb054618fa383c749024e0c8c4be8bac8dc71d243554191826a107c4428cec826b51e4a76829306461c5c20f880700aa57e43ff87e3239250e409386e305fa09fc48e88db026a2a241c88a25137226ecab581e30d6a03548f48a810d920cb40da84b4826b19d417e827f0fc61e0c7a1870705fa06444dc89bb0d6a03548f481351bfa01e436483331365236e13f88db0e9a2a1a46dc2fd1e861d3470546e3852650e4a768807083e0154afc87ff23921e0c1918a4d1a2a3a2ca7480790c0a1d3401682ff172609b44bd821924b21b8c37489de85270a4c4ba48718a3e1b1c39e4293883e236c14988710a0a383c4978d67136a345a46dc29310e2236c0af955d0526236c0af841f1a7e0a4c46d877f13d1238e20f8cec91b70a4c46d8807083e22d43a9827b1639236e20f88710a0a36944388505083e0a4c26b88e3100e107c70184b101de0c5436e8ece90e3107c46d8da70ea621c246dc29310e214bc389841f100e249445a84b12bf21ff48e087e911b6057c69f89b50dba51543fb8d9d059a10b4827929b0806366a492c41f100e24944f4c41f02be33b2492c8b511b725c43a98b1c90e3107c4388da71c1e107c68b829302be201c20f8e052bf21ffc8e4852b168a359c46a827f0582219439195391bfd21c61498925083e201c45a84b12bf225c43fe87ff2382472446d815f1b4a34fc4ac95dd185e21c464b48db963a2d0ca2a86dd0582236c19f4925900e107c45a897119da057c57b4293883e0a4c28394ed0ea629a23d9c9e90f011c1ea568c4a8527107ca1c89ed13de0a4c38a95f90ffa1ffc8e087830ea6369c5348d3f2bba09fc64b87b3295a30ba149c9ef2bf21ff43ff91c10f0647241498da714d23694aee8e8b29d2325c03c86050e0e4acc6174293abf21ff48e084b1024e0c6c17e892515162a2436e95dd067e297451d86b50d7609fc4288a81053a135406e829313e3079c0094925abf21ffc8e487830ffa470425889251c1e2c948ec80d50d6a21446b34925a3921e0ca2a95dd058204dc09c80d500f227c465c844b124927c610491d90c0a1ad44288c850e0e4acc61149ef93de1d4c67649efabf21ff43ff91c10f0647245268d171a2a577417d8ced0272345463b807929d2181423292b3182527b620f88071c0a367c403841f150614bc260854f1abe343c3ff827f05fa3d0c3a98e0293d31fa4a3e49e79b42330a4f0c399028d27461968798939f2a6c1cc49cd900e01524bec30b04fe55ac4be45cb9db219b42e5890093770bfc0c890d093730bfc0c893cc936f548448e49b584fe1142451c31d114526c6ae981d092fb09fc19189b08323062c38b8303123a078c191827f024e55ac0c881b5065a50644be8e5493633ebc0b586e9035649f2433c3230e2e0c0c13f812505e6078cab58867104212d4025927c935f079c48649a784fe062c14d8cc71f5d268e1178676933f0b9c16c829e8ecb1fb448e427d84fa1d921f7c18b07dd26660d1825293231b5c098490f84da243a4c3c27f067e1ad47d78a0c92f7086417381e3065a0ae24bcc80710e925ceaee8adc92e30c5446a496f8966258e36e95f692c30c4446a4807900e24ca4acc2f9280a33b43bf8d9c900f201c4ba48a1913648941c84807900e1d344ac480792c2057c3a988a1083e00c433a821f082a201a4b0c74d12b200c4297841f082a311444f8a7e91b71ad446d48079bee2ce44cf8c450a0a201c44d4957a75e190a277c6eb09de0bc24a9c42b0eed246e0938d4701f62456411823f1051244e13486610d3d186656b861916d1228e13388a29223068c75e824d03d24fb43768668921b0c7c96b40478032011a47fc48d073522a63b580128f13047c3c494ac9143107c45084151961)))) (q (q (ReplayFast.packedGroup 6 0x27ba222c42719bd0c6e2138cdc826f04dc3a6858a826f03642c5813701b2283209bc293024e15343a985cb002a14ac18d8ce1096232440af8a450a0e2334a5c84af0ffe302c16087830c6209c409b88e901aa27b4411431b8a0a15343a985cb002a057cafc87ff063618c413895b30962291c36e898714690c6e28295f90ffe47243c184b10a560c6c59291d901aa1ad442894b917fd0c6e25882fd0636049c50f8a47088a0be41048a350c0a09fc08e9435084628e22e5c7530636049c2a3803102be172c6708a45117a302a222ca1f148e28fc17c84448b9700c417e86550b9616ac00d87ab29f2208c4cd45cb882a172a32aca15143e291c17c84c110ca082451a8a3f0c0a09fc28e8433023a13f4a1a801a8b9728f45148a251975162e06c84151931149e2b58b6681b303644f5858b0a4e233a2c5c0d90b9611c440c858b0caa109c69c46558626109c32a8a528b1711c440c80310a9a0a4c2c58cf914ae1d4c4668d3b0ffe57a44588d268b170c4c3508415062612c43a986550b151a8652586558a0e12ba2e5c0d90a4e172c328c4151a41172e29784150b95193652a94b91839172e527889f1829149e06c847182be11c225bc423082a33f2238c41519dd10fe19c912128310ea62f09524865313cc23841d18f6651820bbc18f29dd03660bb80d90e921d34199843f02be0bf42a483290e2e049c01681d104fe24c44a989bb13721374ab581e3283206d437486c913164b1c9a0954283a300c42a48329024e54a41d4818b136207440e98e55155e551c81292ed070a2d2c4a543a990321ed4afc87ff141e0ea45d344718a3a22bc238443f805a10fc3a6874902be086c25b85490e2e049c3d583c9091a1b2461b8342887f1d240af874d087d13762e585ff104510fe21f84b790ea14ac2588091812252e4416443f8652272c21f821b884e086a21fc5490e2e049c3d58737079603e4009421b882a20b4078ce132bd2389a06cc1770a9a05bc25b80d904361d8206cc54d02de105425b854d04ea1dbc3b08527060a15241948717024e130401684dd1a8209fc4a989b5023a133c27e843f01b203c44d444dd89ba350225bc7450a9a05bc32684150a5636c425b86548c9b15343a2801509ba10546a044b7896214ac6d8802d0a0a4744987854f01aa12dc6d4461b8cae1ac225fc6dd1a8911fe3fa847e895f12bc42644458a5e21920bbc177088a12fc30d87531059186e0af84bf8c3612fa30ec64d1b65186e222854d005a282c260861b0d560c4c20a8da90dba1404761461b8a9a00b4505803109821054189852f186236a40ef82570a02215cafb87fd0dae35043d8832104fe351c07d80952b760afa222c4450c3618743288031082a36c429786559862350417c877f10ca36a2328c0550982258c28285011a961dfc6dd461d882a29aa30dc445097f10546d94445888a057c30d84bf00a9162e36e858b2bed186e20a84c115261414afb88d714bd12fe20a8313097e57e42c5c505152512fe6e387fc888b105422244b7a77e1132222c15f1529047627c811c82ef105414985070c3a28a429781770ea61304a5c95f718621b7440c417794520f442a686550962206400a84b703be0bdc189852f0e2619d428394bb00f6095c3c487810f0e1f740bb91c10f5e1ce442f81fb0b661a94328858b088a205430d86fd2aa512de62a84b7097e28ac6264655862619d4283945b2bee194432a8a3b103214bc283854f0ffe47243c1812d2972277c17d87230d421efa51dc50712c51efe29785070a9e1ffc8e4945b0e26047c17d82090e460b4c3df4a299b661d4c7158a31096228a2518c7531c56153400a84231bbe16acaf48e1694530bf429588cd29721ffc62b82710751187630e84c1062614bc283945b0a9e28a429794b8945716ac61f4a298c961ff462991c12bba206230ec4271c51161e2c3861c883f107c68a4a258a5e0fea505c307141528869a580dd01a24eaa50ac52f0a5a2a52509c0f1269506760ce88ec9317262c00b4a0d882a31e2505c6c700ae1d7a4f7c427082a33024f6c2e706063d0c2ac818b171527a6282850714a9213636e8ec2905b109c20a8a90843700b41838715024e18e48f8808923a24c3c42d875f0d7e1b14a5580d9105a0a644268549103a086ca94954716ca0e124efcc5529762a4a4eacaab297631ba4e6c6312b5d271e30295589367268c9a8423b847638ca4d1c393073e0e84806499d809a04024bec97d0232046c7f6497da1d20454811400fa546003c86981111fd125ee2e38016869b005c1a6923e92eb035c28695de88cf0b5c233492f91f655ec16449258a4604c4492892f2b1902961e480a4925f0c9c362892e92b315243118633124a110c16487292141254e9cc8796927b0fcc1e58012926718cc20c492f8d7e24bc164927d11ca06c40b5492f8e7e23940da49258c4618cc0da48e38c66262246dd389057d228e173828302e10de6173837882eb05d40bb87bc911b096c36f48858a6a1b74a3e922328091136216844c90a7457c7c448418a7a048438989531ead1c1e1818852841f0bec10746e389563582345c1b50e8518fe0d5816a8c6b0c2c31a85950e61140e185863512590fbe0f0831f12790c36929824c839b0f142e183bc832303ac45c413586060fba016c933110a00b420f8d3f026a057c2a68807002a) (q (ReplayFast.packedGroup 6 0x240c1d2419d924e3fd208ec09f0b16005406c802d09620bf423a854d023a0c44077896109ae14142838ecf0dae067418b827f068212d448094650536012c00c8101001a04a43e581a90d8e06d43ac81bd04f62aaa0ded30f037906d63a6831709ba1d0c27681b5154e104c54941b5a81e437ca1a8342835309fc17e81a90e921d4c14841a989fe2a648e884a6833b04744b0850508ea040c0ce87530e9a13a20cec9610a0a00b423a854d03524d2c0da8749033a22641b8419d86223b2c3ca884912c2141c0ce8a64836b109c6c241a992c214042828d730e9209ec6ba411d805a153408e84a9036a09fc01681a90ea6047417e84750e9a06f41bc95f9088a1ffc7a1896f141106f63a6827f05fa0494a0780df037a4bd404290d10032208c3b390df03da15a49d084b51202241c34e41b583521d4c3a68b170a0a06d4afc41a9823a00b42a684a9051207ec08e802d08ea15340d48758837b09fc17e8125281e037c97a887f010a434400c81bd104624040f68569274106a613f851d05fa1c5455286c70d861cf4302862310a20a7406e886b035220a4865800503da208c1998028835306a40d58013081e0f2c2a583dc851307ec2a68b150eb2047423a8103269600b42a6889906e212c458c82890a0e27e21b8d40f066a037ca0782fd154a1b1c36183330c460fa4150819304e611bc2688a010d4107ee08e83710a0a57e41c8827f05fa1ffc7a18749239219540fd827f0a0a4bd435a95f10f650e461c88655805a4c3ca1c43918a0a57e43ff91c9158e0e4458a44a9a61e05a21b8c7490e6d047601684b1023a1d4c0c095f90ffa1ffc8e087e306e2111429595dd0fea2d6c432844d05f203548e88ada888b25bc5b643718e9a047608e86fd09521ff48e095dd0ca906d63fe91c112e62c6208ec02d09620bf4295811d0e3a1414afc87ff0fc647240da844504fe3d0c358837113fe269c4f9437184fe0c7417e8475024a474404488672ad6035443586b526721a9c8f4898b04da0dc2358c27f0e3a2b444fa844d024a149406a84a7287911160168445161e489c4fc44458a561414afc87ff239206d456387e323a203545878505096211320dac39105f21eb208ec2fd088a1d240c08b592bf21ffc3f1811d134e2b0208ec1812bf21ffc3f1878316b210b413f831d005a0bf423a8ad91e2e281c0928525287a047456084a701aa445c37186b5068a0a740c7886b036a17ec9d844a7828e4ad42b8865a888b1d2458b4341862211d44b080ef09ae3b3c36b91952b6e49f218dc75300a9027e06c809f122d0686554833d1521027e04f834081e303c4548409f8b16005406c809f01b200543a681a1100e1d4c01885312a3e1e3c3c1831b0a0a108c253833d1bde11144ea44a793be3774222c0df0de90c6e298951f0f1e472440387530062153498484150846129c35884330dea4eac6ee87e1187d068600a87530e9a1114443409f8636027c0d0431b8a9a05a4251809f0523221c280831b0826578470b41518dea0a4461b409f900e15340b487dd0e92027c2828311084e206c441409f80620c44298809902a2471c3fe88571c6e385404f8c5a8cab2dac2098b5083f707ec50243418b16005406c83410ca91fd6af98a088683005406c88070ea61d341a080310f660be428288910982153c3fe87ff23824724af888650d6a250461b87f508462cb23fad41508222cda3d9c415159d1ac606f81688cab50e432a81a100621ac45638655100e1ecc3eec0df0dea0d0a3dfc39115811ece39b87b3084e2d323d9c2f90a5a104c3d6c86516ad1cde5b48413169d195625186fd0a02195237ec42716ad195626087491122153c3fe91c10caa2d341448b508cab50542098b6a8b9748dc44444458a0a140409b833d1c750de62828507140d0d0620a8b4e8637384c19e8e3883f727d41c88a06830314142808b58826f14142808e14802b283406c858b0a9a05a400a81370302226c3fe91c703f620643a6827b13423fca0fdc18111361ffc8e487fd0a62266c18b827f18a21d342828c0d05f257c443286b525ea33320c0c7530f59005601694390682005440c930f23a2130429585cb01aa153c3fe87ff23821fa43f191c9030257ec0fd85cb01de2354160831b0d6a1bfc4338ec119990c6e8f48723199507ee648844d19110606576844d15c9005632a8015088a0de418b827f18a21ff444d831a802b1c5c32a812505fa153426086fd281e037c03c8737002a0de4411885121a2077435a818103f614143d6c415198507ee298854f11aa1ffc16087ad23921c8c66e8c0b04ba07ea39bc6550d620de237ec4c10caa14c42a685cb0a9e0de43fe91c70d62005476582c10e6e219437e8cc88e6f15344f380148dfb14c4450886518091ac6092871709ba0bc22e5c5050a02332a1bccc9117fe228464743418a9a05a41bc91d10112172c199834086f3049438a82fd0a9a0de43638aa50d86128ca0780df0c460cbc86f83e9010a0a843d28b4b08de064c00b84d106de1a862ef805b077d0de632a853106f2215c2138cc886f319543a481250e2a1ff43508501199a32241bc88228d43195426087490ffa1a8418a84448d4b1bb40d589008d43225435286a1191d1a9618b827f18a22682350cc93015a321a32ac42715d5172e044890e8b1703641064137882a2b8a06cc13701b2) (ReplayFast.packedGroup 6 0xc94182887f0fde55a4117879910c2094a057c057015e1dfc13f811d0a9a05bc07c8f3702a6086a07cc057015e284c13f8091023a23840188475064a049c17e84d501f208bc0de40f9823a03e400d89f1104506f613f8c5900260f2ca63868d2bad05de505875c81f30d4402e94be815f015c048811d006211d42a680af02ee05bca0780f9045e4da49a54177864a1d3437994e5052205ae17e891302ae05e40828249049e197c1c186c9031e169a082c2e702ee1752057c057012200c423a811d064a1534057815f281e03e437b808501461fbc3d240af8a9a05bc02b8091023a23840188475064a0bf43a69569045e1bcca72811d020a02ba0abc2fd0d224eec12682e703d21714a9e8016820b14741a8810526ea40e41df86970bc2176c4594105849a092434681e7011654ea02bc091023a0c942a680570142028c082826b04661bdc3d2816e820b047402b832501460284082854d02be024409383050fa224640e5822f02a60e64069843d11c231643e88399060a208495a872902d6177434e410580ae054c08e803108ea049c2a6816f020a09fc48a92fb12b60af2082c11d0a9a05bc04887530062238429581c880af06f4018811d012215340eb86990d2a09a41358903060a11d44708325020a39540ae875d28c6117402b88e5226a05ac09d88c10ab2513c3e841058d2a1a6c134826b11c20c940ab832d020a1d141cd823b297a094c91782e72a3104163ae86f300ae2394362816b032656940828a972b79075e08e803108ea153404880f992060c14470832502be03e472a875d00ae1b1435f817d049e093417385d5122606cc1cc8c5881f3057c37b89030a4a0c14192812702ae0cb407c89190396093402583990026051c06884fd1072255414d41cb8cc6198434689890eb906f62a68091023a06f4135816e837b024408e88e1006211d42a6816f05fa1d340de81d704fe32fc0e592fa83af14ac2a6816f0ea607262608a990392153a0e5c2bd03621bbc9d085632a3106f6018852b098202442a6816f0ea62a642a7811d11c206f410d81c9882a0a220dec03108ea15340b782fd023a0c940de827f15d1070609881a3241209320cac5df0bca005a048c02d0a9a066c0188475023a0c9409380910ec20c1c0ca81c10142028c11987ca838315340e0875f0ec205bc4928e55250e0c1c2a6819b03921b1c55286c3125e114441082e72a35072672a89250a920c942a684cf0392218413341c99caa07ec49285490a460c1c1928127123208dc179823528320724ac6829f053a234c2f681cb29160f9417441c98a4649ec0b59547039217b414c81d683930c1c396829b07c20724174c3c1068507063b0875f033607042918307064a395411d82e90d8e2a943618899125e094c173873c85d3395411d8549064a049c9e982678a460b9c14182e904a60f2433389330591065608e854d01221d843af8195124a1524183819b006211d4192812704ce395405080a302de0e6445288210fa21f2c36393270682090c26784c12a8e223c1b8d5c506e219ec33f919e86e3469c34291a084cf054c0188475023a153404887610ebe06544928307064a049c07c891904ce0a7ca96803108ea04742a680910ec21d7c0ca8925064a03e418381271232099c14f85ed099e13040b7813b2b31099e36286bf02d60b2434f41958a9a02443b0811d032a070605180a102de216c2f987d11181065608e8091006211d42a6875f1caa1d842918307064a06543638aa50d86226439e895910c20c020cac54d0ebe1d8426784c11caa0c940b7885b1176200c07c88c12b31024608e81c104ce0654048430185ce0a0c164824a84cf054c0e0c11d0602070408e826702be112c17e803108ea0c94093854d04364a1c07c8091011624640bb83710e9218f493f84f306f2506412688250b9e49a414f4379a1ba56c4164437182ee0c9409387590de61c5436382f3053e4b8406e85ed0baa041418d81a713b6540a10dc2670fda3af2048c11d02be112c048874904350d061928127123205ac14f431b834e177c0ec41c183820bf408e83250a9a112c18d8e550eb20ccc4388aa50d86228a18dc11d0896070417e81270a9a0c6c13f88710eb250f4485833329e2506218dc333006211d408e844b05fa0704ab4810502be1d04ae88122838304740e0830182be395422580908383047422582fd038209fc0af8ae88383047401884750666112c17e832502be06f657480f985ce21f2018c1bd03820c6c018811d01f20a460a98195a69608ba07cc807006206f408e82fd0a8e0c9409380f900360d043d54031823a06f4018815f0382201c3a68301032a0a42180c1bd0382201c018815f0e9a351c148c41509821d4c54c82890a9e14bc5188a14832b1d4c17e827f11a203ec48d81950dca4adc27384f902f24e541f941c192f221d40de811d05220c0405080a3038205441a14301852204742a683010eb214742198325024e08441a0c3cb07490c060de82910383057c10d415186821bd207cc433064a10bc07980f90a8e049c2638151186e21bc48c86c1002e0c040e04291837a2064148434181ba004a148c74902be024626081b50a5e02420a1c14309390a263ff87831ad2297c78b8c2483f7013421f41ed83ce50320dec11d0a9a1aac40381a902dd06d621384151c5106a61928763045e))) (q (ReplayFast.packedGroup 6 0x2e3c2f1936a88270e7406c802d080a15342b6816e88170c2449f91f4880b002c1ce842719e90d5e1ab8aec88070cd4a9d43ef841a0e763a68391801627aa1c1ce490346102a1bcd22511350d5e04e8099169d0d360bc83f2868351a4617433f93562b92194c1df0f11040601f8100864f0994907431b8b2213f2180c2d72bb10ba636e8d4c859b186c30e42a392ca353214cd2af1c690a5e28e893c85230c7ca4e428986120a8a13ec50b089908a6132822884e714349ab42678a6a526a11dc12907dd08de00a8c7c828f0c248e881470a42457c1094173a3ea05ca11ac127128d08b6094894884530b74393421d843a4c2c0fb9052843b453425e916e8437166c3664211882e366a0fed405160507a618a83111949075e28e846d086e1e620e5d2a907e21ca427241c18c9622320dec415149d06de36e8b18836717543014181837a07f20b5c257045104de13f8f36820b15141cd866326f21a742f08104826322744fe8acc81db011432e4091825626ba018c2970439002e018854d02da002c225811c8017002c01640858a9a1eea02fc31f035e257a005c1d70982072c02f85050016047404285310a9e1ffc8e4809104fe03b443f92f51e6e1ad407587230582521a076c26b0a0a14c42a787fd18121d343ff91c9238e03b445a88d5058250146d08e1681db09ac28285310a9e1ff4604874d0ffe4724076841518ad03b63a682f9036e50145f5409180be141404285310a9e1ffc8e487fd238e072c292800b023a09ac018854d012203b4a0780df026222d408188d51fe64d2c1608095066a1c9439186050d6a0ca4a1a84d108da11bc21a835702fa06ca098c74d0dea2572076c5310e9a35d44648c2a812309ac18c8091082a3092048c5050a62153c3fe91c11e961b643ff91c90e220be4af882090d72182c048408583960494005811d04d60c6417e813704fe2464076940f01be4bd443f808518921b0479b834d02d6261494240ed80161d3402f803101da017c282852f0a9e1ffc8e487fd238204dc13f81cb024a002c08e826b05fa04c4af881810d6a22d40e488d30fee079c0098647153504c6018811d15a21aec19f86d702622ab20c0c7ff239204dc005811d0396017c01882f9036e501455d4137806214a2076cadb05f22d6c4488864812347048e38121062a2f7c55e94911e96077407685b305a609f43de405f8982002c02f81cb03020474135827f063204dca07887f25ea02140988f370d821b5c0758985012222d404a924709ae4a7209bc00b00be072c3a68753026e22d40e0850104f638ea0e0c0ef12e2491c04d8e2a826f002c02f81cb030214c43a9811d0382153c20a8136838309ac3a687530ffa302463781b717f906063a984151add017e005874d00161d4c01881cb024a0474135831905fa2db458b827f123207a40c080df25ea21fc62486c11e6e0d34942805e830300c45af86dd0a5e1c4c260818116b20704257842d0ffa0b3482791c10fd21fdc94d8403169d07a6018800b0ea604740e58b1704fe07a4a07887f010a261479b41e98062002c3a9811d03962c5c56c8ac1036f09ac13f81250ea60c6417e86a5034604c479b81b7256e03d44c2934102f2240c04b81e883af1534018816c8383215cafc8b528017002c016419b85ee08b4af14193886e263a083c40509160f12082c3270e7e1b8408240f98abe1584471400b80161534018816901be503c08e816d06320bf49a2819b066603e43ac810710ea12c408e800b0a9a00c40b6934502d2503c06f819b05fa0c6419980f90eb2041c042819303ae07041a141d780264a549a585b1020507060d2805b03b20c6c2f283010bde1b0497a4193823a002c2a6803102da4d140b4940f01be066c17e8319066603e43ac810710ea086c0e041078a3a10cc2a282111f360f2436486c1091a0b242b240f9a81e021406f8aa50d8e1b0c25184510c460fa4150846f10420a0c451819309a206544e2400b806215349b280f9023a15349a2803102da0bf43a4810703ae0c9c13f85b1287a068c09890af03ce002c95b421b84fe50f462c81e71216273a0e0c52b0f6a153c3fe87ff238e47240e080ef0a6223ac5cf41c1957e1efc55640f9806215340b683330a9a066c0eb80f9006204749a2810703824a0c0f441d78a9a00c40eb816881f30ccc08e80f90a9a066c0e5812500624a0c0eb81e986320bf4a3b89f11219075e213888e839700c4a1c40f9823a041c488811d0a9a00c4083816912061d6418c82fd01f2248c41088d3073a06941268b632146010c02d84d311f6128207cc54d0eb2047436286bf01f24eec12681a70ba903e62a687590d7e1b14018811d02d2066c18c92f90396075c07c41cb848206943d240f9849203e417385d503a6172414c84a12926134c0e5801283af03ac0188647051a105421391451c51072e0d2805b01f207620d9d3bb049a06cc2ea41c984fe24340dec0190539061e0f089830c42061a0c4c38b232d05deacd818882af138ca2e41058baa540207cc24d049216fc2ea40afaa7a5462048c913060a0414124824f0cbe0e0c364827280bf0bf44898157020a092412781a50d1a05f40c7930329ba017a018c0310059015e0df829c8063024408e854d00ae02bc13580310efe05ba018c54d00ae024408e80af04d605dc2a4869504d22384018847502de) (q (ReplayFast.packedGroup 6 0x129a2a6c0492241152e9b4819c891b12341b4407580ea0bca2a2c46f02be10ba246c2af0ea61232274c32105760adc0a9856e865b0cb44a78012855f000c0c84169855e0a141178168855f26fc79b408189de1d341998717024e26fc19884e928320abc87e8080855f08fc15744e9848e437415d42cd84ca49020c4c2cd031213a480a45318ac658aa297d0d7225114b629393a08a5745ec33e918481030c641258081277114a61fd85ee8a47171c29181d3032e26149c345238d221d62290d1770cf245e2254c6870b59105620a87570e9e393220ac4150e9a12a214ec68d0c8107260d181af04fe0a7447381c88a0f0c7c46d45059352046408990d28683416c81d810d208501f603e834100f629a2280c7931495115e262885923a6512203fc0d708ad01f603e807f088513fe31986ac89db17ac0e685f089cf18dc27344e9859a0e2480f44e786a64c32166c189073e0e1c80b418987460e840c44015859a00546e744e395662dfc5d7833d177512be191868a872b146431a4337866e0e5445f4337866e0e5c1bf9016866f40341c5918a859b00541668ca485db0bb419b44239ac6108c6d181631682139c7058191095e383442a84e289cf108c3aa8da289c7059454344e1a80a1aec41b87e504e5137618189a689af10cc21d80e4897f0cb46e5801285d312fc1748dc489a736cca2a8daa8903125449c84fc87f30fe424044438886134c4fa81631445134e2218a2309a61d3c51944d389a628bc0568a2689a705240b387570885134622680ad07dd133681f811920d913061fd84fc833b067408d81191fcd103e3098acd0c222d0a16dc61916810086010840f05da0b6c014860529f912f6175801905350da60018368896f183c2d644b18d0e1a0434491ae86bb0edc1ae44518e2a0c1c48e83210a86049c3a3851904fe15c42b485fb0c021bbcac68aa524f60ae20c8c191160211440b18cf4832333d422881910e9e34e2005c00b0af112be00592308953002c72344a780163392251c00b1aa912360058d808917002c5aa4471801636da237c00b15fd11b60058d9288cb002c60c445d8016344222bc00b1a4511460058d30889f002c699444d801634d2222c00b1729110e0058a2c886b002c53c442f80162942214c00b0851109e0058a408847002c70344158016392a209c00b1bd106462098a53082a064400587551a61105668e8d2b0dba2e5c22b8c7f19ae339a209c00b1a62059467a4191801634dc698814f2bd234920a7c3150a7a21b4421878f1e96053c36b819085af132c2374287a8960db41dd415b82b64b440b740d99c9203641308287082619dc20a80a1065a0b5c79b441581b23924130828708260c2417f81668513171c06389e305921bba143c26101b20c7cafa81e11c920a240be87f305fe3b8c1fd84cd050e25b433b85910eba059c1178543087a154c27e42898c56419206cc2610cee01ac20a812506120a2420f892d01b10a2620a8423063e0c240f081250fe60984724867705920a2494a818d125a164c7a94423882a1d6c0b28758883f1814315802901b1105697286768827078482a91f4829b113c0a6440582fa175412743fb8e321c6c00b43ef8016346a1edcafb0d762c0a1cec8c5158d0e461c884e11ef21c148d943918d6a1bfc7bc870b23490de64d989a307460e5c8c84369801633ca186c2a506190d0e0058bb485270c241c2893f042508362068d8a84131c24385916c83fb2c742068b1e8007002c00141bd84ae30ba042c6110c1e30ba016c4ab04f9005630d80848017002c1a1852f037a227c0fe820907b606f41a1852f07f600b41498015182e16ac1064209837a0d0c29781fd07f600b414982fb002a12c446694b904121ffc60b86050f063a2c03c953b041b108c60841fd868614bc00a820d13d607f43a984c10c9906f60fe81bc802b08341c88369073a07f410689eb002a1d4c4f48819083e25c43188b0306f233a21cec391041a27ac3a9802d06d234ea1c8c1fd041a27ac00a875313d220640168a57052625c431889f714920de64b3837886d320642588368871b03fc0a14369802a206413182ff06d23b520d8c1e105fe02040d8894b12ce05a41bcc127063e078417f846505e6021c142822f071a004a106d47903fb07f4005847083fb002c0fe841515f107f60fe8015005a0a4c1c8856d00160e74106850512e2105445a8c1505f212dc263837911150e760058343805a19420fec015005a0a4c1c8856d00160d0c5798b0515f62b143a9852f10ae2c0c3ff82f9239207f21a1c015005a0a4c1c8856d001614c410684151a32232460a420d8722002c1068753082a347a146c0a11205047604489430c72119206cc1e1063e1fcc0be804784ca078418f87f3064e06c4023817f0429027e1328706810b32843248c98802b036400a8415023a2be200ac0150686027c45591c70ffa021444d88ab238e1ff4146833d1a3d0d0e04288ab0f2a2124afd88ab238e1ff4146c00b005a226c69d41b58b660b12042c085051a00541f788ab0f2a21240da95e1110e105404c839d09822064016854d0156314c3ba834304ae131c9b290ac87df22ac3ca8849036a0c44a2a439d8a02384a0dac1b5005b002c1ce840507de03642a484c10e8a33dc282802d19de14b42a787ff2392198c209905d0e4a18149a18ce30886) (ReplayFast.packedGroup 6 0x5bc237874d089a0fbc29c81e105fe0ccc0938a1910861cec32393bb0142011c2a741858006492423292a1055e06140d4c74d089906160018445000611949598781238249241f785390e761ce432386d70bea153a0b7c12d0fb5045e0f38522820f0c940d18e490cee028c05081530ef60afc3cc94930a620a22063c675077e031c2a1854907ed031e08380c70c620c942a781610869041e1df80c707d20f8c1f586290c5a187c213800b024e151c47f8105296a13243ae41058c52045c0bc40c7884e002c063810526ea041c0af826b0672012449d8740820f031c0829375064a041c2a1816f030a05742a683272601061619281f7009a1e8489082cc82df0584083c0c7020a06c41d44105818e109c0058325020a041c13485e70d3a0efc0b7856d0a4a0a340d483a50282091c0b08dad0e621d720b7c0c7084e002c08281070bce0efc1b5836d02de145c264839b102e0fb41e58013011605ec46f88e1030a06b4378439b884e002c2648517024e0e6c1e2892107c2125a1d4c67507ed0e6e1b58547024e145c26488df078a1e641a983e109261302083c3a9070104161b5836d0a8e049c38b839b26f24d0c37081050922017434d83e7020d0ce6890948f247506c62a483390735031e06381b10753058c5cc41b18702031e213800b04d2179c9bc869d0cc20ea40638547084e002c2f38269024e153c28b84c907760d4c1f081b1022f0fec8c040c78a8e02840bd822f030a050c21d84c9094a000c0f28117223a031a1d4c269084e002c2f3869d0a9e11b42a186610bce09a4192812702ba05842aa846328960ea40c489c907ce06c421e95d088db109c005854f02c6150c13485e70d3a028c05082470486074c00c8ce3064a23843d28463864a10d60fb930102b907de943808a83e71e740f9905103ea419a0f9c1f303ee450a145c28b02f1109e2a78163082235021fbc75d0e3a12321e1c16102be0da21dfc1630a9d0e06001844483130f0c0c4800a86770134890433789660fda136c12709fa01cc0ae420f877e0cdc005420d8702002a0ebc48709b6121209cc073125502b618289e080d30cbc19882f280c3147428982fb0f064724107813929d213cc4e3400b80160cec6cb84d9086a01846cc846d0e96365467592a1185a01a4434842680d3002c5d54061801636340058e69001608342b4800b08da006c03087511b2e02b413686b50a2a136421a857900f23a2c3c091c10fd2104c58d81270a8613943d584fd00d2118c6c8842b0a6a1b7425994550906485407581d689cb0f842724579801633ac056826d0d6a0184510856908da136421a87511b2e144c28a94632796055c6c6820f1086059ca0a842713a232522b4c00b08da1d446cb84d9086a1814750870f185a18c46c544ef81f6351c41d877d237509b600584ef04da365a277c00b09b210d4a6d95531a7a03546168ceb0f8e2eaa030c0610677002c136c46d0ea2365420b8d8c815b002c2aa846c80c3002c6cb800b1b1e1364af484348017002c0b1800b0eaa136421a8061015a341c745833b001601ec60887570e9e341468495e117ea31d2056c00b0eaa0cec05684d9086a0184136800b084e215479d874f1bc509b66f0806109b210d478b8c410016112c65687570e9e37acaf08dee815b0cec21383170016018426c84350e9e006c0568b251d16215406a807904da278c29f84c50666080c72892b30246208c6219477070902b600587550e9e37bc3ab80ad1bd50cee005833b0eae2cca19dc42709de2cd426c843525422b2c57a88691569018600587550f1620f43c091c10016136421a85690eae1d3c2bc91d929d2018435a86050b160cec6848ded0f86310c19988351795162e26c84350e9e1d5c57a8b3716661f0c5658b2d28ae112ca1d433b8f02471c3c1800b09b210d4230814f067634022bcc5791bdd01862b4878309b210d403085792bd22cbc19d8cfe8af315a43c18d0706762cd2030c4d900c115a60b1800a8ac7388c07044d98ac613622b2c8f50f1d136623681611b1a15a46cc858b0f2a212458d831509b2515445a44d98ad236646c6846d0aca136461681611636162c3ca884928da36542b6833d19291366236853f0ad236646c68565024a006c26c8d8f02c213143d58b1b079634f404d8fb90dae2614a5844d988da15e46ca85690ea2365c6c68d9909b220c48e381610b171be458d45798ad236646c6846d02c247122b4c46d1d0636322b2c563041b08346c6456382ca002a19dc33b084d02b60568ddc89df1d5400544138a7a0c548e391c1157a1ce4afd80eb0dae22e4355426d9b323424209826d02c62cda136c4ef086a379c5e584130eae1d546f68def2542310c136844b0f46562465744ef882605946cc442fa05a409c23c902e80ff01fc21744a3a7be456a21ac4a309de29f421a89fb14f602b453b4435886a1d5c53344ef886a1d3c53344a3886a058c53344279a7a128c21387551ab1109e69e84a3084e059452d44279a7a128c213874f1ab5109e2138b090a2634f48ff8d51284e0cf43c78c830f062fd4a568c20884f34f40b184a283370b2c0cd431d80ba019402183ba83630c94489840481030c743ed846505fe11bc09385490362109c04084ef112e218c0ae41b1824e0abc5d1823708ba02040d8893a830b151c263857b186e061441d454f8006))))) (q (q (q (ReplayFast.packedGroup 6 0x44b488981c70e160514897401d800200bc8929123224e007c826802307b2007487880351f450076891904d07b2008c0178001224e007401ac7d30f9212ec1a4401d803a00bc1b1836707fe0ff401d9093225a444c123926a803f000401783bb224a449c00f90f11006071c9059112803f449401a87d90f5200048938039021a436409d805d0c0e43dc1bc801f000614fc2784039800200bc1dd81c72512444a01ac01d005e00048938fa306c643c41ff9369212500ce3869128805f00048939423070e4492012c53f0f55007600084b3224d00062aa802f000244941d78ffb003a012408a810f21b243c40a9937c803b00bc0009125075e018a000c0250066448c00e8361041e007c01e801d225216bc2c1802f006a01a4408880f0f9219c4990904d00d6004c0009115225a4094332821f033e444a000d321209a15fc7918001007200ec3db92b121e2444c89583d1019e4b949788309040e0ab41798159020501a600e91290b5e160c017837d081e105c1b28039007643c488982470376424201ac5af0b061f4c3eb87c910260df421084cf08820d1a012c033003a0d841079123005e44a423a84c70702016c01a80690fa61f24990904d00d6004c3b4802480d316bc1b383630002103420b85f6804b10ec017801d225216bc1b085830fa61f5c3e4881306fa103c341842122564ac401290d9019223ec2524035803a44a42d78583005e424c01a940900061f4c3eb911d0f92204c86c837d004a10849584033805e0ed47fd810f022a43c486c80030065018e7fd80b9212500be017801d22520e8c7fd402f803a44a41c491250086018c92981d2803b0424892801d1ff60ee4017837f22460d7426293c7003d00be00e8ffb07720424892802f06fe448a017c01d1ff60ee49a692c521b244bc08590f10dfe123c898401d8aaa0424892838b044a177c11183b32246007401782af0172108420b8003212601a41b287d30f920d2c1a485890b1a11048959363225d01a62bf8f230b7216d42de9131225a444c39f824721061d7c33582a90bfe01a2112c5550701088e084912507160ecc89186750bce02e484982230d2244b41fe88dd0faa1f7c20d83d70d2e44aa111c5b50b7a44b422c9112821320bc87883ad06ee3fec1cb810922464d3486c4221844e088c11282212205088e84282232119089e87f9109044e421a228c5331de10c7618e8184889f05c47b9818484db09b40544047808e1512194c2f7065110f62278b5909162c840b289ff157610f45688afb10d22c3a227cb210eaa122a21ecb210916113c590848b08a210f459044518eae2d5a21ec43d0915113e3aa8b58887b059495089fe886b0bec17c844288531a9c4bd4427a80a36f210cc3030431109682d904308f2416220fcbb704b62dfa1bec37d0bb10d1e1be834686930df41a4434b86fa0d2a1b3c37d06cd0d961be836486c70df41b1441b86fa10a2005c41b00151066261800a872f0e5c00543a18742002a1c5c38b00150e261c4800a870f0e1c005437f86fe002a1d1c3a300150e7e1cf800a8823175c005401189560042062d25d0189103e8ab852e865b0c8419642ed85de0bb21fbc45100050fb619084be87d714fc22b41f78a3e07da0b4c16908310f763a88002878b0b7425e435d8b2e0d721dfc74700050ea60b4958c874f14d423f439b87f620721c9c3fb07b90de600380e086b342b48f0908686af26f41ab43398726002a193c4b900150b6e0c4820f099213141ac427d90f613f202cc05900150046008827d0d76142c16087e5106e1c8a15fc40f05b507e607a934a833b1acc37292af29620f2c4c240b1896202c429040b782ae518c1f9849f07922872058c67d0d0645fa015c19d24be494c1d3802b0ba202dc058880b057e05dc08c811302360a340fc81ad01763f7a0fcc13b268207e41a8921301250afe15f819da4be494c1d3802b0ba202dc058804f024648ec19381ad0182030c92f85d1016e494c05883a705fe03540ce8122864f4fac3d042ff8ae6030c17f81192a610bfe0608fd0833b3f6c08982fe82e305c40ce42bfa4a60e9c01585d1016e0afc0b8854a85ff494c2e880b70056013c17f8fd11cb63f4a17fc2bf26d23f9a15fc06b0b4a4dc49ca835103164fca146cfe901763f72144c4f709e6125c24982be84e319bc00a82e92355068652181a1140909ae23594b283ef1af49ea41df89da06120d6c9c10236043c88341a9832a076a0c2c379078a002a0b8c10b0226043c7f541698a32000a08bc4f3087625dc00940c5a6ea4ed4124407f83c218ac20f80a102e1011e001812d249201fc2a7816f04e2011c11b81e10189011e001924902de011c18981a8818b0314222407f800601fc25340c582d23af203fc00308ca01fc22792b30f0247040b783ef008e4924096874d089a0c5429c831308de08dc19984450aba327c0d181692952045c75e407f82de1d4c924404780064924023844f0ea605ba023c16f000603142328185008e04b41f7840d08ba18c40d688430f063a2c592807900fe54ec0d8c411001506b611b9415089903160018185089a011c11b92b304ae077c3c087b1018a0fba0c2d2490e9a05be00182af082e0fba040c4250015011e0019249025a087c199818503de0bfc0238a19108605bc2268081094d05be157945707dd011e0c292490006) (q (ReplayFast.packedGroup 6 0xb8e171800288d7580400140438086000a232c7a70005118ea188002804b009400144138826000a22ed3d700050b6e16d800288b3139c00142d785ae000a0a7c14f0005115e436800288ab22e4001444d9066000a224c8fd0005111e42c8002888b1a3c0014441a396000a21fd5fd0005107e9998002883748b4001440f8a7e000a1f7c4c500050fae265800287b3132400143c18a2a000a1dcc75100050ed63a5800287671d1c00143af8a86000a1d6c75700050e863aa8002871f1d3c001416382c6000a1c4c55300050e1e2a880028703146c00143738a32000a1b4c51700050d960018985064d0a661c78298861b4ed49ba824c8593170c18642ad8006145c2df935b237219b2130c7cf0005075638d87150e5500be01781d4841b000c29f924b041901169bf8170805f00bc0d180448477000c29f851b024a1e9c11184fc841b135c24f411da4c20932017c02f008b0594671403d855a000a017c003059208ec18f812503c2229c08e83090fe60754724867704c2140c022802f0c4a11244a88555002e00f402485bf041900be001823b0cee39243a387510e2a04940179209057501160018309008a4e8c23b895100120faa1b1c555000508361e0820c86bb092c2a68248859304940f0831f06121fcc0b281d501b239242b687c505921d6a1a7c2eb05690d2e4788002805f000c29f84c5005d07565c7816582ca000a000c5f1000217a20b7c4bb088d05b607489e2808f075491b818880070da40b7800302da011a1a4cff901760304847891f2091088e0249260803f02fc061801f20b502e605c80c320f9057e3aa815f04450d1e039806b24590d0e23887511b720ce620b8da8864f10ec3d34303886605e40bf94d529c60fec2fc849685e7178434b86910c5e0e4a16ad007074245b2157c7790c750a960958129002509f631d8fb9285d08de1d08387067240220abc5f100024832029c3f302ae0fc4a5883c900a61e9a0b6c54f000605b422683ef01363ee43bc833d0dae191c11b85f5088905b63a581490e9a05b20c1c5850305095605094f2839f3d8ca6f835e838f43ec44440af80ea09f2034c15f015d009e28b93ca80030b542f185e50002002c21140018bc60b5415785970b2a17942af81b10002009c9f183730d1e384c193805904a9009e00085970bc60b5415785e50b2a009c0e381cf00d20c0c38582a4838f45841c381c6854b071c0e782558aaa402a0e3c55522c5009e00085e505aa178c0d885930b2e0abc2cc80bb0186009c0e38c5303ea3ff49e39094838f0b542f18255116e0642013d18d070e15548c940018b26165c2f182d5055e17940d883f10b3216542af857d06720e5c1bf80010176071c01382f327c615548cc41c7838e4f8c1528fe0804f01e41e8802703ea16dc629879f011247c43e68a911c4e0d3cab693fe838f155489f40018bca0dfc1cb85930b2e178c16a81b107a216642ca857d0686071c00081cf1ffd0d0e0d8925324ce0d0a0e3c027038e073c034858f03221e7c1d487cd1c4e1aec1a741c7a006071c95c8343832235b4ac090ae86070e2c1d0855523110bce19c83970aaa4082171c55522dd0b562f28080859f12ec6d442ad8aaa0612154c45b1b4d0a5e1bd9375056d09b6a1493f11fde47ea12bc5fb00ed01d603a84fc80d301a48c7838b202501a61cb8068845f30cc2708c34844f035c4fb4225860a50f2111c7bb02da0abc001874909a211ba0fdc1fb100210fa021c4cb06a21fc41dd818500860cd400992a900e607b2103d1d929d24acc2c341f98a3a0b3a0ddc43305d9051622a948080c70344851402380fe2acc011834300c62e645b88bbb04f61aac29f81451762104c0a784c5106228443fc8bad175e026c7dc86d71172263407a833502c3503c5c74145868601fc55980631776008c18a8b7105f2501441891c7284e2eba011c02303f20d0a03fc34300fe067c5cc825503760584508814517723cec3c5883d040e088c1818b8e84470784190812705e65144474420784fe2e3a0a2c1270e2a05120ddc343004606ec0fcc751177106ee03f80af2bd22842057c161068501fe0cf8b99024e01fc1a18bb90e2a02bc0a2c7c1171d02be3a8802280ff067c5cc807f0d56351c5d88b8f03f208ba03fc19f024e2e641a18bb100fe008c0a28bb717462e3c5d687c111b2006a03fc343028a09545cc819f00fe2dc41a1874b17760c8475095530eda213c3028b8f0d6a2eb48e0827f14261fdc323869d09aa02bc14b82d90b0101fe190812703c22e3c3e08303169601fc474419f86862e64a0381611422107c3a88bb904aa067c35581bb2bd22ec20ddc0fb1a8e150c1908515098a512445c843300921734372817f11d209b20cfc19f175a10345d7419f86860584508841f0ea22ee417d8b7f0aaa1d2c2708bbb176257740308842828b05845084139817604e40a2847b08fa42ea0a2ce87211104e685f90c708f2423a08ac0c120e1044603580a9018e029a087c93505aa0b32084d0cd00ce4302034c37f2039018e3a580228073079c0f0808a806b1abc37740339866095c64d402f8a2a10cca24813909f9008e5db825d16e1007e0889042803b1cfc1714001803a3fec000811b224d0076017801d076e44a400090da803b00bc0009127003a0ec4019401da24a000401783bb003a000489385b50b7a) (ReplayFast.packedGroup 6 0x1c2b680e5027a546202fc03f013a191499c80bd00be2e6200dc0690d360e041dc809d0ada04949bf831d226a0f8400d818900ca0d440ff82a1171d006e161869b063a0f8404e869500920e04092804f0ade086443c801b17320c7c144826c84330b0c34d831d000e0f8404e8381024a0d441b6835306de0a3410c83e7255e522c1c842c38d360c741f0809d0702012448183b9002601740c482c306a20d4c1d1923b247a0d1a161c381024a21e421d8374809301a41c090f70d320d8c34d81890446012494a83f2833f0e04056409d8996058c1da8bbb058a133c26583630772067c0058b7f0a721034a0a809d0cae210c36f8783058651845dc8bb108b62eb2103d1c90f06476435b8206855337441548dbc899f132c0348a1084230ebc108817a816f02dc5cc44cb876a0eb427144c9956609ec5dd446788ce10fa263d17121ca043488444c589f213ec27983e72afe137a208c3d90a0905d602d801282a3024c3a083d9081e12ac9f0843306960544437836b02e9000621983ef00b2106420882030002407a261c3ab0055039e1f580e6816f0da49e583f3130a02dc37694b0853304a40bf862b0c420a6225fc39708c912f61178c3a890310cc1dc83b5001a032407a86f5006e0f1424040298052041225cc00b1b5d085e8af9433042d12c6200800a895757ac0454273912609ca253c119022641e2251c43708c50e9e08f842d28c2143453083a68023221408580108913171418f824f298e101417386e5130a0ae223ec4472a5d117e0c4936d046d0ef61c7894c85670acc2ed85e1077910be1b4801707920d321dec369002e46e430f85ea8747103c4d2836d07f622a21cfc369002e252cb03439b870e084216ac47d07e100262ce800883af075c16a428d87f60d4c00d4237877a08da05cc0b905190b160d8800a83af0e7c1d19004838f430448f906e81e315c47f1406193860e6c320400b876a0ee41d6867506c60e1c0e3845f024e0f0c43a8db312d236c4535842f0dba12cc677800b00c2116c42187eb00361fdcaee80f1193235046188a131d42554c30586170d6e0b142da879901d6075a22fc6ab06ff36cc13d8b1e838f0d8c1da83b9075a36cc0e382cf085e12241e18b1f00b235046778baf060a09fc11584a3015625fc1bf8fb91fca0ddc93b41c7875a0ee46d883630866071c1e18a6b19de117c2d584ef1a81117e1d683c314d60e241dc8db1070e366c3b6870f186218141768983175d071e1d683b51b660e1c1b18b1f08be3d2c7dc8849012a25fc3ca8abd01d65124253836d038d129e1d68419040605dc1348bae88bf0e1c1b186d7263e111c4c681c724ce106410180590e06407a0e3c3ad076a36cc1dc8db1029e29ac6a0843306c6071c6cd820108be1a4a244c3b9075a0ed46d98363085e0f0c58f8d4119de2ebc2f3822b015625fc93b8fb8885f36a46d895e914d506ce21c81b288570e0491042cd859a093ca6382d9084b023c21f420387de080a13cc373074218d413c438d881e0e32209c39704c10f5e0c2802b03110f5602d818887a70f941af4359a1020464861433782460cdc1d580c1017610ba19bc1230756109405a83588273048c1d58139066d08660bc81b2836b0da41f9406d80da02320bac3fb0421027e37985c70dde1abc15a400b81060eb41dc800b14d6027c58f83af024e366c6d895e90f1a1db436d870f19de36a43c58c311086181441e91d90d6a05d41378bae82eb0f0447480f10866110417684fd01ba086403795c3002503c639986ab09a657741878d4123be326204fc0830cea366c6d88511062a14f4090871305f61e34105870f0db61e043c5860907aa18544218175107a1ddc39d873923b21a8c0da400b81e2020c2538165077214f4090840f0e26366c6d88d410016143c1ec81c7059e36a435d809f1eae210421583d509120f4a04fc083094e05941dc8db101e2366c6a0800b038e36a435d82cf07b2143c0a4812510621fe438f8c3119de0f5c04f80ab12fe4314ae490b6838f0f640a4840f024a10cc20988310ff230c467780df281e027c3e389e50156071c1b680fd09e20142078c16501e1129e0b288b504f603c61e18b1e810703c41d08082894b04b40a484718742059a230c40d08e103c625284210956129c252840d1c4e2d3454882fb1cba1e048e3808301e20154230838f1c5103c604184a5081a389c2558a91094e2d341c78e29029e03c2255c1650105129e0b1808281e31294206842101e11296211808302c6105c6fb8b39094a059453f44a5a54231141c78df92bc22fd4658415d875e0572204c42d01ae15dc2868408891f089c21e448d9b5e36c43088c308917059407444878bf2190a242ccbf2c4e32fc2dd82ba872f10cc066437fa16e0dfc85d438b83a62e62101c40f040508de11b838b20160dfc80a438b87160e5c8c4448393a611920d9c01702fa06ca00ec40f09e652c42fe801d093911fe3448687233d11f6045809300de117223dcc3900f629c223ccb1f082e2c9a23bc26f005511c620b842284230da409591f28107020c0abc2110845020e210840d1b5d0006207800102ae020a237c59b245d076e219846283b311ac40684548057076401581da80db024c03691bc868f4ce41c84003868e000a193c3270005014e029800288db19640014027804e000a1cac3950005))) (q (ReplayFast.packedGroup 6 0xb6417781eb02ba02bc00b84930b3a0eea0f6c387058a00146a383ad23c60d8c1c483b50196237c0ba81ed00ee0b9c16c81eb05c20bbc05786730866157c1af826e83db0d8c16283b5079a4e3c1b58672806300141d681671a8e0d8c1dc832506760e940f394c703da15d4124829d09f206fc03e8c1f0692087408c81f30062338a0f9d02b03ea40a2018c2c5075a002c8f180bb07fe40ec0f992ab00620eac2224349a06602ec82f43478e2a202219dc38711dd0c76190815c863754c4802430d870e0f9c0464029870e1174302802886070eb467142f38792187c0da42c9895a0e9a117c2fb045d05ce06d8172806f0f0401b405386d2014a161c3d9132d024618f809083b30fbc0ec42b3895a1022153c47700090a7e005848c83bf00140ef429786d20d32148c00d06c909ae1ec826a851b00145f9428987b2269213bc3d912d509c602e9096830f061c002426f87b252d2136c005286d0956192825484d30e8420a419387d6064a132c9cd0009096645682c484a7260c002424f87d61fc20f8c0db03e108061f582008473569c0024231ab260012111c005272108661e094d483ff52a400241db86d246e20ebc0050bd5072645a8a8c838b00145fc41bd800a286a0d7c005176d05f60058e1282c3002c6b641578016330209fc00b152104ae0058e26823b0fbc0ed410b87de11aa081c913000903de002939281db001413b40db84de001205ec63107e102de1e08468815b1bcc13840a3a096002a048c1a3060a42bc0488984813f09a4002409da11a430c086908080ff129c03f810b20fd01fe253908a80eb40dc089903c80d3070c4144065801638a202fc011008610f202ec5e70009013e0958074809b0f740ab404b860e1c544db4035837a325a015c46905ae10dc0704023800a1a64015401b85fa0a7a003c875000e0e840b280ef13f2042c58b8af10b5a536c30286b515620ccc41a83ad0739001e19986f30206442c0618348800b0eb400281671732006c1b1809d004603dc003837b26ea44842744023813a0c940ae80a3000e4dd491e82ba800f001c02e818880372e6400d90f71a8d006e1c48363013a0ee400382c5134a06241b6801b1732351c05080fb030a0624093844f0d660fb41968239048e1a7418194328037001c1b18185058a26941d78127013a0d4c146828b036602da003c00502ce0d8c04e800701460174003869b00fe054c0d64007813a0c940ae8127058a1784003804b120a49440e2809d064a057416285e10bb6101400d94e5171d006e04e800525561a441278559171d001e348955b01390016162800500d22e64011836d00ba006c03480051732008c34a83d9013a00d400382bb25f61244175823b0add001e03480051732008c00383d9006a05c409e809d0036099434d844f046207245c7403580d200145cc802307b2006c34d81850d2a0dac1b6840f013a0c7c1c08125092612646148035054e01343f985290b420e42026c01b013a04941c0806917320014011840f06da1a542498499185200d411c869b07b2002c09e897d009310048664035863e0adc12982eb24c213f2011c09d063e4dd401188cb067615bc14b4023a6ea02741da82bb25f6173401a401b9732006c1828b8e8037012402782a7013a001400d8023092601341c0836b07b2103c18f83b9000e049402e80af0e320fec2f0818506aa0146a408390809f013404e831f232a2e3a026c049000a027400d802306d60f641bd8491009a01a402e8045024501361ec840f00d20e04092809d014e498411d824705e60fec34e859d0639012604e80050036008c1ec831f00d201241bd849125f60b9c175823b0491012604e80050036008c207831f000e0e0409282b705760a44175849306360962011d375247a4484148401b800a02741da804d06de013c1b6830d17320c7c04f82ba800b006c0038069013a00141b18b9903120c7c34d8691004624a402481af00a238fc978816080930274034800700360d8c5cc831f000a062434d8691004624a40b8809d027e036c0f3858102c1008e46580ed21960b32002c06900362e644ec810121ee001c04e83b52072017400280230cbe198434a83cf0a0e0e1c1c081250a620e4a011c06913b2040487b809d173215bc97d401b87b2008c0c4801b0775008e1ec840f00d20e04092809d0d36176c2f086970d220fec0d984fd093a098407692510239006e1ec840f000e02741da90f707ea0d7c81c88030abe050c011856f0035008e04e831f21ee1a5412482e70035001e04e80070092008c03290f700be0f641599443077640e41a988f8804702740038049081e0e04092802307b202b44d28185051a0d4c145869d02fa06745cc40ad809201a401183d9081e02740038381024a176c2f086970d220fec0d984fd015a02f411b41b389e606ca05ec049081e049405bc3e7016d008e1b1809d0ada001c02480230d220b2422f82370b8211f2011c02303ad02b604e8223049a1224239405f8092510c03283d9081e10e4401849c809301a435583b50991006e04e92fb1731001e1c38363013a012448183810036001c0568b8e800f001c02680490d2a0274027856f013a51d45cc40078d32006c1f8838107e60f2434a869b07720624032803f20720d4402f8007089a119c6714007809202740c490390ade0fc4032835306a2) (q (ReplayFast.packedGroup 6 0xb1402e8363006e06141dd803b019612640244037870e00ec32382c500ba1a742ce8031078601bc04e8051075a478c1c483b9006e0a2c04783ab015e13f4219959f024502be2ce8839294e121c0f18146811f0e1c01d8647058a017434e859d00620f0c037809d075a478c1458051076a001416d835f0882023c08584471aee03949824037870e00ec32382c500ba1a742ce8031078601bc04e8051075a478c1b183b906d602bc279938f10720f4c2268036815f0e1c162805d06c615ac01d86470d3a167401883c300de02741d691e307720514860409d858a0fec11e836b1da101be1d6897e80a30e1c162805d0076191c34e859d00620f0c1d691e306c60e249bf813d00a201bc047835f07be04141b58289016e128436b84b1075a0ed413e83fd2155023e1c3859d075a478c1c483b9058a0d44219895680df0e1c162805d0d3a16741c48271042606ec1af405180620144072811280a30d8c162805d00dd00ee0188363058a0174002811300b602bc01d8051260e023c226806fa99201bc860408f870e00641d691e3071213143b584fd066a10cc8af406f858a0f0c1b183ad00ba023a028c113000a00ec05782c500b600c41e18363075a0174028806f011f4dfca6480b520dd01be1b183b9075a0b1402e811d013605bca178645051e0a5495b917c80a30b14137803107860eb4037937f00a101be1da80d10ce615842fe85ff032e01dc0cf4051870e0b1402e8363077609bc1d691e307120ed41ac807f0ce6124ca69403b870e02bc162811300620f0c1b1838907720eb402e803b06d60eac059805126fe023c08e806f021a1a74992816f1dba124c04e410d870e0144057803102260b1401d836b07560eb41e1937f023a478c1c483b9076a1834339856129a61b2c249816f021a0abca17410d86c6421c856810d20f905be1b183ad01360cfca17816e80a30e1c0188113058a00ec1b580af07860e241da800500a219cc38d85fd0bfe1dac03b817480a3034402880b520c104ce1dc83571ede0d8c1d684f3090e155c10c809b067e50bc25d86bb22e5034681a80c12161033e1b183b501fe0794a5840b3870e0b1400283ad23c60d8c1c4805d076a00a41e486730d3a05e40ce813280770e1c16280050226016c018847506c6017433a83bb016e127408584a1064e13cc21c8217066a0a5c2d485c70b9e4c64059854100760d9c3eb881307fe43242c2837c816742f48b580b320d102de1c382c500ba0d8c1dd800500b60eb48f18389016e0d4c06780f5130a4c140ce8335004e10bc34689dc819f0e1c162800507860d8c02e80630b96074a05bc2c500ba0d8c1dd8005042e111c98295be815f0e1c16280050226016c01883c3075a478c1c483b50612032c05b81f10526034406780f505da0cac10a80af0d1a03cc11e83ab1f4902de1c38113019600c418482c5000a016c1e183ad23c60d8c1c483b900ba0ed400c818b031a061c1e384f301ca0eec05b8361093219147758259015e0c3c0f589a1219907ae1d68539100a211c3b9897f080d03961c3838900620b14002805b0032061c279818b01960c241d691e306c60eac9c791d301ca457c0578481056103961c38031075a478c044899307ca07b2065c387058a001402d803106c60e241dc80cb0032062c0c6818709e652c497f95ad016f13cc1b180b701ca022405e40e5870e0e24162805d01ca003411694a70bfa1a72072c309127e039421f4187870e1dac43940cb870e0c24162800500b60d8c1c481f10526003421d832705da0dac10a94a7053101461d683b5285e18ec04d877880630d8c162805d000a0f5c1c382c5075a059c1b1805d0062478c1c483b903d60144049808d1c4601bc0658325067608a40c384fd0da612541c840cb870e00c41628051011a01bc0f583ab075a059c0058d4723c60e241da82170866111c27e80cb047a114a10bc3b506be38240e74051858a07ac1d6816706c601740188d4707720ed4063835107d21a74065860d00a107ae16283ad02ce01740188d4707120ed413781eb018e00a41f183c90ce61a720f5c387058a00c41d691e30712024c04681e300de03cc27e84390586094c162805d06c60eec018808d00de0eb48f18389012603cc24b83b90ac6047408bc645072103ce1628719058623a2018c387075a059c6a38389058a0014089805b0062045c07980bd05da47bc67140f3870e0b1400283ad02ce044c02d8031022e0d8c1dc83ab0936127407984eb070a085c8f780e1006d044e1b182c500ba0f5c0024031870e0eb40b38d4723c60e241dc82c5000a016c01881eb02260eac1a881ed0d1a0f7c0829339043a4bbc1c382c5000a0eb40b38d4723c60e2402e8ce30716006427e876b072e05d44cf940c843b0b1400283ad02ce351c1b1805d11be104c2e98175037e50342ac8ce283db0d8c162805d076a1a740da80cb271d044e0f582f3058a0ed41d681671a8e00c4002805b06c609bc1f8841b0ce6493c30284f307960e940bd801305be034c06a81ed214a044c11041f387720eb41da8c3b209637420f6c3b9146a16b464841eb80620b141d68167000a016c6a38363077201741da81ed0d3a3a5c7b7924f0de2237c0ba81eb00ee121c2cf81f283eb0ee41d69571086a29ca0f9c2c500ba0eb41c541eb870e0eb48f1836307120b1402e82e705c2) (ReplayFast.packedGroup 6 0x326a01ac0330016008c06d941510861e0c8e480a30886115c9ff803a8067002c011809f01b60ee41d681f3194500c6011869900a20b14127840280531a6406d82c5286a54ec1e5808a804700c401b87a1070e00a41e18023086600dc0188363058a042c2bd8921047500a61c38023086600dc01883ad23c60b141da816702a6042c2bd836b124235dc378815b186e15c41684023806e00c4028836307120ee416283b50f42008c088811300660dac1d580292962019c1b182c500ba01248374033870e0b1408980350062014401b87a1001602541b183b900ba0ed419381430942004c99c86d70066071c024c0c106c60b1402e820922e61c348bd403386c60eb41da83c30142038c15180492b2a210c3c18505183e551478b803280930d8c1d683b50c76141201dc3b9075a29b461992b31b7500d6011803100a200dc08887a106c60b1402e8271017a120ca7082a6804700dc01887a1001601441d691e306c60e241dc82c500ba0014024802300e6409405589ad00d601c41e180af0166038c01a80f323de01ba01ac3ad06c6025c1a0840d0069008e1c38031009200dc3d0805106c60e241d683b5000a008c34686610cbe091c04781e5093e13d421d823502ce102c01d818f04a201da011c363058a017434e80a900ea008c0c24075858a02a41b5805d0d3a00c4024803707720ed41d580751ede4c943788077858a0d8c02e839080eb0e1c1d691e3071205fc079918080930b1402e8591040a1a7201bc077006200dc024807300d6001403f81ab016e0034028926b015602bc1e180bb0872124403a809702fe0c044eb4097875a01f203ac037006201cc03b804900d6001403f81ab016e02bc05d8491001a02ac1e180e324d60d8c15e809700e902ee1c38031006e01cc006807701560f0c071926b009201ac002807f035602dc1d691e306c60e2427e82eb05ba0064415829b012e01f403a4077870e00c401b804900e601ac002807f035602dc1d691e307120b1402e843300ee13f4079844510ba075434e40b7870e0eb48f183630712067414b40a7860a4f3203fc031006e02ac018803700e601ac02483ad23c60e240a9807f09ea10cc21c80a7015e125c15d40b3858a214c00240af86c60b1402e83bb042e0622054c363058a01741dd81cf0311029e162805d004e0a5c346835a812f0eb4280407f870e00c401b815902a601241d691e307120d3c27e407380a202a2024c05100e602a201bc03100a200dc0398013000a03d41428f36808b14e43738734806f0e1c00281a3063e00c4028836307120eb41628037001a0a443b5836b05de006400580a704963e241e1868d005203cc9728097081a30ba01bc387000a068c18f8051075a478c1b18389058a017400981e704961a343308037077600ec00c84fd092e124ca51403b858a01740e98004806f00c40358027058a0174002807722be074a018c38700a20e240028037009200c475e82ef03ce22a2018c037009200c41e18051075a00ec07f80130aea4dfc1b1807f0176141201dc38706c601141c48049006e040c01483b500761a3404781e500620f0c028800d08761dac24f82dd11d2492c2124045870e00dc081803b0d1a012404782c5076a07941b1805d000a011421d84c30935011601b810300920b1401883c300a20d8c1d683b5071a03fc00983ab008a15d2047c387075a478c1c481b3098101de1c383ad23c60e24162835508661302024c38706c613cc03b805100620f0c01b803b0cbe13e41c48049045a03fc24f80cf0852002c1e183ad011e026c0fe408f86c60b1402e90c080ef00dc01d865f076a001475e81e7130a1212028c363058a0174002836d07a90126162805d006e00c40028043120615b4279803b0d1a0f0c1b183ad009201440c283bb07e205d49bf80770fa2034c24c808e813b14ec0a6408f806200dc162805d00860d8c04780bb22f9023e1b183b9058a01741da810880ef0b14002805d06c60ee41da864503a6065c0f2839080a30b1402e800528060d4c0cf819703a5012648184f9075a091412087a519c500ee01b8031075a0b1402e80050d3a07fc12681a5009220e401d8903033e338a01dc3870bf213e41e18389007608b40674049800a00dc12682c500ba0d8c018869d009206140df83bb034a040c1e183ad23c60e241dc802900a24dfc0a0811d059a0b7c172829b00df125c08b4051870e0b14002805d06c601240c281ff02060f0c1dc83b50aea043c0ba819f1ede10ec378820d085501261c38103075a478c1c4859d07f60a2c01d84fd08660d7a01dc3b9000a20e42438135005d00de0058049058a01741b1803704de00ec323869d00620f0c1c483b900a204740378029264a05bc860406f806e014408e8049058a01741b1826f0076191c34e803107860ee441c844d0c8a480c059808e80a30124162805d06c600dc13782870076191c34e803107860e241d6937f00a200a405983cb033e480a028c387075a00c41e1937f00920b1402e80370076191c34e91e307120144222806f21f2135ca5384fd08023a540608ec880df00dc01882c500ba00ec323869d009201441d683c326fe0d8c137828707720e64037859f013a548403b409d80920b1402e8363006e09bc01d86470d3a00c41e1808f82664302037c643090e095a028c3b91ede4c942cd841c8093)))) (q (q (ReplayFast.packedGroup 6 0x252c0ed410f91020e3c1d0811700ca04ac13d95e9021e21d208bc38f0742020408b81330229045e71595e9022d04ce22583a117ea347a08bce2b000a385a08ad5e10221044e0c5938a8223330c13d95e9197a053c65d410f829e05f2086ca6b00f630c2042c0411b4a30bc53480851d41041e1b480e901f2041c00b83c9018a038a083c3d906d6041a084c4930421041e95584be80d70f340354105824a0e0438d83c900d5013e1c3804e80070e1c1fa400180060002081c00304f10186001806081e7000c23d401d80060072072c00326a9036e001846081b3000c23c40838006020a069c003034102b600180ac81a3000c9cb40cf80060afa00ac0030029032e001838712a5031e001876e818b0e1c3b540c18006212a05ec3870f3102ee1c383e6816f000c64640b38006052a057c3872a8d02a60019326814b0e1c24f40a38006481a04fc0031b9d02660018e38812f000c334409380061902047c00311d901fe0018d8480fb000c6a44077800636e203ac00316d101ce0018b1480e3000c593406f80063282036c003032101ae1c384fc80bf000c61c405d800629c2028c003155101260018a04808f000c13a4043800619ba020c003084500ee0018cdc806f000c6e6403580061d6a017c125005d00ce001876f04ea0b8a017c7c1005d00b637a813b02a100a6014802c8063157c2ca944a805b0e1c191835111861d0c3cb84af0dd2231c4a5859508d900a600191e306a20ecc38b83690052059c0fd83bb055a1f04015828d0b2a0e0a014c0030112503c0fc802f0a4e03c43364025802613ac035802680470d4438a8c3704ee02940124009870e0da420d81b509fa10e40044011870e000c375800b07b20da41d982f10e2e4e3c0b3876b083606d4439907280170f6407e957c800b0fac22d4003804621d41dc83ad076a0014008800300163744aee827b10862ca43c183c314e633dc0148da51cb203543e38d4a8053002c1d683b919ee008c43a82c5076a374413d8b29078629cc00895dd10861e0c001836300ba0014318823100f2021c2bb8dbb06a2064c0ba81848017000c06d802310ea0d8c162805d076a002c318802907860964184808923a2099449b8173017a4bdc09c40298006036c162800b04e2004410f8363075a01740028029031600b4434804720f60e2a016c0290016008c1d682c5000618c4118808701b60014754818b02ce09c452c8e8f14064e6c1f64029875a292c005836307720eb4162845b13021e4ca6d400b8006036c00883ad005a00c4189800b19da00a4525400b804621d400880312bba210c016800301b60eb4002818b24b2002c5344031805a000c06d83ad076a001453a8da70e1e33e4302818b00da08c2016c011004621d41d683b5078600c459593590f1e1f8c67c803301aa037c0168dbc8067000c00283ad076a1f1c6a6403180060c241e180db0022008c43a83ad000a577413d8843163a2bcc8e4850f031600c430282150462078c9b887c7160d00c600180db058a0174002871f0d6a0102014c02310ea14d4162805d05f6397438787810c0a4704a3d869c80070044011887506c60ee41d682c5076a000c61e8c3b2bba09ec4218ac90f060f0c0fa8443097a3a2c22d807c8007008c43a84b300220d8c1dc83ad058a01741da800500620f0c0148dd116560be4a4a9359013203bc6d3878f239250146de8351049e06141dd899d02ea000c845403180220eb41da8031014629d2018c01106c60ee41d682c5076a00a401b8dd08053028c008c02310ea0ee41d683b5000a00440188ca51802328c01480db078628dc639818b10d2496415187e680630044011887506c60ee41d682c5076a12cc0188c3d187609ec56483c3088608bc22d8c2f001710340054031813e008c1b183ad058a01741da80050cea00c437982e922ea469412f87b90f360c0c0c5818322a500c61c381e1013e008c1b183b9075a0b1402e83b5000a0c7c0d180d904720d742b683bb02ce0d4407481068023002c0f7802310ea0d8c1dc83ad058a0ed401883c303ea00cc6528ca3146e10340088c9708b6326a019c3c306c60ee41d682c5076a00cc53a8dd12bd21db41544033864a027c0f783c303ea008c43a83b9075a001436e803314e601ec259803500764b74063403b87720eb4011887506c60b1402e9071118e0b241a88dba806b0ee41d6840d1b4900ce01188750a6607bc1b183ad058a0174206803300fa024c53484b320d61c24aa94033804621d436e809f03de07d41b182c500ba12cc008803306a20eec46380c522ea00e408a403383de0eb4162805d007629b43c08ea12382181439a86470d3900c6011887507720eb4162805d076a059c014803116522cac0fe82f900bd00c61d681670136008c43a83b9075a0b1402e83b51b9237446d082f9081a1e3c6d391c90086109a014c02310ea0eb41da8ca504f62b7a011c3b9075a0ed401180db013e002c0198029078600d456f928d03d2509c206878f192e47240189405193500d601183b5075a00a41e180330016036c0248b2b187a00d429d85652a3d012601483c30016008c06d83ad067a412c5644035805200cc01180db075a0ed431380311b7900a6019802301b60d8c1dc83ad058a0ed4014803514ea30f401bd4952bd20aa2014c0330016008c04f83ad146e1034af48c970052) (q (ReplayFast.packedGroup 6 0xc9c46f83c7003a0d841d583770dae0fc43948035026600e43248044806b08242954015800a0ecc09680c7008640940718015098d00b60138033000a00dc007812d08e20f641d9802500220cec0638043082212fc1bb86cf082e0432013c033000a00dc8f1800f004604b423883d9004a12ac980833b018e1412011c3d90046000a007c037000a04b423883d9004a00440138417006a003c0a982cf02ed003e0088417007204b401684ab001d00e612e8c30805b004420b801f063612ec0168c4d00f63f5201ac005004a00dc01391e3025a11c41ec8715008e0c94019815d046605c40748107060e2d2a019c011082e0014096847101f63502016c25d1865009e016802e804b00440408005076618e48f8830b0e2a004409683d908e2478c0198035004e0fc44ca81db08ba021c0bd94b108ca09ac353836d02d21bc40b68024804f478c1ec8817076e009c04380bb02f610ec25080bd02ea039407680b0806b0c2c019847107b218e48f88715006a009c05d80cd0071009e029802702f500e61ec808702f605c201ac47107b218e48f8871507e2076c11b81cd030a021c1b6810902d20e5400980e902aa1b42019c3d90151001601a8083006600dcaf48005176257a40028cf110d2350a019c011025a00cc01a8ba3010a00140404035806a004201bc081002100ce0088033254200d620b8db0806730ccaf48c3a802300cc00880772bd200da019c0330766027c0088077035e00d442287850aee01e403681350972505403740358012004403b81af006601c428687e500da00d4355807d0316049c185832104fe03ec857804b2ad618fa01ac4dd00f900ce1d9809f002201dc09680f30aee06bc3c087e90f624704286807d00da09fc01986ab04ce57740758f3700dd00ce004807106421c4c02f84311a8e03ec0d1809500de031c1898199065100be1a883eb039500a636383a90bf60fac1a8889903f200e432d4011802206c425c401180120fac038812d002200141a8803703ee0ecc04f84b9035e01b444c8aa50d8e03e402f812f09fe07e4825808b00de069c12a40118082103425c4009829200240968167005e06c401780db015e0024017809b02420f440088713062a1be43bc86530c9e1e3c01482fb05a6081a014c02f013600447dc86d70ef2191c19e83a1015e01fc01d85f5038900461c780af001209a400295e901310026008838f00121c02008c009015e0174004802f029202bc069809b00a2023c7dc86d70ef2191c2fa81bc8013059400488b5002200bc6d087910ee21e3c07784b30a76048420b803300ee10b41fc88f28023002401a8011005e052401481b10106093c4ce8101069500a645a80ef09660ecc0b2802f013605240d8808301220fac014835108920b5c100908b132a4a540558909016d00460178417011d00260578035016a02cc178864706c61bac0b28717024a00bc04d81490362020c005806526fe00441b08009078e0074075809c80cb278c19a8064816702bc05940b5806a02bc0a480ab01660bc4121806d024a0892059c16500f902be20b802e806b05940178417013e00bc20b80830362026c3bc808f006a00540d7831f005e026c6e488b51f721b5c3bc86470456068c05793ed133102be0a49283024a002c0119295128902a61a880230d86000c0ef4091829205949bf80d501de12cc04883631fe641143c880bf2bdd029e1b190ea812305941b1937f016a4112044c10303ad0196226806c806709ec04f83b3006d00be032802f0066059409f4033805e01940b28a17071e2a54af08a5f19ae28f2017c4b901061c0401781050e3a05240198089086602cc0004089806601940e48cef0e02041438e802f053e30c418280df281e01e404486b528ca3502044c2f90e42209c41882cb236900ce0178c3104ba041417c871d053e01940a482cf1b52501435d8831175e1fa40198089039214dc077947d1a8226446774089811233ba019c0ab008e25fc01980a9216502265d780891b6608ac6a040898e022ebc38b80911a8100be017814902ce0194017813f011228f4af080a6811300bc0328089014f0e3c54a408984c60c64032802f216a297c0d18a16805f059425c8165005e041438e8034805f1c5c0b2802f02ca35040b2810f01a21e3c8e480cb06460524055810512fe029c044808108b20e7c05786e906c64332053cd9b0c1e143c5d7871f19de062c35a80a6821f0c4464c40d18196052405581651d961aac17880d101061bac178832302ca02241b1839f015e17240c4801125721282017c02f1a8104160878105022201940a481c907660dfa088c4b9076636ccaf08c9900ca29ac6a08715175e02446774105821e36c2059c351186e1bd4082937f01660fc2087c06507420594549406591021294032810f094a0194440812b022a35bc66b8be2821f0e3c71540659102043c036816110aa0e3c032410f821e2204252811125422e8c62280050002015413d838f18ad0446440810f094a04e409d82f71e2e1e043c5883d27fe35bc18b838f066638ac0b58c09022104eeaf48c54827305f462692a11c2904ce04f825d1879043e252810f026604e409d813d17ea112c68f413d80ca38ac5d18df8827704ec09581151c5504ee09d804102ae082c032413b974604546fc4139821e0e3c099c4b91b362e8c6d84117832a) (ReplayFast.packedGroup 6 0x3c001817728ee4a54008831a802b0014197833306c600340078003083201640bb831b28ee4a52006c009001a003c00283a101aa0594074806d160627dc00084b70b562bda008c00302ee4a5405f80c320b500360078003000a21d4259816506c60ccc1bc86d502ee4a5400f831a80170594002400380060044006848b0009000e002838f02ca001400182fd0022005400b83d9001a002c1d080e3255603341408327003a02947d7836b102e020c37880c105a900460048015002e0f64007800d087a000c02d800500160e840b2802100220bf400d94650542267c16f8283249a062c2b38f6b037e14141c8825d04b64bac1258ac2802f0024007800d087a12ec002800b0742005c01283db014e0024002800f0016005c0128165001a123a00bc005001e000c0b2800d00164c4c07482fd003a008a006c00b002a003416b83510105003600a800300b6002c007800d2626032492584450d660d541d58017088d003600a83eb0782000c02d82a5000a002c0078165065e0e3c1998331004e0074070802b001a0a141a8937105720ad40ec8875066e256c8184027800e0764222401d84fe015c4144003800a005400789d9003a0fac0018803004e00a40b280e08053005400e83eb0006200c0058875000a059416b83512a2643dc1998336804f008c81c8828804b21440114021801200140b2800f087a12ec00583a107b6089c875401d8012003c00283a102ca10f44f995e91581002e00a800500420f6401389d90006002c0b280e28017008400a83d9004e000c0058025000a007491785a3271a0e3c03340278012009400a802107b2002c353800f000a007401486c902ca005c00680dd0502064c04681130126009a00bc4330782016c1528175005a005c1fd806a805b0dac37680ff021500a600281650012002c00e922f0b460014012800f002a00842378509071e07949c685612672025c21e84bb07b20044955806906e1009600283a1000a0594010801507b2001400580250006149c35384330052118c1c786f1062e23dc078809704361b543fd82b5038602c4036402180160014010801d071e14b2014c3a125f90086004801500420fac002800b083e0c5c353800f074209fc36483bd105204044019313001a04a421b84a30326059408983c500c20c34013c131019e1332010c0050016107c353802500420ef44144021800a002c01282fd083e1a9c00782ab26260e8495a400b801e00141c7800b000e0c5c01080270202200c9898129050a0adc0d5881f271a0092013c021000a003c1c7800b000e12d40124021800a003c1c7800b000e008425a801507d60c5c1d082b91dd60d540184021802a003c0809313086e0804041400b801e00140058433088e115440b811d02ca0cbca1f80c901c21fec15b89850d92156c1cd80828017003c002800b02be11c2005c0090016003c21e84bb002a0f64002838f0c8a008425080a507621aa436581650666028c2cd837100210086004800505fa003c21e84bb002a0f6401f8063249a492c401826102ca4e2c08983b100224ad42b3917d018211fa005c015000a002c00e8645267212d448080f5004e05940718021103e4e32013c333000900961d08644803b0e840024015801e001400a8203003a008e1c78006803b4ae4002940b105202040364007800e00240db8b10802b00140b2800507420024007843d01020046004800f009257a403a400f82c60016007800500ba105c535400f8786002406c4005804600dc00e8015001e1aac2598005002204b41df8877004a009c01680290752181420b8da90a1a15dc3c091c11862134c01c819a805304b4002800f002a007401b83bf10ee1aac2598027004a004435a8029067100b60968005001e1aac2598037002a00741df8877004e00948f883430d6a00a64ba8576804f0fac1a8802911321b1c017834726020b5c2f6833b015900960028037003a0efc03c802f00f601e40088025082e30c2012c01d001e1aac00291f106861ad401282728047004420b8cee803b00442108005009a33b200ac01d002a00dc00786ab000a008c04191f101ce1ad413983428047020c00e802310ee049c00a800f0d5612cc00280270a1a035c216946104e61e043c387850d6a1fa43d787e50dc60d141078361005a30f40998cf91a9a0c1c1d4832104fe18140c0402d8a6a1bea013c037002a039c19c8010803b008c00a8083003a009403c803d006e003c3558005068a0d441598342804b00148f886b50c7200dc16382c1001e1aac08f802f036a0d0c1e3850d01ae20fc2288db2803b0bdc17a8877001e001438a8c0f16e2307c1a3801d07ee196c023942b0245008e1d98004802b00141d98037001e1aac2598005025a020c00a83eb069600bc1a885c3037248ec0fb81770e82045c0444015825a059c04180110672005400884171b6500763b28136802b003c3558005002214d420b8cef1a8203e4190834703ba0054075831d012a070464c823f026e088c4af40158dba14d4a3e81d10ee20b04a4c400f81060014008812d004a00dc238800f002a011c00e80fb082e350200ec32504da016c0e183d907660cec05e93010466028419388df065a0dac1d586f107e21cbc7184015800a00dc8f1800f00460f6401280110066009c0168095002a04b423883d907661c541b980bd018a))) (q (ReplayFast.packedGroup 2 0x1cc4fc8b1700022e8c2d58b0a80270024002833306c6002c00783a101aa000c92581ad00e627e42548b16801b003406e8389000a0cbc19982fd0742000c13f8015002212cc02a8433002e004c027811b0e0a1c3438587190e3600647488e811d1a06a407b401781fa0db40854011800a0cbc1998363001a) (q (ReplayFast.packedGroup 1 0x1419983630ae605c417f80072b36046405c400782c64d9a000c009001e002c000843d258e12ec008801280030024002800f071e0034003800b0742) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41184 : (runProg 6 (evenMask 217) (s41184,get4 s41184 0) p41184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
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
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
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
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h60 h64 h66 h72 h76 h80 h103 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41184 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,Z6809,(R u1 Z3 1)⟩,⟨Z1120,Z5067,Z1120,Z1120⟩,⟨(R u40 Z1987 40),(R Z5420 u32 32),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u113 Z2726 113),Z5803,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z267,Z4174,Z7049,Z267⟩,⟨(R u93 Z1286 93),Z5158,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2211,(R (R Z5521 u27 27) u32 32),Z2211,Z2211⟩,⟨(R u40 Z2850 40),Z6008,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R Z560 u76 76),Z4350,Z7323,(R Z560 u76 76)⟩,⟨(R u93 Z1530 93),(R Z5243 u26 26),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2330 45),(R Z5611 u26 26),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u60 Z3060 60),Z6244,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z883,(R Z4547 u32 32),Z7679,Z883⟩,⟨Z1820,(R Z5330 u20 20),Z1820,Z1820⟩,⟨(R u49 Z2524 49),(R Z5700 u27 27),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,Z6543,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,Z6864,(R u1 Z41 1)⟩,⟨Z1154,(R Z5089 u26 26),Z1154,Z1154⟩,⟨(R u40 (R u8 Z2046 8) 40),(R Z5444 u27 27),(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,⟨Z2764,(R Z5828 u103 103),Z2764,Z2764⟩⟩,⟨⟨Z340,(R Z4211 u32 32),Z7093,Z340⟩,⟨(R Z1357 u92 92),Z5183,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2239,(R Z5538 u32 32),Z2239,Z2239⟩,⟨(R u49 Z2895 49),Z6054,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4408,Z7499,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1591 93),(R Z5261 u32 32),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2362 109),(R (R Z5631 u26 26) u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3180 u64 64),Z6352,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z4592 u103 103),Z7819,(R (R Z960 u20 20) u27 27)⟩,⟨(R u40 Z1836 40),(R (R Z5357 u20 20) u27 27),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2556 113),(R Z5720 u32 32),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3496,Z6584,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,Z6918,(R u65 Z117 65)⟩,⟨Z1187,Z5110,Z1187,Z1187⟩,⟨Z2136,Z5471,Z2136,Z2136⟩,⟨Z2784,Z5858,Z2784,Z2784⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),(R Z4254 u20 20),Z7152,(R u40 (R u8 Z369 8) 40)⟩,⟨(R u29 Z1468 29),(R Z5206 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z5562 u103 103),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z2982,Z6114,Z2982,Z2982⟩⟩,⟨⟨(R u80 Z711 80),(R Z4466 u26 26),Z7533,(R u80 Z711 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5281,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2411 109),(R (R (R Z5655 u27 27) u32 32) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u128 Z3243 128),Z6424,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z1019,(R Z4643 u103 103),Z1019,Z1019⟩,⟨Z1868,(R Z5375 u20 20),Z1868,Z1868⟩,⟨(R u113 Z2603 113),(R Z5739 u32 32),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3595,Z6668,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R Z4139 u26 26),Z6978,(R (R Z190 u66 66) u72 72)⟩,⟨Z1228,(R Z5133 u27 27),Z1228,Z1228⟩,⟨Z2179,Z5495,Z2179,Z2179⟩,⟨Z2820,Z5974,Z2820,Z2820⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),(R Z4306 u20 20),Z7212,(R (R Z506 u66 66) u76 76)⟩,⟨(R u93 Z1490 93),Z5225,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),Z5586,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3037,Z6160,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z807 80),(R Z4516 u32 32),Z7643,(R u80 Z807 80)⟩,⟨Z1765,Z5302,Z1765,Z1765⟩,⟨(R u113 Z2507 113),(R Z5675 u27 27),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 (R Z3316 u124 124) 128),Z6468,(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨(R u93 Z1070 93),Z4714,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1957,(R (R Z5393 u20 20) u103 103),Z1957,Z1957⟩,⟨Z2666,Z5772,Z2666,Z2666⟩,⟨Z3707,Z6734,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3769,Z6839,(R u65 Z26 65)⟩,⟨Z1133,Z5072,Z1133,Z1133⟩,⟨(R u40 Z2032 40),Z5426,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2742,Z5810,Z2742,Z2742⟩⟩,⟨⟨Z293,Z4184,Z7059,Z293⟩,⟨(R u93 Z1299 93),Z5163,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2221,(R Z5525 u27 27),Z2221,Z2221⟩,⟨(R u40 Z2859 40),Z6016,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u12 Z567 12),Z4364,Z7339,(R u12 Z567 12)⟩,⟨(R u93 Z1534 93),(R Z5248 u27 27),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2334 45),(R Z5616 u26 26),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u60 (R u28 Z3067 28) 60),Z6258,(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨(R Z908 u26 26),Z4556,Z7734,(R Z908 u26 26)⟩,⟨(R u40 Z1824 40),(R Z5336 u20 20),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2528 49),(R Z5707 u27 27),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3456,Z6550,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3856,Z6887,Z88⟩,⟨Z1169,Z5095,Z1169,Z1169⟩,⟨(R u40 Z2051 40),(R Z5449 u27 27),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2772,(R Z5834 u103 103),Z2772,Z2772⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4223 u103 103),Z7108,(R (R Z349 u72 72) u103 103)⟩,⟨Z1401,Z5189,Z1401,Z1401⟩,⟨Z2243,Z5544,Z2243,Z2243⟩,⟨(R u113 Z2927 113),Z6066,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4426 u26 26) u32 32),Z7506,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1595 93),(R Z5266 u32 32),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2382,(R Z5638 u26 26),Z2382,Z2382⟩,⟨(R u128 Z3195 128),Z6368,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z970,Z4608,Z7825,Z970⟩,⟨Z1847,(R (R Z5362 u20 20) u27 27),Z1847,Z1847⟩,⟨Z2575,(R (R Z5725 u32 32) u103 103),Z2575,Z2575⟩,⟨Z3506,Z6596,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,Z6930,(R u65 Z127 65)⟩,⟨Z1195,(R (R Z5115 u26 26) u27 27),Z1195,Z1195⟩,⟨Z2157,Z5476,Z2157,Z2157⟩,⟨Z2795,Z5865,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4272 u20 20) u32 32),Z7159,(R u65 Z434 65)⟩,⟨(R u29 Z1473 29),(R Z5211 u32 32),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2273,Z5568,Z2273,Z2273⟩,⟨Z2992,Z6124,Z2992,Z2992⟩⟩,⟨⟨Z724,(R (R Z4472 u27 27) u32 32),Z7537,Z724⟩,⟨Z1734,(R Z5286 u103 103),Z1734,Z1734⟩,⟨(R u109 Z2424 109),(R (R Z5659 u27 27) u32 32),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 Z3294 128),Z6432,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z1027,Z4656,Z1027,Z1027⟩,⟨(R u109 Z1905 109),(R Z5380 u20 20),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2613 113),(R Z5745 u32 32),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3633,Z6692,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z218,(R Z4147 u32 32),Z7005,Z218⟩,⟨Z1234,(R Z5139 u32 32),Z1234,Z1234⟩,⟨Z2183,Z5501,Z2183,Z2183⟩,⟨(R Z2834 u103 103),Z5982,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),(R Z4318 u26 26),Z7274,(R (R Z511 u66 66) u76 76)⟩,⟨(R u93 Z1494 93),Z5230,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),(R (R Z5596 u26 26) u27 27),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3043,Z6184,Z3043,Z3043⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4521 u32 32) u103 103),Z7655,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1791,Z5308,Z1791,Z1791⟩,⟨(R u113 Z2511 113),(R (R Z5680 u27 27) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3320,Z6476,Z3320,Z3320⟩⟩,⟨⟨(R u93 Z1083 93),Z4719,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1969,(R Z5399 u20 20),Z1969,Z1969⟩,⟨(R Z2675 u124 124),Z5782,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3716,Z6752,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3794,Z6844,(R u65 Z30 65)⟩,⟨Z1140,(R (R Z5077 u20 20) u32 32),Z1140,Z1140⟩,⟨(R u40 (R u8 Z2037 8) 40),(R Z5433 u26 26),(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,⟨Z2749,(R Z5818 u103 103),Z2749,Z2749⟩⟩,⟨⟨(R Z298 u66 66),Z4194,Z7082,(R Z298 u66 66)⟩,⟨Z1343,(R Z5168 u103 103),Z1343,Z1343⟩,⟨Z2229,(R Z5530 u27 27),Z2229,Z2229⟩,⟨(R u128 Z2871 128),Z6024,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u12 Z574 12),Z4384,Z7390,(R u12 Z574 12)⟩,⟨(R u29 Z1567 29),(R Z5252 u27 27),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2338 45),(R Z5620 u26 26),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6272,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z927,Z4564,Z7748,Z927⟩,⟨Z1828,(R (R Z5342 u20 20) u26 26),Z1828,Z1828⟩,⟨(R u49 Z2532 49),(R Z5711 u32 32),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3463,Z6560,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3873,Z6895,(R u1 Z99 1)⟩,⟨Z1175,Z5100,Z1175,Z1175⟩,⟨(R u45 Z2096 45),(R (R Z5456 u32 32) u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2776,Z5843,Z2776,Z2776⟩⟩,⟨⟨(R u8 Z354 8),Z4235,Z7114,(R u8 Z354 8)⟩,⟨Z1405,(R (R Z5196 u20 20) u27 27),Z1405,Z1405⟩,⟨(R u12 Z2249 12),(R Z5551 u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2939 113),Z6080,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z689,(R Z4436 u26 26),Z7510,Z689⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5271,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2386 45),(R Z5643 u26 26),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3209,Z6384,Z3209,Z3209⟩⟩,⟨⟨Z980,(R Z4625 u103 103),Z7835,Z980⟩,⟨Z1854,(R (R Z5366 u20 20) u32 32),Z1854,Z1854⟩,⟨(R u49 Z2579 49),(R (R Z5730 u32 32) u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3536,Z6636,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z139,Z4124,Z6950,Z139⟩,⟨Z1199,(R Z5122 u26 26),Z1199,Z1199⟩,⟨Z2162,(R Z5483 u103 103),Z2162,Z2162⟩,⟨Z2802,Z5954,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z447 65),(R Z4278 u20 20),Z7174,(R u65 Z447 65)⟩,⟨(R u29 Z1477 29),Z5215,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5573,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2996 u124 124),Z6136,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4492 u27 27),Z7549,(R Z748 u16 16)⟩,⟨Z1749,(R Z5291 u103 103),Z1749,Z1749⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R Z5664 u27 27) u103 103),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 Z3304 128),Z6444,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R Z1036 u92 92),Z4694,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1924,(R Z5384 u20 20),Z1924,Z1924⟩,⟨(R u113 Z2617 113),(R Z5752 u32 32),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3642,Z6714,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4159 u103 103),Z7020,(R u65 Z232 65)⟩,⟨Z1242,(R Z5144 u32 32),Z1242,Z1242⟩,⟨Z2187,(R (R Z5509 u26 26) u27 27),Z2187,Z2187⟩,⟨(R Z2838 u103 103),Z5992,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z550,(R Z4327 u32 32),Z7308,Z550⟩,⟨(R u93 Z1498 93),(R (R Z5235 u26 26) u27 27),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),(R (R Z5601 u26 26) u32 32),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3047 u124 124),Z6200,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4527 u32 32),Z7669,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1811,(R (R Z5316 u20 20) u32 32),Z1811,Z1811⟩,⟨(R u113 Z2515 113),(R Z5688 u27 27),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3333,Z6484,Z3333,Z3333⟩⟩,⟨⟨Z1099,Z4732,Z1099,Z1099⟩,⟨(R Z1973 u104 104),(R Z5406 u20 20),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2679 u124 124),(R Z5790 u103 103),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3724,Z6767,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3816,Z6851,(R u1 Z37 1)⟩,⟨Z1145,(R Z5083 u20 20),Z1145,Z1145⟩,⟨(R u40 Z2041 40),(R Z5438 u26 26),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2754,(R Z5823 u103 103),Z2754,Z2754⟩⟩,⟨⟨(R u8 Z308 8),Z4199,Z7088,(R u8 Z308 8)⟩,⟨Z1353,Z5176,Z1353,Z1353⟩,⟨Z2235,(R (R Z5534 u32 32) u103 103),Z2235,Z2235⟩,⟨(R u128 Z2881 128),Z6036,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4401,Z7494,(R u28 (R u12 Z581 12) 28)⟩,⟨(R u93 Z1581 93),(R Z5257 u27 27),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2358 109),(R (R Z5625 u26 26) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6280,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z936,Z4584,Z7777,Z936⟩,⟨Z1832,(R (R (R Z5352 u20 20) u27 27) u32 32),Z1832,Z1832⟩,⟨(R u113 Z2552 113),(R Z5716 u32 32),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3488,Z6576,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3877,Z6903,(R u1 Z103 1)⟩,⟨Z1180,Z5105,Z1180,Z1180⟩,⟨(R u109 Z2121 109),(R Z5460 u32 32),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2780,Z5849,Z2780,Z2780⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z4246,Z7135,(R u40 (R u8 Z360 8) 40)⟩,⟨(R Z1409 u92 92),(R (R Z5200 u20 20) u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u12 Z2257 12),Z5557,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u60 Z2957 60),Z6092,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4451 u26 26),Z7527,(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5277 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2396 45),(R Z5649 u26 26),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3234 u64 64),Z6404,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z986,(R Z4632 u103 103),Z986,Z986⟩,⟨Z1864,(R (R Z5371 u20 20) u32 32),Z1864,Z1864⟩,⟨(R u49 Z2589 49),(R Z5734 u32 32),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3546,Z6654,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4132,Z6973,(R u12 (R u8 Z159 8) 12)⟩,⟨Z1205,(R (R Z5127 u27 27) u32 32),Z1205,Z1205⟩,⟨Z2175,Z5489,Z2175,Z2175⟩,⟨Z2810,Z5962,Z2810,Z2810⟩⟩,⟨⟨Z491,(R Z4294 u20 20),Z7203,Z491⟩,⟨(R u93 Z1486 93),Z5220,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2300 45),Z5579,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3000 60),Z6150,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4511 u27 27),Z7559,(R u80 Z758 80)⟩,⟨Z1759,Z5296,Z1759,Z1759⟩,⟨(R u49 Z2491 49),(R Z5670 u27 27),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z6460,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨(R Z1040 u92 92),Z4704,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u40 Z1937 40),(R Z5389 u20 20),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2651 u20 20),(R Z5763 u103 103),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3651,Z6722,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z247,Z4167,Z7037,Z247⟩,⟨(R Z1253 u72 72),Z5152,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2198,(R (R Z5513 u26 26) u103 103),Z2198,Z2198⟩,⟨(R u40 Z2843 40),Z6001,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z556,Z4336,Z7314,Z556⟩,⟨(R u29 Z1509 29),(R (R Z5239 u26 26) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2325 109),(R (R Z5607 u26 26) u32 32),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3051,Z6220,Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4536 u32 32),Z7674,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1815,(R Z5322 u20 20),Z1815,Z1815⟩,⟨(R u113 Z2519 113),(R Z5694 u27 27),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3392,Z6534,Z3392,Z3392⟩⟩,⟨⟨Z1114,(R Z5061 u27 27),Z1114,Z1114⟩,⟨(R u40 Z1978 40),(R Z5413 u20 20),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2713 113),(R Z5795 u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3741,Z6777,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z6820,(R u1 Z18 1)⟩,⟨Z1127,Z5068,Z1127,Z1127⟩,⟨Z1989,Z5422,Z1989,Z1989⟩,⟨Z2731,Z5805,Z2731,Z2731⟩⟩,⟨⟨Z281,Z4175,Z7054,Z281⟩,⟨(R u93 Z1287 93),Z5159,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2212,(R Z5522 u27 27),Z2212,Z2212⟩,⟨(R u40 Z2852 40),Z6010,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R Z561 u76 76),Z4352,Z7328,(R Z561 u76 76)⟩,⟨(R u93 Z1531 93),(R Z5245 u26 26),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2331 45),(R Z5612 u26 26),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u60 (R u28 Z3061 28) 60),Z6246,(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R Z4548 u32 32),Z7680,(R (R Z905 u20 20) u26 26)⟩,⟨Z1821,(R Z5331 u20 20),Z1821,Z1821⟩,⟨(R u49 Z2525 49),(R Z5701 u27 27),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3452,Z6544,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,Z6865,(R u1 Z42 1)⟩,⟨Z1155,(R Z5091 u32 32),Z1155,Z1155⟩,⟨(R u40 (R u8 Z2048 8) 40),(R Z5445 u27 27),(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,⟨Z2768,(R Z5830 u103 103),Z2768,Z2768⟩⟩,⟨⟨Z343,Z4215,Z7095,Z343⟩,⟨Z1358,Z5185,Z1358,Z1358⟩,⟨Z2240,(R Z5540 u32 32),Z2240,Z2240⟩,⟨(R u49 Z2901 49),Z6056,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4414,Z7502,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1592 93),(R Z5262 u32 32),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2363 109),(R Z5633 u26 26),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3181 u64 64),Z6354,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z967,Z4596,Z7820,Z967⟩,⟨(R u40 Z1837 40),(R (R Z5358 u20 20) u27 27),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2557 113),(R Z5721 u32 32),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3498,Z6586,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,Z6920,(R u65 Z118 65)⟩,⟨Z1190,Z5111,Z1190,Z1190⟩,⟨Z2150,Z5472,Z2150,Z2150⟩,⟨Z2785,Z5859,Z2785,Z2785⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),(R (R Z4262 u20 20) u26 26),Z7154,(R u40 (R u8 Z372 8) 40)⟩,⟨(R u29 Z1470 29),Z5208,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z5564 u103 103),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z2989,Z6118,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z712 80),(R Z4467 u26 26),Z7534,(R u80 Z712 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5283,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2412 109),(R (R Z5656 u27 27) u32 32),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3263,Z6426,Z3263,Z3263⟩⟩,⟨⟨Z1021,(R Z4644 u103 103),Z1021,Z1021⟩,⟨(R Z1869 u104 104),(R Z5376 u20 20),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2604 113),(R Z5741 u32 32),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3613,Z6674,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z4143 u27 27),Z6979,(R (R Z191 u66 66) u76 76)⟩,⟨Z1229,(R Z5134 u27 27),Z1229,Z1229⟩,⟨Z2180,Z5497,Z2180,Z2180⟩,⟨Z2822,Z5976,Z2822,Z2822⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R Z4308 u20 20),Z7231,(R (R Z507 u66 66) u76 76)⟩,⟨(R u93 Z1491 93),(R Z5227 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),(R (R (R Z5587 u26 26) u27 27) u32 32),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3038,Z6162,Z3038,Z3038⟩⟩,⟨⟨(R u80 Z813 80),(R Z4518 u32 32),Z7645,(R u80 Z813 80)⟩,⟨Z1786,Z5303,Z1786,Z1786⟩,⟨(R u113 Z2508 113),(R Z5676 u27 27),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3317,Z6470,Z3317,Z3317⟩⟩,⟨⟨(R u93 Z1076 93),Z4715,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1960,(R (R Z5395 u20 20) u103 103),Z1960,Z1960⟩,⟨Z2667,Z5773,Z2667,Z2667⟩,⟨Z3708,Z6736,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3771,Z6841,(R u65 Z27 65)⟩,⟨Z1134,(R Z5073 u20 20),Z1134,Z1134⟩,⟨(R u40 Z2033 40),Z5429,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2743,Z5812,Z2743,Z2743⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),Z4186,Z7061,(R (R Z294 u66 66) u72 72)⟩,⟨Z1304,Z5164,Z1304,Z1304⟩,⟨Z2223,(R Z5526 u27 27),Z2223,Z2223⟩,⟨Z2867,Z6018,Z2867,Z2867⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4368,Z7341,(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1535 93),(R Z5249 u27 27),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2335 45),(R (R Z5617 u26 26) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u60 (R u28 Z3068 28) 60),Z6260,(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩⟩,⟨⟨Z920,(R Z4558 u103 103),Z7735,Z920⟩,⟨(R u40 Z1825 40),(R Z5338 u20 20),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2529 49),(R Z5708 u32 32),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3458,Z6552,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,Z6889,(R u1 Z90 1)⟩,⟨Z1170,Z5096,Z1170,Z1170⟩,⟨Z2083,(R Z5453 u27 27),Z2083,Z2083⟩,⟨Z2773,(R Z5837 u103 103),Z2773,Z2773⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4224 u103 103),Z7109,(R (R Z350 u72 72) u103 103)⟩,⟨Z1402,Z5192,Z1402,Z1402⟩,⟨(R u60 Z2245 60),Z5547,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u113 Z2928 113),Z6068,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4427 u26 26) u32 32),Z7507,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1604,(R Z5267 u32 32),Z1604,Z1604⟩,⟨(R u45 Z2383 45),(R Z5639 u26 26),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3196 128),Z6376,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z971,Z4614,Z7828,Z971⟩,⟨Z1848,(R (R Z5363 u20 20) u32 32),Z1848,Z1848⟩,⟨(R u49 Z2576 49),(R (R Z5726 u32 32) u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3527,Z6630,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3910 u20 20),Z6946,(R u65 Z128 65)⟩,⟨Z1196,(R (R Z5116 u26 26) u32 32),Z1196,Z1196⟩,⟨Z2158,Z5479,Z2158,Z2158⟩,⟨Z2796,Z5868,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z440 65),(R Z4274 u20 20),Z7160,(R u65 Z440 65)⟩,⟨(R u29 Z1474 29),Z5212,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2279,Z5570,Z2279,Z2279⟩,⟨(R Z2993 u124 124),Z6130,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4474 u27 27),Z7546,(R Z745 u16 16)⟩,⟨Z1735,(R Z5287 u103 103),Z1735,Z1735⟩,⟨(R Z2433 u103 103),(R (R Z5661 u27 27) u32 32),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u128 Z3298 128),Z6434,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z1028,Z4660,Z1028,Z1028⟩,⟨(R u109 Z1906 109),(R Z5381 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2614 113),(R Z5746 u32 32),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3635,Z6696,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4148 u32 32),Z7016,(R u65 Z221 65)⟩,⟨Z1236,(R (R Z5140 u32 32) u103 103),Z1236,Z1236⟩,⟨Z2184,Z5502,Z2184,Z2184⟩,⟨Z2835,Z5984,Z2835,Z2835⟩⟩,⟨⟨Z512,(R Z4320 u26 26),Z7275,Z512⟩,⟨(R u93 Z1495 93),Z5231,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),(R (R Z5598 u26 26) u32 32),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3044,Z6186,Z3044,Z3044⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4522 u32 32) u103 103),Z7656,(R u80 (R Z826 u76 76) 80)⟩,⟨Z1799,Z5309,Z1799,Z1799⟩,⟨(R u113 Z2512 113),(R (R Z5682 u27 27) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,Z6478,Z3327,Z3327⟩⟩,⟨⟨(R u93 Z1088 93),Z4720,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1970,(R Z5402 u20 20),Z1970,Z1970⟩,⟨(R Z2676 u124 124),Z5784,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3718,Z6757,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3799,Z6845,(R u65 Z31 65)⟩,⟨Z1142,(R Z5078 u20 20),Z1142,Z1142⟩,⟨(R u40 Z2038 40),(R Z5434 u26 26),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2750,(R Z5819 u103 103),Z2750,Z2750⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),Z4195,Z7083,(R (R Z299 u66 66) u72 72)⟩,⟨Z1350,(R Z5170 u103 103),Z1350,Z1350⟩,⟨Z2230,(R Z5531 u27 27),Z2230,Z2230⟩,⟨Z2873,Z6030,Z2873,Z2873⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R Z4390 u103 103),Z7489,(R u28 (R u12 Z575 12) 28)⟩,⟨(R u29 Z1568 29),(R Z5253 u27 27),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2339 45),(R Z5621 u26 26),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6274,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z932 u66 66),Z4568,Z7749,(R Z932 u66 66)⟩,⟨(R u40 Z1829 40),(R (R Z5343 u20 20) u26 26),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2549 113),(R Z5712 u32 32),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3464,Z6564,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,Z6896,(R u1 Z100 1)⟩,⟨Z1177,Z5101,Z1177,Z1177⟩,⟨(R u109 Z2110 109),(R Z5457 u32 32),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2777,Z5845,Z2777,Z2777⟩⟩,⟨⟨(R u8 Z356 8),Z4236,Z7115,(R u8 Z356 8)⟩,⟨Z1406,(R (R Z5197 u20 20) u32 32),Z1406,Z1406⟩,⟨(R u60 (R u12 Z2252 12) 60),Z5553,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z2942,Z6082,Z2942,Z2942⟩⟩,⟨⟨(R Z692 u16 16),(R Z4442 u26 26),Z7522,(R Z692 u16 16)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5273,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u45 Z2393 45),(R Z5645 u26 26),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3211,Z6388,Z3211,Z3211⟩⟩,⟨⟨Z981,(R Z4628 u103 103),Z7840,Z981⟩,⟨Z1858,(R (R Z5367 u20 20) u32 32),Z1858,Z1858⟩,⟨(R u49 Z2586 49),(R (R Z5731 u32 32) u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3538,Z6640,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z141,(R Z4126 u20 20),Z6952,Z141⟩,⟨Z1200,(R Z5123 u26 26),Z1200,Z1200⟩,⟨Z2166,(R Z5484 u103 103),Z2166,Z2166⟩,⟨Z2804,Z5956,Z2804,Z2804⟩⟩,⟨⟨Z455,(R Z4280 u20 20),Z7176,Z455⟩,⟨(R u29 Z1483 29),Z5216,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5575,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z2997,Z6144,Z2997,Z2997⟩⟩,⟨⟨(R u80 Z755 80),(R Z4494 u27 27),Z7550,(R u80 Z755 80)⟩,⟨Z1750,Z5292,Z1750,Z1750⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z5666 u27 27),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3305 128),Z6454,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨(R Z1037 u92 92),Z4696,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u40 Z1925 40),(R Z5385 u20 20),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2626,(R Z5753 u103 103),Z2626,Z2626⟩,⟨Z3644,Z6715,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4160 u103 103),Z7024,(R u65 Z233 65)⟩,⟨Z1245,(R Z5146 u32 32),Z1245,Z1245⟩,⟨Z2188,(R (R Z5510 u26 26) u32 32),Z2188,Z2188⟩,⟨(R Z2839 u103 103),Z5993,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z551,(R Z4328 u32 32),Z7310,Z551⟩,⟨(R u93 Z1499 93),(R (R Z5236 u26 26) u32 32),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),(R (R Z5603 u26 26) u32 32),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3048 u124 124),Z6208,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4531 u32 32),Z7670,(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1812 u103 103),(R Z5317 u20 20),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2516 113),(R Z5691 u27 27),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3335,Z6486,Z3335,Z3335⟩⟩,⟨⟨Z1107,(R Z5057 u20 20),Z1107,Z1107⟩,⟨(R Z1974 u104 104),(R Z5408 u20 20),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2680 u124 124),(R Z5791 u103 103),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3733,Z6770,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3818,Z6852,(R u1 Z38 1)⟩,⟨Z1146,(R Z5084 u20 20),Z1146,Z1146⟩,⟨(R u40 (R u8 Z2043 8) 40),(R Z5439 u26 26),(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,⟨Z2755,(R Z5824 u103 103),Z2755,Z2755⟩⟩,⟨⟨(R u8 Z309 8),(R Z4202 u26 26),Z7089,(R u8 Z309 8)⟩,⟨(R Z1354 u92 92),Z5178,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2236,(R Z5535 u32 32),Z2236,Z2236⟩,⟨(R u128 Z2884 128),Z6046,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4402,Z7495,(R u28 (R u12 Z585 12) 28)⟩,⟨(R u93 Z1582 93),(R Z5258 u32 32),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2359 109),(R (R Z5627 u26 26) u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6284,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),Z4587,Z7783,(R (R Z957 u20 20) u27 27)⟩,⟨Z1833,(R (R Z5353 u20 20) u27 27),Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R (R Z5717 u32 32) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3489,Z6578,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,Z6905,(R u1 Z104 1)⟩,⟨Z1181,Z5106,Z1181,Z1181⟩,⟨(R u109 Z2122 109),(R Z5462 u32 32),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2781,Z5852,Z2781,Z2781⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z4247,Z7138,(R u40 (R u8 Z363 8) 40)⟩,⟨(R Z1410 u92 92),(R Z5201 u20 20),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z5559 u103 103),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u60 Z2958 60),Z6096,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4452 u26 26),Z7528,(R u80 Z708 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5278,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2397 45),(R Z5652 u26 26),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3235 u64 64),Z6410,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z988,(R Z4635 u103 103),Z988,Z988⟩,⟨(R Z1865 u104 104),(R (R Z5372 u20 20) u32 32),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2590 49),(R Z5736 u32 32),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3559,Z6656,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z177,Z4134,Z6975,Z177⟩,⟨(R u8 Z1211 8),(R Z5128 u27 27),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2176,Z5492,Z2176,Z2176⟩,⟨Z2812,Z5964,Z2812,Z2812⟩⟩,⟨⟨Z492,(R Z4296 u20 20),Z7206,Z492⟩,⟨(R u93 Z1487 93),Z5221,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2302 45),Z5580,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3004 60),Z6152,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4512 u27 27),Z7571,(R u80 Z759 80)⟩,⟨(R Z1761 u66 66),Z5297,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u49 Z2495 49),(R Z5671 u27 27),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u128 (R Z3312 u124 124) 128),Z6465,(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨(R Z1041 u92 92),Z4706,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u40 Z1940 40),(R (R Z5390 u20 20) u103 103),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2660,(R Z5764 u103 103),Z2660,Z2660⟩,⟨Z3680,Z6724,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4170,Z7039,(R u8 Z261 8)⟩,⟨Z1254,Z5153,Z1254,Z1254⟩,⟨Z2199,(R Z5515 u26 26),Z2199,Z2199⟩,⟨Z2844,Z6002,Z2844,Z2844⟩⟩,⟨⟨Z557,(R Z4338 u103 103),Z7315,Z557⟩,⟨(R u29 Z1510 29),(R Z5240 u26 26),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2326 109),(R Z5608 u26 26),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 Z3054 60),Z6224,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4538 u32 32),Z7675,(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1817 u103 103),(R Z5325 u20 20),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2521 113),(R Z5696 u27 27),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3393,Z6536,Z3393,Z3393⟩⟩,⟨⟨Z1116,Z5063,Z1116,Z1116⟩,⟨(R u40 Z1982 40),(R Z5414 u20 20),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u113 Z2714 113),Z5798,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3756,Z6794,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3765,Z6822,(R u65 Z24 65)⟩,⟨Z1128,Z5069,Z1128,Z1128⟩,⟨Z1996,Z5424,Z1996,Z1996⟩,⟨Z2734,Z5806,Z2734,Z2734⟩⟩,⟨⟨Z282,Z4176,Z7055,Z282⟩,⟨(R u93 Z1292 93),Z5160,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2213,(R Z5523 u27 27),Z2213,Z2213⟩,⟨Z2853,Z6012,Z2853,Z2853⟩⟩,⟨⟨(R Z562 u76 76),Z4356,Z7333,(R Z562 u76 76)⟩,⟨(R u93 Z1532 93),(R Z5246 u26 26),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2332 45),(R Z5613 u26 26),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u60 (R u28 Z3062 28) 60),Z6248,(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4550 u32 32),Z7682,(R Z906 u20 20)⟩,⟨Z1822,(R (R Z5332 u20 20) u103 103),Z1822,Z1822⟩,⟨(R u49 Z2526 49),(R Z5703 u27 27),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3454,Z6546,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,Z6876,(R u1 Z44 1)⟩,⟨Z1158,Z5093,Z1158,Z1158⟩,⟨(R u40 (R u8 Z2049 8) 40),(R (R Z5446 u27 27) u103 103),(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,⟨Z2769,(R Z5831 u103 103),Z2769,Z2769⟩⟩,⟨⟨(R Z347 u72 72),Z4219,Z7100,(R Z347 u72 72)⟩,⟨(R Z1359 u92 92),Z5186,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2241,(R Z5541 u32 32),Z2241,Z2241⟩,⟨(R u49 Z2908 49),Z6062,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4416,Z7503,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1593 93),(R Z5263 u32 32),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2364 109),(R Z5634 u26 26),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3182 u64 64),Z6356,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z968,Z4604,Z7821,Z968⟩,⟨Z1838,(R (R Z5359 u20 20) u27 27),Z1838,Z1838⟩,⟨(R u113 Z2558 113),(R Z5723 u32 32),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3500,Z6588,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,Z6925,(R u65 Z125 65)⟩,⟨Z1192,Z5113,Z1192,Z1192⟩,⟨Z2151,(R Z5473 u103 103),Z2151,Z2151⟩,⟨Z2786,Z5862,Z2786,Z2786⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z4268 u20 20) u27 27),Z7155,(R (R u8 Z374 8) u16 16)⟩,⟨(R u29 Z1471 29),(R Z5209 u26 26),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2269,(R Z5565 u103 103),Z2269,Z2269⟩,⟨Z2990,Z6120,Z2990,Z2990⟩⟩,⟨⟨Z715,(R (R Z4470 u27 27) u32 32),Z7535,Z715⟩,⟨Z1712,Z5284,Z1712,Z1712⟩,⟨(R u109 Z2420 109),(R (R Z5657 u27 27) u32 32),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3292 128),Z6428,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z1022,(R Z4647 u103 103),Z1022,Z1022⟩,⟨(R Z1870 u104 104),(R Z5377 u20 20),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2605 113),(R Z5742 u32 32),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3620,Z6676,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R Z4144 u27 27),Z6980,(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨Z1231,(R Z5137 u27 27),Z1231,Z1231⟩,⟨Z2181,Z5498,Z2181,Z2181⟩,⟨Z2828,Z5978,Z2828,Z2828⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4314,Z7234,(R (R Z509 u66 66) u76 76)⟩,⟨(R u93 Z1492 93),Z5228,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),(R (R Z5593 u26 26) u27 27),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3041,Z6164,Z3041,Z3041⟩⟩,⟨⟨(R u80 Z819 80),(R Z4519 u32 32),Z7649,(R u80 Z819 80)⟩,⟨Z1788,Z5305,Z1788,Z1788⟩,⟨(R u113 Z2509 113),(R Z5678 u27 27),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3318,Z6472,Z3318,Z3318⟩⟩,⟨⟨(R u93 Z1077 93),Z4716,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1967,(R (R Z5396 u20 20) u103 103),Z1967,Z1967⟩,⟨Z2670,Z5775,Z2670,Z2670⟩,⟨Z3710,Z6741,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,Z6842,(R u65 Z28 65)⟩,⟨Z1137,(R Z5074 u20 20),Z1137,Z1137⟩,⟨(R u40 (R u8 Z2034 8) 40),Z5430,(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,⟨Z2747,Z5813,Z2747,Z2747⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z4187,Z7064,(R (R Z295 u66 66) u72 72)⟩,⟨Z1341,(R Z5166 u103 103),Z1341,Z1341⟩,⟨Z2224,(R Z5527 u27 27),Z2224,Z2224⟩,⟨(R u128 Z2868 128),Z6020,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4376 u27 27),Z7356,(R u12 Z569 12)⟩,⟨(R u93 Z1536 93),(R (R Z5250 u27 27) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2336 45),(R Z5618 u26 26),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u60 (R u28 Z3072 28) 60),Z6266,(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩⟩,⟨⟨Z922,(R Z4559 u103 103),Z7736,Z922⟩,⟨Z1826,(R Z5339 u20 20),Z1826,Z1826⟩,⟨(R u49 Z2530 49),(R (R Z5709 u32 32) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3460,Z6554,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,Z6892,(R u1 Z91 1)⟩,⟨Z1172,Z5097,Z1172,Z1172⟩,⟨(R u45 Z2084 45),(R Z5454 u32 32),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2774,Z5839,Z2774,Z2774⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4227,Z7111,(R (R Z351 u72 72) u103 103)⟩,⟨Z1403,(R Z5193 u20 20),Z1403,Z1403⟩,⟨(R u12 Z2246 12),Z5549,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u113 Z2933 113),Z6076,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z671,(R (R Z4428 u26 26) u32 32),Z7508,Z671⟩,⟨(R u80 Z1640 80),(R Z5269 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2384 45),(R Z5641 u26 26),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 Z3198 128),Z6380,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z972,Z4616,Z7830,Z972⟩,⟨Z1852,(R (R Z5364 u20 20) u32 32),Z1852,Z1852⟩,⟨(R u49 Z2577 49),(R (R Z5727 u32 32) u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3528,Z6632,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4122,Z6947,(R u65 Z129 65)⟩,⟨Z1197,(R Z5118 u26 26),Z1197,Z1197⟩,⟨Z2159,(R Z5481 u103 103),Z2159,Z2159⟩,⟨Z2797,Z5871,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z441 65),(R Z4276 u20 20),Z7161,(R u65 Z441 65)⟩,⟨(R u29 Z1475 29),Z5213,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2290 u76 76),Z5571,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z2994 u124 124),Z6132,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4476 u27 27),Z7547,(R Z746 u16 16)⟩,⟨Z1736,(R Z5288 u103 103),Z1736,Z1736⟩,⟨Z2435,(R (R Z5662 u27 27) u32 32),Z2435,Z2435⟩,⟨(R u128 Z3299 128),Z6436,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨Z1031,Z4668,Z1031,Z1031⟩,⟨(R u109 Z1917 109),(R (R Z5382 u20 20) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2615 113),(R Z5748 u32 32),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3639,Z6704,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4152,Z7017,(R u65 Z226 65)⟩,⟨Z1238,(R Z5141 u32 32),Z1238,Z1238⟩,⟨Z2185,Z5505,Z2185,Z2185⟩,⟨(R Z2836 u103 103),Z5989,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4324 u27 27),Z7285,(R u12 Z513 12)⟩,⟨(R u93 Z1496 93),Z5233,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),(R (R Z5599 u26 26) u32 32),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3045,Z6188,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4523 u32 32) u103 103),Z7667,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1800,Z5312,Z1800,Z1800⟩,⟨(R u113 Z2513 113),(R (R Z5683 u27 27) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,Z6480,Z3328,Z3328⟩⟩,⟨⟨Z1091,Z4730,Z1091,Z1091⟩,⟨(R Z1971 u104 104),(R Z5403 u20 20),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2677,Z5785,Z2677,Z2677⟩,⟨Z3719,Z6760,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,Z6849,(R u65 Z32 65)⟩,⟨Z1143,(R Z5079 u20 20),Z1143,Z1143⟩,⟨(R u40 (R u8 Z2039 8) 40),(R (R Z5435 u26 26) u103 103),(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,⟨Z2751,(R Z5821 u103 103),Z2751,Z2751⟩⟩,⟨⟨Z300,Z4196,Z7085,Z300⟩,⟨Z1351,(R Z5171 u103 103),Z1351,Z1351⟩,⟨Z2231,(R Z5532 u32 32),Z2231,Z2231⟩,⟨(R u128 Z2875 128),Z6032,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z4391 u103 103),Z7491,(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1569 29),(R Z5254 u27 27),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2356 109),(R Z5623 u26 26),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6276,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z933 u66 66),Z4572,Z7761,(R Z933 u66 66)⟩,⟨(R u40 Z1830 40),(R (R Z5347 u20 20) u26 26),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2550 113),(R Z5713 u32 32),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3465,Z6573,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,Z6897,(R u1 Z101 1)⟩,⟨Z1178,(R Z5103 u27 27),Z1178,Z1178⟩,⟨(R u109 Z2115 109),(R Z5458 u32 32),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2778,Z5846,Z2778,Z2778⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z4239,Z7116,(R u40 (R u8 Z357 8) 40)⟩,⟨(R Z1407 u92 92),(R Z5198 u20 20),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u60 Z2254 60),Z5554,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2946,Z6084,Z2946,Z2946⟩⟩,⟨⟨(R Z693 u16 16),(R Z4446 u26 26),Z7524,(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5275,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2394 45),(R Z5646 u26 26),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3232 u64 64),Z6392,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z983,(R Z4630 u103 103),Z7844,Z983⟩,⟨Z1859,(R (R Z5368 u20 20) u32 32),Z1859,Z1859⟩,⟨(R u49 Z2587 49),(R Z5732 u32 32),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3540,Z6644,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R Z4128 u20 20),Z6953,(R u12 (R u8 Z146 8) 12)⟩,⟨Z1201,(R Z5125 u26 26),Z1201,Z1201⟩,⟨Z2170,(R Z5486 u103 103),Z2170,Z2170⟩,⟨Z2805,Z5958,Z2805,Z2805⟩⟩,⟨⟨Z459,(R (R Z4284 u20 20) u103 103),Z7181,Z459⟩,⟨(R u93 Z1484 93),Z5217,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2297 45),Z5576,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2998 u124 124),Z6146,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4496 u27 27),Z7552,(R u80 Z756 80)⟩,⟨Z1752,Z5293,Z1752,Z1752⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z5667 u27 27),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 Z3306 128),Z6456,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z1038,Z4702,Z1038,Z1038⟩,⟨(R u40 Z1927 40),(R Z5386 u20 20),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2628,Z5757,Z2628,Z2628⟩,⟨Z3645,Z6719,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4163,Z7025,(R u65 Z239 65)⟩,⟨(R Z1251 u72 72),(R Z5147 u32 32),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2189,(R Z5511 u26 26),Z2189,Z2189⟩,⟨Z2840,Z5994,Z2840,Z2840⟩⟩,⟨⟨Z554,Z4332,Z7311,Z554⟩,⟨Z1500,(R Z5237 u26 26),Z1500,Z1500⟩,⟨(R u109 Z2323 109),(R (R Z5604 u26 26) u32 32),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3049 u124 124),Z6212,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4534 u32 32),Z7671,(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1813 u103 103),(R Z5318 u20 20),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2517 113),(R Z5692 u27 27),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3337,Z6488,Z3337,Z3337⟩⟩,⟨⟨Z1108,Z5058,Z1108,Z1108⟩,⟨Z1975,(R Z5410 u20 20),Z1975,Z1975⟩,⟨(R u49 Z2682 49),(R Z5792 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3735,Z6772,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3820,Z6853,(R u1 Z39 1)⟩,⟨Z1147,(R Z5087 u20 20),Z1147,Z1147⟩,⟨(R u40 Z2044 40),(R Z5441 u26 26),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2757,(R Z5826 u103 103),Z2757,Z2757⟩⟩,⟨⟨(R u8 Z310 8),(R Z4203 u26 26),Z7091,(R u8 Z310 8)⟩,⟨(R Z1355 u92 92),Z5179,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2237,(R Z5536 u32 32),Z2237,Z2237⟩,⟨(R Z2889 u104 104),Z6048,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4403,Z7497,(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1583 93),(R Z5259 u32 32),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2360 109),(R (R Z5628 u26 26) u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3158,Z6286,Z3158,Z3158⟩⟩,⟨⟨(R (R Z958 u20 20) u27 27),Z4588,Z7789,(R (R Z958 u20 20) u27 27)⟩,⟨Z1834,(R (R Z5354 u20 20) u27 27),Z1834,Z1834⟩,⟨(R u113 Z2554 113),(R Z5718 u32 32),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3491,Z6580,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,Z6910,(R u65 Z115 65)⟩,⟨Z1184,(R Z5107 u103 103),Z1184,Z1184⟩,⟨(R u109 Z2128 109),(R Z5463 u32 32),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2782,Z5853,Z2782,Z2782⟩⟩,⟨⟨(R u8 Z365 8),Z4251,Z7141,(R u8 Z365 8)⟩,⟨(R Z1411 u92 92),(R Z5203 u20 20),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u60 Z2259 60),(R Z5560 u103 103),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z2978,Z6106,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z709 80),(R Z4454 u26 26),Z7529,(R u80 Z709 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5279,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2398 45),(R (R Z5653 u27 27) u32 32),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3237,Z6412,Z3237,Z3237⟩⟩,⟨⟨Z1016,(R Z4636 u103 103),Z1016,Z1016⟩,⟨(R Z1866 u104 104),(R Z5373 u20 20),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2591 49),(R Z5737 u32 32),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3589,Z6660,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z4136,Z6976,(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u8 Z1217 8),(R Z5129 u27 27),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2177,Z5493,Z2177,Z2177⟩,⟨Z2815,Z5966,Z2815,Z2815⟩⟩,⟨⟨Z495,(R Z4298 u20 20),Z7208,Z495⟩,⟨(R u93 Z1488 93),(R Z5223 u27 27),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),Z5582,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3005 60),Z6154,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z776,(R Z4514 u32 32),Z7614,Z776⟩,⟨(R Z1762 u66 66),Z5299,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u49 Z2505 49),(R (R Z5672 u27 27) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 (R Z3313 u124 124) 128),Z6466,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨Z1042,Z4707,Z1042,Z1042⟩,⟨Z1943,(R (R Z5391 u20 20) u103 103),Z1943,Z1943⟩,⟨Z2661,(R Z5766 u103 103),Z2661,Z2661⟩,⟨Z3684,Z6731,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u8 Z262 8),Z4171,Z7041,(R u8 Z262 8)⟩,⟨(R (R Z1278 u26 26) u27 27),Z5156,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨Z2209,(R Z5516 u26 26),Z2209,Z2209⟩,⟨(R u40 Z2846 40),Z6004,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z558,(R Z4340 u103 103),Z7318,Z558⟩,⟨(R u93 Z1527 93),(R Z5241 u26 26),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2328 109),(R (R Z5609 u26 26) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u60 Z3055 60),Z6228,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4539 u32 32),Z7676,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,(R (R Z5328 u20 20) u27 27),Z1818,Z1818⟩,⟨Z2522,(R Z5697 u27 27),Z2522,Z2522⟩,⟨Z3395,Z6541,Z3395,Z3395⟩⟩,⟨⟨Z1117,Z5064,Z1117,Z1117⟩,⟨(R u40 Z1983 40),(R Z5417 u20 20),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2719 113),Z5800,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3758,Z6796,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3767,Z6823,(R u65 Z25 65)⟩,⟨Z1131,Z5071,Z1131,Z1131⟩,⟨Z2003,Z5425,Z2003,Z2003⟩,⟨Z2736,Z5807,Z2736,Z2736⟩⟩,⟨⟨Z283,Z4183,Z7056,Z283⟩,⟨(R u93 Z1293 93),Z5161,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2214,(R (R Z5524 u27 27) u103 103),Z2214,Z2214⟩,⟨(R u40 Z2856 40),Z6014,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R Z563 u76 76),Z4362,Z7336,(R Z563 u76 76)⟩,⟨(R u93 Z1533 93),(R (R Z5247 u27 27) u32 32),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2333 45),(R Z5615 u26 26),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u60 Z3066 60),Z6256,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z4551 u32 32),Z7683,(R (R Z907 u20 20) u26 26)⟩,⟨(R u40 Z1823 40),(R Z5335 u20 20),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2527 49),(R Z5704 u27 27),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3455,Z6548,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,Z6885,(R u1 Z45 1)⟩,⟨Z1167,(R Z5094 u103 103),Z1167,Z1167⟩,⟨(R u40 (R u8 Z2050 8) 40),(R Z5448 u27 27),(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,⟨Z2770,(R Z5833 u103 103),Z2770,Z2770⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4222 u103 103),Z7103,(R (R Z348 u72 72) u103 103)⟩,⟨Z1400,Z5188,Z1400,Z1400⟩,⟨Z2242,(R Z5543 u103 103),Z2242,Z2242⟩,⟨(R u113 Z2921 113),Z6064,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4420,Z7505,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1594 93),(R Z5264 u32 32),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2365 109),(R Z5637 u26 26),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3183,Z6364,Z3183,Z3183⟩⟩,⟨⟨Z969,Z4606,Z7823,Z969⟩,⟨Z1846,(R (R Z5361 u20 20) u27 27),Z1846,Z1846⟩,⟨Z2574,(R Z5724 u32 32),Z2574,Z2574⟩,⟨Z3505,Z6592,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,Z6927,(R u65 Z126 65)⟩,⟨Z1193,Z5114,Z1193,Z1193⟩,⟨Z2156,Z5475,Z2156,Z2156⟩,⟨Z2787,Z5864,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4270 u20 20) u32 32),Z7156,(R u1 Z408 1)⟩,⟨(R u29 Z1472 29),(R Z5210 u27 27),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2270,Z5567,Z2270,Z2270⟩,⟨Z2991,Z6122,Z2991,Z2991⟩⟩,⟨⟨Z722,(R (R Z4471 u27 27) u32 32),Z7536,Z722⟩,⟨Z1733,(R Z5285 u103 103),Z1733,Z1733⟩,⟨(R u109 Z2421 109),(R (R Z5658 u27 27) u32 32),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 Z3293 128),Z6430,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z1025,(R Z4648 u103 103),Z1025,Z1025⟩,⟨Z1871,(R Z5378 u20 20),Z1871,Z1871⟩,⟨(R u113 Z2612 113),(R Z5743 u32 32),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3632,Z6680,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z194,(R Z4146 u32 32),Z7004,Z194⟩,⟨Z1232,(R Z5138 u32 32),Z1232,Z1232⟩,⟨Z2182,Z5499,Z2182,Z2182⟩,⟨Z2831,Z5980,Z2831,Z2831⟩⟩,⟨⟨(R Z510 u66 66),Z4316,Z7254,(R Z510 u66 66)⟩,⟨(R u93 Z1493 93),Z5229,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),(R (R Z5594 u26 26) u27 27),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3042,Z6172,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4520 u32 32),Z7653,(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1789,Z5306,Z1789,Z1789⟩,⟨(R u113 Z2510 113),(R Z5679 u27 27),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3319,Z6474,Z3319,Z3319⟩⟩,⟨⟨(R u93 Z1082 93),Z4718,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1968,(R Z5398 u20 20),Z1968,Z1968⟩,⟨Z2673,Z5778,Z2673,Z2673⟩,⟨Z3715,Z6748,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3793,Z6843,(R u65 Z29 65)⟩,⟨Z1139,(R (R Z5076 u20 20) u27 27),Z1139,Z1139⟩,⟨(R u40 Z2035 40),(R (R Z5432 u26 26) u32 32),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2748,Z5816,Z2748,Z2748⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z4188,Z7066,(R (R Z296 u66 66) u72 72)⟩,⟨Z1342,(R Z5167 u103 103),Z1342,Z1342⟩,⟨Z2225,(R Z5528 u27 27),Z2225,Z2225⟩,⟨Z2870,Z6022,Z2870,Z2870⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z4378 u32 32),Z7364,(R u28 (R u12 Z573 12) 28)⟩,⟨Z1553,(R Z5251 u27 27),Z1553,Z1553⟩,⟨(R u45 Z2337 45),(R Z5619 u26 26),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3105,Z6268,Z3105,Z3105⟩⟩,⟨⟨Z924,(R Z4560 u103 103),Z7738,Z924⟩,⟨Z1827,(R (R (R Z5341 u20 20) u26 26) u32 32),Z1827,Z1827⟩,⟨(R u49 Z2531 49),(R Z5710 u32 32),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3462,Z6556,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,Z6894,(R u1 Z92 1)⟩,⟨Z1174,Z5098,Z1174,Z1174⟩,⟨(R u45 Z2090 45),(R Z5455 u32 32),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2775,Z5842,Z2775,Z2775⟩⟩,⟨⟨(R Z352 u103 103),Z4231,Z7112,(R Z352 u103 103)⟩,⟨Z1404,(R Z5194 u20 20),Z1404,Z1404⟩,⟨(R u60 Z2248 60),Z5550,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u113 Z2934 113),Z6078,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z688,(R Z4434 u26 26),Z7509,Z688⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5270,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2385 45),(R Z5642 u26 26),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3199 128),Z6382,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z979,(R Z4624 u103 103),Z7833,Z979⟩,⟨Z1853,(R (R (R Z5365 u20 20) u32 32) u103 103),Z1853,Z1853⟩,⟨(R u49 Z2578 49),(R (R Z5728 u32 32) u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3531,Z6634,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4123,Z6949,(R u65 Z130 65)⟩,⟨Z1198,(R (R Z5119 u26 26) u103 103),Z1198,Z1198⟩,⟨Z2161,(R Z5482 u103 103),Z2161,Z2161⟩,⟨Z2801,Z5942,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z446 65),(R Z4277 u20 20),Z7165,(R u65 Z446 65)⟩,⟨(R u29 Z1476 29),(R Z5214 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5572,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z2995 u124 124),Z6134,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4483 u27 27) u103 103),Z7548,(R Z747 u16 16)⟩,⟨Z1737,(R Z5290 u103 103),Z1737,Z1737⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5663 u27 27),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 Z3300 128),Z6440,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z1034,Z4680,Z1034,Z1034⟩,⟨(R Z1920 u103 103),(R Z5383 u20 20),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2616 113),(R Z5749 u32 32),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3641,Z6713,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4156,Z7019,(R u65 Z227 65)⟩,⟨Z1240,(R Z5142 u32 32),Z1240,Z1240⟩,⟨Z2186,Z5508,Z2186,Z2186⟩,⟨(R Z2837 u103 103),Z5990,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4326 u32 32),Z7307,(R u12 Z519 12)⟩,⟨(R u93 Z1497 93),Z5234,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),(R (R (R Z5600 u26 26) u32 32) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3046 u124 124),Z6196,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4524 u32 32) u103 103),Z7668,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1801,(R (R Z5314 u20 20) u26 26),Z1801,Z1801⟩,⟨(R u113 Z2514 113),(R (R Z5685 u27 27) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3331,Z6482,Z3331,Z3331⟩⟩,⟨⟨Z1095,Z4731,Z1095,Z1095⟩,⟨(R Z1972 u104 104),(R Z5404 u20 20),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2678 u124 124),Z5788,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3722,Z6766,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3813,Z6850,(R (R u65 Z34 65) u66 66)⟩,⟨Z1144,(R (R Z5080 u20 20) u103 103),Z1144,Z1144⟩,⟨(R u40 (R u8 Z2040 8) 40),(R Z5436 u26 26),(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,⟨Z2752,(R Z5822 u103 103),Z2752,Z2752⟩⟩,⟨⟨(R u8 Z303 8),Z4198,Z7086,(R u8 Z303 8)⟩,⟨Z1352,Z5173,Z1352,Z1352⟩,⟨Z2232,(R Z5533 u32 32),Z2232,Z2232⟩,⟨(R u128 Z2877 128),Z6034,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u12 Z580 12),Z4397,Z7492,(R u12 Z580 12)⟩,⟨(R u93 Z1580 93),(R Z5256 u27 27),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),(R Z5624 u26 26),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6278,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z934 u66 66),Z4576,Z7776,(R Z934 u66 66)⟩,⟨(R u40 Z1831 40),(R (R Z5348 u20 20) u26 26),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2551 113),(R Z5715 u32 32),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3467,Z6574,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,Z6901,(R u1 Z102 1)⟩,⟨Z1179,(R Z5104 u32 32),Z1179,Z1179⟩,⟨(R u109 Z2116 109),(R Z5459 u32 32),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2779,Z5848,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z359 8),Z4240,Z7130,(R u8 Z359 8)⟩,⟨(R Z1408 u92 92),(R Z5199 u20 20),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u12 Z2255 12),Z5555,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u60 Z2947 60),Z6088,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4450 u26 26),Z7525,(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5276,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2395 45),(R Z5648 u26 26),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3233 u64 64),Z6402,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z985,(R Z4631 u103 103),Z7846,Z985⟩,⟨Z1860,(R (R Z5369 u20 20) u32 32),Z1860,Z1860⟩,⟨(R u49 Z2588 49),(R Z5733 u32 32),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3542,Z6648,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4130,Z6957,(R u12 (R u8 Z152 8) 12)⟩,⟨(R u8 Z1204 8),(R Z5126 u26 26),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2171,(R Z5487 u103 103),Z2171,Z2171⟩,⟨Z2807,Z5960,Z2807,Z2807⟩⟩,⟨⟨(R u12 Z472 12),(R Z4288 u20 20),Z7202,(R u12 Z472 12)⟩,⟨(R u93 Z1485 93),Z5218,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),Z5577,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2999,Z6148,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z757 80),(R Z4508 u27 27),Z7553,(R u80 Z757 80)⟩,⟨Z1755,Z5294,Z1755,Z1755⟩,⟨(R u49 Z2490 49),(R Z5668 u27 27),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3310 128),Z6458,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨(R Z1039 u92 92),Z4703,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u40 Z1936 40),(R Z5388 u20 20),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u60 Z2645 60),(R Z5762 u103 103),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3649,Z6721,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z244,Z4164,Z7029,Z244⟩,⟨(R Z1252 u72 72),(R Z5149 u103 103),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2197,(R Z5512 u26 26),Z2197,Z2197⟩,⟨Z2841,Z5996,Z2841,Z2841⟩⟩,⟨⟨Z555,Z4334,Z7313,Z555⟩,⟨(R u29 Z1508 29),(R Z5238 u26 26),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2324 109),(R (R Z5606 u26 26) u32 32),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3050 u124 124),Z6216,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4535 u32 32),Z7673,(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1814 u103 103),(R Z5320 u20 20),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2518 113),(R Z5693 u27 27),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3361,Z6533,Z3361,Z3361⟩⟩,⟨⟨Z1111,(R Z5060 u26 26),Z1111,Z1111⟩,⟨(R Z1976 u104 104),(R Z5411 u20 20),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2708 113),(R Z5794 u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3737,Z6773,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3821,Z6863,(R u1 Z40 1)⟩,⟨Z1148,Z5088,Z1148,Z1148⟩,⟨(R u40 (R u8 Z2045 8) 40),(R (R Z5443 u27 27) u32 32),(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,⟨Z2763,(R Z5827 u103 103),Z2763,Z2763⟩⟩,⟨⟨Z320,(R Z4210 u32 32),Z7092,Z320⟩,⟨(R Z1356 u92 92),Z5182,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2238,(R Z5537 u32 32),Z2238,Z2238⟩,⟨Z2893,Z6052,Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4404,Z7498,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1590 93),(R (R Z5260 u32 32) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2361 109),(R (R Z5630 u26 26) u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3179 u64 64),Z6288,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z959 u20 20),(R Z4589 u103 103),Z7818,(R Z959 u20 20)⟩,⟨(R u40 Z1835 40),(R (R (R Z5355 u20 20) u27 27) u103 103),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2555 113),(R Z5719 u32 32),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3495,Z6582,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,Z6912,(R u65 Z116 65)⟩,⟨Z1186,Z5108,Z1186,Z1186⟩,⟨Z2133,(R Z5465 u103 103),Z2133,Z2133⟩,⟨Z2783,Z5855,Z2783,Z2783⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z4252,Z7143,(R u40 (R u8 Z366 8) 40)⟩,⟨Z1412,(R Z5204 u20 20),Z1412,Z1412⟩,⟨(R u12 Z2260 12),(R Z5561 u103 103),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2979,Z6108,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z710 80),(R Z4462 u26 26),Z7532,(R u80 Z710 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5280,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2409 109),(R (R Z5654 u27 27) u32 32),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 Z3242 128),Z6416,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z1018,(R Z4642 u103 103),Z1018,Z1018⟩,⟨(R Z1867 u104 104),(R (R Z5374 u20 20) u103 103),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2602 113),(R Z5738 u32 32),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3591,Z6664,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R Z4138 u26 26),Z6977,(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨(R (R Z1223 u20 20) u32 32),(R (R Z5130 u27 27) u103 103),(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨Z2178,Z5494,Z2178,Z2178⟩,⟨Z2817,Z5968,Z2817,Z2817⟩⟩,⟨⟨Z504,(R Z4300 u20 20),Z7209,Z504⟩,⟨(R u93 Z1489 93),(R Z5224 u32 32),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2312 45),Z5583,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3025 u27 27),Z6156,(R Z3025 u27 27),(R Z3025 u27 27)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4515 u32 32),Z7625,(R u80 Z806 80)⟩,⟨(R Z1763 u66 66),Z5301,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u113 Z2506 113),(R Z5674 u27 27),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 (R Z3315 u124 124) 128),Z6467,(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨(R u29 Z1044 29),Z4708,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1956,(R (R Z5392 u20 20) u103 103),Z1956,Z1956⟩,⟨Z2664,(R Z5767 u103 103),Z2664,Z2664⟩,⟨Z3691,Z6732,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u8 Z263 8),Z4172,Z7046,(R u8 Z263 8)⟩,⟨(R u93 Z1281 93),(R Z5157 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2210,(R Z5517 u26 26),Z2210,Z2210⟩,⟨Z2847,Z6006,Z2847,Z2847⟩⟩,⟨⟨(R Z559 u76 76),Z4344,Z7320,(R Z559 u76 76)⟩,⟨(R u93 Z1528 93),(R Z5242 u26 26),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,(R Z5610 u26 26),Z2329,Z2329⟩,⟨(R u60 (R u28 Z3056 28) 60),Z6242,(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4546 u32 32),Z7678,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u40 Z1819 40),(R (R Z5329 u20 20) u32 32),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2523 49),(R Z5698 u27 27),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3434,Z6542,Z3434,Z3434⟩⟩,⟨⟨Z1119,Z5066,Z1119,Z1119⟩,⟨(R u40 Z1984 40),(R Z5419 u27 27),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2720 113),Z5801,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3759,Z6797,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41184 ok41184)
