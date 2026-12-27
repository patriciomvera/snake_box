import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s32978 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277107) (lf 155653) (lf 155653)) (node (lf 59926403915789) (lf 109963377180726) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 127552879132686) (lf 128106595147973) (lf 128106595147973)) (lf 136904835899561)) (node (node (lf 13490266249) (lf 3309941) (lf 13490266249) (lf 13490266249)) (node (lf 99517816152213) (lf 9298122870339612098590) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237781) (lf 118757322850326) (lf 121510599237781) (lf 121510599237781)) (lf 1974385)) (node (node (lf 30238650327059) (lf 16643981347) (lf 30238650327059) (lf 30238650327059)) (node (lf 136902151184567) (lf 9298059828740921819182) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930377) (lf 130857722298476) (lf 136904298930377) (lf 136904298930377)) (lf 136905775538359)) (node (node (lf 8412526037914533249156) (lf 1144050655733727352) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1441187619047702584) (lf 8707493781512778776584) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1892515) (lf 1720444884563640414))) (node (node (node (lf 1409359877) (lf 3473729) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810471) (lf 116561655005256) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663115) (lf 9076473705580984451092) (lf 1663115) (lf 1663115)) (lf 16040943819)) (node (node (lf 11610988677) (lf 3441021) (lf 11610988677) (lf 11610988677)) (node (lf 9002857885867424645268) (lf 7379517376979811090472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 107763145932836) (lf 65426915254295) (lf 65426915254295)) (lf 16577896691)) (node (node (lf 963870385950048390) (lf 1135014319756378152) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564861) (lf 9371810779537410097204) (lf 1564861) (lf 1564861)) (node (lf 122060556353738) (lf 9003056044246666379320) (lf 122060556353738) (lf 122060556353738)) (lf 9150697582724241866934)) (node (node (lf 127005875364007) (lf 139648580960286) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 91268592222216) (lf 1728707) (lf 1728707)) (lf 15906709733) (lf 3293443))) (node (node (node (lf 11074183301) (lf 3391829) (lf 11074183301) (lf 11074183301)) (node (lf 855780147877691534) (lf 138552827412566) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 909383) (lf 8560117993903508357140) (lf 909383) (lf 909383)) (lf 16175177957)) (node (node (lf 11745222791) (lf 11543273516) (lf 11745222791) (lf 11745222791)) (node (lf 105015777091735) (lf 8855446054063609479208) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 107763280150566) (lf 118211661586583) (lf 118211661586583)) (lf 139104933028083)) (node (node (lf 12819095695) (lf 963869287243235380) (lf 12819095695) (lf 12819095695)) (node (lf 8389107757) (lf 8855392018564662329398) (lf 8389107757) (lf 8389107757)) (node (lf 8523620447) (lf 129755526299716) (lf 8523620447) (lf 8523620447)) (lf 13872496543863466033208)) (node (node (lf 57727112224777) (lf 100067101294636) (lf 57727112224777) (lf 57727112224777)) (node (lf 5839069255) (lf 7969885227341442498568) (lf 5839069255) (lf 5839069255)) (lf 7986798631) (lf 3162391))) (node (node (node (lf 11208302727) (lf 3440993) (lf 11208302727) (lf 11208302727)) (node (lf 8929043885775664726162) (lf 7379472335485979164702) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916691) (lf 91269531746326) (lf 14295916691) (lf 14295916691)) (lf 8523735147)) (node (node (lf 945853788350218387) (lf 13422362691) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 35737953558581) (lf 8855337969871575646252) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526963769431) (lf 127556503011396) (lf 66526963769431) (lf 66526963769431)) (lf 9298276040563618513108)) (node (node (lf 1351717) (lf 1135017065582231619) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 8855401035659521736776) (lf 8523341879) (lf 8523341879)) (node (lf 6510321753) (lf 135254426697816) (lf 6510321753) (lf 6510321753)) (lf 1121531563521802424)) (node (node (lf 1044936279962452104) (lf 123156980039726) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7047028807) (lf 101164465455116) (lf 7047028807) (lf 7047028807)) (lf 66528037642281) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 131953610063926) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147913) (lf 101164599672846) (lf 128106595147913) (lf 128106595147913)) (lf 132506789159081)) (node (node (lf 2885804043) (lf 3342711) (lf 2885804043) (lf 2885804043)) (node (lf 134702859493557) (lf 9150666011339979096094) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510330671253) (lf 101166076067876) (lf 121510330671253) (lf 121510330671253)) (lf 1657386792662171752)) (node (node (lf 47832447049751) (lf 16912769148) (lf 47832447049751) (lf 47832447049751)) (node (lf 136901614280873) (lf 8855446057362144362542) (lf 136901614280873) (lf 136901614280873)) (node (lf 1117015867454570696) (lf 2015350) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905775440087)) (node (node (lf 30239724199943) (lf 94568603549726) (lf 30239724199943) (lf 30239724199943)) (node (lf 175926223028280) (lf 6789068426640514777096) (lf 175926223028280) (lf 175926223028280)) (lf 1990819) (lf 14093884494345342271550))) (node (node (node (lf 2483134469) (lf 3178821) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594852390) (lf 136352864600136) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15906463885) (lf 8707601874500905631764) (lf 15906463885) (lf 15906463885)) (lf 68727060930667)) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 65424767508519) (lf 7379562412976084877352) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 127554355527716) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16309182643)) (node (node (lf 156136825651220) (lf 1008900885470511148) (lf 156136825651220) (lf 156136825651220)) (node (lf 1564843) (lf 8265096207105371308084) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 130854232637496) (lf 8389369941) (lf 8389369941)) (lf 66528440393833)) (node (node (lf 8486285992611741450374) (lf 100066832859176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940559313576148996) (lf 118756383326216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16443613413) (lf 3482023))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 1071961176664227982) (lf 138553498501216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322920488879004368910) (lf 7305793440084505690132) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 16175177901)) (node (node (lf 783713206178758790) (lf 12080021539) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669463) (lf 9150666016837537234984) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 127554489745446) (lf 135804116066455) (lf 135804116066455)) (lf 139104664576181)) (node (node (lf 15101075615) (lf 1144013272338382900) (lf 15101075615) (lf 15101075615)) (node (lf 16980123837) (lf 9371954895824997842998) (lf 16980123837) (lf 16980123837)) (node (lf 6376054815) (lf 118760544075846) (lf 6376054815) (lf 6376054815)) (lf 136905775554793)) (node (node (lf 128104447402149) (lf 117659287601196) (lf 128104447402149) (lf 128104447402149)) (node (lf 127008023044231) (lf 8560262102494514708488) (lf 127008023044231) (lf 127008023044231)) (lf 15638257863) (lf 3391773))) (node (node (node (lf 13355835527) (lf 3162467) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412501) (lf 6715425577628246376478) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929188018558074372242) (lf 129752439291926) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 132507192090799)) (node (node (lf 3556941829) (lf 14227767363) (lf 3556941829) (lf 3556941829)) (node (lf 66524816023607) (lf 9150593961442522431532) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426865737) (lf 129755660517446) (lf 66526426865737) (lf 66526426865737)) (lf 9298262528114529304756)) (node (node (lf 88255274414894044026257412) (lf 1144030862041055299) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575607) (lf 9371954905720602493000) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095064) (lf 134155988795496) (lf 123709958095064) (lf 123709958095064)) (lf 2072701)) (node (node (lf 7181033515) (lf 139649654702126) (lf 7181033515) (lf 7181033515)) (node (lf 57729259986953) (lf 101164465455116) (lf 57729259986953) (lf 57729259986953)) (lf 108807751488355205487591464) (lf 3227943)))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 109964048269376) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 8781623034677966864398) (lf 128107668906121) (lf 128107668906121)) (lf 8855486620552901755048)) (node (node (lf 909820592747806859) (lf 3449251) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 103915996881045) (lf 7895981175048344272936) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406036) (lf 127554355527716) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507124990184)) (node (node (lf 118209782145171) (lf 17046986878) (lf 118209782145171) (lf 118209782145171)) (node (lf 1116994424628740264) (lf 9150666020136072118318) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 778323) (lf 107764488110136) (lf 778323) (lf 778323)) (lf 140204310421687)) (node (node (lf 88859811120682653817520134) (lf 105563719991326) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115624304824) (lf 81372987424776) (lf 106115624304824) (lf 106115624304824)) (lf 7047258181) (lf 140204243140798))) (node (node (node (lf 4630814725) (lf 3293509) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943849737030778894) (lf 123159530176596) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 129757137682628) (lf 9076545763175022510100) (lf 129757137682628) (lf 129757137682628)) (lf 62129722662957)) (node (node (lf 25840603750407) (lf 3473791) (lf 25840603750407) (lf 25840603750407)) (node (lf 65424633159703) (lf 8855337967672552390696) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 101166210285606) (lf 135804250415315) (lf 135804250415315)) (lf 66528306159701)) (node (node (lf 1288063580368977934) (lf 1135001675037114412) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362575925) (lf 9371954894725486215220) (lf 4362575925) (lf 4362575925)) (node (lf 1843421) (lf 7969885260326791331908) (lf 1843421) (lf 1843421)) (lf 66528440295481)) (node (node (lf 31338833174565) (lf 117659019165736) (lf 31338833174565) (lf 31338833174565)) (node (lf 15369576645) (lf 7231952413996934955016) (lf 15369576645) (lf 15369576645)) (lf 16443547813) (lf 3227913))) (node (node (node (lf 1543626759) (lf 3359067) (lf 1543626759) (lf 1543626759)) (node (lf 7717969971) (lf 139654083887216) (lf 7717969971) (lf 7717969971)) (node (lf 7584096329) (lf 9002983966861419020308) (lf 7584096329) (lf 7584096329)) (lf 16980484269)) (node (node (lf 9530605704) (lf 12215148598) (lf 9530605704) (lf 9530605704)) (node (lf 135801968320663) (lf 7896017206044386557996) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 127555697705016) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 139104933028021)) (node (node (lf 303139) (lf 1135007172595253302) (lf 303139) (lf 303139)) (node (lf 1135012671898681516) (lf 8855337980866691924032) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15101321431) (lf 130855172161606) (lf 15101321431) (lf 15101321431)) (lf 136905775456441)) (node (node (lf 128105521160357) (lf 138550008840236) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486466154191170060422) (lf 127552476479496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040911015) (lf 3359007))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987297813) (lf 7896026205547059920926) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972254741) (lf 7969822184643240591382) (lf 48933972254741) (lf 48933972254741)) (lf 140203773485231)) (node (node (lf 117110136283283) (lf 15033172003) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279119913) (lf 8264952088618760306734) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311441764553) (lf 130856380121176) (lf 119311441764553) (lf 119311441764553)) (lf 69827109511255)) (node (node (lf 125906229469349) (lf 1135024766928781398) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292335) (lf 9150593984532266614870) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 135255768875116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1711436585126035516)) (node (node (lf 15772000427) (lf 116560312827956) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745221) (lf 82472901722126) (lf 57730333745221) (lf 57730333745221)) (lf 132506789404841) (lf 3244331)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 1062952877763674252) (lf 131954281152576) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8560262138234951729288) (lf 6051207677487115059220) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449976939)) (node (node (lf 1206988890263601156) (lf 3219847) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 9002857885867424759972) (lf 7822230227550390878248) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1343524) (lf 1761367) (lf 1761367)) (lf 7986913395)) (node (node (lf 118209782145159) (lf 1134993975838007326) (lf 118209782145159) (lf 118209782145159)) (node (lf 516147) (lf 9371765743541136310324) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 8560262128882793775160) (lf 1810635) (lf 1810635)) (lf 140204310192311)) (node (node (lf 127005338443943) (lf 123155906297886) (lf 127005338443943) (lf 127005338443943)) (node (lf 680003) (lf 8707601867903835865096) (lf 680003) (lf 680003)) (lf 7315693605) (lf 3187075))) (node (node (node (lf 13221568645) (lf 3211601) (lf 13221568645) (lf 13221568645)) (node (lf 105015105872015) (lf 139652204838996) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062970471896088716) (lf 1212436) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 132507057873069)) (node (node (lf 9961448981879698046982) (lf 10940039198) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93696104703966975552176150) (lf 9150539916047970631720) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415303) (lf 130853024677926) (lf 135804250415303) (lf 135804250415303)) (lf 66528305913909)) (node (node (lf 10551960982613777367054) (lf 1135002771931029550) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4094074925) (lf 8265042165009354391606) (lf 4094074925) (lf 4094074925)) (node (lf 2072797) (lf 9002983993249698086980) (lf 2072797) (lf 2072797)) (lf 66528305946681)) (node (node (lf 57728185999399) (lf 138549740404776) (lf 57728185999399) (lf 57728185999399)) (node (lf 15369543813) (lf 7969876220142187741192) (lf 15369543813) (lf 15369543813)) (lf 7047274567) (lf 3162383))) (node (node (node (lf 4764917767) (lf 3539291) (lf 4764917767) (lf 4764917767)) (node (lf 16308936883) (lf 6346436652957855711262) (lf 16308936883) (lf 16308936883)) (node (lf 7718215763) (lf 6125057705276382412822) (lf 7718215763) (lf 7718215763)) (lf 62129856897071)) (node (node (lf 12013707411) (lf 12885450816) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 7896071249239915102252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 135252279214136) (lf 53332287348821) (lf 53332287348821)) (lf 139104664461525)) (node (node (lf 1351843) (lf 954868679756505152) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 9298167925027583557696) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 127557845188696) (lf 14967038111) (lf 14967038111)) (lf 136905641107641)) (node (node (lf 1044936279962468516) (lf 105564793733166) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166964805) (lf 130851011411976) (lf 48933166964805) (lf 48933166964805)) (lf 9076870068535266164902) (lf 3490079))) (node (node (node (lf 13490004103) (lf 3457393) (lf 13490004103) (lf 13490004103)) (node (lf 93091568025198314593222676) (lf 7896107270340352737310) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307530437) (lf 107762206408726) (lf 119311307530437) (lf 119311307530437)) (lf 1080995317913796782)) (node (node (lf 116560313360530) (lf 16107044899) (lf 116560313360530) (lf 116560313360530)) (node (lf 106115288719541) (lf 9371765740242601426990) (lf 106115288719541) (lf 106115288719541)) (node (lf 136903762043081) (lf 129757942218856) (lf 136903762043081) (lf 136903762043081)) (lf 69826975031351)) (node (node (lf 125906229436549) (lf 1135039060579942512) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325167) (lf 9372063005305799114848) (lf 17114325167) (lf 17114325167)) (lf 1876163) (lf 139104597278908)) (node (node (lf 8633859947400709554314) (lf 136351522422836) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5973286921) (lf 91268994875406) (lf 5973286921) (lf 5973286921)) (lf 136905372803301) (lf 3359023))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068316684945203691532) (lf 116560447045686) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 110514274869385) (lf 129751902421006) (lf 110514274869385) (lf 110514274869385)) (lf 128108474212521)) (node (node (lf 900812293645844612) (lf 3162487) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702322573477) (lf 9371909846634584522782) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771141) (lf 91270471270436) (lf 134704738771141) (lf 134704738771141)) (lf 7584211053)) (node (node (lf 47830836371475) (lf 16644333688) (lf 47830836371475) (lf 47830836371475)) (node (lf 136901614297257) (lf 8265096203806836424750) (lf 136901614297257) (lf 136901614297257)) (node (lf 1008925627905638600) (lf 1933420) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 140204444672231)) (node (node (lf 8412526040113556504708) (lf 1144052852273938499) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 76974940848136) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990891) (lf 1720444884563640382))) (node (node (node (lf 2483101701) (lf 3506497) (lf 2483101701) (lf 2483101701)) (node (lf 61026049810447) (lf 117661166649416) (lf 61026049810447) (lf 61026049810447)) (node (lf 15772246155) (lf 82473304375316) (lf 15772246155) (lf 15772246155)) (lf 16040943787)) (node (node (lf 1155205) (lf 3473789) (lf 1155205) (lf 1155205)) (node (lf 1499191) (lf 8264961092519480180776) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 8560181053094384680996) (lf 65426781003799) (lf 65426781003799)) (lf 16443662547)) (node (node (lf 963870386419851398) (lf 810742501865848876) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548467) (lf 7896107282434980642868) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 9076843020541638803512) (lf 6510321749) (lf 6510321749)) (lf 9372063017957162926262)) (node (node (lf 127005338427527) (lf 94569274638376) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613893) (lf 101164197019656) (lf 1613893) (lf 1613893)) (lf 16443580645) (lf 3326211))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664260774) (lf 139652339056726) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 581647) (lf 8707691946493453205524) (lf 581647) (lf 581647)) (lf 132507057823917)) (node (node (lf 11745353871) (lf 11677319203) (lf 11745353871) (lf 11745353871)) (node (lf 135802505339063) (lf 9150593959243499175976) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164759) (lf 108862791794726) (lf 135804116164759) (lf 135804116164759)) (lf 136905641320661)) (node (node (lf 999903581552427150) (lf 1080962877555081268) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1024061) (lf 8265105215404137693238) (lf 1024061) (lf 1024061)) (node (lf 6510338079) (lf 134153572876356) (lf 6510338079) (lf 6510338079)) (lf 113643491687329514818043960)) (node (node (lf 57728185999369) (lf 105564659515436) (lf 57728185999369) (lf 57728185999369)) (node (lf 98531217821732469624815622) (lf 8560181037701221892104) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 6912794663) (lf 3211543))) (node (node (node (lf 13355786375) (lf 3490145) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 7895981169550786134046) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 101165136543766) (lf 16309215443) (lf 16309215443)) (lf 8523735143)) (node (node (lf 1220629) (lf 13423370312) (lf 1220629) (lf 1220629)) (node (lf 31339772813353) (lf 9298059827641410191404) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882121) (lf 1605700) (lf 66526426882121) (lf 66526426882121)) (lf 9298276040563618513076)) (node (node (lf 29140078370853) (lf 1117009266760155220) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228243487) (lf 9298122893429356281928) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348696) (lf 129757942218856) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9187586568371679461560)) (node (node (lf 1400875) (lf 131953073193006) (lf 1400875) (lf 1400875)) (node (lf 4899528713) (lf 108861046964236) (lf 4899528713) (lf 4899528713)) (lf 66527500509225) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (node (lf 130303739125925) (lf 136351656640566) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 8781532962685419290638) (lf 128107668906181) (lf 128107668906181)) (lf 136904835670185)) (node (node (lf 9597722763) (lf 3375481) (lf 9597722763) (lf 9597722763)) (node (lf 101716973625493) (lf 9372026940224896368670) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 107763145932836) (lf 134704470204565) (lf 134704470204565)) (lf 132507192107241)) (node (node (lf 10256777044238822162438) (lf 16912449603) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136902151184553) (lf 9150593962542034059310) (lf 136902151184553) (lf 136902151184553)) (node (lf 1117015867454554312) (lf 7305793459875714990136) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 136905775440055)) (node (node (lf 56628540203047) (lf 95668115193886) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926223011896) (lf 7231790284410349322248) (lf 175926223011896) (lf 175926223011896)) (lf 8929278100447367282850) (lf 140204310388927))) (node (node (node (lf 4630618117) (lf 3195205) (lf 4630618117) (lf 4630618117)) (node (lf 11142328842320922066958) (lf 138551887888456) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15906611397) (lf 9002749779680795328532) (lf 15906611397) (lf 15906611397)) (lf 62129722712109)) (node (node (lf 25840603750411) (lf 3383707) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424767508503) (lf 8265006128515753967656) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 129753378816036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1108019665060905138)) (node (node (lf 156136825651212) (lf 1080958479508570156) (lf 156136825651212) (lf 156136825651212)) (node (lf 1466539) (lf 9371909858729212428340) (lf 1466539) (lf 1466539)) (node (lf 761941) (lf 9076897063737167347768) (lf 761941) (lf 761941)) (lf 66528440393817)) (node (node (lf 8486322021408760414342) (lf 105564391079976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115941660810297348) (lf 127552476479496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906676933) (lf 3514795))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959233624260750) (lf 139653010145376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 794697) (lf 9002893894868871446548) (lf 794697) (lf 794697)) (lf 16980484325)) (node (node (lf 1171597) (lf 12080930868) (lf 1171597) (lf 1171597)) (node (lf 100617327796375) (lf 9372026945722454507560) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 107764488110136) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 134706483601589)) (node (node (lf 1843393) (lf 963870386754863158) (lf 1843393) (lf 1843393)) (node (lf 12685058221) (lf 9372026953419035902006) (lf 12685058221) (lf 12685058221)) (node (lf 1040479) (lf 8707908146763358076998) (lf 1040479) (lf 1040479)) (lf 136905775554777)) (node (node (lf 101716168335497) (lf 123156845821996) (lf 101716168335497) (lf 101716168335497)) (node (lf 1035945575462789314) (lf 8707836055084459556872) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15638257831) (lf 3440925))) (node (node (node (lf 11208417415) (lf 3228003) (lf 11208417415) (lf 11208417415)) (node (lf 31339638464533) (lf 7896017198347805163550) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 135249997512726) (lf 1744981) (lf 1744981)) (lf 140203907735783)) (node (node (lf 5704425477) (lf 14228676692) (lf 5704425477) (lf 5704425477)) (node (lf 66524279136297) (lf 9298167914032467279916) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769417) (lf 135253218738246) (lf 66526963769417) (lf 66526963769417)) (lf 9298276040562678857908)) (node (node (lf 99517413531813) (lf 1117010366271782998) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 9150593983432754987092) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 135255500439656) (lf 843877) (lf 843877)) (lf 1711436585663037532)) (node (node (lf 90068884478223274941366282) (lf 100067638165556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973286981) (lf 118756651761676) (lf 5973286981) (lf 5973286981)) (lf 108807751488355205353373736) (lf 3260711)))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 1597575) (lf 1597575)) (node (lf 846771849111306380) (lf 116561118134336) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044953874296258756) (lf 118756785979406) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 9150634525732254580904)) (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 134702859460773) (lf 8264916056523206393896) (lf 134702859460773) (lf 134702859460773)) (node (lf 9002984002601856041108) (lf 129753378816036) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16175186156)) (node (node (lf 100615985488007) (lf 17046683715) (lf 100615985488007) (lf 100615985488007)) (node (lf 1116998273120780456) (lf 9372080992216517935150) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1558297154291384394) (lf 7969885253729721565240) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 135805995245751)) (node (node (lf 88859811120685952352403462) (lf 109961766567966) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 8707538817509052563464) (lf 565315) (lf 565315)) (lf 7047258149) (lf 140203706269886))) (node (node (node (lf 9463472261) (lf 3162439) (lf 9463472261) (lf 9463472261)) (node (lf 96218744414351) (lf 131955623329876) (lf 96218744414351) (lf 96218744414351)) (node (lf 120959836651660) (lf 101165002326036) (lf 120959836651660) (lf 120959836651660)) (lf 68727060930605)) (node (node (lf 2080497671) (lf 3506559) (lf 2080497671) (lf 2080497671)) (node (lf 93694038668630720082395158) (lf 9298059825442386935848) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 108862791794726) (lf 119311441748119) (lf 119311441748119)) (lf 68727329415221)) (node (node (lf 1288081172555022350) (lf 1144008874291871788) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4362575917) (lf 9372080995515052818484) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 8560181070686570725444) (lf 16980386013) (lf 16980386013)) (lf 66528440164409)) (node (node (lf 22542605918217) (lf 123156577386536) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495621) (lf 7305739390291907379208) (lf 13490495621) (lf 13490495621)) (lf 15369543845) (lf 3326217))) (node (node (node (lf 2617368583) (lf 3391835) (lf 2617368583) (lf 2617368583)) (node (lf 92487031301390908245950482) (lf 138555109113976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 184725470445640) (lf 118757188632596) (lf 184725470445640) (lf 184725470445640)) (lf 9298240007368016167084)) (node (node (lf 1543675923) (lf 12214362166) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 8264952087519248678956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 129754720993336) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905641205973)) (node (node (lf 319523) (lf 1144014371850010678) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 9298059838636526469184) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 135253218738246) (lf 17114603743) (lf 17114603743)) (lf 136905775325369)) (node (node (lf 128104447385737) (lf 139649520484396) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035945575395639430) (lf 8781713103371979554824) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16577781959) (lf 3408159))) (node (node (node (lf 1188989884648439812) (lf 3178857) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 93089501971846011145191444) (lf 8264961087021922041886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610133) (lf 9002839852772854530070) (lf 64327403610133) (lf 64327403610133)) (lf 140203773452463)) (node (node (lf 117110136283269) (lf 15033720928) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524816023593) (lf 7379517380278345973806) (lf 66524816023593) (lf 66524816023593)) (node (lf 136903762043093) (lf 134154915053656) (lf 136903762043093) (lf 136903762043093)) (lf 69827109511223)) (node (node (lf 99517413499013) (lf 1144031964036055126) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292319) (lf 9371954913417183887446) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 134156391448686) (lf 1892581) (lf 1892581)) (lf 14020088509751603462204)) (node (node (lf 11745452171) (lf 117659824472116) (lf 11745452171) (lf 11745452171)) (node (lf 48933166948361) (lf 7305586271203111387150) (lf 48933166948361) (lf 48933166948361)) (lf 136904835915977) (lf 3375405)))) (node (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877763625100) (lf 136352327729216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044953874296258696) (lf 6124994653782087483412) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16040960235)) (node (node (lf 11610988683) (lf 3375485) (lf 11610988683) (lf 11610988683)) (node (lf 9002857885867424759956) (lf 8264952085320225423400) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254355) (lf 101166076067876) (lf 65426915254355) (lf 65426915254355)) (lf 7852679219)) (node (node (lf 819742003734659206) (lf 1144003926154002462) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516139) (lf 7379562419573154644020) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 9002983986652628320312) (lf 1827027) (lf 1827027)) (lf 9372063017957968363734)) (node (node (lf 100616656707719) (lf 131951999451166) (lf 100616656707719) (lf 100616656707719)) (node (lf 1614019) (lf 90169080578056) (lf 1614019) (lf 1614019)) (lf 7852564549) (lf 3195139))) (node (node (node (lf 10000375941) (lf 3244369) (lf 10000375941) (lf 10000375941)) (node (lf 131404458746023) (lf 123159664394326) (lf 131404458746023) (lf 131404458746023)) (node (lf 129757137633420) (lf 7231952420594004721684) (lf 129757137633420) (lf 129757137633420)) (lf 16980484331)) (node (node (lf 10671480971) (lf 10603749406) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730989123407757334) (lf 9298113868637915480104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441649815) (lf 135251071254566) (lf 119311441649815) (lf 119311441649815)) (lf 68727329300533)) (node (node (lf 10671546511) (lf 819754099167117364) (lf 10671546511) (lf 10671546511)) (node (lf 499765) (lf 8855337975369133785142) (lf 499765) (lf 499765)) (node (lf 1826911) (lf 118760409858116) (lf 1826911) (lf 1826911)) (lf 66527500640313)) (node (node (lf 57727112241161) (lf 139649252048936) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377182341) (lf 8560172030501967134728) (lf 125908377182341) (lf 125908377182341)) (lf 7047274535) (lf 3211535))) (node (node (node (lf 4765048839) (lf 3318163) (lf 4765048839) (lf 4765048839)) (node (lf 12282388627) (lf 6641584558137745408030) (lf 12282388627) (lf 12282388627)) (node (lf 102158438002440724053245970) (lf 90170020102166) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8523751535)) (node (node (lf 14161191059) (lf 13087801408) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 8265006130714777223212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 1507384) (lf 48934106603593) (lf 48934106603593)) (lf 139104664461493)) (node (node (lf 1368227) (lf 1135012667535679552) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 9371954901322555981888) (lf 8523358271) (lf 8523358271)) (node (lf 17114587295) (lf 130856380121176) (lf 17114587295) (lf 17114587295)) (lf 136904835801273)) (node (node (lf 1044928033423917192) (lf 109962840309806) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259987013) (lf 134149546344456) (lf 57729259987013) (lf 57729259987013)) (lf 1908841) (lf 3522847))) (node (node (node (lf 11342520453) (lf 3482023) (lf 11342520453) (lf 11342520453)) (node (lf 101716973740197) (lf 9150485867354883948574) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530389) (lf 7969885235038023893014) (lf 119311307530389) (lf 119311307530389)) (lf 1144046262788374702)) (node (node (lf 954862087049461892) (lf 16107462768) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107974313) (lf 8265006131814288850990) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622493385) (lf 130857453863016) (lf 123709622493385) (lf 123709622493385)) (lf 113038991888536552793096246)) (node (node (lf 6641602578041397330052) (lf 1135043456478969976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325151) (lf 9372081019704308629600) (lf 17114325151) (lf 17114325151)) (lf 1876131) (lf 139104060407996)) (node (node (lf 1417261) (lf 138550545711156) (lf 1417261) (lf 1417261)) (node (lf 7047028745) (lf 91268994875406) (lf 7047028745) (lf 7047028745)) (lf 132506789388489) (lf 3408175))))) (node (node (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 11068532865973856059428) (lf 117659958689846) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107668906183) (lf 135249460641806) (lf 128107668906183) (lf 128107668906183)) (lf 136905372803273)) (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447589) (lf 8855446048566051340318) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307415701) (lf 8707610890496253411364) (lf 119311307415701) (lf 119311307415701)) (lf 7584211049)) (node (node (lf 30238650327047) (lf 16643981379) (lf 30238650327047) (lf 30238650327047)) (node (lf 106115288703145) (lf 8855392014166615818286) (lf 106115288703145) (lf 106115288703145)) (node (lf 1117015867454570708) (lf 1949806) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 140204444672215)) (node (node (lf 1368103) (lf 1144052856904466556) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 78074452492296) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1925315) (lf 1720444884563509310))) (node (node (node (lf 4630585349) (lf 3522881) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 123158724870216) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906463941) (lf 6125057704176870785044) (lf 15906463941) (lf 15906463941)) (lf 1071986469458493610)) (node (node (lf 1417357) (lf 3506557) (lf 1417357) (lf 1417357)) (node (lf 31339772796967) (lf 8855256902879259574312) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 118758262374436) (lf 65426780905495) (lf 65426780905495)) (lf 16577880275)) (node (node (lf 156134677839884) (lf 819749701120606252) (lf 156134677839884) (lf 156134677839884)) (node (lf 1548459) (lf 9298059832039456702516) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 127555697705016) (lf 8389402717) (lf 8389402717)) (lf 9372058511608756486326)) (node (node (lf 6715398561535624495238) (lf 95668786282536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734143692805) (lf 107761266884616) (lf 46734143692805) (lf 46734143692805)) (lf 15638241477) (lf 3416479))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 1071952929991475342) (lf 131956428636256) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 909327) (lf 9076626827968315326484) (lf 909327) (lf 909327)) (lf 16980517101)) (node (node (lf 96217938911371) (lf 11678277678) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107859607) (lf 9298167911833444024360) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 118758396592166) (lf 135804653068487) (lf 135804653068487)) (lf 136905641320629)) (node (node (lf 1581215) (lf 1116991674574110772) (lf 1581215) (lf 1581215)) (node (lf 12953559221) (lf 9371909859828724056118) (lf 12953559221) (lf 12953559221)) (node (lf 778327) (lf 8560262136579375169606) (lf 778327) (lf 778327)) (lf 13872496543862660726840)) (node (node (lf 101716168335525) (lf 109962706092076) (lf 101716168335525) (lf 101716168335525)) (node (lf 127008023060679) (lf 8707754990291166740488) (lf 127008023060679) (lf 127008023060679)) (lf 16040927463) (lf 3277079))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 31339638579221) (lf 7379481342685233922078) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134419) (lf 108861718052886) (lf 14430134419) (lf 14430134419)) (lf 8523735087)) (node (node (lf 3556941843) (lf 14227767331) (lf 3556941843) (lf 3556941843)) (node (lf 66524279136309) (lf 8265096202707324796972) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287332425) (lf 118760544075846) (lf 53332287332425) (lf 53332287332425)) (lf 9298276040563618382004)) (node (node (lf 88255274378863047984037892) (lf 1135023665269669972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341871) (lf 8855446071655795523656) (lf 8523341871) (lf 8523341871)) (node (lf 15101321433) (lf 130857453863016) (lf 15101321433) (lf 15101321433)) (lf 1121531562716496056)) (node (node (lf 3154485291) (lf 136351119769646) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 134149814779916) (lf 57730333745223) (lf 57730333745223)) (lf 108807751488355205487820840) (lf 3162407)))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 1138823) (lf 1138823)) (node (lf 130303739125901) (lf 138550679928886) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502109321) (lf 7969885230639977381902) (lf 119310502109321) (lf 119310502109321)) (lf 9150666052579048063176)) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025317) (lf 7379472340983537303592) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406084) (lf 108862657576996) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132507124990184)) (node (node (lf 100615985488019) (lf 16913031292) (lf 100615985488019) (lf 100615985488019)) (node (lf 864792845495992488) (lf 9298167915131978907694) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778333) (lf 7969876246530466807864) (lf 778333) (lf 778333)) (lf 136905775308983)) (node (node (lf 56628003266567) (lf 98966650126366) (lf 56628003266567) (lf 56628003266567)) (node (lf 12953575609) (lf 7305577260705321746440) (lf 12953575609) (lf 12953575609)) (lf 1876069) (lf 140204243271902))) (node (node (node (lf 2483200005) (lf 3227973) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 139651399532616) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14832672909) (lf 6789149498030877360148) (lf 14832672909) (lf 14832672909)) (lf 68726792478765)) (node (node (lf 2080497675) (lf 3408255) (lf 2080497675) (lf 2080497675)) (node (lf 30239992635415) (lf 7896107275837910876200) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215052822) (lf 130852890460196) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2007157)) (node (node (lf 1279072875734794252) (lf 1080971124496269356) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 104466222563498) (lf 9150593965840568942644) (lf 104466222563498) (lf 104466222563498)) (node (lf 1024093) (lf 134152767569976) (lf 1024093) (lf 1024093)) (lf 66528440393785)) (node (node (lf 8486322024707295297670) (lf 109962437656616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940565910645915652) (lf 129751499767816) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15906676901) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3539287) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 136355548954736) (lf 1466419) (lf 1466419)) (node (lf 925769) (lf 7969885233938512265236) (lf 925769) (lf 925769)) (lf 139104127590573)) (node (node (lf 1171593) (lf 12080144436) (lf 1171593) (lf 1171593)) (node (lf 135801968418967) (lf 9298275998224501112872) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191327264458147414166) (lf 108863999754296) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139104933028069)) (node (node (lf 15033958558) (lf 1080963977066709046) (lf 15033958558) (lf 15033958558)) (node (lf 16980091061) (lf 7822320312737077985344) (lf 16980091061) (lf 16980091061)) (node (lf 778271) (lf 127556637229126) (lf 778271) (lf 778271)) (lf 136905775554745)) (node (node (lf 128105521160359) (lf 131952938975276) (lf 128105521160359) (lf 128105521160359)) (node (lf 963880284776317062) (lf 118756383326216) (lf 963880284776317062) (lf 963880284776317062)) (lf 16577847527) (lf 3490077))) (node (node (node (lf 13355901063) (lf 3260771) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864357) (lf 8264952079822667284510) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972369429) (lf 1228822) (lf 48933972369429) (lf 48933972369429)) (lf 132507192058031)) (node (node (lf 5704687637) (lf 14362632278) (lf 5704687637) (lf 5704687637)) (node (lf 35737953542185) (lf 9371954890327439704108) (lf 35737953542185) (lf 35737953542185)) (node (lf 12691900403601495457864) (lf 1622086) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 2023543)) (node (node (lf 95119098552453) (lf 1135024764781297750) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575583) (lf 9298167936022699835476) (lf 12953575583) (lf 12953575583)) (node (lf 827427) (lf 130857722298476) (lf 827427) (lf 827427)) (lf 1711436585663037500)) (node (node (lf 11745468587) (lf 105565196386356) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 127552744914956) (lf 7047028805) (lf 7047028805)) (lf 136905372803303) (lf 3326247)))) (node (node (node (node (lf 1204363) (lf 3506491) (lf 1204363) (lf 1204363)) (node (lf 1062952877763674276) (lf 117660629778496) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 972888033719779464) (lf 127552879132686) (lf 972888033719779464) (lf 972888033719779464)) (lf 9150666052579047833768)) (node (node (lf 3020005387) (lf 3539321) (lf 3020005387) (lf 3020005387)) (node (lf 134702322458773) (lf 8264925063722461151272) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 130852890460196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16175186152)) (node (node (lf 118208171532423) (lf 783713201077731358) (lf 118208171532423) (lf 118208171532423)) (node (lf 1116998273120764072) (lf 7379517383576880857140) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1827037) (lf 9076689898154307928120) (lf 1827037) (lf 1827037)) (lf 140204310323415)) (node (node (lf 100617059377319) (lf 116558836432926) (lf 100617059377319) (lf 100617059377319)) (node (lf 581699) (lf 82472499068936) (lf 581699) (lf 581699)) (lf 7852630117) (lf 1148553160883421374))) (node (node (node (lf 10000343173) (lf 3211591) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971431) (lf 136353669906516) (lf 131403384971431) (lf 131403384971431)) (node (lf 129755929673868) (lf 130851816718356) (lf 129755929673868) (lf 129755929673868)) (lf 139104396091627)) (node (node (lf 3154239495) (lf 3539327) (lf 3154239495) (lf 3154239495)) (node (lf 93696104730989123407855654) (lf 9371846801737359360040) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881991) (lf 118758396592166) (lf 122610110881991) (lf 122610110881991)) (lf 68727597867093)) (node (node (lf 1288081174635470870) (lf 819750800632234030) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 532541) (lf 7379562420672666271798) (lf 532541) (lf 532541)) (node (lf 1810645) (lf 108864805060676) (lf 1810645) (lf 1810645)) (lf 66528306077785)) (node (node (lf 57727112241189) (lf 131952670539816) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369674949) (lf 101164197019656) (lf 15369674949) (lf 15369674949)) (lf 9003074085041038983332) (lf 3178765))) (node (node (node (lf 4764852231) (lf 3440987) (lf 4764852231) (lf 4764852231)) (node (lf 12282405043) (lf 139654620758136) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 9003074038853966594068) (lf 1728595) (lf 1728595)) (lf 1957999)) (node (node (lf 3422724115) (lf 12885426211) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 9371756731943835041836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 130854232637496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905641205941)) (node (node (lf 352291) (lf 900825483422728227) (lf 352291) (lf 352291)) (node (lf 4362592311) (lf 9371846814931498893376) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 9003056061838852423768) (lf 15101321375) (lf 15101321375)) (lf 136905641238745)) (node (node (lf 128105521160329) (lf 98967723868206) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646665) (lf 9003074032256896827400) (lf 1646665) (lf 1646665)) (lf 16577781927) (lf 3440927))) (node (node (node (lf 9740205152082650513412) (lf 3211625) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93091568025198314593337380) (lf 8855256897381701435422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632900) (lf 9076626829067826954262) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1144046262788374758)) (node (node (lf 98966046916740) (lf 15033172035) (lf 98966046916740) (lf 98966046916740)) (node (lf 11511308765289750364200) (lf 7896026214343152943150) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 123709622509769) (lf 135254426697816) (lf 123709622509769) (lf 123709622509769)) (lf 66528440279095)) (node (node (lf 125906229502117) (lf 1135030259721961539) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 9372026976508780085344) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 135256305746036) (lf 1925349) (lf 1925349)) (lf 139104597410012)) (node (node (lf 15772016811) (lf 123157382692916) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 82472901722126) (lf 57729259970569) (lf 57729259970569)) (lf 136904835915945) (lf 3391789)))) (node (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 138551351017536) (lf 1433647) (lf 1433647)) (node (lf 1044953874296242312) (lf 6789077440436839301140) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 15906726091)) (node (node (lf 1155211) (lf 3391869) (lf 1155211) (lf 1155211)) (node (lf 9002839869819446395028) (lf 9150395800859894513704) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 7305793448880598712356) (lf 65426915254343) (lf 65426915254343)) (lf 7986896979)) (node (node (lf 963857191810515078) (lf 774711505823563816) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 417835) (lf 7896071253637961613364) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 9076770962947600744504) (lf 1827019) (lf 1827019)) (lf 9372063017957968363702)) (node (node (lf 127005875314855) (lf 136350046027806) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630403) (lf 91268592222216) (lf 1630403) (lf 1630403)) (lf 7852564517) (lf 3219847))) (node (node (node (lf 11074117765) (lf 3342673) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 131955757547606) (lf 131403384938639) (lf 131403384938639)) (node (lf 909387) (lf 7305739396888977145876) (lf 909387) (lf 909387)) (lf 15906726061)) (node (node (lf 11745222795) (lf 11275624488) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 8855401018067335692328) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 1359910) (lf 135804250415255) (lf 135804250415255)) (lf 68727329169461)) (node (node (lf 12819095703) (lf 864790095440904244) (lf 12819095703) (lf 12819095703)) (node (lf 8389107765) (lf 9371846809433940754486) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 9003056050843736145988) (lf 6510338135) (lf 6510338135)) (lf 13872496543863466164312)) (node (node (lf 31338833158153) (lf 95669054717996) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670170696942895236) (lf 8707745983091911983112) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7986864231) (lf 3244303))) (node (node (node (lf 9597689991) (lf 3375457) (lf 9597689991) (lf 9597689991)) (node (lf 16308953267) (lf 8855193846986918133790) (lf 16308953267) (lf 16308953267)) (node (lf 14430150867) (lf 9002749780780306956310) (lf 14430150867) (lf 14430150867)) (lf 69826572574767)) (node (node (lf 12013723795) (lf 13422362659) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 9298023798844391161900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 108864805060676) (lf 66526426882133) (lf 66526426882133)) (lf 139104664330421)) (node (node (lf 1400995) (lf 963880277192015907) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 8855392028460266979400) (lf 4228309039) (lf 4228309039)) (node (lf 1144037465621446814) (lf 9076897081329353392216) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 1121531563521933528)) (node (node (lf 8560118005452542083208) (lf 116559910174766) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 40136939708425) (lf 135249057988616) (lf 40136939708425) (lf 40136939708425)) (lf 66528037642341) (lf 3178789))) (node (node (node (lf 13490004101) (lf 3391859) (lf 13490004101) (lf 13490004101)) (node (lf 101716973740181) (lf 9298059819944828796958) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 8560181045397803286550) (lf 117112149942421) (lf 117112149942421)) (lf 1144046262788341934)) (node (node (lf 116560313360516) (lf 16107044931) (lf 116560313360516) (lf 116560313360516)) (node (lf 136901614297269) (lf 7896107279136445759534) (lf 136901614297269) (lf 136901614297269)) (node (lf 136904298930389) (lf 135255500439656) (lf 136904298930389) (lf 136904298930389)) (lf 140204444672243)) (node (node (lf 8412526040113757855906) (lf 1135043453861691459) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9371810785588483047582) (lf 9298276037806919712880) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1925351) (lf 1139544861982818492)) (node (node (lf 24741897609229) (lf 139650057355316) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745161) (lf 101164599672846) (lf 57730333745161) (lf 57730333745161)) (lf 132506789388457) (lf 3457327))))) (node (node (node (node (node (lf 1138821) (lf 3424567) (lf 1138821) (lf 1138821)) (node (lf 11068532865973856059404) (lf 123157516910646) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119310502125705) (lf 1163278) (lf 119310502125705) (lf 119310502125705)) (lf 136905372803241)) (node (node (lf 2885787659) (lf 3277175) (lf 2885787659) (lf 2885787659)) (node (lf 103916265447573) (lf 9150593953745941037086) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771093) (lf 91270471270436) (lf 134704738771093) (lf 134704738771093)) (lf 7584194665)) (node (node (lf 47830836371463) (lf 16644595832) (lf 47830836371463) (lf 47830836371463)) (node (lf 136902151184565) (lf 9298122879135705120814) (lf 136902151184565) (lf 136902151184565)) (node (lf 1117012018962530504) (lf 1998964) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 140204444672183)) (node (node (lf 30239724216359) (lf 92369580261406) (lf 30239724216359) (lf 30239724216359)) (node (lf 175926223028284) (lf 8707502788712033533960) (lf 175926223028284) (lf 175926223028284)) (lf 1925283) (lf 1720444884026638398))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 11142112669538808283150) (lf 131954818023496) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13624713357) (lf 90169885884436) (lf 13624713357) (lf 13624713357)) (lf 1941613)) (node (node (lf 11610988677) (lf 3539325) (lf 11610988677) (lf 11610988677)) (node (lf 31339772698647) (lf 9297978760649094119464) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 8707908128071660404772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577880243)) (node (node (lf 156136825323532) (lf 900814494413422636) (lf 156136825323532) (lf 156136825323532)) (node (lf 1564851) (lf 9371846808334429126708) (lf 1564851) (lf 1564851)) (node (lf 794717) (lf 129754720993336) (lf 794717) (lf 794717)) (lf 2039929)) (node (node (lf 8486322024707362447522) (lf 98967321215016) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11953868501719538221060) (lf 108860778528776) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 15638241445) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 3408215) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1071961176664260750) (lf 136354475212896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7449698319) (lf 101165002326036) (lf 7449698319) (lf 7449698319)) (lf 139104396091565)) (node (node (lf 96217938911367) (lf 11677491246) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669479) (lf 9371954888128416448552) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 8707908129171172032550) (lf 122609976533143) (lf 122609976533143)) (lf 139104664576213)) (node (node (lf 1843359) (lf 1135006073083625524) (lf 1843359) (lf 1843359)) (node (lf 12953559213) (lf 9150593966940080570422) (lf 12953559213) (lf 12953559213)) (node (lf 8523604055) (lf 8781623065464292442182) (lf 8523604055) (lf 8523604055)) (lf 13872496542763149099064)) (node (node (lf 92919941079177) (lf 116559775957036) (lf 92919941079177) (lf 92919941079177)) (node (lf 127007083520135) (lf 108860778528776) (lf 127007083520135) (lf 127007083520135)) (lf 16577798375) (lf 3375389))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (node (lf 29140480991253) (lf 8264925058224903012382) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309182611) (lf 118757322850326) (lf 16309182611) (lf 16309182611)) (lf 140203907735787)) (node (node (lf 5704425491) (lf 14228414548) (lf 5704425491) (lf 5704425491)) (node (lf 35737953558569) (lf 9298122878036193493036) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526963769429) (lf 127556637229126) (lf 66526963769429) (lf 66526963769429)) (lf 9150688575524852891828)) (node (node (lf 88255274414891845003001860) (lf 1135023662652096579) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341855) (lf 9298167929425630068808) (lf 8523341855) (lf 8523341855)) (node (lf 15101305049) (lf 9076897090125446414440) (lf 15101305049) (lf 15101305049)) (lf 1121530463204868280)) (node (node (lf 3154468875) (lf 138550143057966) (lf 3154468875) (lf 3154468875)) (node (lf 48933166964745) (lf 1146892) (lf 48933166964745) (lf 48933166964745)) (lf 108807751456828358694338600) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 1204359) (lf 1204359)) (node (lf 130304812884133) (lf 139650191573046) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595131529) (lf 108861181181966) (lf 128106595131529) (lf 128106595131529)) (lf 9150666052579048063144)) (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 7822194198753371848744) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117540287063797563540) (lf 118758262374436) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 132507124990184)) (node (node (lf 118208171532435) (lf 17046683683) (lf 118208171532435) (lf 118208171532435)) (node (lf 1116998273120780468) (lf 9371954891426951331886) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 761939) (lf 8560172056890246201400) (lf 761939) (lf 761939)) (lf 140204310421719)) (node (node (lf 88859811084653856798556166) (lf 100066161770526) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559225) (lf 9002677715489687502856) (lf 12953559225) (lf 12953559225)) (lf 7852597349) (lf 140204243271870))) (node (node (node (lf 4630683653) (lf 3260741) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 117661971955796) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15906414733) (lf 9002758786880050085908) (lf 15906414733) (lf 15906414733)) (lf 68727060930661)) (node (node (lf 3154239499) (lf 3441023) (lf 3154239499) (lf 3154239499)) (node (lf 65424633258007) (lf 8265042157312772997160) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748167) (lf 134151425392676) (lf 119311441748167) (lf 119311441748167)) (lf 68727597867123)) (node (node (lf 1302559) (lf 1116987276527599660) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 9298167918430513791028) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 135252279214136) (lf 15101305045) (lf 15101305045)) (lf 66528440295513)) (node (node (lf 1384489) (lf 116559507521576) (lf 1384489) (lf 1384489)) (node (lf 14295834821) (lf 1114120) (lf 14295834821) (lf 14295834821)) (lf 16443547845) (lf 3211529))) (node (node (node (lf 4764803079) (lf 3178841) (lf 4764803079) (lf 4764803079)) (node (lf 3691421747) (lf 138554572243056) (lf 3691421747) (lf 3691421747)) (node (lf 925793) (lf 9002902902068126203924) (lf 925793) (lf 925793)) (lf 15906676909)) (node (node (lf 1155209) (lf 12214255651) (lf 1155209) (lf 1155209)) (node (lf 105015642742935) (lf 8264925065921484406828) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 118759604551736) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139104933028053)) (node (node (lf 1335331) (lf 1116992774085738550) (lf 1335331) (lf 1335331)) (node (lf 16980091053) (lf 8265042170506912530496) (lf 16980091053) (lf 16980091053)) (node (lf 8523603999) (lf 129755660517446) (lf 8523603999) (lf 8523603999)) (lf 136905775456473)) (node (node (lf 128104447402121) (lf 136350985551916) (lf 128104447402121) (lf 128104447402121)) (node (lf 1035937878814244998) (lf 8707908112678497615880) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16040911047) (lf 3522845))) (node (node (node (lf 13356032135) (lf 3309923) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864341) (lf 7379517371482252951582) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 7305739397988488773654) (lf 64327403610181) (lf 64327403610181)) (lf 140203907735727)) (node (node (lf 10182981059645083369476) (lf 14362001475) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023605) (lf 9298239971626505338924) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709622509781) (lf 127557845188696) (lf 123709622509781) (lf 123709622509781)) (lf 66528440377399)) (node (node (lf 99517145063557) (lf 1135024762163740739) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114341567) (lf 9371954912317672259668) (lf 17114341567) (lf 17114341567)) (node (lf 942183) (lf 134156257230956) (lf 942183) (lf 942183)) (lf 1711436585662906428)) (node (node (lf 11611234443) (lf 109963242962996) (lf 11611234443) (lf 11611234443)) (node (lf 4899512329) (lf 6789068429939049660430) (lf 4899512329) (lf 4899512329)) (lf 132506789404873) (lf 3162411)))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 1062944631225090188) (lf 123158187999296) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044945627757707400) (lf 130851414065166) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9150666052578913616040)) (node (node (lf 3020005381) (lf 3187075) (lf 3020005381) (lf 3020005381)) (node (lf 6936804533563976614036) (lf 7379508369780556333096) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834291348) (lf 134151425392676) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16175169768)) (node (node (lf 118209782210711) (lf 819744752982736926) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 8264961099116549947444) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 108863999754296) (lf 1810643) (lf 1810643)) (lf 140204310323383)) (node (node (lf 96218610196615) (lf 117658348077086) (lf 96218610196615) (lf 96218610196615)) (node (lf 614467) (lf 90169080578056) (lf 614467) (lf 614467)) (lf 7315693637) (lf 3162371))) (node (node (node (lf 11074084997) (lf 3457359) (lf 11074084997) (lf 11074084997)) (node (lf 131403384971407) (lf 138552693194836) (lf 131403384971407) (lf 131403384971407)) (node (lf 129757137682572) (lf 134150351650836) (lf 129757137682572) (lf 129757137682572)) (lf 16175177963)) (node (node (lf 3154370575) (lf 1335363) (lf 3154370575) (lf 3154370575)) (node (lf 93696104730989123407855638) (lf 8855392010868080934952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881943) (lf 127554489745446) (lf 122610110881943) (lf 122610110881943)) (lf 68727597867061)) (node (node (lf 1288081174635470862) (lf 900815587817930787) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8389140541) (lf 8265006136212335362102) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 8560262135479863541828) (lf 16980353237) (lf 16980353237)) (lf 66528306077753)) (node (node (lf 31338833174537) (lf 136350717116456) (lf 31338833174537) (lf 31338833174537)) (node (lf 14295801989) (lf 7305793433487435923464) (lf 14295801989) (lf 14295801989)) (lf 7986815079) (lf 3244301))) (node (node (node (lf 2617434119) (lf 3490139) (lf 2617434119) (lf 2617434119)) (node (lf 12148170899) (lf 139654889193596) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 134150351650836) (lf 5839167571) (lf 5839167571)) (lf 69826572574823)) (node (node (lf 10134659219) (lf 12886237248) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 8264961094718503436332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 134152767569976) (lf 1777753) (lf 1777753)) (lf 136905641074869)) (node (node (lf 417827) (lf 900825483422752832) (lf 417827) (lf 417827)) (node (lf 4362592303) (lf 9150593972437638709312) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 9076843038133824847960) (lf 17114587351) (lf 17114587351)) (lf 136905641238713)) (node (node (lf 828755251310133384) (lf 100067235512366) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 4899528773) (lf 129751499767816) (lf 4899528773) (lf 4899528773)) (lf 15503777959) (lf 3473695))) (node (node (node (lf 11342520455) (lf 3285391) (lf 11342520455) (lf 11342520455)) (node (lf 93091568025198314593337364) (lf 9297978755151535980574) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 101165136543766) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9372026984762366017710)) (node (node (lf 116558232961156) (lf 15033983072) (lf 116558232961156) (lf 116558232961156)) (node (lf 11511308769138242388008) (lf 8264961095818015064110) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 136904298930391) (lf 1769560) (lf 136904298930391) (lf 136904298930391)) (lf 66528440148023)) (node (node (lf 125905692565637) (lf 1135039055815114819) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819226783) (lf 9298276029010826690656) (lf 12819226783) (lf 12819226783)) (lf 1990885) (lf 139104597409980)) (node (node (lf 15771984011) (lf 131953475846196) (lf 15771984011) (lf 15771984011)) (node (lf 7047159881) (lf 90169483231246) (lf 7047159881) (lf 7047159881)) (lf 128108608430249) (lf 3457325)))) (node (node (node (node (lf 872488965) (lf 3440961) (lf 872488965) (lf 872488965)) (node (lf 25841409253391) (lf 139650862661696) (lf 25841409253391) (lf 25841409253391)) (node (lf 1925323) (lf 9002686729286012026900) (lf 1925323) (lf 1925323)) (lf 15906726059)) (node (node (lf 11610988683) (lf 3416479) (lf 11610988683) (lf 11610988683)) (node (lf 9002857884217955877012) (lf 9297969753449839362088) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 8560172045895129923620) (lf 48934106488855) (lf 48934106488855)) (lf 13651122103080490516530)) (node (node (lf 963870386419851410) (lf 819747502097350696) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1414164371881738282) (lf 8265006135112823734324) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1728715) (lf 118759604551736) (lf 1728715) (lf 1728715)) (lf 9372063017957968232630)) (node (node (lf 100617059360903) (lf 138549069316126) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 8707610875103090622472) (lf 1663171) (lf 1663171)) (lf 6778560549) (lf 3260675))) (node (node (node (lf 13221601413) (lf 3342675) (lf 13221601413) (lf 13221601413)) (node (lf 131404458745999) (lf 136353804124246) (lf 131404458745999) (lf 131404458745999)) (node (lf 614415) (lf 7969822183543728963604) (lf 614415) (lf 614415)) (lf 139104396091621)) (node (node (lf 10671480967) (lf 11544059948) (lf 10671480967) (lf 10671480967)) (node (lf 135802102669491) (lf 9298122875837170237480) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 101166210285606) (lf 135804116164807) (lf 135804116164807)) (lf 112434528969722038816768052)) (node (node (lf 14966579351) (lf 954862087988478004) (lf 14966579351) (lf 14966579351)) (node (lf 499757) (lf 8265096208204882935862) (lf 499757) (lf 499757)) (node (lf 794719) (lf 127556503011396) (lf 794719) (lf 794719)) (lf 13872496543863466164280)) (node (node (lf 57728185999397) (lf 98967589650476) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 107761266884616) (lf 1630279) (lf 1630279)) (lf 7986798663) (lf 3277077))) (node (node (node (lf 10134560903) (lf 3408225) (lf 10134560903) (lf 10134560903)) (node (lf 16308920467) (lf 9297915704756752678942) (lf 16308920467) (lf 16308920467)) (node (lf 16309199059) (lf 9076536757075279380502) (lf 16309199059) (lf 16309199059)) (lf 7584210991)) (node (node (lf 14161207443) (lf 13423108168) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 8265042159511796252716) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 118760409858116) (lf 53332287348809) (lf 53332287348809)) (lf 134705544077493)) (node (node (lf 1466531) (lf 963880277192015939) (lf 1466531) (lf 1466531)) (node (lf 4228309023) (lf 8265105225299742343240) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 134154915053656) (lf 1843297) (lf 1843297)) (lf 1121531563521933496)) (node (node (lf 1044936279962468488) (lf 117659421818926) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5973286983) (lf 90169349013516) (lf 5973286983) (lf 5973286983)) (lf 66528037642313) (lf 3195173))) (node (node (node (lf 110512261111941) (lf 3195253) (lf 110512261111941) (lf 110512261111941)) (node (lf 134702591025331) (lf 8265105202209998159902) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510599237829) (lf 108861718052886) (lf 121510599237829) (lf 121510599237829)) (lf 1144045712696983726)) (node (node (lf 1237015) (lf 16107724912) (lf 1237015) (lf 1237015)) (node (lf 106115288719529) (lf 8265042160611307880494) (lf 106115288719529) (lf 106115288719529)) (node (lf 136903762026697) (lf 1900648) (lf 136903762026697) (lf 136903762026697)) (lf 136905775538391)) (node (node (lf 8412490009117514285188) (lf 1135043458626453624) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 76974940848136) (lf 1581121) (lf 1581121)) (lf 1990887) (lf 2089087)) (node (node (lf 59926403964941) (lf 105565330604086) (lf 59926403964941) (lf 59926403964941)) (node (lf 119310502125765) (lf 118756785979406) (lf 119310502125765) (lf 119310502125765)) (lf 136904835899593) (lf 3506479))))))
set_option maxRecDepth 524288 in
private def p32978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37aa3f6c6fb11121fb224bc15b1c61124e2498517092d3b661a382129d6b3ad474f43bd87360ef276bc5750cf13b562e3860e9da7147c28e84ca9da30cac1204ecf8b46184a766c32504813b2e2078ebc8f83225c3e042c9859204822b6c56d0ad60a9c0c84ec985920c4a763c31506260dcc762c28704fa0cb2695c1531a553b0e2168ec1884e148275dc5a51d7512fe25f85209d7f1bf42c54889903222220d5c15b0355220e44b88829d7b169430940018002042a695c5c11a553aee200860c9d730b1c0d54eb78c3619e275ac14506253ace34585c50cf13ab61cd8eac9d631f243e9482b83ea0cb23d7c7af10553abe0a985c105620642756c0431d5938d62e58e349d5b102c1de45bf872a16fc24e83c29d57001400985af09060ef2754c51d08613a9e2c1867e9d4b12dc259852089a70e4c2cd846f07551346268851b09a538360378e0c9d4711742674ea18d4216bc2c54d978736365a16dc05f01050b6616c832705b51fa62d187550c251ef605c87e9110a1ef274fc009000a046a74ec00502391d36350874d0e410f2e1ce83ca8f8b21dc3e24e9b80d20f3a150c16f01e60a76150832305393a662a083671d2f1e1474acd81026937ae0378dea9d2712e41e54e918a2a048e1ba8790823f048c007811e9d1f1c1c7194e8d85da3a1a745c159007a05ea744c2e305da27fa743c9f905e627b2375c0d701e91b9637585770dc921ee298843a8fef228c2f3c87b0fed16e62dc85e69d0b07941164e838b66060a23ec47d0a412276116889d113e1fea161c2c3057e0cb2740c37105a51c8e23385208e3f1c7c2bf87229cd30c7c734889a835b17540d64e7f86d6380240bc8b5063e209c40b4e3b856e22bc403c891100d357637b86f1141d226622f86aa906b20d443fc89910fd33f671d8cfc9a570aa40c8473b8022162a39ac73b0e6e1cd468e473b9a561cec6ae4e7d84aa0cb273dc72d0e56346273cc15b0ba2162a3d7c8990f5d39de33e88729ceb07b41204e738736103401c83bc9ce3162c35285209cdf102c3064e6d8b8a183a735c31f103639a6455881082d305443f181689ccf0d5c1c1476b8a5a1dac3d2c89d0f4a217c2b1476b8a5a1daa447c335070920ce45087410f4f1e9c44743a987260ea23f0c897106505960a881648b230e4c2c883ed07511ede3db87e09ccb1a8c29047e585ea1f9444b880c9cc71b743bc4e6181ae03da72fc55b06f61e4a72ece510ac5396e29a83af086539662ab87190f21395e1b180b7026d395630286969c4f0d5c7134e538db21b1c2c547818de21e02728c3871c9f218c43288229c9b0dbc2a987910b9a0d24299877b0c3603f2725c5531c930dbc3c94e478956391642487d49c87158c23981288f3b14e43bd40fd8ef21dec35085a90b1503e607c800901f91e6e001879d0f350f4e03683d29c831bf43c8851b0d5538fe3c38e3d915221721e9c39d0992174c1e94cfd99de33443998cfc9c7738ec667873119e938ee39d872f19b138e61bc87949c6f169c0e486109c6b056c16281cd035538ce1ba878e9c63172c0d54e2f84ba0cb2716c535086d38ae36b87629c53095416a4e27866e0e1a712c7df101d388e06b81209c430ccc6bd4e1f88ba148270ec4011bc9386e0f6821290eb1f7c43a483190b620c23efc8990fbd386617089a69bcb172470b47d19bca1f421e6c39d0799385e1ce83ce9c1b0e747064e039c061f4270ac655048d384e3d487d69c23186c33a4e0f835a17442ea87949c1b175c1e74e0b8baa06aa704c15b0359381e06e811a9c0b035c08d4e0391562172700c1ed048d37fe29a848e9bfb0e741e94dfb873a175c1e94df982b6175c0d64df788ba12523dbc8850f6d1efe43b87be9beb1a843704df38a6210ca6f8c5331bdf0d343bd4ded913220aa6f5c5d7035521164558844906f1f2442f47a98f5220da3fac89f0fe937a66c7885e9bcf21146f2c8ab1135212e432884a90931e9c4244de386920e423f1c83110b61f8a6f0c3471b79377e40188910f95377635b833d0edd376e30d86529bb3200c44888a09baf173433a4dd583da090a30bc5c70c19185630a85730c2d374e2bf85830ce937462b985750ce9373e1c588a49b9b024c3138dbc9b97173438e48798f5221e26d3c33f1b4d3726454889a9b8f363c6d94dc58a96196c3c04db3867636ca6e1c2dd0656092a6e0c15d02be0cb26dfc54b06b6196c6ddcdbb070936f60f682189b771eac3c34d7b8cb635ea6dcc4210a4136de19282429b6b0d3c328877c9b6714b435b876e9b630d546cd4daf903a1f2644f87c88fdf367c1c147998f321fbc0f54dad82d60d2c1094ae3866e0ccc5714dab873e0e842904da981c61ab424842078c66081a6d3c52d0c661dc26d2c2551b4707b41a5832c9b4314b40944d9f9b1e20726cec2ef13dd2bce1ab835515e5366e12782b69b3314b43b74d978b5e0ef26cac7dd0cfb225c3f2467b8cf615f433e482587061eb63d6882490d31e6443485709b2708b445887fd90f61ff23fcc8ab0ff1364622e84909b1f227c44e4d8d870e362e09b8d899036361e45587d09b0b153432d83670f0e360e09b8d8191661f6643287d8915322ac4544d7f812608626bec32305a935ee1ad854b0f0e1f361c387ab915222ac40d438b8f561f321c4c38b062e0e226bcc527066a04a26bbc41f0861) (ReplayFast.packedGroup 6 0x153c7c74fe187063f7e6cf87709fbb12447edc51f086d3f6629987789bb3093c6ec4fd7830a0ad26ecc33d1bb21dba7eac8070fa93f4e2e881a69fa306cc65b4fcf833e3f36060824090871f3c42148958f5a22527e5c65b0f0d3f2637887849f8f153405b81389f8b084c7e1c5ad03013f061a1852d0c4e1dc27dfc16b05313ef635c87409f771ab414d4fb98c8e1dea7dbc6491f6b029410c4e8d8b9a3a327d9c6331b4e1fdc1024fb18ffa08a27d7c3671b061e127d6c5cd0e353eae2e983ca9f5319943c34dd99bb209da7d3c8ad1b1e37727d2c45d09193e8e19482149f43024c0964f9f8a521ad43b74f9d8a963e3a7cdc6b51b313e666e4876e9f2f1e9c4574f95900222ca7c9c36b048d3e4637c87849f1f0d847c6c6f30f093e2e12788109f1337243c24f878186091a7c2cdd10b8a18427c1c5cb034d212e42588b29f03174c77b4f7f8b6205f27bec04102f53dee07f86ed05ad3de60ca82409eef169c0be4f7582fa05ec2b9800503513dce03683cc9ee3169c7b7c03702fd21be204886e9c4b3d441368e249e47019c7914edd80ca3b727b6c0db01e93dae1bd855b0f213da62a987909ecf01a47794f1f80ce3c7a718c57f1c613d9601e817e9ec7169c7364f578b663d5a7b0c03d01a13cb62d980451e593d7e03582c503553d7602085b1052a06027adc4c71bf93d6631181f89eaf01141de44b5896a12bc2904db1808636c2797c1c91e5d3d5614581809c3b01bc70e4f5184da3d427a9c06d1bc93d462ce81509e9f167c1d44f4d883e18927a5c25505ad389671282f49e9310143094f478eb6183a7a2c5d703513d0e30985c50d253d063cb87b501313cfe02b82a7032121d62d881808b7300c41ed815110ea16e279ec25506e20b5a79dc515099d3ce601b80829e6f0d2c6de4f35814a10d2799c06101053cc62d3817e85ef389417b4f2f8b96169c796c1ab035206046d2817e9e5716cc0c04f2986520862793c5b302fd0f3e03183ce8b7700dc0bd443b80c637920c7c5bb0376063a21ac4350a3210ea792c6490d213c8e11e8f218ba2382278fc23d10ed12261b982d68903119c35380e088f7120423d405980b2122278ec6c10b152156097814c905f1a6426986fb10aa20ba106c85d0ac50236106861f01193c6e1b483909e33158c3f8885e9e2f17540d44f1584ba2262789c1f50b153c462d487669e1f0b1408f4f0d8c46023604681f89e1729342708a3c910b17344424f098abe0532783cdd11cd93c162e285a10d16183a781c5a10c1d3bbe29885689d430dd41964e8d9ba61c9273dc5330ee939be2e78dfc9c9b204c3e34e4b89b226c22b5c67d0ad5390e29884308b2303c4070402b80561642707c32105b9370e2e387510c2521f612d80e090e721f4644482d891e17ae28f84328bd320ec416456b90e617ac2b585e88f3702143cd4db18916365a6bec063079921be031886e9947156c0a14c9f8842024264ec3711b85317e19582dc91570a9c1548c5e910f221c65183ed1939227e2708a22912f35f41c848918ece1a843b2488787c20f5c64f48859ba61c6a43ecc910372320a43bc5d103511efe3df800290e3175c1e8486f8b920f42436c5271c851f9602687e490d7056c70742078682081a432c06b1ddd15b602b856c90c70e6c750485b86fe3a3242cc7291cf5215e7268e4a8f03151c3c041678b4a39ba0a8c15102cd0e9e1c983a6875b0e4c1d6482785c236c20c9c15303250f0e1ca83c2831f054c0c7480b904e202a3edc8270fb51f3e41387ce90032194400481990ca218a3d1c8190f451ece40c87b28f43216c3d048039122200a34fc89f0d3d1fc644f87f08f3f227c3cf48139156204a402c8ab1009094e43b825290ab21dc44341eb910a07aa41dc88510751e5e44b87968d3f21f434f457190e215c2429c86f0ae121464368570907f21ac2b8451390b2144a40ac8550a25204e42885129003215c28947f190a6144a22dc83f08b50c7e40a831e8f3f204c18f42539002094a0f5c7f103d5000e3cf80028f2f1e5c00147a18f42000a3d1c7a300053c062c186529dff173c1e54e9b873a3a6a741c1591d05395e2a68e569c6f172c71b41f982ba07e20d4c15b0351069e0ad81a6830705640c1418182b206020bec15902f905fe0ac817e834b056c0d243d1873a0f42130c15f04c111a61d0846882f705640bd4d9986863662705c06b1c153b8e2e98ee29c6b01ac71a4e5986ea39626fcc06f1bf136d629c8db49dfb0cac19482d48f7302e43dc88289bd7072c6f5421b8d421c9210bc217064a086a77dc4031c2d3be601c840301053bde0318e169deb018c779c5cf1c2d36961b88da49ddf035c7774ef180c2072c75c4eef85a20482776c421086d3bae01c840d05b5382e0ad82d11c153ae60ad8eb89d27174c7494ee988ea217c420c89f10813b9e6d7838089130e54773447d891211f21d5c393075506460a98190835b01ac0ad82d1035937ae0ad8dea9dcf127c1e14deb858a37aa772c0691bf93ae62ea8eb89bf701bc6fd44bf898a12fa23dc47b0a413b8e1ce806d09920f42770c535092134ae2728a348fcb06dc15487e51a551ee644b87b89dbf00d40414ead8b4a3ab276ec13b02393ab62428eac902322ac408831e9d77172475d4edb8cf2160c3904e318b0619e21e7c39d0b9210241e7488982b6)) (q (ReplayFast.packedGroup 6 0x45960d6886b00ce328a76bc5731dad458e791886b00d6050a8b0c03b01ed457e0c382e7196145761d8911ea2b70cac1928f12a2b328ec0848998a2af0cac1928298a2ab031400d515384b21aaa8a8c2990536453e020817ea29b09643628e40a297095c00d51498daa1d7a8a3c535075e43d4246422d9cae0d8c11651458d5a0a7a886c7172219450e0cb80c70489450688f8005007237f420d513f848644dc123513d883e10840fc4f139b823c4c196513b86b20d545395139807a3cc2897c357225d44de03381aaa26b0c4c899c16b03b544c63028694a25f0d5457b512d84b20cb2895c109026144a62bb85730e41449e1968dc103e2162a892c06b10d5448e0ba8216a2430054090511f883a104c0318dfca23b01840d2511b875e10c288cc08f03f1445e7b590a71cbd44560b98216a22709ec19651118ab60dec3ca510f8ce6162a886c7110b15442e0f88f4ca1e313fc878510986aa1fba883c549026d44161ac8136a20719c47a651018cde1a3a87fc7ad070d43f61b9832ca1f705ac8658296a1f3042487bc549026943d628f8430a1e705c40f050f1875e124a877c58b21d6068416a50ed8c66340a875c7010e16162a874c7f91035122612a8488a1cf05ac0f050e5869605d40f68214a1bf19a4336858a9f670d0c7d94db786d636da837c33720dd16e62cf85b89fe30d947f8508f8b96423a3b6c2f10ed93ebe2a78fae9f7f0d2c7df4f4f80523d3a44fc4eb113d116e1cc845a84a7055c129479982aa1e620f5c15503d543362a790de9f230d847c850c7869a433283cc343218d3fde0188f4e9eb716c483c4e938a523fda68dc5cf1eb51cd61ce8e928e5f1cd439487310e5e346a108c5ad04213c9e0228f269ee3074c7b8487180de21c2741c0451d05438e1b38d871152153c86f81350dda03fc26750e186f219cc0cc8dd4a1bf0d9c3c24fbb868614b43e48d8f02523eec6cc4e81832a3a027c8c5471f21437621884350a3e024c24a80e30249436e380870b20e5048e2a98122a1b30ccc1c050d78a9e361c454813505561e1286ac5410ac5434e29e85270ac543463378e5e9c8f391c09a50cf85ce0e22077c085004e03ba6dbcdb7072138f62b18e3d0f093de61b88f78a19b1b443bb50cb86560c8c0b58214a1930cdc7cf50c78a5a04aa862c3290642192410c50c38ca21e72860c3790cde1e3a75fc7031d7d42fe1bd855b1cbe1e443358ebe99470dec65150bd86aa07941c0831f21770a941134211807a08440c150b9884a10ac29042bb8b52422215cc2bb06320ae20c7c04d031d10ee207843aa16f017c71150b5970a30040dd8bf880cb019406450b38b3e00c48594f478b9607347a3473b80261cea859c3a90fc60592858c42f082d42be1ff8568a15700f485550ad8e320b72855c5ad042205fa76ac7511da942a607b829ea14f173433c50a5806a03da6cacd9502c901ce1ea8072a147153c09b50a18bd20ea284fc0670191427629683430ee1426e72b90999b120e127a2c06f1e891efe296877081df1efc0774eb38c363aca84bc5cb1c6e183c3ad8414a12b1ebc1d350938d821aaa848c1c90c1d423e3ab81cd0c1d1ede3db8098a11b171433a508b80861baa844c61b1cf1421e0b98212a10b1b3c3bc416982d20ea2841c3a90f5e01d2822c543208942062e581a8a0ff0d641c2507d8102076a731c537069a398a83dc5d700de3cb283cc28d02f941de0cb81991bf941d63368e16a0e718dc320858aa0e316ac2d4848ca0df14947f0506d8ab21c3408b84cea0d70d541599069870a419e403881ea0cb1884290506381e61b5c24950618766107282fc10f022a006a82ec6450a72117427883af209212346bb8e52a0b7150429387f0a0b31174278848ea0af07cc123505587360e7c21850538c7e18d42c550518d921b6c2c5504f8a823e3471e8562a09b15fc2b986e6a097107420a85c91bf93e361b08f8ca09317bc1e28412a08f147c28e84cea08b04dc701ce030ac5410e27584e314752ece1eb83ef17653f360ca8244994f0c9419081971f9932165cc8ca703763212820c5b1030540fe1bc82498e0a155c3c8424584920ca4122503d8c8a10c281dc19505b140e6337900ea06f065481acefd04853ef62d381829f2f1e147cb82ef1f7940ce2a9900f86f21e4a3b6c6b7068218cc3b688a11146200c2f3900ea0630e0c817c7ab0f09364e3328d930f1140b62d8817e834f17540d3502b8a4a3772814c46501c104e62a783670df204e2813c06703494096771887105a9408e32e902186ce153c3c3501f8bc233fa80ec2e51bb1406e2ab8e4884f30ce40b182f104f140662d6817e9f77038c7dd50138de6093c40b8784827304243c48d81027138560548e14845b404c11650178b5a05f280ac7070f21404e3ec87fea02322a47c7500f82c6081418e8274a01b19743c1500b832a090a7c6c5411f1940264548fcaa00f181c0f044ab88ae137425550058da21de2429c19f1d011e863d08852a0071c4438b90018c8618e42c54fff86b63f262a38fc89ffb0d6c3c24ffb85da399a7e5c54b1f953fe64538f9a9fef0cf435e876e9f1315241b386f11f123e6a7f7c0a11fdd3fd62a683671f953fce17683829fe319743c34fef8136006a7f6c16b03ad3fae12a829a9fd3147421b4fe78b560ef27f2c7ef0edd066e0cd82d29fc7) (q (ReplayFast.packedGroup 6 0x40468088db2a5a3172c89b52cf84e23662966c33b0a5603b409452cb86aa0e126e6c3430a5a1f246c78dcc9c2b0d9c70a50f986be43e26e6d0791b9a1dc27f1c1a71fa61e527d3c52d1f4e3f8a964c3611f954b1e3e481288f97011479542738f96200c13952c58f92363c6d092c384de36627eac1090a920adc7ea8134a583058c64d52bfa57e2c5c1768b36a57f0b8c1738b1e84ef377c13b51f38da6162a5b8c52d068647cc83c48758432085401e887496872dc45a18b4896e32dc45bc86f716e52dc637986f916e148ee91d881aa57b0d6c7e552bb86660812887c671221d4ae64548ffca56f044c65152b58cb63412959c5390ef14ac600280f6a55f398493a52ad8536010414c52ab8d063352954c7a70fa94a9e01a81d6a54b1c7c69752a38a9e0d9c09a52a1869a1b7429b877ca1470d9c851529f869a466294ec3b701e637fa94dc5350872147c24a5299807210d294bd275006e0a5a94aca47146213a45125171a2e2285a8dbd1b7142d4a4e28d8142a5230f1420d528f8b4e168c14e528d888633b2945c10918d94a2632a80a904894a1e2c1857d0e414a16278845d25070ebc6ff48538226214a940c5a90ca549fe0bc829ca4fb05740ad8242a4f7155c3ca527999a632241008be0a4ef3f541594d83a0420d9c2a78d82a4eb0a5c925817ea4e716b4329527183320912937c6f90f1149b612a86d50d8a43ba914c36b245149ae22e84f124d314d41d7848ca4cf168430792658afa194a900c8a924020d7c6c388a921464974054881103c6091a931c113021a006a930d25900d6090292fc535246549761b0854f219a0abc09a50119136152c808525b807600f414e5259848e090492bc5d1035540161a690049c3f14d470f4f59811e3d62907c5390f3a18ec907484b9096129a92ac4650a41494e3d5925186660e1a8dfc373237d3d969258f65052d493e89e8436a49b363c7cf4f7b8a9e0d9c6c388a91ef540561ba9014a4970a5c2d8829aa4930dcc16a524780da04820cdc373033543f612a90fca443079491052458fb20c7a921c2990b5a45426c9c54b1b2549060ec81e100c2382291fd13d065948f629c86450ef948ee45490cca473061416a52378b5a376a91ac11723e91e861ad83868313062c0c487a084430d74454880504422042919c4f31b2148c62ac8142a45f18143b3522d9b3e3662915c345240946f612a91bca4530d141c852278a6a10c2912c559022e050a911c0ff0e323d2a910c65f0459487e1c588b2a43b181c34b50bb8fa61f5c3cf87fd2175486e0df8cb6a3e71f3c8f94b85970a2ff40de8bf6a43319ac3c751a78cce469a8f5c5c523d5485e37b920988ae391e2a48e469fa348246488fd11755485623284d4a41348240dd81c11905484e2f78690a4231cfc239874480bb0174030824085070cac1418214a41f3dac72f855b0b9a466a8b3d167142d3e8e7d18390a01b0d74806520d8696430a905cbaf197a06cc64c51f1869609ec8f85209972e06d45ce520786d60e42902c36f0721480e2e5860e9d2f1bb407f8e96a403195481051ff8de23eba8fec3431b4147ee2f68764a3f3118c37f91f78d8a454a74ac3670a9e3a548104b43968e1bc45a1500986c240228e5c367239547d612a82d2a28b0d0c8a251d78126475a8c6c3430a5a46328b7d16f20f147ce4538772a3e3082c19651ef80be046a8f6c5f10b1547ae2e38794a3d31ce43b751e791521e0a8f2c65d1489478e3078e6d0b8e1e3a7fcc3431b421f3c7fc51e188d214828efc7d9116643328eec54906ce3e440848e94a3b70d947e4428185020cb28ecccbf174206f464351d7871641e28eac2550e0e0b528e9c05f0241472e0f682411baa02a432a91cb214547467e981a70f1d473e12382410ba2473603081aa824f1f240934f2180c23c828e5cd812041066e089819aa3931c1c7b551c7a1fe229a8e2c46f1a21470e2a38ff0a3830ddc6d150e58c8643928dfc70d237b045c16b51bb870e206c8dcc8a91f5145166d08d9901c645128d6c0e323593f7629a8fdca36f281c17389b2a2c7156c1bd9162a36b0cdc3b751b38e321e528b3d167148d46c637690cca35f191c86351ad81260492806c6f3201908861108782a357152c3c251a9815204c28d3c6371e994696793829ca34705ac10b51a18ce638e28cfc6d502e20a728cec649042d42fe72f8667217d466e6d580fca2cb024c0955163a2ca458c88851998c8a1e727d4c54b1f51465e44484d09ef743347bd8134a32b145c28f8438a327181c347519182be452a8c7c1ed06f219bc860913f0baa375286bc35b21ad38568108e15214546363b88dcf20f1462e28a8fe8a3130c9c14b518783e20cb28c2c34b02ea1b5414c51838caa1a4286bc89b114e435c4125181903a0e1a6c6c5491b1945fe3e88772a2fb181c0b581d8a2f7024c7164221863a088415a51799b1e1dc28bbc2571b4545d6296834322de04a28aac0c722a9202e40588a6a2df373c6cc4ac3a2ea45bc561517585e60b9c5a35059875e4162891c3b1086939e63219122835301ac0d4473b8dc20a6a00cc37504aa18148a68e8f0e0e452472c86670cd63dac16a82d70e7639e400c811ca2e71b8414e5171948e0ba4503516f85d22a8a8b6cdaf070d446e29a911aa2d736241c35169875e10d28b3c2f31365299e1ab835914cd) (ReplayFast.packedGroup 6 0x13fc20d53ff882e0e6c1d8858aa7c3019c9f04add86862b729fecdf903bd4fee004825701e249d22c8c4610b214ef612c93bca7f3191c95053f7807e0ef29fac09327e70cd409553eda7da34dc1ee8d44a7e3057410a53ef87b62f029f6c3e907ea34c29f5cccf175206f464753e9866e1e829f3cf5708694f9601f8436a7c703fc26853e1a04e3c5c7a553df8b46169c14c53dd8b4a0ef29edc16f00860a729eccd8924a14f5e50984d914294f561ad91c6a7a728dc26c8a40a7a30da41b58df885070d2c14153cf869a41443be4e3d8a8238f29e6c53908614ede0ac93b6a797028c00d459184ae16429e4c5ad1edd4f1e1ac8386a78b0cac1929296a787382c12253c1851612529dfc6df05314ef63658898852b3c9c247829509194eee3659150a7730a7414d834b02fd449e1a59126a76f056c0eb53b5864e0c8414f53b3806a0a7a889c3750e224cea701c5431c0604d26c5c3591b1532de65b84e109ce28ba142c28522253a8612a8ea0a76326a44db82e913554ebe4d684eb136d16be2d786e0996f28fc26c8a34973b0cac192829e837306e46588cb703862e720dcd3af175606e45d153af837606dc66853ad8b4e370a8a5cdc122960cb2678cd9f071108961128cf0a75715fc2b986e0a75326742738994a38f0cdc8e391b4a74f432419b87eea74b139c4d753a3a13204da9d0ca1309ce286a890c89f147e137c514473b85361a84925873a801b00348904e159152361c0f683711c294e7e9668eb121f1087e1b1821ea3e71b0c8f9520f86f6483a97dc53725f54e760c38c60a7370794114539980d61332613c163184d4e5e79390171d1610d29a0c5371ca61de23dfc3430f92363c83c87bf01264d029cac6b904ed087e6c38805102204c410f82b28ff719742a7824f06c24d540f288ad0fa61fea9b2cdc90ee11fee3fd878926ca08a262dc16318b531a6634901718b54e4e19682bd04814e462d085a90ebd45668ac8a0696db16846ed4b2996522db45974b298d6e2ca29c7c303032a3bf47bc538d8b5a060a130c26106594afe95f8aa315360b84555519f8612467a166c37b239209240904261859a0982834c35520d14e2e2d391e2a713155c3c94e719b5639c2366c15f002e004408e82dc8c9b19343668776986f09b41358c36a70f155c807426181ba1a9c1304fd586be3f529c2c5a90dd14e0e1358c98a703042471d537f9136369a9bec1bb19794dee18a8cdaa6f30d1c97f526f86c249ba9bbc5591d454b6e1b892da9efb3df494d4b298d6a2ca29bac16319313dfe7bf90170eed4dce386811ca6e30d2497f536f849e09da9b6c34921094dae1128cbca6d30dfc7ebcfd713e94d9e1c4881b11524af29b2c2b102694d8e12d934ca6c308440f0535f866e1dc29adc6ff26b54d7637f846309954d6e3849072a6b34d543e9535786be0d9c5a4535583ca0ce43cf5353867a1dca9a8c5730b5a49029a7c57f1d4d4d361818e80a5ff0da497f534b8aba148274bc371032a0d9c2a78e811d2e0b5291cc7d30fae1e7c3fe824d2472089a861c34f21850ad612783552596419c15a53499b124b2a9a3c34f06594b3e18182d49b434b3c6d0506985c241a29a2c5af0dcd47b62fe91ec84ef0cec13b92cca6431c1499053438a6a1484213849496db1ae45b653418c4e085a7c5c35d1f154cfe0718494a67b00ec07a531386de4c22117c36b068e08ba5a3cb47163e4c4c58b4b47a67a4c4c5a3533d96ae0b9459b533b84ba0b5299cc19506e2472a6ddc35b1b75119e23386aaa0d7093c835421b8eca086c3b35337a64e1e1a99ac3770b02161c33a927ca0d70b848355333866a35ea998c25f06594cbe6c388a91c294cb6198931ca4df151c93752f19b42366407192f0a6574b346e78e92a65336bc9665327868622b445a8825a58a2092992c15902b60762991c67b1a094bfe1808390a10b14dc8424b0996124bfc587427781da09da8f2c16d014e085a584d1e50cb62c22152c2a504514c862798ea2a3730d948dc531f91361f1c19d8da104d23662110c22111354c761ad931b85de0e1298cc2b121994c5e3228774a62b206c4548fc8900f1bcc403531385c20ba45964b4785de2d1a988c35506b62d22987cd871152428c81080a9115d4c360ff8810a60f3afc976c539260d4bae3048696a027076497581de9faf4bb450b48af8caa092a403c36105ca093c2a790cd1f5e404c45780a903c6201c7eb8240a617078c0c28240a6130c2c1c853078c964c163668774a3670dd48d94f1d8a721e743bc863b0c963c72981c36905fe0e42980c8ad21994bfe32f8b74a5fb0c8c16b52fb8d9e1dd2912c37324494be61b6920f9b82483a133c0ed1461080e1338202a5ef182c0ef52f586e2065417f92f50fb222cc86690210dda195481a52f585fe0d9c2a790a3026a4bce05480ff25df4bbc7bc52f18d5a48ca44bc3690e0e225a977c32b1d014bb61778a46a58b0d0c9624f59846e3d62975c037208138ee1b086f91c763e42974c0e501d21e8a973c6270d2d4b762d692dca5cb0b2c12052e38b4e0602970c25d25bf1b0c44c52dd806e060296dcd8711523dec1958e14845f07b46e688ad0fa63852115c22f063608aa96ccdb31b923f2296bc5a7042d4b563138434a5a74a0c28f8e5a9b8f371c3e94fa986ca3ea2834d069104d1b4e36986c3221d)))) (q (q (ReplayFast.packedGroup 6 0x2c6e58d83f907c6352258dcbcd07be2f1a58ad1d9036e06c45cd4ab58fc60f543a7800515422aa667b8ced07b2338a550c5c71c2d2a3e69a83f31a91257e4af8bbf07d62f324afc3f907de34ea3f1c74f19ee1f8c1fc8bae92bb25745e683dd1a7525761ec83e7177d1f8e1ea87e3288233b24abc43b19d925560d88cbc8fc71d3c1ef8cf68f071d4466d46579a22350c6508c7919820a9c13682f48adf1afc2b78f3e8b1b05a42d2874f19c60fac67b42f785da4b020b4c2f70bfe05a42c692ed16a516360b486010bfe16349768ab28b1b1d442ff85a102d21e0c2c692ed164916368638a2a82d31f8c17b86010b4a16842fc85a70bfe16343a887490b8e1d3c81789550cae255c54b816905ce2c524abc6570e9e171c3a487510bfe169c2fc85a10b4a180417b87e3205e25544ab8aa105c234446938c9b0c6642ca4abc7e30e9e171c3a487510bfe169c2fc85a10b4a180417b902f0f06255232bc7e30e9e171c3a487510bfe169c2fc85a10b4a180417b902f12aa1bb4386870712ae195c55a878385da336a32bc6ed0e921d442c685ff0b4e16842d286010fc61d3c2e385f905ee40bc4aa870d0e0e255c19b835b151e2ab44ae895f05da3fcc6888d2d1a4e326c40d86b30c5222a47fb87831052195c4344a8f8e9e171c3a487510bfe169c2fc85a10b4a180417b87e3205e25543768a8e92af2c9c5478b2292ab2c6c55487070aea16344aa8b551ba2196c656826d1ae525565aa895712aa34446968d2719361acc3148ff7105221a432b86751a512aa65548b1b166a0b8c68f8d2d19362d841388b4d188e3d4429a848d0872036c99e502f9422098c2c686ed02d240bc500870d0e0e09545118a2d230a0d6c2a389c50f0a18cc831c8ad1b1e4272817c2e7135905a66888d27193618cc0188168995745b46bc4b5d89b2434a547c35b0a8e40bc9f447e38bf217fc513874f0e9217e42d287e31a762a3c5ae8a3d09be28cc6d88a4496bb136c51e4a8f8bf2180417b8a8f136a1c3450c82e714111f8e30085f90fc60f644da85f905ee2a3c50c82e714121d243a885ff0b4e50ec3868255053232ac6764b3b85ce26d2547cb3b0e921d442d2874f0bfe17e417b8d1f16a22a3c5ae8b61a38a34b259dc7510bfe16943a793ea951f1d3c2d2943b20c61d243a885a70bfe17e430092ed151e347c6888337053a038ca218b3b259636bc8fe4b3ba87a2cec3868b60a8870f641f98d17176a51060318082a87b50f45288707141150f6376835b0a8e40c2a1dc5f913ee17fc2fc8a270bf20bdc50c874f0ea217fc2d2943b05da4fae68f85c727d63442a1dc6010bf226d29f5c3d907e64ac65da8ef71a2d32ae19083231dc621c41694a8f8bf2293a17bc74f0e921d442ff85a70b42169417b8a8f287628ac6558c2727d532aea1d814b149213947d28a36951f17e42ff874f151e4ac4235814b195633da958ca8f0b4a16842fc87490e9e28cc7d2cf51244d3e8e3e491fc9ea3147c28c848c9b6314bc2468d6f8a3615a2655ca33148a13945134abd837a324a547c2f70b4a16842d38751157a2a3c5eb8c27819e10d2560c0ed184d2af63a787490bfe169c2d085a50fc618cc1d6943f138a272c26f84e5139250f44e34a918a6a1232547ccab037a349a3f1c74f19ed0bde2d285a10e9e50fc17b43a5801e4ac217bc74f0e921d442ff85a70b421694300944106fe163439383a505ee35bc31987e31b621c9c1bf8d6f0c661f8c54783471f452a3e5468a8f09be14d47d28a908fc72a4c1d6c0a5042d0bde69d8d5f075a34ec35e8d1f194a0dfc01882f702a10e963a787490ea217fc2d385f90b4a1804a20837f0b1a1c9c5588ac1157a34ec3f18ab7074a32946af8d1f0d7a510a3f1cab115822af469d846b075b32946af8d1f00623d443f183ac957b139426f8ab7287a2af26b7cd6f1a4e32ac6a0826d0062510e17b8f50a88318043a485a1287626e2a1fc5311d5215a2a1ec5351f4950ee1a487769b2314bc2778d90a5ab024c96a5439866e435471e885f10ce363c3d69437a36a1cb41c24833906646d2a1ac3370c663f7c92854338c8a4bea983d2fb1ed618ec983543186924662a17c3790f1d50b62e483caa85713fc2f98412a85318ec7a654278c961b643be542586ce3f2298dc3312635205e0f288171fe1508e29e84e10ac5508619d8128a7df0d9471e43f5a7de0fd41f48cdc82f705ec0be80050ae606aa8eac7ad071145f617e91d480330bf400c512b861245f256ec33515b919361a7864ca2070d7c89550bd83ea440a847c5a3211d119e12f84669a3701b468d47ff8ffe42f284bc1cd212d20be395882ea04b01b48124f9786b63e5a773c3351dcd38fe2a08e3f0ac52be61ad835706aa2be2a0fc9af1b6313944d64bb997720fb45e44d2b89d634aa5ffc2991b620a5a112cbff044a32d2a0ec3410edd506e19f812a824f158c093885ea8330c8416b4add867e2b728bcc33722f13b9e773812aa7ef16949fb4a838a82150c29e8a82a82f1214913541580d617626bfcfbb20f20cac6bf488f86b2223aa09ca5509d628b2a08ce0b0995503e0fb8624a7df33841ee8ce6974b4fb45dc93ef17910f6e5d58ba507b62e9aa06c51f0a321242a05c33f025150261a6877ca80f15047fe5405864e0c8414c54039c9e0e22118c18704614fc60ac93f0a803) (ReplayFast.packedGroup 6 0x4c8395051802641427f7c0131fdd394e0098e5290af004c42b40fd802603f22c5c0130b15006e009801aa16707449d64d47868a42ca608c5570e0a1e32606cc0d1822110c6a34c0d888211146064efb80c63beaa0ec2fd1c511e9629285410f493c5e78b82d7034937266e490cca3db004c9db91eca7db005c08d47af8b96073c8e6401f9e9e1ebc00f53eb9cd60e0a9e6d35510394f2e2968ee6905f072c7994031806220ba8b6d16d025549ee1b7927aa6d70cac19282969e5701147938f371e554d96009809d27954d264d589b705de269a725c9af1c9626ca99ed3d7142d425600985ad211101d6012909500e93a760048e9ca63b0bb41c44d819f52360472b531585e60e22984c3350add3e5e3788f96a5fb1bc47fe524d86b6150429292fc9c9f149c86a8e4f1e35486e06183771c013e1e1bb8f86a00f154c3c64f1b866a2e526f1c3750f2504b61a1812c975b0da45d64d7585f238a26b4c5411fe134be1b78de299a7301c9b58d04975b0be47a54abd99a62af45d64d258616401a4bcc525283921ce0e181bf1735210e43988430362486a496c6050ec9205e1b2881691ff0d2498448f786de1e3a475c34124991e963d28770908732c40da8cd08e6f030c912439f868a3c6a009c84300250e6e9b2902080270e7c1cd801309ae23fc47b88eb0a724f342198651012614fc39b48eb91fe23dc475844f12f11cde293856310be1f24095833f089e24b2398c35924a11cb639887371ad61cb469247378e521cdc69747319a5a35d43988d68a5f30d2497c4cf58152024c06848ff99ea004e00988f7108623fa97ec3371cb94b961708331269243e2915c303207523fe22788fe873b0d141ce522784d63292910c35f24130424904490d9c9e0e12421c843121947661bd8248a38b0d141839204a3130dd4180870725fa4bfa8bec5350929432e17c922aa16746241c84fb9869e191c3bb4985869e3ee2421c539130911de966884308ed40f60f2822d816e08b2758ceb125993ece0f28fb29fe7367c83f4e9386b63a4a78dc2f91e353f960bf829c9eab14e48024f3f8d6a3302749c331262a4c726d7c24f05ca1bdc7ea4cc1866e3f9260bd0cb1f7d25fe6d7812892e30da4169492186ca38fa486c8eb1219241e1ad8e3c91c7217c6c78e9291b70dd48be43a186920e7618383908027004c0a588da8027004c82a89071219004e00988e30a62004c7aa835b1fe61824302839d074223ac19a8c1712fe24842a582f3070a206c4548ffd1f921bb479f8970982f004c4c2c39f073640f2471c39f073623ac4c28533207915e605b8c1680273304009839f07360e842bc85330a421544471904b2143033c6f950558a6635ce2a985688b0b154c77745799ae615e42c28653073614c41cf902f814a10ca7f9c39b073a104c7aaccc111c53cfe2a884ca9e7337248644c8d8dd21d9a30fc61f19c92f8e6748c8d04022f8a73ac36b1ce93b8e2998e258aa215a270ec7511ed50ff69f683e707fa0fcc6994dab8aae14821f2c3d907ca2eea1f8c3f1178535ce298905499830e741cd8aa891d723ac66083d7073a33b26a1c5590299328665091fc9a530d1c9894d2782aa055c3cf495d868a257267ac5650ace36aa660c39b19c523ae47188eb1b1e42741cd87c925aa41e2475c85f120e23ac26b852d11ee31e629f856291d7241c4754b9586b60e12475c8eb11ed241e2988c7891d70e6c29f88eb10be1f246c7907925aa4272475c907172a23aa483c52d0ac60e6c1ce841309ce241c227860511fd32866e7909c99031ab4071917498f30e7c1cd90550866189c633c09323192e561cf839b074214d4246922708661ab4313809316e12a6e28f92268c3f33d42528c6687eb186c30f824684cf099c54d43db87ea0f6a5b0c3410c6614943b84b55814a3c9a1d5c03107552d4e299895e8fdf0d0c3f7909c969b100c6be483580b61a642df88350d7d2cd60208f54964f018c79c4b2594020ba45084b2380da12ec1ff83cc803f007c03a4ab589763dca550c5cd0cfd2a3e2cb90a108a5257e1a4877892bb0c1c90349578b8a17440ed45eb8a6a17ac24a421f86b20cc41278381043e206a43fc32b25c9203e1ad85252871203632486928fc702dc91041698c2a05a42e386108f832074411867d8f92363c40c865790da36622b7c2e9259515b61b78790898b0d2c6d191870cf110ee02f8ede85eb25745478bc680031c9c3a787490f061f8c17a8751035e0f544af8aa903a6073c4378ee3093210ec67b83eb1a86328432b8c79101a0a9c02b87c10002389221dccc107d6331217ac7e30e9e0bd421d84c5198910ee1ef843b1636073c661443b88760fe470e8ba0898b073c70e8b1a85eb1d3c67b874f05ea2c6c1ef895685eb1d3c3a4887f101e0f547718b230fc606bc3c1858d0b8e1c9c2b68ca502b23d5c23582f504de1314629456d87f215b2262c3cb073613122b6c43b0e9e1d2443f880f07aa3b8c591839b0fc606bc3c1858d0b8e1c9c5cd81591eae11ac17a826f17220f2c262c6ff098a2ad42c542f5854e0bd4406856f0cfa15b243fcd5f07f210ec5ed480f8f061d3c1ea8ee316460a9c3f181af0b1a1c9c136859d15420ef423582f50adf203c406887f0cfa15ba591cc8107f210ec5ca4ab5883e11f2550c01d1c491f8e3a787e3156a00e400283d51542)) (q (ReplayFast.packedGroup 6 0x39a248ec4791d851dae1829324843f05740af821f06920cb210fcc1f043e37043b5891d125224aa497c6830f0d24a61a28931125e03ec2278928926324c41a2857b0b121c9ca3f86e312f5247648e8345126215ec2c489650dc652044bd49658c0e18144b2491d82b6056448e497b868a248c0ac91751a5a32bc0718c3692cb002c00880828ed7087c3b580cf17ce258e0ac8947840232624a2cbe50402325a10fcdc1071e0d149db821f117924fe49f897b128e1ae44b2493f92c624fc35a89448ed71dac6e04c1b818609024b8c15919311dae1a2876b071e232c0a28c1b05c6311c4b888d09837306c0ac8c88843f232c1c7815b02b2051410f8c47189332245d181b31961311e178890292c71adc35e89628ed7311c45e8345071e3124484814b11e602040a288df120651f445c84eb0a861daa624d3250c16181c07d88df11e6114447d4c29988631541368c28988f056c0ac88bd071e075a622c15d02be0d1c1964c318ca20d3c9f84c2f81da232a612c3470c924fc24a4c15b0022005c0af811d249204824a1cfa90f56399a49ec93d129235ec4a14c2191ae0e3460fc38f1b8130761708388843f087c4b8c15b0022005c0af836926e625c210fc15911a2087c17183471912306e0b188be98330d541ab893492e3056c0af8970971b0d641ad891a87a3151c7fe87bf115903ee1e88017028e052c07d80111196239c46b88b9067613f45c58359023a23b42a48b8d08e22344154810921312e3646b88b906b22424465815b02be244499391dd219a234437682dd06e236044624b8b8a5e38923c4c52f09fa15a21e8c0fb11964cac48440fb8b0215ec0ad800b0022005c0af85330f12135c27e84f70a0203ec1de83d11832237c46588ed08ae051c08e88b901da11dc9cf8b8b0d5a23440418779060651da5c5cb8b07c60fbc6244b8b971a0f5c5c54c198f1213f447347899196002c00b80f51832306c4738c1d0a66052c96688d70f8e0d646c388a90ad2415429d8551122204d409b88ed094211143c44c1d81da14cc2c0801102964b3446b87c706b2361c2b4853b0aa204dc6fe84431899306e29986cf1ade124260cc533117215542b448ab8a663bbc3228fe8854f1b3c9194221a90e232c10fcdc11832235c15380170016521c07a8011044224441bd8379023622e446288ab11ce306c4768109043d306e2ab93209157056c076939f185a307447682b10e0a3112110cc1911ae093c153815b044223141bb88b91156242484288e704ee1ab47ec814c9157153c1aa833b264e426498c8cbe84431dfc60c821d06fa04f415380170016521c07a822112120a9c00b800b290e03d484288aa98330a9c00b800b290e03d40088dc106da0dac1b7811b118a2444110890926da22ae47380ed1865088619d824f02b605646238cbf193631dc13882b104423662153c017290e0044153811b05520db46e042a991960b8446b42a7a90e22ac4658017001603d40ad815905c622f41538c1b18320aa41368c212916307a153c2e3117a056c0ac82a705563094618826d291630ba455d48702b6056445582a7119609ac64348aba90e056c0ac88ab18b209ac46548ab82b25224171826f04d622f462e88ab29171d2499254899196521e005801702be056414c82970dae03daa42c58102b616240af82d305b20dd438d5483928e18cc4a15481925e51fe49186b7126151f648188cb0d6e2422a3dc5532071362e6c58388a6e74dcc16a547991f618cc484547786420b4a28cc6350a321e4c28a851d0ef60c94312451986420ca43bd85190c4938ce8868e32a8b71c54a2d547585c24dbaa39c66f0f2951c6123908904812ede1f28bb6a4fb091c93e9154923b0764421891c9b37042417286f706be366a90bc4dd242d426684c8134a8df14bc1d78df309f6147c247546d838e4732a35c5290fe150a60fa9428a8d31c0c339942ea8cf389c6c48e56a8cb168c6fa459f8b3e1e42a31c465021e133aa30c7150e1e162aa2fcfc90f563c6a7efc3371fbe0e1a84ac1ed048236f484a82128adb154c2b6497f866a25fc78d545d8f92363c9784fa381c63e8aa2dc5570f19516631387a49b531f246c791fd1b521dbaa2bc34d0ef136562a985330f22167c3c944778a5603b423b401f87de007a0c8ce351bd6104a026c2c52239008e01181b3009a36540c854558416083c196508b8a5e36c42b4851b21161242a29c5c70d4e162aa28c5530cf5513e15582a71975318663582a918c151363bc85150f22370475f544b9daa1d448945083804a0fbc0269082a1df15f417e82550afe15cc87754499e4e4f2421a459f8b9a1dec30d80fc88e31c1c09143ab8b3e11c41d5544780d20f32a22c61b0b9e162aa21c5010c0a1d72a20c337278d50f62918562a87704dc077d1fd01de41e2a1cc6070d294f3e68f8d6105523312983c7211d421c6a009c013260d449e0099126a75b004c9e75191802646428a5c01322954d060099340a3e7004c8f952638026498a9adc01326b53c760098f1ca4db004c936510f8026443a369c0130da5455600991549e27004c789515b8026456a85fc013217d4436009910ca007004c8014ebf80263afa86dc01321b5422600990888577004c15d500180264002877c01321dd437e00990dea1d7004c875505f8026417a829c01320a54176009905ca0e7) (q (ReplayFast.packedGroup 6 0x246e14c8c81052d1b3611080fb0b02056c00880170b12057c366872505fa521c19082d3028e0472366c22101f61b3419a88ed028e2e344888385103622a449241fd9036207440887c903fa506a366c15b05fa246a110c221120616242c0871b02b61b3416f891b92920b62366c91106b61b34a2f896c8d9b24441ad85890b021c6c19a815b02be0564296891b0ed625fc35686b701c6250414f8321028e1b3248dc35b28bd0f463d68f1a844308844b9895313024c2440d8d8721f2051c48d422186b6088478d881b1152251c7e48f9d1295088648182df02b20ba417989511296247c37883d10441251e4b58f91129d24ae29784ef1ae521561bf8854922f0b8419b91090edd20ce29486b509ba20ca473c33705de3fcc6ee48df9bd2508a462c53f1cb91d0663682b11a110df629291b4859b0df4481821f059a1ab4110830906061d0436788d711962344a3a88e68e830b34356822105be087c46b8335118a24243a088d0918b15ec2c482fb06061b8a3b5d22d07090df616686ad04420b7c10f857b0b121c9c1be86e305f6235c48488d1066a1d0691692ca86fb1dac11088c505f60df446f821f029a0b3435682df11da232c749891102461bb43a084d720a923161be876b11be0b34110821f122e231436e88b911a223b447388f38212485a462c727061d22fe19a8c2e86fb1dac46f8727059a088416f821f029a23cc17d82891b82005c008811b122e087c0ad837d06f222fc46288d1066607949848cbd125631b21bec91702b60df419a83851036361c4548911117223ee8519289204123ce2bd858917161b9a46fc21f11ae248c0a382cd04420b7c45f88f3118a0ccc2938357070a32ac41180e30a722064a1188ed11f613ac27388df20b2239a47dc6ad1c9e1d0448888958dda3daa166c947059a051c47942cd92c6251c166834d1b820d4c0af8159053e038c493822105f631343b582df112a0ccc1c2881d0f9235e2166c2cd0442087c187876b11f631344a3822105be056c0af83731246315460c852718b2045c91282dd01521bb445f88c5122207941ab8d92983323ec62a8c190a4e3166a1188ec98ab219c3d6838506ae231260cc37302b6057c08b90ac92c7251c1668221043e258c187835106e637024b1c94712461dac11082df05f6306445f85271dce258c3f78908989b0b344814c478a724c5a61ac4e7287930be2a18527070a3b9c40d80931b0e04dc60fc0a901a1245e1ac8355122d251e3b5822105be22fc19988b920fe20743e48359043e05640a68531183e24243f7894720f1307e005801702b21de41a680f51196301661c8d0704e232625c5c4ef17152fe62928562929b038c6c842cd843e0b3446b492382b605741bb8c1a859b088418480fb043e0b340a648fb86620ccc49142cd917e253411082cd061203ec18182df11f6181c5f2c6450d2d25ee2a0878691f723ec47942cd82b6004400b8159059a3dac6518751019a076a47dc333266a2be41c2881b1152231447d8d691221253600b822100160c2407a85870af605644a686531a0e30e464c8d0304e2520a4a6c21f04420c241a8892701f623cc16f815d02be0cb41a983771212161c2c0906f0c4e19fc8c949338ea63daa492cf9111a12256492893306aa0cd4379838512fe206c28692b88e831d0444a8388927714948e3492786f637023b5c21f11ad0aa661788e6844308849db808111bd08861ea8221043e235c45f892705524edc00880cd0b024c942bd860d02b6057400b815f028e22e41ac876b01fe046c7bc88c512760b541ba891127b24a8a49dc7191b0224423b5c35912061dac376893b05d2234438c891124a6433249dc6ed06b224ec38c8911127b48ec78d493b866616040ad858911a21c74a3d88c503ca32c4631838112570ab4735476b82b60b643b54927920600442c080170b1223b41548147023a22e4a4288d10e420ba437b810918e90aa622588f28443336c99293b70c0e182c110821f0b0e15ec0ad800b002e057c0ac89270ca614e43bc900506420cbc15480f5259e1c1c64c8c371279249e99293b70c0e182c11080cf043e0564493892b05520a74756843492574c943a7815b02be05649678373280a03ec0a64927a64a4edc303860b0442033c3b0892b0002249a495d3250c1615ec0058435077a340c97d93250c0e51e2110c0cf0b0e15ec005874904421b4436b8653077a10d2110c21f02b6057c07d814d1ed6088419082d519b60aa615488d08443161c2c093350cee005c00580f502ba057c0ac832d06e6088449d8935129a254c32e897a8ed73014468421f843e0db41b4892b17f20c840af8159060e0a6414b8c1f17ca056c60287490ed6210c45e4c1f802238125fcc21f06de24442c4821f06de0da42c0871d17ca24ac1b58bf9060a22f460f86f31205307e0ad8cbb030e23125fcc589043e0dbc1b485810e3a2f941b6815b17f230166028c1f18c2318a60fc2b1289e32c2602ccd9289e31aa5fcc01127d92f9610f836911a125960ad81591932255466d492b843e0db445c892b043e0dbc488493197f230141588bf09257087c4b2821f06d224c446883531256232a498c15b043e153c45683530fa624c409b497b992a30d41358cd4926302a41a989310f0d04e633280b7027125961b588c492631954669492b849e4d5445f492983ca) (ReplayFast.packedGroup 6 0x16fe00592628b3b002c9ad458b80163c722c4c00b18a9161e005910e8b03002c369457b80164552269c00b217d11be005910c8787002c80143ab8016466a166c00b1d7d0b2600590da8587002c80042878016437a138c00b21d5087e005905e82cb002c829415f801641720aec00b20e5056e005905082b3002c7f7413d8016218a07ec00b1ca503ee005885680b7002c07e40598016162a00dc00b0035015ea2a817e8063015c757402d8c4e460a00bd11b0a3e4a0a008c6652079002e005821f123e03ea005c0fb035e16042bd815b02ba0564016801102be002c18a8313050e252490582c31d8a184c208840905821342005c15f005a002c00b805901e9004609e802d01f606bc2c0857b02b6057400880170b1205646fe815f00b60c54189811d051e0a1c1518c99197a25249058ced1a0e31b498385c30c263b2c68483d50822338c252803119ed016e0af8581002237f407d8949005a03ec0d785810af6056c0ac87570ea21d6c0b28611193232f4905805b19da341c6848cf707aa170c20782a3093a00c46714165805a03ec0d7815b002205643028edf2415057e4b280fa827b03ec4b2802d01f606bc0ae8ec7005a002c00b813d05fa03d20a0c49d19d904f6016805b81f606bc1868059851e098c39382df01f606bc0ad801102b2326465e894924161e0c683859d0eb63b7c20784091a1233dc1ea8ce319da11bc41a402d81f606bc0ad800b0022056461c8c9912922594905802d00b21c9c3ab87510eb6341c6848cf704e211cc2ce86990d7e2204418808307aa103c2698ce280b303ec0ad8159241625944a48cbd193206bc2c0857b0022005c3098ecb07aa10442048ce319ee33b41d5805b0b8620a43f08059078616fc63684990592342207dc0fb117a087c0ad815912820e3406781d681f7059407d88bd059a161c2c0815d0b12057c0a689230dc624941a79347124e0dcc09e81410cee1c72371c165117a0b340058017129a0d2c07a8c3902b232642bd85890dc622744654165917a0b34005815d002e1edc6d680f5119605940ac8cdb270630e20b2c159117a056c005801702ba0b343db8dad01ea232c46b81db019a22f416681fb02b233fc5f38c99180e164c0b248d782b21d5c602489d84e2341a3dbc8bd014a0b3207dc0fb117a30c416641038aa237f207dc8bd059a03ec61288d681f703ec0818c2081f703ec4a388bc81f722f4166815d002e057c07d87b71f7e22746d686d722c1331e3829110990b182483e421f82ba056476c821e836732148ce8cc703662f3a8cec1c1036a2e7a8b9c34d0dcd2fee60a81b517f5330e6a681b5198531263d693e88af3197c2bc4165810a059258acb15189145be2a884f71ddd235e08188d69f3b14bc7ce515b85e63cfa885c34b1d4144267cc9424a1bb117427784cea1772224a0850ad86923c72854cfd3034e1e32063c6950c361a5a062c0c7018a006c9319362a12f181c835c1df006e0762834c2cf05960cb27a7c3d71e9d41662e8823d1d6d3fce12d90289e5f01bc7974fe98e02097416b4fd98a3a146c72d91ad25053ed6356916e80031d8400087669f47168c2d087749f3b13ec2b44f1b801200140904e6b806e3cca734c34119e21dc26e0c35b0a824cda6d0c7cb0869364e19a8e5c9b230bbc48642b586620ad262ac2fd18a923ce1af88f29aeb150497e43e587ce0f9243fc32710fd33660af945296db1a2c5b642a78a6e0a9a65fc55928c532ee1a39206995f0de4a394cab86d235d201dc03b0dd5326e29c9426992f0ca48ad4c958c7a442a643c28701f106261a192f082a7054c0c44c7786ba42ea3ffc8230ffd31ae29a90dc98c30dc49c94c5d8b4e425a15ac2e10569316619d8da098ab0dc49364c4d866241a2622c33120d530be2d09350912f0c0444b4c198aae38e4a14946092e7155c4b94b8d8aae0d241b7859e93030974355459f8b3e39224b9d4610f2125c696d881a92db14944dc496b86de0922486c90d0ac5258e1a786511f69254e052919c92a30de4196494f86b61fba4a6c15d02b2029410947b7861203ea0b2c0290f6e05924a5c24f270125260ad8971197a06d467f49478b0215ec99293b7010218324a0cc45043d24fe3569474926b0cd4655471d8e3a056c65e8c6d1a12334c1588934924b0d3c32393f0923f056c0ac80cf2415242629580ed05de25fa481c37105b923b62928fde91a3197474a48b98d761acc2b8489d82be05641a5829685530b9c1c2414f89be434a081c00b002e040c0a784ef01ee227415484f709de24fc2bd85890dc2315a44ec9090206053c27784f711720b7c2bd800b09ea0ef4296889d0fde4b54773489d86b2227245cc57b0016005c2c4815901ee45ca45bc373246922760a388b884431ab44a6414f82061544777410783ca197c44e8da6820724241108147002e004408e8335029e240c45b88ed11720d642a488d1123e41fc9d3909904c6206c40e8103020e361c3e4943a91a3240c16f82e9290a234248fc52d066a247c453947d0edd247e19a87ad20fe22e23a5ccf11b4d0886110855301f6002c00b8159123e0c843c8858509fa03dc3a5491f81f6154c77794870016005c0af815909fa1d648544911853e1d6414b474b8ea61d2c14e46cd88ae11da110c9091222088407d86cd05be056429693d527d21ab440e8fa30539))))) (q (q (q (ReplayFast.packedGroup 6 0x1f6c47e4317922a1e8485f87cf11ea149c1cc83970a823c6418b836706ca0d8445d88c711a60c0487588e91cd24b3408b870d1d5d43ae47a8527217e1f3c09580930252038c48a87a10a820e641cb8f1909ae2004452936d121636643b8892b8d5a189c7ee491591ea149c1cc83970a823c6426b90bf0f9e416c42f8fbf120a508c27588ef11c2117448a83170252038c941491591ea149c1cc83970a823c64482905b10be508c4778fbf09ae1f4c45687871256245286fc6d724d51e8646c88f507320e5c82d881d066a1e8286ec5fb0d2d436e29b80fd0ee942fe47a852707320e5c2a08512a16737f41e980691945424e3af85f9130201624bbc5c30ebe17e4970805884bb1c1c80a851b04ba3a44747866b0cce0594982805884bb09748494635a00a431c1a686d10a2e145431f8635289a0b3419386ab0f1a19ac0b24395872a25da856c7090dfe016283ec1f30b7d41ce17c92288f530e641cb87a8913314dc3bc87750646192c31d846f106a22642c3505f866a04242a490988f2b0dd438887948c3b118c8a943ab8f260c841d585210c3a1dea82ec24f05ca4e5228cc6670a31256e888845d0ab6328c4ad84cea0a71c6465750518e561dba81bc359274d400e2ac821f0285400630287650b3a39524b8c97124a139a673488e89fdf0ebc7a88432922b22ec2a087851f1a1bb4469891526ed3f6627088ee9f7f23a427389049f33244c474896b1cd313644774e138c6639a2608c66b28b525d62ab845d06f6087c888814326ee256e26a84f11ecd24e61aa890c92330dec38c91bc922b045c45d444992de25ac4ad43958e0a155c1248975072a0e5c81c8c111ed624e448a8655123214fc05b84491c2604da47ac24911e93e561cc83970a7e3c62729c5431ca53c767b584bd0992352276fc0bf0176006a46fc52511be377276cc6511b6a122c79a4ebf909221842b14e5387320e5c78c424982960922726d02112571114851424984922362425c41f00b11ea68fe852d1c9911d68f5860c8443363c3e491fd04423662124c24911c2051c23a44e3a1721a3223ac8bb08ea394c27184e91d7d11d623a87a9089a23f23d4c84b122651ec3d488ef125623a23d4c54d07320e541cb88c71cae02dc3eb87d50f52212422484a7894e1954376900690970d64729884b1d7d3b2e2a890dc9d7f23bc5c588e888eb14ac72983350a9a0d6423a91809ca724142988ebf09ae35cc72989129d7f14c41cc8395028e22ec729891308e235cc46984f711de21362a4884c9c8b39142544e53828e22ec75f88fd0a9e0d6419a8399072e36044638ecb121614b47294ecb8c8a4bb473d8ec78d261b041434ebf849211344704eaf9e7a2332738c03f1b2d39ae25090cc9097138c425491586ae0d6448a47db87320e5c2a587da8493051c1244e53a1fe144a678cdb305de33c2719c5330ad1365635c847690970e641ca85470de2212c7e44c4984aa46fa60cc3af18321ab48a38f510c4e319c72d48c185d24e9a420c09325a5205635687710c4e451a124c8bb0492210482a88151225211e6bb8058902b205429588410296092429985690a3a211c3e388a911b223a495e911b0c8a23f2423c841049214cc2b490c3108d2056420814b102a0922423c8c111d20cfc7ec4815a1860e641cb854f10261f1c40a88fd11b238844604815a33222ac197916487270cdc83f42498a9a242c1c98c4906b20cdc40a916b18920d6409a8249120a14b442348159216244c624852d10290926238824911a604244774c4982962362423c33707320e5c409881b113641fc39c91b48fb73e547e5439387261f6c477481587320e5c62485128fb715444208eee849309241bc8d95118d0e4e420884712161f6c29488e9075e0e4c69d47db8a9221041cc8395072e144c40a88010fb6212445988a521f2129c46986ed1c6623f430294430eca1ab418091b511b138ce2388ff51225211e4238904909b0424254884d0fb643e2712c6f706be04247234847921614b42a48399072a0e5c3f88801103a211c45284a70dda1bc4489856d11b20cdc1ac94369083135c28084f509f623bc48288e911e6234c2a48399072a210425388470a5611d2420c6ed0de2048c4894475872e0e64a35890b0a6621041c984750d5a1ae4a2b88cc9b2b341c2a68399072e14b43f84d078fa6395a63ac3451cf9008e1588022841308241424c718b960162637c57b028531561ad81e506664faa42dc85b269130e627b8e24986307b4143919310e930961cb83990fe130861b89036983314d48ba8d9901c622948eb882c980b18ec02c4be78c0a10725c6c2e905ca27b25bbc9f905c2286a594cb29165a2dac35e8b7692e70d6c19b880f0a4a0e1439987391f32501a4b2c31b03fe45b24a6c6491bc125263238692928f42cc3c8459f86de0d2429c859e92832ebc0db8cbc925f3c6c16d449d89421274637492783e60242492c2e71421248e40d88a906b6150449788ec923f030c12248d798de31d424e8c70919727bc0768a20917b071c735489d8b52187402c400b801642b2062c00b0189167e005859e9103002c5c64863801625ca42bc00b183120d60058e329063002ca224829801651823f0c00b1b291ede00590ee8e3b002c9b240138016004a371c00b27591b4e00593fe8d7f002c738467780164d022e1c00b23e5) (ReplayFast.packedGroup 6 0x4d06202840727f93fce0888ff2a46b1c4c4c04cb583be48d40eb495783b6255c7044c8f8aae21ac6fc9398836b323c65a81b519dd3d4e7a984cea66f32f467f81b519313d4e7a984ca9f8b07b41a38fc51bc1195e3e98d870f92363c42e8656a66b05ac8ab8daca6631a54063867e991b2244646532593ba13944ed43c9879213e42ff941509a14c868568764a63308642d68212a62f38bc8ea5307a6624752982c54113414bf601a86ea8cfb0d0c456867d11654bc639e82ab0e8d4ba6209803908354b8e2ab9038a1eb145c87a52d58daa17e43b352b983e20162944c1f1234d43ee1a590faa4fb03c4941526d8dbe46c2751c45d099601b475145118a2230d2371c5390dc5498e35a91c6a4bb161c42b52538e320b62924d26b19024a1291dc45d09e641b2829c55720a5029e1db80a7086948d62d3860ca3e712e48f95233963600e455446e98dd21d72875c85f10ce1eb4875522f8fa6361c40d90eaa45b118c8ea417782ee16d24a8c1ed12a1485e0f88218a3e744447b38ca29e77279427389dc8c87190c5bb89fe8c872ddc3214c498232044400d464394160bbc4f546399e3e475a111c37b0c72190c43141eb85fa3122044c223011207aa5c6c5171e752dde5c68b76a3af095416e51d58c9e18f402c51bfa5c61f2c20c51bd850a084a893d185224d46ee50782e113f946d61ab93a68bff17cc2ff805898df0ddc6374bb39766344264ad065192946c61da8a90a35b118c355519d94aa139c51c41a79fa6069c93d519b8d6e1af451a51958abe43ba8c9c4292695460e23790c0a3030b3433588f6a2db02a41fa5165996e28ea8b0c2870d2545567d1869692070684481510f875e13ec20a4c318caa40f2477ca3f05de27ca377c19f19391ac647782408d3f0d3c3238fb90c9a1b046184571859a50ba101c7f506620d5c0f2820326a9116607387a30ae21ac422c86ef0d3d000e08587c50005443637e8586a203037c92350ff8cbe3a12877ccb70a0a33da870d23b26110b0e870866f06f2181c880878f0dfa0b0a875c337258a41fa1e8c85f10ce4b141e84f01867604aa0b4c5771e0100063b0800102d21d9a872c627232942fe1d9843493070d5c4c147f792c20cac26242079b4e1fdc1034d7f8f9235fa859cdb3107f1f4472b41eb83d620fa023c3b3008d3fc62a58dba9fbb1efc40e4b4586b60d545a248b988de3daa124c249117103be12480ee9fb3092497441538492054a001c24900051e8e12487a28f2f09243cb483f849220fa2b8c2490ae12146124885090d309244344fbf8f563ea27ccc1ef0b7d3e560ca8f79019a077a7a0cdfd0da53abe280922e9d2f14a435e935292fb0ddc324834b03da439479b912d014e25f2734c5310a0235ca5f3c3af09fe2f9a729c4ff228d37a63249168984b13945174af584b615ea4c1c35515e925f6143917724f925be42f8867258a47524b4c3af0d2a19b488f4967875e1424a064961a25a4c1a40ac8150edd256612a8fba9257192472a4923915246c248dc703200d24561a787e0922717e4321869692170d2c0b58255123524161ad87cd1fe123be06e88ee91fb0d6c19991ba91eb3e7c6f48c3491df01ac09048e9850e091a470c051015621b63e4886c91b3206c42e889b070a2fe439c837c91a70d649ec8e56918f0d8c72b87d31b0e22ee98f935490db09241a1852d23fa04ac06980271e8120b61b38d871152497440848019f761e123edc25505f63a5a3e1c3371f1e1eac2b747a992464fa23d0c30524511e6e12486b700a236cc8ba88a501a603a41c5810b20f21e6c3e147858fa622b486692a308931bb407f8bac872b0ecc82543178a6a1c741db882c84930c5c22487a111ea14fc2278249062e23d422484eb11fa23840af83951215092647a831704923efa289c5d3216511261248904873320a44ba439781263b9a1cac8f50a4e0e641cb8f1909ae144a124c8d3049247641ca88f50a7e23d42938399072e39a478c4395872a242c0098248872b0e542244513868623d42938399072e204c3d487c71136038c83c8d990ee2024c495444991ea149c1cc839711de14f478c88130f52135c26f87c701c623844209078872b4764124c24911750c5e47a85271f29092647a85271ca623d42a1852707320e5c3c282490686144c4008c250f9e229442f8d9910da1f6c463895884931e1418b824911ea259c27384d912fa25bc224844f07291e161cb839911ea149c2a18801114a23643c286ad1b32092448548d991ea150c12480e30f52242a3c2c2490f0a135c2498397073223d429385431002229412488d90c4e42741d78ee112c2117426f896e91b323d42938543072e0e6428987cf0256024c466c4d71fb91f6e1cb839911ea149c2a185130f5a4f1a18bc24911ea150c18b852707320e5c4c183430f52144c4008c251ca6038c3e788a510be135c0958d990ee2024c356886d0c4e3f744b442498fb60dfc097824902991f6e3ed88cd0a6e234c44088d891a70c5c48948cd91ea149c729812f04920534463c31711ea3e647df47db91ea231c73487db025e2414124936d0299231e47a85271ca51f6e47a85271ca61e867ec88f4862f1e8448a831726da43ac3c2c34312150c5e1cc839711ea416c4568541062e1e1437689150f42149c78c84d7217e1f3c47492cd09ca23344708307125a)) (q (ReplayFast.packedGroup 6 0x539e3569152a747178490842b385de4e8a0f4c343049e0394359826f0d761e7c15981e902a53e7e2378f148943115c26e8d9482af1d1c250873e82ab05540ab88109bcf151c37884ab1bce3e7aa35c36728d5539632d839aa2131adc19e91088df31be45054fa181c63e8279cc35b1e723f22a71c6f31409538632e839a89631e4c3c88e310b9a429c39084b120c91f861a687e0a9bf273c37889c8a9bb294c3788a40a90f1824998533b86e2065418182712675438e2a7948721c53866a6e82e71c3153764d482ed13d505660ac8216a947528c87c54db85e60e12154c357055152dea5b8a1e88ef1af423b4da9868636a21e1c55306ea048c3c983c30e221c5c333869725ae0162a6cc37502461e4c1e187110e2e199c7538696a9af0b9c50554d58caa378aa69c9b905ce2832895c1092739439e8958f2121cd4cd631387ee990305ac6d6933519024daaa68c46f0245533e3648164a96b52d41e554cda65a2672a65d209138d246e335891aa9933e6c07754c7a64e3ea2a62ce57016e1f643ff53cd86ae0b8412793cd1ccd24fe49f8a3098ab0b841278c54a85f36eca1788aca987285c7df932ca98323cc51d54bf9c42292aa5ec8d9139952ee4fb87db136952e617789cea6530bb41989329070152de6c089d8a1c31bcc87054b5a88e4d225dbcba507fa2edaa59ca1301da27b29a4c5cf1c1a0912743c41d0b92105242dd34910b63a1c1788a1aa963001406454af81a603baa56c52d286952ae35b82ef0ed552a63829006a94f051c4c8514581fe3b2a828ca5723ba2832820cf6b228a1c82692d0150a361c1c18093791d1e0dbc335866f0cce462497f8897212625dc74e8323035241048288d250102140a9afc52526bd529628c944511b715cc46d54118e2211bc0b2941091b719ac41a44c58e0e444446d85d104aa0dd42624e4786be1bdc723518783e6006a4acc2fd12b1460e6c48e66a28b397c33390d11ed60dec35086a71f720cb40fc91192289006612a83750e0e3a3c00c82fd2182199c33589770a0641427d1c5190cde40e48c185150c7e3e8c34750138c0e0c0c34a8697018e18fc138875f0d820aec8095185827603427ccc34b06e60bf412a8feb255a0a648c39185050209c47cc54a38fb222cc937524ba49611ba657c55b195e19bc061891f05a2328a8c7c37b0d62328a489c91309a50b0e33782c31d1e463a8a2c00d1945425e1a2811f1d3a095417c9303255d41f66c787c9228905d60b581748c7303cc07885bf1dbe328a0bac34b21fa07bc1ba8255230e05d40b9846f0b7e444431c8ca295ab0ccc1988ad490a30cac192829a84a7094c4284f999f321222062c303032a425c0628f7920fa4bba863d0c70da2490aa50cf7f26e941463b282d705aa181c2f681a892e70be4a1b496586b6236419b90d7105a259484e48d990364942407c33706b61504407897311b220744548d8f20a2501aa4fc52528693e367c6856e80eb012c03a4c9382c618cc649480184aa0be4400479b9b66226c6c392a30f36428aa4ec4c909761d72a4dc16f03c1526604080d0a4e319b4938549786b649428cbc8a91b0e4a8c47d80ff232d39f61b88e7ca8e719b4a39549583460912a49c0bd0182006aa48c303032a020497b548f85fa3cf29cdc35d030e4e6aa3ec6d123f2431c183947d02ca181c384875ea91b0d0447a548b812a054aa44c9cf09ce271aa43c4551025521632d89e2a7c738349f15483933a13ac4c954818ba206a293fc6df01e649faa3fc07b01a151f61a486d1218e46bc1ce8307064e490aa3cc9db09d62792a3aca2d09ca28e29a5d34b099551ce2f78694a8d70d944c551f39f522682695cd2b1452139c510505f86be417a7f7c5351fdd015e2d68056852312ec8f9428185220a028c0c57d2301216e1bf885a98eb0da463a469fa35e1a7aa32c1ed1ef1518e3a49464809b072c02647b786e21eda0fec33f03f951761a1945c8fff0ccc3ff476b866a1daa84cc35921311f061a187c0a8c30d3c323877ca8bf0d545044f8d8f563e32a29c52528a5516e05b90448eef14643bb5453866e24323bbc34d288a056c28b87770c7e05944149152a89f149c19a890ca89b08a42228226a88b0d340ad8778a8770d2c3df8d7f02d60c4aa1bc34b1afd50be16f8d7ea84f0d5c928541593c64af44f4540586f6028404d80cb2005088e1a58223280a08640b9817503de07c41cc5411869a1b6c3bb540f85d23e343d58e678666399aa02c223042d4ffe8fc86d500b1108e211940ea7fb2b74095495b822e1c644ad53e190be31e26bfcd8f1afd22de45b811727c248929f8c65510194fb63978d549283250466d4fc1881a10d20e0c1c1193135fe7e08d7ea75b0f142f993aca7d7197449053d98b861d8a9dbc71326754eb638485d88047170401153a58cce372a9ccc66700b14e5632492ea80ff01fc9c9c3b3082d4dde9bb860e9d4f17f402c4dcb86de218a5fdcdcb0b9a3a9a5fbcbfb17ed2a968278aa4a70741745194cab8e3232aa9c0d3a5136d4b5e2d092d6a6ef0f142e384d09d5314547544f4583723d1420d52179d6e485a8d9c55723654dce20d84150b4a39b29b2c46321712a8610c869103e22a829aac4f126a94d8e79181dea6b700e401a848ea42f485c33c535581fa0f142fb8418a6a31c4c02c523588c648d29a5c1ad0999) (q (ReplayFast.packedGroup 6 0x22a46ba89e88def1bdc4194f1793f627f4292880e9d8f1bc471e4e9181aa054a742c70125c1399e6bd89e89c831b5c92f4d938a4e364a707c6492439368605286491b42254a6efd3911bb51d1e26b8746984306541b883030e0e444c9c7903b18424b3c2c380bd01820374300906b003536de3378db69baf1c5c388815d109534be1b18fc69a5b1c1c747875f0cce19ac2e14c89992e090a626c66f0d2930fe29688d90fde4c34773425184a232242ed85bb1eea06e25ddc24f030e43e4084927695db0ebc5768e5a97730d64713881b103a361c09b88e102692dce1ac94ac95db107c21a92811fdd2b96313917a95ab02b4028886c917722b445488ba909710d471683b510952b3e49f8bb895830c8c707493f87d60fdc1fc8bba91b7001ca58489980fa01e400d4895965234b2445d347110207bc10f488181c23b7c0a148559eba398410a82170652215242bc0a122290b4e78b82d290ab032c0a14845865207c443148078b9a016207ac00501e91f7606582188db316fc0a14689a2d6395a057d0c3015d059687e92250196030c92740af815e4a7c0b246779d220d3472f87770cd6410231fc5390c8a1dd4360919906424bb428c82cd243201622bec6450a32466486d83210cd61e3c2e3868c8a6f14dc3ba86930db21b1c14342b5817a415a133c32328ed04f682683210279097692a871c827b462c21a813d0f2105960579431139627d450b814d02ca02bc50385390c8a09745239433127e1dd212eca07049e0d54322833920ba28c412e8a4b265a1bcc2be881b056a030c1bb930b1021097628c8f6b1cbe173486d4165815e50c450b81651395080e29c864525da3b1c3ba416593ea097405781651f4619dc52589b328660d6c101425d93ea19dc18a9167015e26cc32292c110ae1f720b2ca17015e059412e867713c2292c1b289f5136650cc101d32914610596403814d0cee0c548b38203015e146446d863f0d123dac388816508de3964133468995a62b3c5498ae506ae4ca2133c9f50a0a1a5c07c85fb1eee4a549608267187d19de0579013142e0cd434481951fae19dc0a6891f106b19547f846778d1206540578fa316622de40a680c3123e49c47bc92250cd20c945b984a10cee2dba40bc71d17c11a2605790130d12201e4fa89e12986291a344c0af0d12292a101cb0f15da2d6c56a8b31015e399c40e8203012619143fad2790fbb3a0c21a46898a32236c0a68f6b0e2211bc0b285fd0d2d02be0578a448bbb196c32f8b0e815f02bc0a285dc874313fc7f742ada676016213cc6b901da4b346ef827884a333447bb8c88815f02bc4e5418b860e0da412a87f4815f26642ee8689015e0dac1d085dd015e0dac34487dd106a281c19f91dd240228ec3e3888b04a2291c3798faf01520cfc518852b283604a4049818b13660bac9d1418ba932062a057c689015e1f749ab8a071496278429c833f055a401452342ad8cba07942a7900d1d2a205c45882ad1f611a263ee85dd015e1a24525836b069227d45038339100e291c9b688ff146203e44d98f7f15811a263ee868913ea281c3fd89e08fbb17741cf87dc906b02bc52547f5869223fc8634689815e1a223eec5dd015e529452592f5069227d4a5089b28d131f8c58740af933202bc2ee86891cc6281c5188539200a2204a608a468d1302bc2ee82f91a5d02be4e580af0d1227d450b89990a722204a528a3b140e15c46d78a468d1327d40a6834926063dfc1a4930326ea26ca2eec0af142d15166e98f86856f0adc44c863b0c961b1c2c38834815f291405789ca89571b749354459818606547bc938f123e07d46eb40eba27a14e46519119019618ec21b40b581d61162057d4bf10aa02d405742b7a17a226486d86d90ce620d205ac999016a039e1a6920e816b030c65180ff0ae227d49b48389103a1f249668a31016a281c44a8c4c816b030c65185390226043438e8e40815f215419a82b706fe23c44f0899906ae47645239251103620743fc84ab04c6197c87f80a9016a02bc9128a0722e2039c51882518dba49ac0c5c44d1449039e1ab925110361fe40f2822903164e6c4108879103a1fd43e4852b1dce04a404b80e70f2e1f742a2862b0c62054c12884588a8b4aec34485dd02a112ae3e489f5259a28c44ad857c856f0dfc29c8e85200a0d3442a8a3b13c22664523835706f6509c40d87f9100a21148d88a0722e21bdc2a290ff0152328c07f800d056e12ac1268a31065a4a8431d81f8a3631fe42ad89e1069a14e4750913d0a4243fc0548ca30226043438e8795236211a23cace310f293a1619a8855133215f44f0835713ea28ec8e49369148e0e04250881b103a28c43fc82030126197c74291b18152328c08681130a7239065f094eb1ed52f8621a8437076e108400d485785da024c5f042038f92080c09246e38dc618ec325925d10521b2430e46e38a72502485e86e30db619cc42b458b8db246c2001c0e7000515f650389e1279a27d22b8c37925da15c42c583230afa161ca1480588afb1b0472045718afa19cc2b854eb8c76192c23754e98c961b8aa52c7e313c13b4676882dca823038c4bf518386560964a384be184c64b047458be09f3f058c551463f8a32436c07e863f1f3e0592608d1831cad1dde60887769d231464a528e910e2e50428cbc5e1088a1a22491c923232d) (ReplayFast.packedGroup 6 0x27ec33e89f081cf029432493e712a500b60b280e7005903ae05f92b681cf149c19a80e7034a0a0c1be889f10be219c3e487ad025635e4984809301c607e4075865113ae05d410b40eb8a7213141a6855b13ae1e5475080eb227a04348f041f9869a0dec36e92a11b6a18ec4eb82551d423fac14f81f905f6001c02b437d89c2277a141c1a501ce0cd4393828306fa32dc44f885f1b1e279c86488cc86fb397c7b585cd0ab6149c29a88c5214e3adc44f862120ca217c3e4812b012610e423c8cf68507039c3938283196e227c42f8d8f13ce43244ee4283834a039c19a8527118a227c42f87c90256024c1418dd71ed50a0e43387ad2612275a0d2c0e71066277a073c1a501ce279c14184e72192363c3684283834a279c4ee837b0ab214d418b8e1f09ae13c4148841f08421b443e48d8f1af2038c1be86ad1bee0edc1da8282834b06944768e63119a139c1e448ed93d2149c40789e6834b27a4293854106b6203c4f38645254227742738d92805b05940d2802d044523362278b04805b00b486389e4805b00b4111c44f13c500b64f28f55005a233411189e9249a279a466c2fd066a149c29a86d7118a227c42f87c91b1e04ac6bc809301c643c414e916b119a02fc5f089e928b2279a466d16b0a6a0dcc466935f0c4e462c40b8113028523362938b13120e1bb4a0e88bd01a100b67aa833515f22334111889f0da221744338d8f11521eb40168384919b2be47aa8335118a394444f48c589ae279c4ef8c1909be276a42bc59101e2037c77046358592448c138422393ba13644ef41a582ca088c31a81a48da3149c9f041a5834a07ac2278b10834b06941e4c89f10ae21720d2c8c51af2038c33d84d711da4c9446685391bde192c31d89e523f21b4485680590bfe1d8c9d683c906120692476ce41250a51e2466c53f282a279c33e89dc918b1f1c42bc8a92829088e0b28635200a088a31ad1d913c9088e0b2822303d62792111c1650a4e2be4111889f0a7e18d4071885713ca39044de89e913ce277446c846d0cfa204c21e897a84472be419a885d10be219c4548d8f0f5a088a44fc52718f1215e7aa89e48c6b2be419a8d790f8e1f243e788a9103a229c111c38513ca3d54016c9d705ce279c4f489a526be25ec303802c82cb05941114283905240320b2c16501ce18d40b2828310ab02941a58f6b1cbe173490b428382ca0d5c1418e590a7e19de3fb8d928507059431a87271ed6397c2e682831db518d60b28635066a149c393867706ae14fc72e87f78e4e135c270889f196e1f0660c8a408d5f141466746358e4e059433b81ef0507059448c83350a4e0d5c29f8d9309ae139c18b8a37138e280c46c81e505d21fe449a893b11da20447738027289a1654357862d01aa522a0b2c63502ca430c85e904082cb059431a864710ae4fe41a687270abe029429c8db512a63edc8c58435086e468c73c86c910aa0a0c7ab828d065207c428f8059111617bc2828aa119f9059631a86450c6a4a8429c834d0e4e0d5c293833502ca467446241658a4e1c9c3e08165196e23f43fb47c18a820d5c6c9872709ce5224a078a028c6b0cd431a87c08fef537c9f747c18a4e0d5c1c3881b104622a440c94231f52290a31ac3350a7e0d5c1c3882310321c9c61a8d931f7e28e4a09924914ad088e46680e70445131631a8676844742fc1a5822306f6131472f8f6b0b9a1fdc7b58e5f0b9a029448c870f22c647548d1837f0626282c8af89b6898b32fc26280a521fa244c2278357141228f44da8b3b0a7a433c3b587c128a624d43568a3309be038c8788a269227156c3828cc71226113c86f8a32a1fb0c2464050df9c4e14fc3e050bf844642fc52983570a4a2934a1a89cea17f32fc29f90bf0dae0cd429383571fbe24d41c38e5d0c4e038c40e84d7281a1f249fa8e2ca17f0cd42938357238e24d472e8473138e50d45194ea3817e3b7c38e90be997f113c52749139c3e437c2798ea31de63b4a111d0fd1226156c1bd80a50c92254c8d1885702ea07bc29f9013044632dc1bf85270ac6294ca1d885e8447003c8b48591010646120f7c34b1f6e07bc32488571e6a029473c928912a6156c1bd82231052400c7ab900d1dbe0ffc65f50fda18e0d5c87e853f22f632dc6c9517ba22a25d28b5c10d0b21445626b912121ff306452950fda1fa14fc87f491986f648948d989190e32045c8eb82fb1e3d43fe4ba9489284e28d43e08a52a1fb0c5c26b853f12eb0d5c6c943178ab6387c210841f08ba49b441489751d4632fc0798316a18f134c2fc8fa38c821a5a466c8cd241a3e8c7aa8a54a17b150419a890520af23f44e64fa39eaa23f44e748cd9f4623348029041889e294281dc1ef193d404e76f80d123a6050a806d003043e13542328edea00b0d2c7ebc6491f6e07c47d8c80d0cfe171434b4fa3919a3e8c2a0833506960d5c3328fb09f8f14d40c44fb1a85e25ea7d1c52706ae02947d88fa31482199471f84d727a6137c52986d71fde28aa7d8c541066a24145274fa386960d5c3248fb710ae0cac19481ef043e400c76f90291eeb038c49a4f5d89fe2052466c3350a4e0d5c466853f13a2274c7d486650cfa38fc4e384d7089635d660c89c4919b149c1ab9427126a207407187c927e6024c7df8a570a7e471c7ef87c11cba1ab431388cd147120ce27090d310ba)))) (q (q (ReplayFast.packedGroup 6 0x37a2720cfbb133d244e48989948da30d8c29e85631c06217408488a91412470c5074561812a390404a8105005a39741b186d108d63a4487c81091b0e21746f4850f0a4a15847238a529d23233c5058a0d09c2375e2928bac8da3126465b8dd70a4e380c42f81091b1e1b445064e5d8a7a12642af899d0a4e267ca11834310be23d444e89949c83126473191949bd314f424c9423222a158a6ebcb5d0a7a126465b85630a4a28da6dacf310d2d364e90f84aa9aff264487c89fe9ad328dc519949f138d244e50191dd1471089e0528de8812b04140168af9012a35a44cb9431068a089c4898307073a0c9c5208d799f76341a489c7c11225089e293836f073a1f041134d69812a2d862278a3c8f83157c26b91650f824482577cf0b28b5224e8e88cbc908b12ac09a41a594ae28e47cd8a54812b041457c8893012a2114a1881a508ba14d448984d70c5a149472b8da90fa5244e1b1862d0a4a516a0d2c913034a0c1c42a8d8128e9244e2938226908b0d141b7896b0aae39249028845274a190486e891311d9025608280951b0241020d2cd812339025604a80b715de14942ab8363208a135c5b0845d0a6a32540d24b618a860d8c09b844f0cae28ca0d2c45d0aae49b441481a524f52bbe2ab859f197d0256577896b0aae167c04a853508ba02dc29283630a8604dc82287d309ae36a2577c5570b3e2d842278aee96c3155c2cf8b418fc6293a04ac3630a4e32fc04a948928b5025629380b7068207941b18543068a04dc3e987d70f921e7c3fe87e3049a3eec8fe865728360be404a8b4096273d3402c49218372210c8a7929691272be4082802d11262d844b58307068a0e741938b3b10aa268449084d716264b5436b91510c0e1d9a67ec6930d2a333e2f6815c9243149c332892096c325ac7aa899f060e26844cd8d69115a363c5b083451afe2622449caf9020a00b44494c7989ae4ea43c0948294f705746bb4893998e224c6639431133e29ec9d49249290529ee29393050ac6217445491f29127149c1a2836f0aae4814724879105be4e94376864121ba1a5ca4185db1126112c53d48938e8a224c40c8c78960b0d145824cc7889e266a52fcb6114bd30d66fc934a975b0d0c2a190451c06158c41b84aa8caf0d0c32b484586963edc0528e7910891a6e9b186948c5b360452b422786c6516a04acd8f1b3242742ca802706c6079404a879f0c5a089c34d8e9096770ca41908fb69627264c27289949623199c02c85f90d2d2566319834129c102ae29383630a86380c822856300a202ac42f8d8f1b4e21b2423c9590f0912ae02894af0251000e19f941b012a04a40138002820b275457c8105005a088c4c591c513d212ac4ef91dd073e275a255d1c513d20c1c1a2947d13ce0e741938fbb089322b43e98e4c86fb226406840199cb20062082c02d15f2088c4c589e50a86149c08289e928d650c44f3834311ea2774423904f1c0638f422489d6820b279408294791e760df492484ab13cd0416293802d1316150c4f28af9068a158c42f810513ae095417c8fbb13ce430c72c8e630f3a425c58841058a4e00b44c585430ac6217c6c787c910ba361c461835f21f2380c82289df020204142ab859f2992279a588d4eb17592c16182920495f300b4784484789ae3064a3c47818a6a0ebc22e926b209249b4365815d108d07be32d8780805b05140f7802d13b107be0a281ef005a27b20c6c18d045516e669d8d59194a16e46a44aa183b241ac9c6497b89f24c82466c74f25be140a42ac4f920011b9e2898e6f2221131688c82848523217c5ae41ef8dce00b40a2897b052207bc1a5853f119a13145508343143907be0f78854852325ec0a2829113860cfc29f86dd1543285450d85270abe131450e88f52846284c48cc89d10bd0a460a289c3067e14fc4bd8a1b1232458c36e84c50522287447a8a1292f7051422790c7143125862fd915c913b14d43e48d8f23fa41e46cc909d01c6024c3568627086e0c5e28f8960852314d42ad837b1c3e0c5c210841f09e20a444bd8009000a028c07983b7102e17ac32086cb113a20a48f5866b0bb125ee10f8ca30b223b7a0b8c171277d259e83c909d012643924b0c53512ce125249dc4d724d24482489c5351c3e117436f83b5227a3b1424a48ed8abe142c6958cf6919b0dec72f8f6b214e17340f88960918b138450d483389c23b1a3cac54111e91bde20f8e1e8dcf149c01686e71eaa14fc0a28a1f1f5222cc40c8e632742158a373c02d0dce051450e8a1f0686149c7d488ad1b1e14fc2258a111eba19f450946e78a4e051450d8a1d143e0d0c7d488ad0f92363c7cd87710ede284c31386ad0896284429a911b075e45a428f8fa109291b762278a188da3282c7cd8a028cef051450f463f8dae3e6221cc4d91471059626b84df183228b2016c165005a27520b2c02d02ca07e21e4c2e90ded05961e48165005a14fc141835713f619dc19a88f513e21c9c1bf924912b627bc32184eb289d0e661db83b507310f2619a852702ca0d5c016853f1e2e27f43328dbb1c7e112c27084e71b3a27cc0af89f085073dac29c863f188e15f432286a122aa1b9a0b2c165005a27e486381f9889e27da0d2c6790b9e132a0b2c02d034a05944fe852706ae199471f84d7089627ec60c89ee834b27f447e90c3137d05964fe853f1f52) (ReplayFast.packedGroup 6 0x2acc19592ac88330ddc9188115021e132455983b30831121e754814281734a3460340559aba1be452a400d828a003402a8499253e1ef42938de910be363c05c8cf709c223148908a53066a205205cc263012a030c24384c30f7a003402a853d0932157c26b80b90a11130e26185f6817314d41d78c1308be1b2c24a80e3277a15dc8b5929f12fa05140618377229e02e40a1851d1cb6024c067871d033e01c42028fd112da049a05cce0b1d9202e2243c00d04c6025486880550932157c38f8487277a304c8908dab8a1233da609d47302ba43748b04b41806e3d82559d18724b1244e9e18ca28c7319b4a4a461f865605c464b414183723cc458a400d84c60254061800c80eb33dc0a08d08801b098c04a800d00aa12641bb80751946050c76385f70e3e187c73186390a2a0ddc6fb8e908c7312642af89128c3f12642af8505196e187a2fbc2fb25dd01d61318095001a06bc02a849909861ef42fb8e5f1ed619c433987210d96126439086a5225211ac78d813f0abe0ddc29a86bf062e035c85b90131d86123428483d500e917de3de80550932098c04a800d0abe1e842fb849919ee231478583351af641022fbc53509861c7c9de83770a1202041d78ec7082e17dc1fa8d768bef17dc301805880eb301c5d7807519c5130e0ca8f7902260bec08681f31566006a245cdfb1d420912006c263012a030c0068ca31ed605147648263012a397c338805509322adc33991c106ee382c120832503e61ef424586392495122e89493bb0e41003613180950186098c04a8377001a050c28e805509323b1c5a081450abe37dc261848b064a091c4428c128917164424c83771bee050c28e85150a363b1c2af848b04aa20ac6d5865320e20ed43dd85089b57205c716819f019e01c2245c51d0932157c189871f09160cac1238c139ba2376c88d8913a242142430f448b8916454492183b51d51122e28e8beb1d5238b42458f64898712642af8505196e130a3dec055090f12648ca400d9682098c04a83771bee00341928241048e01ac2e892591ebe043438e884701a216fc94c9449006a2fac14e400d84c6025402a8499028a2d0460985351bee0ddc763800d04aa044c086882b102e1c745f592730f7a034421d829e801b098c04a805509323b1c0a28b41182637dc1bb83131e36003435893fb24ea006c8e980e300d62504122896d1ba23c1c56e91510252121c24587cf155210644538912982737dc1bb8c1304aa044c0868e7d0e3a07cc06885bf2532512401a8beb053d2d0602a849904c602542af8e630a0a32dc5a04c1386262a325a0c4991d8e130a55bc32b04aa463a559c16f254e4daa12cc32b04b2161c1214ab1833217dc0ef4a8d9e364abc358c32b0d6101560a280548733117429a8dab083e0e62489cab31562369c54646db8842400a0c9c44f156d0156131809500aa030c2af897d03261b6c293853f0f822b742b1885f0f9204a409580e3012603445a08c130986018c4894b418a0a1424206947322d217ac365815c8db70d34322923d0db61b241439429048a1a442e5815a8327030c1bb9231244a0454087871d108e0344801807b006e00d4189936b24b101565a080550326149c50a8a3f1482203c5214ec781860ddc6fd891f1d4309046e98dd10b9e325a748c3af0f75244e4898dfc9bef030c1bb81ed0696486c052912d212937be6fd8ca59cde247a5f5c3f525011ef61d788471cb610d420f81692502194c2f585730b4203cc07886d30b7e474a3ddc51d1d5210cc06783f5082e1684329419384c602540618377025e08742ac9231244a0454087871d108e400c69d8ca50da251fc18987bb099222240298d2b27020f141d9889903723c0c21a405398262fac6b08cc5279e021402985c10f7a064a3ddc7bb1a56130a652c263012a1c7469d88470abe12eca3f8ca49a7707b41a59086994b1c743dd850b1c3e14d440b80f3076e107c9408df68f770ecc44c843524ce105a261cc130886352202ac263012a01545b040b9a2ae090202ac0c319463dac1e98e5f0ce20ddc10e84bd098620a408a810f24da1c744239003077205e402a8d2b1132105202acf6b194612f40978f1d18262fac69d8ca500aa021405c87bb1bda3d3a5a0cb41069a098c04a80c30abe14e47318def0ef24594282863b1826244c0ad4e5d81a2391e01c84328dcf01b43734b41869a098c04a80c306ee48c429c8115021e398c6f7871d0ef218ec0ad884720062d0426b8d2b00fa0ecc7434b4186ee030c918810f022a1c7442390031682244c6094b41821e045438e855f0a1601f40684913888a110c6ad85cf1a91211e0f98c9e8da3117494e456196822742055c1091351025657c8345012a14f40168561060e47140558f55073e0e7429383270da22d742b1891309ae137c36b87670c0a3a444c946d190be39047dd9050831715dc2b98724815700b4082809515f215848e2834503161b440558e5d0c5a113c42340ab8a4e0d1424c8e471d4202ac423c84714a102ae1a28847121e10e40554ea1949e295c9e993ea9c8f14f44cd899f1342265433e91c28da3149c7238e5d20a21b4426b84df18323a4651691dd14013976293899b133e26849f5845109ae30644c9418ba6da149c72393790315391e4898b5d09b2217436888a91336470c4d0456195f20e7c2b04de98a4e)) (q (ReplayFast.packedGroup 6 0x37ec31393c9053e038c606933d27a63a84837835b08711c261318095095a18d4192832b05be18144ae855f0cda39bc11a896102fe326414f80e31cc231b467b8e4b267a330c24f8ea08c6b1d4c2338c12890f098c04a800d0002064c30280c312fa0ddc26184871f0e473c33480cf0c6a1d7a0c9c00104c60254061800d0abe034405188730326140ca5a8b1b156116361f18d44895b1b543628757050e1a520c9c0c301a2028c439897d06ee1814261858d05fa12b420e841b1e4e10bc4448691048239bc1958325032512b617e86050ea6304c72a846722a610bc28d84ad082d163606184c30c0a0344051887312fa0ddc24382410a2737ec20b842f1ca9121e195832522ae3c5c9218f27090d130e3628c12895b491c63740538a2e3f6a021c4f920c100060008f6b04c602540618ca306ee00348a68e5f0b0e47248ec8f1b1cc2467c7aa85271bee05142c686d50a262adc9308325255e0a7c16f8f270eba24bc612400184c60254006804304aa00049a6813b09850006006855f04c6025402181450f6e0bf40f58da51eaa12b402987090a06184436a80008e131c242088cf68e13030c0688cf7014602743a785bf291d12b60068263012a010c6d28145095a0bf4384475d9e4e16e420b470999b633fc0e181bf175e32642dcc0cf289112b64d589a3137638844da44198eaa0a720bcc1c10e4a08cc14240538abe4cf49e984ad14861ea451e404380a60034021875b04c602541838df706120b7c7aa817901860a243d785270abe03440498cf7267a12b45a28ee68513030c1bb891f048217140fa867483270e9414f417981860ddc91892611c6a07d4846891e80870a241318095001a014c6fb830900861d740bc818b1d1a030c7c3824506560c9475c8005074a3b220bcc75d01860c24393837704c647e49188873293a1c249308e0b06560c9464b875902f20ee420c87251e3a16e2021c28904c602542af800d00a60c1c6fb80c306123d541bb84d70086140c48388890326033c8e791cd081a07d42b986530869064e068841701263c9c0c981c199fe07045d741938a4e064a483c4d71bee030c1bb891f048207d448380cf081a10d46e88652920f030c6fb852701a21c940498193832614fc56e812b106e50f2021c4d704c602546fb80c3001a0c2418382df06ee48c4439949d09f2498419583250eb2241c7938042920f0f6c6ae4759806e4eca392cbaf26fa33fa144c263012a003402983071bee0b7c7aa83770d5a1d64144827f10564a043928cf70abe4cf49e984ad168a1daa392c0c30a8b0ddc9188115021e21cc38e8f6480a7098c04a8df700a512b62af933d087213641ad8d6880a7098c04a8053001a157c256860b0bea241c2818a8d0ec21c945f581c922ae15125f5cdd3123d2a362af800d0c16140c3008263012a030c1bb86c504963b1c3d78a8d1b2e0bd4558cedb19ed2a36051947e920f098c04a80c306ee48c408a810f10e61c74a3f44ad80a6098c04a855f0f42030c006852706ee17cc4398a8d0ece1d7c26b85030dda0204a4c8ab103be024c04e8725032e006c35284ad0286120429d80e3024d12b626b80ff027e3b0c20b83bf120e14f475f84ac920f28544838a42951b17cc7aa86d50d8a2fac5468199192e1c943b285030102065ca4c81e1013a0a4c8a54a8d83be0764067808127cd21ce06183772462045408790030fcb1c7442345f380f6526a125c2450482171464b414199b621cc67f405384c602546fb800d1eaa098c04a83770186014c0a08143246214542f98f3b04961eee19583251e9d17ce131809501860ddc00680530282050c29d851524623d54293855f0ece1d7c26b85030316158c42f85f3111217543dd81ab1e4e0e9414e414182821f9478d8e611ec11f960618377022a043c38e88472006496424bc32b064a4ab20a0c7670ebe12f40c58f1b1989014e1318095018600340a28f550a4e1c9c1bb821d0abe1ab454687490eaa014c0a09231267a4f4c9ea904082832a3424b8263012a08741bb800d0e4e3d540a280c30d5a2a343a4875500a6157c3f28f1b1c963984798814126d6473a3f2c263012a00340618f5506ee0454087871d108e400c3f2837d283d1f96061837717d64a644a040538a4e04bc02981430a763e62029c053092f01ac24b405380a6033c3f24a8d801a1b1436a8263012a030c1bb855f151a48c47d084d71c961d9439285d510863dbc0dc4fa184c602540618377151a050c29d800d0d5a05147aa85271f333e642b145f384c602542f982409243376c8c545f386560c9449085f2951b00347aa8a8d1c161d9426b86ad028a149c7d08f9990be363c6cc8f989f43158c2a090409f33287452b94d31c9d2a36131809501860ddc7d08f9915193e861318ecd01293e66131809506ee030c08781150e3a211c801800d1eaa098c04a8beb1ecb4a6406845f39f7626e2125c24b0be606ac00283a51ec33cc414e4f4fa7be454279dc5c516da3e1474686750ec2102c6bb4cc59cc23f923f2cbcd1ac2347c3f28cc49e3b3f44a0f4f17a55a4aba612c55f0a0630945158a11138a384c5134925935a249450045f38be63e142e5824a9db71ef4511404380860a7a764c17f053d3a86521852712fd30965d284df18493a4630580811cfb42c4a4c4d5d9422393c51647bd89b2137c51046f9a4b2) (q (ReplayFast.packedGroup 6 0x222489b91cd01a2105c04985db27c21f2430f85430ac621843d38745089e41e45be4079813a098c04a836b271219c46e583b10aae1e4437185270f4201e49c5946316da4f8421a87c9019609045ce80e30c7101e604e8263012a0dac9c486711b960ec42ab87910e1e1b8c29384870f420d1404880010bea033c03e8079289210d48c893372502261c14f854301c6158c41b8638813b098c04a87a10002027426b93a92912467449187c71136068c23d80bc8347149c2278a4f281625e42398a32817b098c04a87a11a560dac1a283910f3a14e43bc863b0d9209fc1469445065a0f1405e8233017102f69c0933704960334905409d91da098c04a836b068a0e443d08001013a15cc6e883b1227e02f444481ab239a0e9420b908f18ba2e7205ec0bd0489027613180950f4200040d18527051e2224901875d013a033c0e08496813b098c04a87a10002068c147920311120dac1a28391013a024425680c1019a08cc9c9914a895b222404880d11132473c778846503ea134426a8653081a3aa2147c527017a09141478f07019e1c9424b40bd8a4e02a405e84ad20890a3e12280d11bb63f0467b41a384c602541b5834507220244000879d0a721de431d827f051e0a34a2283c5013a40a444c804701961c740d18070808f024444c80d10182011c00d409d81fe149c04e8e03095b0d9c1af844f1695125e22784ac817b149c04ec44f092d02460f980bd0842027404846d38182460a079c53f12da158c42e885f1b0e363c0798d99157e43e455346398a4e47f4094833f13a1187e3e485b48beb1b4c25c841c8b6b41e44cf44ad95962a945644497951629d48278a8889231c7421a44878ce61c5493d447d86be283a23dc5730aea53a21fecd770ce90a86935828f250909f681684ac8327478ca2585a11d521e420b8cccd174e070c67340f394ba297c52c400d8a3a14540518e5c8003098c04a8df702e2098c04a80010a6a003436b837703260bf418480c30f6e03cc25682a10b22050c559851b0c720ff424883f124da09f476283af192e4b7c3a88695046a10c699b85f487fb1d4c3ad8697277a0572150c3770dae0c2417e80c30f6e03cc2569261173a388c85b863901a204fc15083f1084e11f21f8c53515223d441f8843085431d6c23d84290d2d064e0b88263012a003400086d707fa0a8436d80c3032652d424385910f52065e03b819700e1121e06192710c0e031436b83770d62121c120806b02421184078829d038e034409f9342890f1b5c192861f05364b7c85b886503bd0ff60b88263012a000429a800d12ba434436b83770186125c3f283fd0286146c243926d15220a541d79157048e1954143912d065e14fc2258925142236ec516448784c602540b8855f001a000406183770dae125c3f283fd0b222acc31c81430f6e13fca5a84870c8240640ae9183053a455c4668485239e124e1ed81c11359121e28e8ea9282e46921fec263012a000400683770dae030c24b87e50f6e1ac493083250f764fec9218ab323a6394c03581b90be90fc622f815c85134b1c42f4171801a05c41448e1d04c6025400680010f6e030c1448ca302e20bf436b893310ae474c1bb830924c2397c11a86710dce0a641f882cd0e4a0ed417a89ac87e30004131809501860a24651800d0f6e1b9c0b8893305320bf436b885723a61c2472f93bd0b0e0ed4249828b0b6a189c1f280d10126121a1f2cba5176e0ff41f283f085330ebc2094289801a05c418482fd04c6025400087b701860ddc24582990df20a243ad85cb1c6a18440a1851b24d91be61318095001a00040b882fd06ee1edc061848b05321b5c079870906121be4497882f028609140678dd112411be61318095001a00040b882fd06ee1edc061848b05321b5c0798309095a07042fac44b135912b629a827b0516015c7938a9b092903ce29a83b701e63c6c9498494853313fc1d78413082a1ebc144417184c6025400680010f6e051406186d706ee125c73187e50532328c55b84ad1cbe45342c38171233e329c71144ad84c60254930832522ae1eec9fd86f90536490c79391d300d6038c0dc896d0a7e2b7409487c910be158c26b8fa485330ddc36b80c3092e1f9473187b70a6a1d6414c832b04ae1ac41208143032e147400d871d01210a661bb86d70186125c3f287b7053203c4878829d05360c9412082471c6e17d214cc0c30532329c3d4429986ee20ac14d8299050207cc00d807709591f96061825522d6214c3d4c7e500351d663ac8f8706560c943d447599e7617d224bc535076e03cc93f84970eb2125422f94708f6f13cc36888728f5345447a7818b22911b6e36b83770ab213cc42b857b0db6387a3acc3b701e6496c94d47099cc60002256d143095a19d231ad46d01a117d6746875e895b06642fa81de806b37ec0dc4001801a098c04a855f0002030c01a8607061249c42f988730326140c3b386d50d8a325c1438f86890f463451541938612181c04081df20ee3a4490e40358002098c04a80c312fa00341bb8193090e00d417e84ad239e0cac192875901060e942dc829e806b00d404183a5278a017201ac0a3006e00d494c829d26d619043629470890f064c00680011eaa098c04a80c312fa257486883770abe181403e807910e6121c16f82fd095a473c559832b064a18d438482450d22) (ReplayFast.packedGroup 6 0x65a3e0c0332531006623880188f77190486e4283a53e0a0a3dbcda1272d1ebe2bb933a8f5734ac94a40a1814234ea3d4c57323011e860828af0812b098c04a409f813e40ea3cdc1af1e891e56294926287570eac3c64785a2121e067d3879a8ebb112c54b475994b629a4082818711251d367418f5b202e3a2c7be473199360ebc743860f08391c2644d909c8a470cec29180ed0513150c1448562841b4cbc10646f9a5b6226a369c5410da51b9e29e84e11b211b7e13f881a8db7238c5ae46d386b62432368c6450d251b2633790c10dfa33f2347c3550a2119f613f87c68caf093c92290f88c73093c9ac462589be01c230fcd87115239ac9514601a45e395a288c335049e14422fac0931e0116c62c08e5e8b470ed42c34595849e0b8471d4591a58a2e52288c2e1187d143e2b9896089cf4b343e4885f09ce14446ca44d19f221eac60e44ada012226a24bc8c51429124e2ed868c8917325c31244878666536a23dc89b114a361c1c5847a88fb1f24230447b826a11866c3813702aa12aa129c4e104a511261aa8a7688633624398431784aa3a02150c60121e50a5674c8faf1b264332147d0cd254623ec37693e284fb11e485c425386be0424712850f1c050696084909880eb52d403a40f38a462d7422b8ee881df28fca718a42800303cc000826301de0252080c37922ee0d2c4a8834b03da02940488d3b04324c64369801a81df0d2c0f6836b245202948de40bd932e137c4c94051992e3d32000c0510abe0004131809512ba0532038c56310ba361c1b38e3f1c7a428c95184a3088e3c62028c05109ae02f4731807122421fdc87f4071817a014426b807104c6025422e878124da03bca09866f0aae38e438787151052325c8d340ef80e2014426b80bd0f02398c0778527020213ac508880f145503be05e805100e2098c04a80ef0cde4b8c72491210a36304c365893a81df02f4731805109ae0004077899d14a6273c52a8525068204048908a3f102a47746c78785141504067318a530a4a00044ce853508ba36a422440ef817a398c02884e10f820004038805109c204042758263012a0dac1a280bd1cc614d426b845d0f02504c51580ef140209543ed8785052a41f2077c52511ba11ac13180ef0129040663c8996817b03cc0388051017a00049d48543196e098c04a92e3233a040451a8a5302b7195c33e8e4c8203098c04a836b068a149c2a184e711ca28dc077880104a503be1a186f324023a647d787c7095502f66958263012a0d3491e864508f61b2414394292426056a028c55f000205340388263012a0144337827d0a86069429a834525c62c1472490cb240a0a3c28d851d2182190462685c71b86396c3a683af0126125407180bc80a3157c000814d04fa069473180ef0326398c235826300a2294c4808dd681df149c17c825504c602541a285430ac6217442f92db1f76295a028c5271cc611ac13185430ac6217c3e481931c06411402882a1209e040452b890f01dd0a864678bad141909f62af8071034a398c0008263012a26744cf89890a4a0d0413e89a10a7e158c42f8d8f0ee2189c0a6828f8cde0d149718b051c92432c902851d21821a3c88d91291b8509f6000899f0a4a150482780f30ac6263c1a2885f04aa0be472041a5834a4652129ca0d140652344e041a584c6025403892e304a60004293827d0a86158c42f8d8f034a094c293800104c6025403892e304fa150c2b1885d04ff22a46c38e4c84fb26744cf899513420d0c3ca425380e250c407941a38b7a363c6cc86991b1e0d0c84e8d991a4e20442ca861904a5064e1b3847c80e300042af814d04c602544ae807082f313cc71541279382388450740f380023c2204ec35906be27fa03cc46124f901c60008263012a157c03c8535029a1e840388615013a135c89093af0da2117414a81c11e664cda04ec55f00e236ac13180950abe000403c814d0f4201c430a907306d6398c04e80cd019e51248e781f50862033c8e680610ae6020c3299298813b01e422e8263012a157c000814d0f4201c430a836b068a0e4429a809d2712155c33887911b961b7c1da926d092a12e41458492813b098c04a807100f2157c000814d0f421854839836b068a0e4473180f302f20272079c263012a01c403c845d0abe00040a687a120e60dac1a283910c2a398c29a80d1014602740e0817f0b6616c49e0409d92da125a038c263012a157c0008079029a41cc1b5834507221e8404883af0542047c2c8889900e2135c743841d0c1e168c2d0914680e333dc131809500f2398c2af8001029a0dac1a2839105420244839811f0b22226404e80a30196024c1d787a100e2064c29f84171bf6090439280f304fa02f435680e3173901c603c800104c602542af814d20e60dac1a283910542047c2c88e630122226404e871d0196024c1d7848b00e2105c7a385a30b42446c18b80e3150602f62938126813b0ebc72d843501a2107c0b486530b4203042b98f4080f3098c04a80010abe01e4839814c80f3157c000814d0abe43bc13180950f420dac04e93890dc6155c24386710f22372c387807909ae34ac9c083b1017a4e2c5b68435019e4dcc444920a817b104c2fa8889019e512499b407991da098c04a836b013a155c3c886ed271219c46e586e30a4e121c1a2839105be1e8400083b100f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38fc42f88190caa1f247c3942103c6099418f426f86b6149c8698e3f10ba46e4a42420d841a287c52a84e105de500c869420d80e21b7474981a3889e2932079cfef075e43c40518f6d091903563ad869680eb50c41418f0880e312642af800101aa50c4293807513f60d0c079807113fa1b240a28d2510ea27ac08f928a80e30354a18852700ea00044fd853d028a2634312807113de135c26c8c1913e103ce000853d0932157c0d189f880eb0354a18807501e6051433786c921821a4c31b864108de1b6410686db11be1b42106c99f04a6294a079c0d500ea50c429380010932157c07986db11be1b4449081451a4a047c106826f2516231c4eb426fa5162702106c6db067a12644ca898b1312263c0f2835d049e204442e889b1246434a079c0d500ea50c400084990abe279c079892113a205144cf8d251cae0d8c31c8a0c81e70354a18852714a6508c42e8d871cae18b203ac0d5286203cc106833d0db6237c36886d300ea28e40b290d310ba217c6c392c521f2283c1808cda80eb03cc106833d0db60354a1888df0da21b4c293849900e2135c30f87c7113650843b8876f0c4e09bc34b8e550f0601d2369c0d5028a12644d08995117e03540a284990f4a189c72a8993296a0f04676420d81aa03cc1b594310a4e295c3698145133e414433e830125fe4b34780942125b60c9451b809301c62174106814f10c11b4e06a94310a4e294c41983670c5b05144cf40f38a4e03cc36d862d0da627a451c836302ca516a369c00101aa50c436d88df0da20cf429380710c3e1f1c44d877118b2189c90e87b7193118b600080d5286203cc36d88df0da2248431689a113162624a3588bb1f511b4624c855f146a24646f4462d828a0352079c0d52862279c0a2862d133d0356079800101aa27f44f6853d0932157c293833515f219bc36486d113f227ec0d1c8f5284624644f840d5800203cc4f6835b0a4e0cd449280d5131a47744f588ed0da623644df40d581e600044f6835b0a4e20cc4fc8925040627ec19a853d0b2226fc46c88a91ffa1e1c7c886551f0e078c40893e9126a03540d1881c924b03cc57c49239eba02f2490c649243a3682476d33910292376a5b899080e3149429e8070917f135c60c80bc90c3135c9698a2a902f0cc4529899f016e0aca373c49b0db6237c51a899d21d637a224dca53133e0d6443040f38abe053407990d109351b6650588df1419126e079853d0db2080c293833b0936287436d8a130dce135c26f89228dcf158c42f8d8f258a3d742258d5c8937080c293853d0936295c36d8a3902ca25bc2b1449b84061644061853d09320d6c26888170dce13649e9849b138d1b9e29e80c30406134440b835b0b22000437388bf093723646e09327280e126c21e8812917f080c50680c50f6e224e9ba89b8902f0d6c72785631c7e0bb4412865513723f3450646e78a7a27444128563029e135c6ba46d98db2191446e88ed09320d6c7498a53104a37a448046d981e6030c04883770dce286c50f88c509ce149c8278a1313fe1b642258a108dcf030c04883770dce295449084e706aa28e450786d90f7b112c51646e78a4e14f424c835b1d261344505844b14521b6465b8a350ac638fc22b885f087a416a36cd169075e028c75486d88b23030c1bb921b03da02944a9881528ca19b431a824081e703cc86380f305060cec24c88cd11ba0a0c29388170dce2d746f48a3481e703cc000853d117e1ef42938591143a1b6c50988930ac6053c26b8923983228422c8c00101e622fc3de853d0b22248c52b86db12ea059451c492391fa2744483c6651b811ef624c855f0c8a14e4a19890701f21dd434b921d0a061ef47bb875718a6489c68f45918a7a149c491859113ce2d742b1814f13ba135c60c89da9247241c471c44b13b522fe00084991b42430c30385271e4a195445f89d9143e0d9471f84df27ae089c50848bf8a4e14f445f835711c6295c36d8825147205942b148e38a4e126471f84df1b824f4c1138a2a917f27a46e089e681e7126445f892306ae03cc49088fd11c5248e50d8a1f118a1bc429393ee81e70d5c4908e9301e6294c9f88dc09243218452a40f38c923cd41d1853928c21ab40798e93146a112c1138a28920f191472a48e391c6270a480c2630abe1b9465b85052336357a47dc8df149923b652b88df14a91b4e30f92db05be1b4a471c9c913a63a4c4e748dd943a237c50d48cd93be279c46f89e4902f217c3e492cd10ce1eb41ab8c1d102e0e14412931b05be28dc4dc8a0d14a6181c696489390ba22a42c88fa9143e224c52b459190ce1eb442f833b13b227a42c889e6917f277c4ec89e91d26279243ac095005a2632326c44f117d191e1a791af0c8e25247dc864d243a1a5c9a788750bda4ae245fc44b16a1224e1ab882491134e1c3388862904b0cec42f882510cd219644d88a51b0e0e2c09b8cf51e01215e1ac88568dcf0d5c37348618676149c373485785de22fa3d1d3951b410ace2a18359056511f623e881c841b1504293820c852b0d0c14a445b888e02cc05688130f46128c34e845a90a719247d8483785be0a6a417d31b1b3e40aa40bc3311ff5205632489530f6e029479b480189ba3e5a079c4d901e5010e302804284b30de412c47f78a6a2f823f2c535102d08a61b89034832f0d5c11440c18182) (ReplayFast.packedGroup 6 0x4412009c1a704a60c642248283002609944118819113e135c5b0855b08ba387c2c5841f084220a41cc91111da63d442e780fc8893094c0d3828300161b7218cc253034e0a0c22782b389ce28ca13ac3590891069e159849b0b46069c51f932b146a49242258a28834f0acc24d85a3034e029419e85250d6e40ac473882f05de245c45083530632200c13a8161042e193c31e8863132e22e450245a381e61b9a24dc00b0b450ace0d3863913ce0acc04881ed06f203cc90d80c3148219c4651922520064984431864f23c90ace0d385270c72279c29f81ed06f2294c0058a1d05de0cc44cf849b06b20acc42b8a41121a02a402e8e5909d649640408a2a8c73294c0058a1d06ae4c6c40e87c90c7203cc52085270d9a167e2cf94208c73002c40b8a1c834f002c12981a7265603cc2d18cf1139e191c3478a0a834f069c00582531ed61bb419d8a1d14a603cc0618a411946489407f8a0d104e419c2b745a3a656286c50988df089628549248a10834f094c005833b01e6168c31c81a7143627944e793cd1415069e815889b19e2069c4e14639a656002c31c864729560d5c466895b13b9191e51a895b147d18e6509895b1429168e12980f30016287436689e714820d5c49a859f8896038c9428a2a84a7002c78441a793b21b644ff4177814a07b41a382190c7a084c98c810106de34a416687910f96145428e84328017069c3128177089e167c2ab800b0ae205140d3899b149a28f424a8253056e28220bbc1a70c4a168c4b581a716c2113c00581a702ed168e2d181a70c4b00040fc45a3834e168c5b08cbf089e4cac2258a332492289a2d1c44f0b4516c644989d08b4723ec527431d83da0d1c98b8de08017069c18e800b005a041404a90c30ac326fc312898c80170c742b0936d12d60d240d3836f11fe430c00585390f3a1c0c4af862711ee1ab432a85a30ce616062278a328ac30c7497c81a70a4e0c742cf8557089e278c2c0899a863b051418e81a704450c762278561012a0c741a381a713ee266c2d88a4d12d64c4c97f8a3d0c7228222d8c83f205515860d38cbe863b05140d3800103f2069c66382230ac230c418e4561889e273218ec1a7044616c44b588f71d1e1bb419d8cc70ac22d8432386570fa60c740f292c51faa270232bc3630cae1b4c50446cd94a6139c51b45b1834e000466385b1020a26fc312c7e313ed16c66638223089e395c5268dc7149d16061b1844f15dd069e0a281a712d61ea4000836f0abe01c469286c9124214f431293970dfa474447b86550b020414366903d15a116062c089de834f0004a188145034e4b8c2d8807113e516c633790390a3a4b8c03886930c4e29042258901231a288c0498e5a834f16c40d346cd80e20dbc5358e590d9a1d620d3c07113e6396480d86cd274a069c18887bb0c821d7434b89410b4a309a2d8c0710f46265c0f88e590d9a069c3db85b08f47150c038852706761e8c72c901b0d9a4e940d383110f76190434b85a5086a024c09587c910be158c0678941275d1e8e51f855f09ce28bc4668a411cae22743e9477182ba10da36dc19d0e160b6236cc1e51f1518de31b82c923f625da369c9d70fc62702368c05f02391b3680d93a50bfa3e8a34fcf130d26168434a45a393be4dc44d889c903ca0cec0b182050fe61fe49cd8a048b0326c44e481e502c6320c0c3822d14e11286325863b105109ce139942084ef093c1718276892b29342508a3282ef0514a348263093205dc1808e8f202a1c1c97f91890ce2146c28a83231d3a1bac34f858125be168c24a469f8932157c51984d90d9a1ab44c0875f0ec217fc28141779336282419d8527273e43e451987d30f9204ac04981770896289a31cc9b50c72266a339c4d90d99194619194188c730b8c31641f1868e1e8c7db80a50c92254c86281f123161a5c1c8894710a518961858607243a1a5455085d10c4914f60ae853c8b63263c4c3898b0c7216c2323d0f91cae275a31cc8751312058c4c3462d86c62eea312d241154230bc0c180051c1116c60c38c828a7b2c4434945118d3e191a246c15d0d2511de22b8476827b04f462344598cd61a521c4c9e7207a27421aec703243105de72d83af09fe107c2e18f5081e703cc000807103f103ce227838901e6053c1ae86db11be01c42278a33149a05dc4e684591412517c28844598b6214d40618ca3012230842df89b5076e4c7440e87c91b1e47f44b3933e82ef16c40618ca301fe02441bd80a51c0207b43398241030a311450487070b7e3c541db858723aa4b5c0bb435d81e6113c038853d13c64cac1ab8a33104a112c1ae8bf8829f113c0a7838980e2051450c414f81e6113c36d80710a7a2944519835b104a2fe40a7835d89ae0c7e60c8a2681e703cc0098071197d004e2ad8071093214e418f85710026445c72f85830c76107c832846901be328c0658436863f01c424c831f069f113c785431f863e01c497c86dc863f434c43387ad089e01c4526826585de0e22106c0a50ca20d3c6de40f3828a01c41068cbf04c614e41328a1f063e135c26f843901e628b218fc0710a7a434c43387ad183a283c4ba931d13d211644dd42658a72098c24c826509ae137c26c831f27ae2844079c6cf01e50c7e1ad8071089e28cc51386cf04df3dd4878426580e21b741ad833100e209bc29390d31c9e)) (q (ReplayFast.packedGroup 6 0xa9c22780e3133619f4094404386b61264079804304de02f2021c5270c3e0994021401783de057c0a78013041a02542af828900e2191416e852709ae44844779411002d0a26009828905661cdc2278a4d13361b7c99642b39392388451e428989320d3a0f7c15f029e0d6c00980950abe07bc101828905ba126c517428989b216020f7c0130abe0b7465b415f802602540f7815f04061b72132c7c70be9057e4628a1b142a13ac508815f0db907be009855f05ba4cf20a7c0950026053c0058a4303de080c82041ef80164674a09815f2081053e00584e101e6137c21c8a1f14aa268451686cf06b209ba04ac013012a099414485410a4e0cec2b1885d10be1f246c792cd03de053c1e88361049e38fc408865503c63e1c288845a829f1504293856310be1f249668d8f00160acc2738ddd258a053c7278a13142a3f1c50d41ef8a4e0a242a0856310be1f24a1080e3259a2174454833b04ca0254009831928620f441b0824f1c7e204432a81e31f0e26549b681ee87a305144c743198a4e0a242a0856310be1f24a1080e3259a219c3d6885d1152025418c904f1f22307450d8a13054e285218cc013041a1504293856310ce1eb44ff949713810a2604a82650676149c0058a0f1342051429f8a1f237624e2132c2650a86149c19d85230512158c07480e507322172132c543012a002c1e885270a46158c42f8a571472363c13285350632517452143d18a86002c293856310ce283c3d68c1d143e50c48204095812a1504293833b0ac6217442f87c928424b3407480e50732114422483d1028a14462a085270ac6217c6c787c9132a267c29a8189132e01c466343d180261504293833b10ba217c3e492cd284203a407283990016139c0a78737142a0f4452044e793220f444cf444988a202542a085270676158c42e885f0f924b34a1080e901ca0e646c78449028a116e4cf8ddd1339114600980950a82149c19d856310ba217c3e492cd284203a4072839910ce1eb4106845126e2004c005845b029e1cdc50a94971391116e4c894971311114604a85410a4e0cec2b1885d10be1f24966942101d203941cc80e311521124a18814503df26544ce899b03de265c94284511325112600980950a82149c19d856310ba217c3e492cd284203a4072839910ce1eb40058449029e1cdc50a88ef1c9d1126a668990873322a46c3836721464a8c81090cd02aa116a18fc0a51bc10b7639b814c84cb149c009800b00e2434c0798a5110be26843e48d8f21d63c0484e8da7143e024c3138de113a5025616e809500260cec293800b14861cdc4d0828901c6099216ec00b00e2410204ac013012a002c51c8a430a461cdc4d042b3943a28341708e4e812b002c04a8a3884470ddc2df81a1193a2bd416e4105932247744ff409f8c3635da021c36709ae137c30f8fef11b22712016c07d0085004e04f8013005a04144ef82b3044650c44f3932b13ba49244714223813e088a159c105013e277c15989e30896276c18f89dd02be49244f3431f813e002c4f489d906b6004c24d802c8567004c016809f13b20cc40058e66820b03cc009409f820a027a113d2cd146d05961598a4c813f027c009802d0732241c009802d013e0e642248527063e435411381650a820cc448290572866199447e94b91b75089e2738227167614442258a2a8a2302943248e2d0a3e029c8c5822728663b644b191210656222a273d0c3197d1126009802d013e0e6422484e711fa271a273c365093703b449a4449813e1504009802d066224140058fa9115a22d43e487ad259a4cb451b8a350a2228ca1ccc36504c619947d485271c7e22b422584d70f922844a108f0101c62104a59431f86620d94728416591fa274204fc09f001619dc009409f8016004c016809f265628e429a8357105e209452a831f14860594869431f802600b419e826300161174a2e84f3103a41b48dd8384813f004c016800b013e041450f8357126a053c0718a4304cb4a143de4105828a004a04fc00b14ae004c0168a39259a1f2440e8145143e509c86189d2812b099496640138026262c04f8013012a2634082831f133e11249248398889314944cb8071133622fc9f543998896264a18fc52706760c7c4cb844b1326113c0af899a863f0d942a080711066266c4ce890526da2642082c995131a4b348dc87c6813f027c009c31f00260e64082844f0cfa278c8fe807101c6277c94288e287330c7c2af89e7089e0e644f14105820a277433e92cc8027004c18fcd810892025418f8071001627f4521932b147249243de44499b020c7c0058a570abe0e66a18814c863f002c82042838506263218cc00b14ae27f48158a54813f002c4d040758f920ceca108d271fb1004e4f4800b8002027c038800b00264b8c4f9400b8026041443a800b00ea004ca3389fa80eb01d404f425383da0de4061824119460b447b5409f80261892005c00b002627b2020c09f194602942df83b72536010410b401384a6004c131800b063247648e4807100ea248450a8a41140a1a3c4e4431984a603cc00991d916c10a46227831f14650a0e9958994834f2dcc5dc41a39d8637fa009c013034e0a0c51a857d03450a0e00981a70506273c0058a1b259a1f2440e885f183a509c5ae8a0b13ca28fc82981a2850714e44c281a284cb1f2414840fd8152) (q (ReplayFast.packedGroup 6 0x334262886b23d63dac387816f1cbe199c41491ed0bf6169413b8e9b176513161bd8559018602fc43580cd23b205142b791110cce19340ef84c5061d193618981b9089515be1bd8559018602fc43580cd028a476436680af02de077c0dc83d1074e1a2497387ee82df030c8b1813b028a033405d80bf061e0c4c2b781db04f60a2c0b79029003515be0a283130bfa20a43338e5e898b44cc26281da8793126c270854309be125c1e483370ade18941a7c89d103909de29f8277069e457c326475d8c8e0bac29347598632061c32347518a5a442239cc7511d751cde05284351eae0eb2399c0a50c9210d2398c40f00720ef2381c3ef0e051cbe01287028e570dd42c3900a80030004533472380022c222eec0010bb902be00080ae8e130004594470380022a3a37dc00122b11b9e00092be8dbb00049ab46d980024c42369c001168d1b3600091708d8f00048db46b98002459a34ec00122751a3e0008ac28d130004897467d8002266233bc001139519ce00089e08cc7000458644538002114a32cc00115ed195e0008b168c9b000459c464780022cda31cc001169118960008a308c3f000459f45f580022c0a2d1c00116d5167e0008b6e8b1700045af4581800229fa2b1c00114e5157e0008a6c8ab70004543454580022a122a1c001142d15060008b588a7f00045a7452780022d5a292c00115a5148e00089f48a23000458f44ed80022cb2275c001165d139e0008b3089cb000447844e1800228ea26fc001140d13660008a4a89470004522449b8002292224bc001148d11f60008a2488b70004575445180022b6a227c00115d1112e00089b28893000454a443d80022a4a21cc00115450f460008aaa874f0004562439980022b1a1a7c001155d0c660008afa85bb000458542b380022d9a153c00116b50a660008b74852b00045bd429180022de2147c001161d0a260008b64850700045b4427780022bfa139c00115bd09be1b3854f044222b43e990cd026a1bb48a242658e46524a127c35b2795089e38a91a084070a1c64b824683f307e40fec3791ed107e68869032831b169c84840e9996a1852058c3211e51026632491e4810f14b419b888f1dce1dac3f7881b103a1acc35d86290ff205543e491fd01ca03a41348811010e02643da87970f3221a40588659031907be56a8134834b151c1ad852d11b2361c45492a32146433481084a3088e204a0c4d1df25450596298902e82bf0d642968335111e426423e881a82b70d6419a8688829f19146238ea91ce2462a082c10527da1cbc69087331acd041635688590e5e355c39c8d2281e73f2c45a87ad21b10366567893f07f60fbc69b40bd80021b9444a4097812e2aec35b8a98812f1ad435c8a9e812b1c044c0408586b625c2038c2e90349010e19e824f248a440a00ec5471001002e000800a802f00045a1400b9f3e2b5a000c0010016051400e8541010a0d0c02180710a4e005c464898d13e60d9c33e809513e211ec14a8bad0a6a36640c4872b13f1025600b898d003a15040ad80858086002ca18801713f5004e0ae80590bf21a42005c00b010a004c78480c3008601c400b89ed13e60d6c4398737014651fc0688e190129002e04280131e12030c0218071002e002c5958b2110e61cdc0518b19237603441aa8095a0de189c3e040858016004c00b804300e23c2404289fb13da27cc10183350e6e27e47c689ea810b030c5998b2b0c8a1512021c01703f100b6052894c803b002c4fe8017812a005c00e802d0086135c60c85350026149c042845d1b5222b43e9881d051e112c4c98737028a280460e8a10810b135c60c80710896288a021c017012a135c0168c1900161ef2016c017265600b42258a20805b002c00b932b1472150400e809500e2149c1ea802d14260d6c4078dc1264e501c51a84ed0cc624ac427843d138e220c46c868f0df61a74409402d8016005c9958a390a82004c00e88e500e20cec293814505061e0433e822f146a3c04a1089c7012e039472a83990c4e1c2200ec0172656025426b844b0521005e00b8095197e01c42938a41003a167c0058a5700261f2433e881d133e1cdc0a28a0d183a287200ec01300e229040058a570d9a28dc11384e50cfa28ac4cf802d10e5005e009801706d60d24106853900864db447f937107221de47bf82df0d5a00749ba89af00974dbc4d44043812a005ca1880430026012c04280bd013f14e41d7926b01024d5404f9428810b004c00b943100960254021834906d6135c04280bd889e289c2758a4c810b326c048928524d61cc4363889901ae03647899377078a0a62025c095002e50c41a74043889e059200ec9c1134609dc4e34017812a004c0a78017041a007402582030086149c1598085054e038c4bf82e1089e2822042c52706b60cc422789cd141228cc1278c1d05c203b40fe82728087004c10684d909a2280c36780428097053c00e8331002e190c2a08dbb061e004c2af814d01861114604401d8026005c0a7809506760074101804b010a1b3c50a926b0c99021629394b302521f1c45489ff25922862025c0f30209007629c93a1092e1174235830f0c86135c009821d0abe053409780c3181221cc00e80a3076e4d6c5f48d11176a02141f9804b0f720e9a00bc14f012a004c293833b041a057c0f7801704061b3c02182b30e6e) (ReplayFast.packedGroup 6 0x52c0578145005608a40d0819f06e20e7c3c7839106460cbc19282d71f2603fc06686930c4e123408e86ad007613ac2af84e70a5a45fc951403b815e126c33e84d90a5a15341b3886526a500ae1b8839102960c8c16a819508960dc41cf828f052a32ec1c8832305aa06540d0823d052e19a417a89770f6e19bc340809105ae0d240a58145074241d401d80d1010600e43e08b6d005500ee01d80a30e3a312406f855d0a12068a1d0c371073e0a3c14a8cbb07220c8c16a8195034208f414b82f50a6a1edc337868101220b5c0a5814507aa304c1d7845f07421a2c3f2916901ae033c55e84b307d22e8c6658c3300421c0a259cc8b0e5e2e5a1f4c1bd175d0e8634086970742034420e84170976464a1d0c3d508a620e46f6807d189239bc64c84671fee12ca17ac37107220c8c16a8195073e0a3c14a8cbb034208f414b87b70cde19a434082d70692052c0a283a107d20bd41ea8e551826215430286a30aba42e42298839193237b47fb8ccb096706fc67042f582960dc41c8832305ae0b540d0839f051e0a5465d8195047a0a5c334814506921edc1d083e920ea12cc3b2868b0bf2137421a80cf05ea11f226ec7311b2e12de05180d0896703e434087550a0612dc25986971fe642e438e802b8056119e666844317f900ae01581bf1802110c673402b9916221c5ef802b19210fa63af876121261814259850287431c24372811d18261eac2858cf2823b46b4233811c852f0e4419182d50692052c9cb83a11cb237ec14b849b0cee128c1be876d1bbe125a14bc525052e0fa40b48ddf16da0aec39684ec87d3300c2218ce8874338441bec523093619dc64984a2852f13ac31989f6852b0dc47e7428f846a3bf2134c3711da1094e7e686550cde3fc414a402b805617a4229422b860a0a5a0f4c6870d061a146b141e78be23a9a0cbc19706320d94153419786b60d5c14741759b66125a0a9c64b180903ae0758d0d07ee343a075c3eb07da3462013c8290bba14b40758357004e50d433b40eb81d619ca072c68100831c8c9914027828a150c2ee852d066e0294075867306ae389c8e3865f1af63f7c40d881d0d5a136431386290c5e1fe43e487bf20f247f401381750a464caca5586b304d203940208625092e204405483a103ce08ac1f4815309bd05d6075867302ea0d2c8d184df0432112c0f18187032d010665180ff0f9241e48fe8027100a1ab499582690c4a204402081e703d2137a075c2530cee03ac41481450d020ddc06185dd243607b46e88dd3183642242e8837d28ca369426e845b8a460bb4225437d814a18d410b42538bba03ac414852d286a0d6c26c40eb818603ac129837d08b619da1bec0eb09be094c41485230186328c07f8377188a061433b81ed1835094e07588290bba14b4a1a835509bd03ae0618ca3021a03ac0a285dd1052094c38e80910a5a19dc709820506fa0fa2414c1450a85209e31383ac904b154427b8e328cbb19748118e951b06238445648239422276c0ad8992903329444f18d811335200e3278802902f188421b481390020f845e4480f9bc642a2401c3b110f520062c683f707be2f0a2c6c3fb07f216323fbc49b0a86519c33944dd8946150c26e84d88fe7101c6be47bd853e095418947b98626442c18a47b585b60f6a3d4ce191d1227b224ec49d1a291e9620586148f4728744f686bd14251e7650a899702b6277a3ccc987134a056c4d547979d3a0b6a3bcc29712220c4a3a5c39907a20e9c296897e8e7314a48ad47158e6a3bfc80346879ada1a1c6b244b187963eac2e7900688df12c42378f688e1f0d6c81846b98a66515a326c5491089188e961888e87d347241f445e78c6619da2eec0af0935116e651837b03da368c9308dad280a1ac21f4c1450d020fa42ee932287d31a041bb80c30bce37446e9845b03da0904a388e0d0ade1a041d688bd1c6e0fa222dc0af0d02179c6e88ddb08b643b433b45e78bce341222dc54108b6388414a45e78cb613622d1cd030d0e33fa1f4cbaf19da0fa467f456f828e11f2256c4ad1b4d137619b8dbe899b0d646c644c9850203e2262c57324c90ff673189f6877338441fe431b8b3e1bcc2d142b3892e137431242898ac602dc32c42738ce602dc33e42058d72150c16f849705de148c366814d015e126c29682550336081425182730f2a3f7c312862722d61f92139c35706b619cc65784d8840b02bc24d81f70cee14b419b86331b4e50d465088a306360d5c07185e7040a19cc0b080c326d63de20fbc0a5190102fe30481de8177051436680bb017b0c4c66d40bb815e05bc0a28f6b0e1e397c2e686cd06f615640fb8273246202fc05d80c301963d6479190a71d6e15d43108435109610dc6fa85170512075c05e93db0502464444042898b9a0c3c14289570e72059c266427384e6458c0b781451ed6043c09d811503ee397c1bd871d0b9a526465a830f214e15d4311860d050a255a139c0af02de05147b584bd0992043c09d811503ee1c3c72f86cd0b0e1c74a4c887307720bd4144853f05661d2c13941f782de0dec2ac80cd019e01ec0a1821f10e63dac72f8c9f03ee429a0b7cf6b028a47641bd855902de050c08a810f0e1e1c5436680af0936150c26f84970e3a05741aa87f7274e1892248c15d092109de2d285ab0d2d05be0a291d90d9a0dec2ac80bf0186)))) (q (q (ReplayFast.packedGroup 6 0xe0c08089ee810f4b140434383809a29820f7c54d06b207bc882437d841a28b2155c6490d2d092617d890a841b15bc4c9833506b6092495e88ad1a4e196c155856f06fe361474a80b3015a21b45158823041a2712155ce210493289c12482ab029e28a4511929f1d2627ba155ca27049211f45c58a21029e28a4484929f13dd09261308249145611f4298835b187209bc51482838f2a2882124c26108fa051c1248a2b144e0a0c5138a2301ce06944e242838a5a153c23e835b0a5e1e2427e851b1b5222b43e9881d2042433409a83930caa0aac16f8a010c6e1a4a130c47d028e264a124ca29049229f41308a7884931dfc514828306fa2d8c556824905710df61ad8fc91d2627bc5158383135909861ad8fc9116a1eb44568d8f0f9222a43b4849904c2427496c89ad0c4e0df44f74383916a1eb44548337070a236416f81f713890df6296833706b60e1446c812905be271407190fa86c31d0465e433ba1ee4bcc88342ff8a564fd2141ca2d04c30bcc1308b63050629e415cc33706b60e1440d854f213220743e493a70a5a52ac2304283828e162a130c35b1f9222d43d6931484930dfc5928d9d0fb636044ed41bb8a2e35ba0c7c1bb0ad6063a0a7c14f0c8a1a342f685f9029e311c8cc86c1064a2c4a0a7c769029e1772076c52301da18920a7c6450d2e092429986052866053c2b4424997ca1a2c3aa8e7a843f39ec05741918bda1c2c33681a10bb101d603a82488313289ca568a2a830b3d5c5ff40bb9cae1f6405b87ff207a5354500404d96e62712019ce350066013420d82ff098e3bbc1628e350066013420d82ff0982131c20e806b023638241d98ec30176043c10f857b108d02ee162806b035638247039499046605341c793d1065901360198e350676383408d82c500d6382401980bb009a061414182df028a14fc06180d10bba024c1274185828e0136162806b01760bfc0c280ff009a1bb40c88a6f03122cf20c8c2df057220243ec899306be153409a411b80660bfc71a82c500d64a442eb85d501d201342ac84cb0a2e15642b4847c809b046c06f84cb0aa211f2019c2ff1c6a0b140358ef1039601347af8033217615442ac91ef1d3e381c70282db032209840a680af0ae6072c1b58345060e45dc1968f6f173a0ebc9d5431b8d2207a42514261862202bc2b9857f25061ba2019c06b039637ac17f8ef11da6145c01982c500d6037c08d82ff009a37ac71a92e90122087a019c0830066391a05dc2ff058a02ec2ab806b22c630d406f811a81770bfc162826100d6155c11381ab061202ec18d433b9c1a03a205dc101028e02ea18dc26105fe0c6c0a685571ddd0c6e2ab82c506de0c1489282271ebd098617f831b0aae0b141b79125071e403c3c8823504c10c6e17f82c5061e47642ab806b0236037c81f8c3485ff37ec78782ff1c6a0c6c20d856e863738d4162806b0396474c08f9257125e037c0a38413004e128c348813f21710bfe71a82c507aa03a40e5892e85e3345c1eb8d10857f1d443c04297a59a373c74b429592b21972148c0691cdd079e25185dd0d9a079c4be8cdb032e0c4c0b5829105ea0c646848bfb1a0a1994153429186863f741c141e7894617740f386ed058e0bc4366852d052a0a5c15382910db20e0c6608fe11e7e207440f86ad0c4e167c3e487a708ba14d46358da9076e135c439874517f6124a14bc2c706c2150c37682bf07050a5632382950c71079e2ee82c709460bc42ac86cd1a120bd436c838319b620741898d8f1b321ab430e8d99092e4324394829719fe1bdc0f342f58c8e0a9c379852685e3005c38f8d08858f0cdc1a08450857f206c45491aa85330cec19a85108017002c32b42978636187a14ac54b0e1d0a3e8a6853c82eb0de42c38c88823b4d2477b40e9900216344098bc0812f025c14a8acc8057052c1cf8523052e00ac180937905fe03a41cf844b0cee1edc960402b823a051433e828f09b200ac37690cd115a363c0ba85dc852f0a3c14b81450bba0afc14c822f0a890afe14784d9057e22b401586ed1b890afe14b83471b9a177214bc14500560a3c2ee86ed0cfa0bc4251428f85fe1774015839f0e0e0a5c65d82bf051e112a15fc02b0e2e1c44337848c852f0dac01587170e220afc14b866f071e1a7a14bc02b058e0bd417f839f058e02bc22582970b764cdc76a85a106f90c761be844a85ff0bfc0ca802b073e0dac1c88cbb06460c940a28e811ef2402c1e980cd0b9a077c0eb8e830b4e060c74e93b7097a1c34143841519690bc633b84d91b92369a074c39f01d20c74291844b05e2125a18ec39f028a19f42ee802b0dda1c1c29184d9258a4c02074c1450cfa0b7c07492f509b103a60ca802b1b6e225c38b9303032a444c1928f790e563e54066860301d10bd6015836b1cea375406585cd063900ae0a580af0056126a01dc533015d00ae01d802b06020e7c0a2852d092e1394291867d0f0a136214bc7251eee482a147c4970a46128c3b6867680770a3c01582ff073e00ec22585230cee1d349ba42958ed2025c55c86bd15390a3e1cf802b0602052c3b481a38dca03e438485230c4a03b462b403b83da0d1c1b88e2f005623dc630858701964c62015c03b029602bc0a2802b0452068c24d8677094619f431988f709b21be484e41a383420dc473f80cb063904761cf85228077) (ReplayFast.packedGroup 6 0x146c0a380270946030c993932b0f0e1894048800d23160b2432a81cb04460572074c0c30066328c0a28147004e128c0578093019e03a409f81c683971b0c04a41c78936150c12784d8827f0b7c09f845b0a8504fe3039361243903a60678377018600cc0a1851b028a051c01384a3015e25f40c886690cda071c09f82df0d8e0a8490e820301d247da0e3c2fd23ea3cf46fd82710bf209dc0f7413f8946064409f85dc8323091c34a913106560c9430385ed0bf2080c36291531b863d3a09fc093027d03a65b6842f03de37ec7d580e90ea6107209fc66d231a41e431387cf0d2e229c2fc87831b32539c101406b883601aa090c0f901c103a60dc81df089502fe048800d003501ae074804c806700cc03580bf1ee604840a380270946064406180910b7e013443f810d02260ddc09f891f183619a491981c70e0209c41dd8490838f3bf496f875b1f46016209fc87f058a0b4496f89770aea080a090c06b017e3dcc04885bf009a051c2849232817f01ac0898147004e128c01980c306ee02fc15a81f30cd219b47378241058a0b44090860509fe4f62090c145028e030c1028466817f01ac0868113018622641d0406b806602fc0358dfb024204fc0d5818f075e50aa0c7c145028e08341898380827f051c01384a3010218241d781ee824305140a380af079202fc035812101be37ec78d8033027e051c01384a301860ddc0c7824703ea071c0e5821d0c0e138a10ec04d00d606ac16d85ed043a03420e5c04d0b86120c2f6927105b603a20e3c1f5009a01ac09080df01ae3c6c8be85c30bda49c43da418f809a02fc035812101be035c6fd8147004e128c0618033027e19a4336823524ae170c303818f038e072c14e837701861ac40a28147004e128c0578377065a16441a8418f81a203a41ed847f1d8102fe78d8377028e009c25180c30d6200cc09f8145123e306c334866d017e01347b983e50b86063c16d80d1043a17e4125845f25be3b0c3a783f0843b03a41ed848508f24d0a0c7c66d0cd2170c0f68607031e077c0ec90b7019e214474185ea831f19bc07f8309072d02fe0a380270946247c3378033028a063c04080bf17ce1c7c18793bd1825063e0a3802709460ddc60d832501861ac40198145031e0c4c186860504c2035c85b92472801063e0a380270946247c336866f028a0e0430284ff075e447a019c145028e009c2518377043a00cc28285030e4e18141ea83e91e360e5473080cf082e306c0f684610d8e0a0c076830d171230b40c78c4088c34bdc6428309271a395220bc5030a0a181428943e9822637bc1f48147004e128c0198505021a140c30281ef012222621f4c1470066030c08681130a0610341d0c71d01a100ce0a38027094600cc0268f73155248cc1bec277077900ce0a38027094600cc393860506fa0e54067841b1bf601b465243959e3639840a2814701865264363828301da0c34619437d828e009c25180330c0a0e540d0914106f90e560a3802709460ddc48f8c1b0cda07cc8a085be806703fc0a3802709460ddc1f28caf022604341d08033183607cc2df889907290e860a380af028a081468f91650742126a1f2c145028e02bc1e443a189b20d0c24b8de70c490e5e291854309b2137c2ca84e087031b3400bc01725490a7e2218d1685070ddc06180270946125c14f8283064a3e1c930866905fa162414e8b4106fb02442df429f84aa1ac2141c49706ee20ac13082fd0b123faa130c027094625f40618f1b24ea098401384a301860ddc93083250d6225f47b9892f009a03441418911053e1d5c074428396aa44e40f7426184c20344a2484c3053d098630294731caa10bc8558911223d083601384a3018619bc4898f6a83df105c1ed804c83130f94026415b8612318a09ec13d0a85021e29a852d06861f246c78da90256427428f8ae4809b01340438a1081773d4c3b24087829611f2026c087017615bc02689db1326430c3f189c4810f0cd423e853106fa154c05d856f0d0201340c48357070e20743e48d8f02b614b4a569079213a021c0498627086e014c05883ad1e6a1cdc20f8da90b6613f4237415b8ade056c53e4189817615bc0268a65160224dc092d44106b252b440d881d1b0e07ba05dc20d145a049423e80bb09fa04f62978d7281770df4513804d08fa154c4ed80e7028e271405d8992824b08345168283031228a423e837f04c241542838e59066a2c941c0881d0f92289c28c87771196049404991990c8a04f2141c18906fa15f45134189850606245718a2904c228ac23e846b028e2e2c4c9804d0706519c57e4383870e206c0aa852d19e220743e48d870c9a1332141ca2904c20a0c5154189944e0e0c514837d031228aa1c1c20d145a11f42a980a50c920aac6d080b11cf247ac309426186ae013423e8359028e29920c4c04d08fa0624579855329b1062623e852d0312280412483c31b3a0e5a0c4d4ab0a5a0ba43f78ee70c4e024c8d189ee809b0e0c514847d06fa51ec1308359009a15c40c4438386fa0de423e8553009a09843c8947b06b206243f090550a9a367439a928d1b15021e1c18ae0809b0df41bc847d009a24544e2404d810e2074515856f13260cd423e947b20fe0e840268ae0874311f40808d9d145211c45008c1d13dd021e515847d28f6289c2b7899307420d6404343a18ade)) (q (ReplayFast.packedGroup 6 0x519c2fa43778d1e1d72197c6a1100d0bc669e81911aa90bae22e8ee085c70f5422942db87aa0ea2026c3f300990b3e226804c859713a402642b587de0132150c3ed00990a661fc804c8527136c026428b87ce0132141c3e300990a061f0804c84ef0f7c026426187ba013212fc3d90099094e1eb804c84a30fec026424f87ee0132120c5e3009908ee2ef804c821f043c668416f828e05ba021c35f008503ce1ad80f283e300b40f8422b868a08aa11ac1830961009601287028467403c407418d8b960632113c5830f5d00ee01d944484471694398421d8d7202ba107c557044d08363f080ae840714b423d40038a56000a0f9c3430955072e0d78250838f14b44b241c59c321ea44d541ad9afa50b406c40f5801e03d20c1c1830aae13dc2b48183295213dc2ab87050a2e2e34265806d1de639a40c1419187d601320c1d03f0bba476433e867328ce060a0c7c5290c49060e4b5854282f70d0c4948da68287236c00a80f6827f3d5c0f741118ef645cc3ba408f83f61fd2045d135061d0116022808b0bae3bec06881111bf201bc79780a50e3a10bc2168e83011e3c3463a813f08ca37f209fc5d700de3b0c0818d431bf904c691a87131cca411c2108c488223022c08885d71df610bc0684111811601142eb8efb00de3cbc0988235047604fc088802701a20294048814d1d060d148a5413f8116175c77d80d1027e16cc0228f2f1c1a022c098823b046a175c03783af099205ec0a1851b02060384251825f11d1050e213842d028505ee037871c827f0114797907b011606540988d1b027e3b0c2609100827f022c2eb8efb01a104c62eb8efb00de1a440f484a30a62034438e808f83d2109c0bd408b808a3cbc045823d011e1a440f484a30223063c70640e58a6206b2047c5d71dca022c1198239008a16cc2eb81cb2926023c0c1820f260d023e12b82812051022e83d81c5008a38342eb8f2f0b6637e40458111026210940c884bf011e15642448521245a060a047c0451c1a064409f81310b663cbc83d81c5011604446fc83ff0bae427c04780e502d6258c8ea9235191a1b92072d07b008a383421284bf1bf20ffc0e28f2f1d063d2c1ba80e50bae4cc2072c81901ca06b608185688323175c77241318b6601147978e0d011604441ff85d71dca37e42eb80cb00a6462c21b84cf083e4d42088cdf907fe175c037853108563b945c687190e26016408886970cf5044634884230946009c064408b9bf2175c04581111dc9022e0228df903220b2c0d680ff1c1a0ffc83d81c50bae01bc797801b0116023c834832f038e3a0c63a82930ec604140988eed1dca072e26084c7217104c605485310856113c16e85271d4607941ab855b247204c20e3c08b28aa0d1c77685311d4605320c8c239059e37e20c7c531215e040e2eb806f020505ee34884a31bfa154492a4143a4aa37f209fc3af1c1901de03d80770035020e004800f0105046e8268e16802b005400780c8822b051c05740d981b21074026410f8d0a3352078c7d1220d03ae1e0804c818b0dbc01381af018a125c4b5852301d603a437d811f23a205dc33b817b18b503a601580e881d7009c33e852312d606bc44b86fb023e03ac33b863302c631a2075c89709be0b8c4b584e102ee18b433940e99d1e225ca409188818b0dbc1ce849681874d940ae40c18f56142c37280f90e1203b462840bf80a6133a030cf2b042d01769d8805d29ae286a02ec2f305d627fa019cf2717fd00361bb80c3028e009c2518145001a48942ac9231022a043c2c8871d10e60344019947f1682047421d80390f820134363864100ba3ad4178405d89464984192832b01a201748fc92970ef2080c143811b0489017636384a3061a017427980ed187a110c5f7405da6ba03ac2f6820280675264068807d156500360a28147001a081402e937b028e030c019800d004e128c0308609009a52d41f2850925de075458d4061828e051402e8299015e030c0198ca3001a08141bb81430a3a146c01384a30d2e189c05f809301a2249ca3f807700360f9412d80e101c6328403040bf815e071a030c2530a8101760a380af018600cc0a2800d00ba17dc1e4405d828e02bc0a280c30066328c006820500ba024c0e3405d828e00340618033092e0ddc0a1851d0a2a034402e8061081e10ca030c04d0a12410c67b405d81860ddc01981430a3a249c0a380270946034400681451946125c0c7897d040a146c34a86972792336c02e887d11320134a5a8509208635241f08d5880bb05140a380af06ee038c762874b046a4cda006c377018600cc0a1851b1946051c01384a301d20344006897d032219b4062805d0012003c12b80e101e2018405f80830c0a395406082fd0896473499b40c1a2ae1d7c16491ce817f17dc30383092932140c10d406181a23dc414586970ece4f24a4c850280bb030c1bb8033028614740748927028e009c251800d12fa146c0688899296a02fc00280c100c20174195813f00ae36d209fc32b0946064433680c522ae112c09f82030d56370c99b413f8bf24cda062c6d50d8a080a006c147028a150c0a380270946030c0198ca3001a031426c84e10a46134426f400d828e030c07480d106ee0514006844b061a473c0f685bb0cee0bdc291400d86ee030c0a380331946050c07485dd09b2051c291835b0a76) (q (ReplayFast.packedGroup 6 0x14c405280ad14a2192440682ab086e171420f867f102a3cdc707809f13f902b626c807113a6430c1308a56813f52ac52a407180e227a413888d3143d01c61388a1f00e2027c52b80878a5a0ccc0fd8359278e3f7c40e86270f924ff40498201086a3cac64c407184e2287c04f8a5700e22dcc528407184e2027c03889e9143e519c52b4071816a09c450f833301fa29540438a430a9204240388a0e810f136404f8a5704e2287c1ac84ef11b2021c6c3881d0a9a02b2084c0b501fa295404f8a5704e2287c1ac88d92956361c4fe82fb067503f626c812f22de181c27e9439243a290c06389690cda190477f80eb055a283c08f810918f6093c63e40b5813e295c51c8271143e0d6405a89e903ca03f43ca8a5481fb50e432a822c816b28e426c8a570a9a02d48b79439243a290c30d866d0c4e190422b82ad052e283c4fe810921f20c243ea821b10920a4c07584a8816b153451c8a5704e2287c52a90c91136229c6c387ad015b09c450f8359072604d407f8316813f09c450f82c313d2153404f8a510c8a053c94f919914aa27f4192853714724b3482e82790f8e283c4dd8d8701fa3de204fc4d9058627a41388a1f013e3d54025882513fa290c9728a0f29220b3a04fc271143e13642a682c313d207ec1ac8a5524a2206c40e8d870f92441405480ad13fa4b3451c809f13764e5c18a82f6813f1a041678531013e13ec1d78081082a3a1c6fd83b9048902b616189e904e2287c1ac854d24a2206c6c3813501fe0c5c88280ad016602a440f87a7104221e440e87c90666055c507905f148602d44dd82af0476027ca4c82ff14710abe26c8551062e09c450f82af171628e2157c0910a564fcc09480932422526406886ed023a485403b40b5869a1f241388a1f06661364298890f232e178431386310c561df495086ad14721cfc29586f5055e02d40944157869a03fc18b80a909b214c448782a30bee26ec8cb85e10c4e1df495086ad1472055c001431784e2287c16f82ef05e60ba44fe89bb062e283a161c271143e0b0c0a7929f14aa27f41778c1085871f8c528420783ca081a138c14b09b109860a58a1f121e04920dfc4a3058613620d8cba904c2337a0a4c991131238844d040f386423b32042d2ed1eaa4bec84284fd0d9e422c742863b0646054c1388902809702bc7aa814f21864bb40be808505be012c0a582e1061a11c40a489f713fa03cc4df4149a186053c0a493751399052619882df26ea36fc4e9404b810a0b7c7aa89a702924db45a99371135e1ab402541499eaa430c4d1814f136a0b7c4d5830d08e203cc4dd4085810a4bb47aa90c302fa053c64c8cdb037e06c40de8cff197a2ebc2e586110a023bbc20780fb8a3a4282042d0c31eaa053c4da89a713460ce407d89ab010a261c0a491c91af626ea042c0fb13563d544d390c313460ce40a789b5029211c44dd854f120a02144d241499c32336a07dd0c313463d544d3814f136a0d249b8814901f60e444d4898713760dac3fd89a485c326ac4e1937513d9018603084348437053ca3d85012262181475794731caa19a410d889127fe170c9c2425f977e097c5e342b9a99e08720f0d4d10cce378a09fc1df03c221c409f424988ae213210bcbaf051633b20c9c03105621fb20aac84303b2112a09ec005077903be3aa8f4e816315341498457021203ac7229102811328f46be810901d62fca03ac8d700ea344c2528d1c80eb127c24e4045825e0d9c022826300ea052c0779327204202246d080b11c2a1f1c40d889b0c4647f2058c77f0cb62062044c04506ce052c077932720421954a558075025e1dfc99c865b103250e430089e4808b0d0c0448045016236044ea88ed1af627da058c34306ce153c0978249016236ec3c382df286e22b2058c0a501421dfc32a865b101a2062050c255069607b40508f3706e2015c10940898a5a0d0c0a5812f0efe029446e89ed03da3cdc1a58fb70c4e539450c40758a9e1dfc0c98089119e0afc9958a0b1406052c27e808701de22b43e98137016601d2044c33d0a9e07ec296814b01de307486b82e1122e206c84e8dbb127a1acc35d8d8702aa20b430c85bd011204da022c0a5027a0ae419b90d723ba14c484e862700a6462c0588217086a32542d9832b13f227cc6c084f7215a132c4ea804523950cae19b90d7213a189c6cc86ad069608640f1832b105a1f1c40d91fd0726038c41b42b993d60d2c6c089d703da37347db88ad1fea282209ec54f06fe1c9c3e189eb05720b7c640805c80eb0afc1319021219a0d6c03a881d183a0e4c70c8ff51412383c50540758b7a363c05686610a5a01d46cc40ef827a286c07794a6827b430c50e8db32656226c50988a9027a13bc50a83c3143e50948ed8991001a27621e1c1470aa6430c50e932b142604f42778a1509ae029435b917501c651bc6d988a10f4e226c6c38d7f06ea0f0c3c88a190dda08ec39e413da18628749958a1311aa051c4c882bf027a287a077d0c3143a04bc298932b142613f40438d73115a1f4c50f9021214609bc32a80a911ba285470083711afd015602a80ee879326bc4d889b71376261c7c489b887833c9c72190ab1be5058e0b1867687770d1c1ce83291f6d0ea63b38765065e1a521d0d1310a023abc72a861b065e24b21cbcfa9054d0e562f384a286ef1a3c1bb83d08703) (ReplayFast.packedGroup 6 0x32020b7c0af0c4a148c995849a82cb1b9407680f918a1056e22e85350a5a1adc6d982e51bb2228407187a7250a123c11d8746821304240abc027000504e631286b50a5a148c076901c825f4cac291410982121dfc056812f0c4a00343398497028a08148da8542825f04241a1800d0ce61dfc0568145040a150c1ab812f069e0e12097c95b02dd030672480c102431eec9d24109828e126a078c52b146d03760a580b3828a03f4016c0af093600b41a282f904aa00ac0a286731af219f2016c0af09361384291802d015a125c35b802b0ce6051433e82731b320d8c078402d8a4600b433b80af093603740598365117503767d480b3805619ca016c02d2186126a016c34709c200b426c80a5068602cc26f802b0ce63ea41b288ad1152363c84e86270432078c3cf8973263e148a059c4d91f2222b46c7909d0c4e0c7c3398139028a19f2016c02d00061dfc0568497068e1384013867d0166137c37d80dd0a4636cc4058d9a81bb009c33e835f014a040433982730cbe34bc3e987d71b1e1ff484e86270432468c0f18231089502ce013867d005619cc059852305f250dc68340b3805619cc01390b30cf900b61b783470c9248140168673028a02940f8918b060a0be47f1844b09be1bec08f939c810b1a849a240038212056c4e6815702420a8c4cd808501ba1dfc24c854d025e286447c84a3103220945268165103620746c388a90f924a8c8518ffd01fe02cc3768ecb000628ca0b2c12f14320d64243932d2975056e86181578242266c04280dd0efe153440c8a4f094601144e6812f14320d64251826f11b228cc6c388a926564a8c7fe89f701fe1bb43ed948f136a1ce452641219336021406e84a3025e28645048121149a055c5278045038e27320abc825094504864cd808501ba04bc8708a1881bb04bc50c84a300e202b40908a4d2186273472c8a0905d230444f1820f270e07f433886e30942436c9c189f6810b266c0978a3d010a01c40568121149a037450488f31b5e0ff451940dd894604bc09090c3139a154c1ba8de3041a19544fb903d092a0adc4f14085947a04bc50c899b06b2128c3bf815b149a20648ee8a0901ba1bb486688a9010a293c02294bc81bb1dfc51e815b149a0594075881913364774504837102ae15340978a1901ba012c4da8a4f066e05dc0c381a7058a3dec40d93c6834f1dfc40c899b23ba28241b8812f14320b5c16f86df0725061e12a82bd13ee0bb468b4177866e0dc4a0e89f705da0e4c84c881b01fe317c98740dd86e20c0c0ca922b259e3bf407f80dd1d2a3b7445740859eaa27dc025812f14320d642518303010a0cec7588a3282cb28f40ad8a4d0efe266c40c91dd141204bc50c84a32922012c5278045034a27320adc77f133604bc50c8e930de227dc40c91dd14121f6c49e82f31369055e056877f288e3dcc77f8fab079a1bbc40c412f8296128a090c1210212266a090ca4f14321dfc0568a4d066e0d64090846b025e0e0c51e412f86b21dfc0568a4d295627dc25182210fa620741c993090a9a0b7c504813506ea488a090ca190efe02b45268795146504260a384a2818b28f44e48a41295a285205bce2513fd02b603880ad0032010e02180b703f2193c73485530f121cda05bc04303fa1bb4a3d85710aa611c429881831ae61e2426b80b702960222058ca03141a11dc4f54089811228544ff89912442284a044c089016102de504899b147a488451940b1941a267c13a8a41241228da044c089013a2dcc4e494cb138102264c4898f06aa52b203bc9d9137a279ca5689e28087010c2988d7309ae154c3c4814b030611c47348077016202244eb40b18a9a052c72b87d5109202244e08a05140640f40758457094d022606280b70112531450a80b1142503164ef89dd01d60922044c9c90162271a03bce69046a010c0a5818308e2047c4c88989132e263c4c5833303ca03ac03b80c52872181c0448ce71e42041e1288ba6818b0d5c4c4899b295a267c7aa93cd0ac1022648d853d18ca32cc37e82b119d501de4c58357131e261c0c382a921d25132021c5530f12052c0c18471023e39a486180e7014a1cdc313863d0c9e0b348038f69064e0c84194835304263d5c0b2851f084208d475b8eb30ba207bc0668077008626444c7899f130e0b9c3f740438086022449888cf13fe0494506408981122822021c043016e278a021c043016e279a03bcdad024201da021c0b713b2230c0924019815a01c40628677021219cc0f2867d06c6060c27080af093600641b7839d0a4609cc02184df1a4a041c25140198a8600642918673015e126c0f2867d03061384139804309be30c474740198ce602bc24d834103ca19f40c184e10a9204bc2518019023e137c37d82731a5e31dc5f8815b204e44ac225412f815e126c27281a6821319dc33e857109361b24251810916e6150a084c183005603f608f86fb18d9031603880ad018a06fc06290c3093619f42728177024a150a062d0c30936060c270867d0ce603141b783750a86137c87c8d871036389a062d0c30cfa03142258d290fed031607e84a32186126c33e8727018a1fda07ec73312a60d74707828f0f9502b60388147015902d60758cec815b0dec01384a309a60d742bb853c813f1404777407180e226840a384d880e301c44e990c314ae09c450f835909b2))))) (q (q (q (ReplayFast.packedGroup 6 0x153c45687d3214607647c7849683b3005c144415f8bba01341a2822f1fad04be1828c170c4e057a016c12f009a3964016412f809a09c400b867d005604ba0cbc5f108b105de19b835b070a36ec40e850d22f105161bf804c825b04b46cc4121802e19f2089c0d91e4e3f42084cba900a30a0c67240138bf217b4667828700a2004a07ec4410886335478f8bfc81ab005c07e40a797ae0a0c6a7404d802e0532013d11d28e6473200bc1450a86051402681770d8e005c2ee852d0686042400681970226029c01384a302423b9c1c2876b0c4e207435687c923fa038c06a943702ee024c31380a7053a072e793843482ef005c01384a3243a177408484d90396005c05383090c4e05dc13c41cb802e009c2518607028a04242ee81cb0d22189c831828e8397005c01384a30c0e029c1848145009a003432a81cb21ce11420e5c14502120a3c0a2800d063207940268647039617741a18109032e0a2a0e5c017004e128c30386970c4e0486084800d028a072a00bc04d021200340a28113004e128c102826f0242079c30485f1002e142c2ac81d90c4e1a4c33f86211c3d04860a2804d06260972089c145021200340cb8275051e177408982df06860482147c00d072e0c6213ac5dd02260d0c084800d032e0b7c45a87ad070a150a0f3c109014e009c026830903cd09be084800d032e009c251804d0bba1a5434b86550c4e42743f7889b054e0bd48f341d9821200340e5c1970bba42743f7889b063246e41534113804e128c026800d0396044c6fc806b1e421a52089c26f0396029c0a281d902d609d4026810909b21774163800d032e09e418c864708a2044c0f28fa9051722b4458879f0ffa0a9213cc00d0ce623f433b427584de072c05381d902d605142ee82c7021200340cb854302430424006812084df072c006804d04ea09bc02685dd06860514084800d04f2191c31c89430cb109e613c8145009a0034145875919610a2e006915f0ce509e602685dd06860514084800d087211241e883991f7e4b2a13acdf9223a01aa137c145009a1b1a0e5c145009a072c36380270946072c12e8605014e1e0c68f87610532064436b8bb50446344212ec145009a0ddc66d41cb828a009c25186070c1217c40e5820504ee0a6495841cb840a347a053c1cb004e128c0538145009a00342a18673015a148c26f895318aa19da0e5c0270946072c05381450bba003412e81970a8619cc03894c70a45097626985ad2439029e0a2804d001a02bc2a18689014d072e01384a31b4200340a2804d0dce0c34225825d039509a634a883103dd090626c9011092d07ae3bf80ac82c7058c64c41b1953a2b349958ab8834f2eac14c8cee825b373c096419b8d2209a433f40fb8a62103c20880fb0ad1062609d861504420de430b826f0f19057e182817682af031c1d4413b88ea088430a412f9b0219ca02dc51900b504562a6815e82270a9c3328318821b334c339404d82120132053c497093652ac291404d809a0034057802709460514102854309b2065c19a8ff10caa199434993350cc50136026923b01ba00342a180a70cee19cc47e8070814f055c026863f1d0a14d432480a51b42029c776884b060616fc36d409d8a8e0d6c3e68ffc809b055c0268115025e1892026c001028a00340cb81150686013416f81210a8501361b98115028a0434006819b013a0624089813b009a50741e980b8809b420443b831b0c4e427444d88a9009a02b20c4c145021a00340cd809d04aa0dcc8fa8f4b05a63fa42ea8005074a449c0c487491ec1066e1b988b6821b0bec0008373001a04348fa819d033607ac1029487034d066e000800d06e6043417d91f5033a0274303933083130004998410d85f609540cd8373022e043404e86070be63b7c0c485030e3a52620c4c2fb0c0e17cc07b801b0e3a467c17d86070be60954a4c9025077a062464f843526d60b2445e8e28813b081404e86ae822b045424d41a594a6286c0d289ce82cb47fc50d83350999007679c801d13f504861c2881b11521364026cfa90ce5006602681b080030064090800101b904862ee8109040a150c3128497206e19f2060c109029a00042ee87690242042469280c082431c24282809d02c9030600080f901da042437d811f184500663bf8018813b0acc8b240018bba060c04e820502420904084800104f20cdc13a909b018109e62fa93a705b909d6084809d024209040008337030608141c2881d1b1e1dbc29483811329090604e8542824302742a1809d20a6060c08486250d3a08149d38496813b02742ab818302120dbc81c8345160a1e441c886ed05be112c09087ab0c4a19f424b86730d6a090472b92a90e8504862ab81211c9103064ca86b50ab502763b485570306030472c810903061b4c33e85430c4a125c04e93a6821302bc084427385c617a416d426f8b8a3b5c3064261a72e097e64c825d8896058e0b1852284930c9419081db050a077a11ac42d04b9013612f828b009a34d2079c0f3240d064e2e08192846308045bf41b183623392110c5fd0442000a116c2b517ad088630182ce84371a5414881ee84331ef418a420f8eb61062106cbd91aca0a0ca168d50840f024c10341c7838e07e61298283177d071e5e382b51a6906fe82687e88177145428b80ba834f1eac2858d1e830f17f4879417798ce) (ReplayFast.packedGroup 6 0x128a00fc0af093614b41a180ad002e19f400084a3003e189ca72401f809a07ec057849b063e04ca005c0010946005c057800b0082072400f807b017e126c33e84df0a4602b419e852d095a196c33b8827073502fe06080bf01660132060c07b003e148c2ee824109bd02fe0208221009a0dbc00f80010016172c04d807b02de13c422e8121191d01ee026800b0082073403d85dd190204bc0498fb480f7002c02081c9039a000425180af093619dc3198ca101c6351a00fc01f073e013200fc04d0082002c0ca81c9002e19cc2ee801f0cfa1efc683401f8bba01040058195017e00042e5809b0182007c27880dc803f000400585cb013610140b380410392073c0d780af01f203b438486e5171e313c625807b1856013c00f40c1815e19cc000800b0b96026c0d18001094602bc33b820715d902fe020800b032a04e2020c001009a02fc060802b01d20102060c0bf009a002c7c192d106d60304077839d01a903be00080af0b420fd432940d58016172c0d5800501823cc40a240c18016172c0d580051f0602fc026895d014a3f1205fc00b0b960004781860f031a0134251801702320d1c96b821503da032c339867d1dae15e204dc6150442183203dc18f0259002e026800b0136033473a807b03f602fa03dc0010016026c06792d700f603347368245021901ee03d809b03a6002c0fd804d068e055405fc1330bb901ee04d808103aa0884000860d0b8a0302005c09b000202bc005807b0442020430685c5098a02fa060c04d019a03cc08640bf8002128c68186831a0901ee04d800b0002185420780c1184d002e04d8f710002005c00581d500f602fc06a804d260600ac1b4839f0646099c96780ff0dd6057c391867b0e921e0c61b8cac81ab1c1c1ba818301aa0b6205fc04d0136002c0ea8017019a03cc05f818310de1bec08f8c7f08862fd206ac2d504b61b42005c09b1ee232640778783009a336c3ab875b06020c1c06a816f00160bac97e836081df026c00080af01de16842628b6d0c2210240a6cd05088233b2077c09b1ee23264681895501dd051605780010639026e00b809b0299046600080af093603041ca8d028137026c08c8145005600042518017015e126c33e80ad09be0d0c8e5920126fe19da0afc0010946005c2af84e711a21e820a2c09b027307ac05f41338002128c00b84e50cfa02b432e867282330dac1b780bf8002010204dc01701360dac1b786730cfa3604138409b817e026c09981450896075c08c8cab01b9026e05f8133028a112c0eb81190056000409c834702da057c05991b31892171404d921682bf04cc05f81450896075c0af8118827302fc09981450896075c08c80171f7a04e41c8415fa4a6037209cc2671cb23a7208cc02b0002128c00b8391073e0d1c33e86731f7a19ec46d8578817f04cc05f8391068a17740ec8270817f04cc0a2844b03ae058411080170bb6000425180af02be03fc37d849b0cfa125c26f855706be04ec92481390c4a05ac1a286b51ff219dc0f280e31f6618cc4468673231a4bc412c81190126135c39d80be82bf00040af816f0bba02cc2ab92490275057e2ee8133028a112c0eb816b0002128c00b86770cfa02cc26f86331b4e155c1af918d113604ec0498d87235252620a2c941026700041c68133035e482c2d391e3008200040d785a70c1e15fc736824b1baa032c06081ca826704cc182844a826717741c780010946005c33e854d028a19cc0158311044207440aa86770c66369c8c6889b0126361c60f8017026e04cc36e81210df5055673a80cb1c35051600080170cfa177425187e31cae19dc3e987bf03a2112a090c3791111046600080af098a05a40ba40ef815e0e9c00084a30c660eb421e40c1800202bc9334033850200b61418baa8003013401986930d2a02cc01680010c92333c8fc8260806702cc090802d000200cc1b492ff06021c34191865105aa046443b4033800204840168fd30066186c34586410c9216740a291f9060e0d141ce80c102f20c9c0c282692792055205dc84325ba06e2019c0010d2e17b42fc8e55005a05148fc83bb060e0d141ce8059064e3d3c07780330e9202ec6bb4145805a1edc0f8825e824300b4000804d12ba112c3db892102c5004e009871d00a60252060c4f91e2225ea016c145009a000409083090182177401686270c0e005c582834512ba0e741a18c2f0d2a031c193852d0caa057c35687730cfa20fc339415f8ebe0a6c85680e323fa1f2445687d3002e1bec26c92a30ac649bc2c041218bba00b431380010c0e150c18583430a5a04843af87650d5a1dcc452838b23fa03b427980b2824300043038695005a17340ae80010dfe02ca060c1210182150c0008303005a181c015937915421a54063819d05761d7c383867e8183048400086070afe089c74280c1266104860908017068a0532090c00125fe150a016d21d000300b40268001203602ca000c04d005a19bc339866b0002005c33e8e570fa604849d280b2824317746c7909d0c4e1f2483c80930aee212a016c4d9024200b42ee815f03b3148c24b901109bd057e1b3802d009a17741a1815f0cee079445687d303b24084851836b0caa02a412381e30d26189c84e889b105a137a0f2c343068a1f246c79079213a024c3138435040207fc64c879f1e4e09341828fba83b3)) (q (ReplayFast.packedGroup 6 0x510c00040ef8ada0002076d451000103a6455800081cb50fc00040e39b62000206aceef000103160918000817f37cc00040bd8aa20002058c4ef0001024627e8000811313ec000408789ee000203fc4f5000101e6297800080df140400040678aa6000202ac5550001011e2b48000808b159c00040418a62000201dc003001a0b3a00ec3590a9a0cd429694ab022a080c8f4400d8002052c0a3801d001a00ec020933300e10106000801d0b0900ee00090c3132228740228c1900e202b45098a1b26563e6c4f6889b0202361c72b89d8801b0004020801d028e052c01d800d008e033c066944900aa26444d589c305c202fc0da8bf7067e2764222843f0122226403c8a1300ae01c4295854d204209fc45687c70fe211b409440578b0a000202ac001001a00ec0a58147003a010402380cf28924cdc000898713464ccc5b9807120aa26e2023c001008e26ac4d180551c424154038405582261e644c389a3010e26e2020c001003a003404080d90076077c16f8eef0aa601c40008147029600342d1842f01a202a46c29367132100de19a8ff0803b00040a3814b0076003426b850109ea13ec03385a3006e02040ed81df003a0bec899828d00aa0874044401d8002052c0388147042203440548d85029226544c8899d132e430c00e4037800200340a5850100ce01c42d1804109f613d40a3803b013a0dc401b89ab0792388486189a2806f4cdc39280371f86095402b4067800214040a5800d00ce01bc50d901f135501be0008565001a14040a58067013a378c09185cd0e22051c01d85a300de53ac8ea85ad266e261c4dc8b731345019e000856509ea14040a5803b001a1a0404085a303be076c2d6806f0116019a037c0011bc6186ca68406783be076c1878249051a4acc91b9273250e1e3201dc00100ce01bc27a80dd09f614040068681028e01fc0588071008206541b881a11c2202f40628da5029200ec8b68d84807700ec32940c590b60c5408740bd81ba1a04327864b02920f241b380c5203e0692058c00100de13d40338dfb00fe15943408de320b202e203fc00d0b45019e000806f09ea37ec06e84fb0a02135c006807b028e0274040807f0b4600046fd800d03de037404e85310d0210bc21280d120b2019c05e8e0904ca02c205ec0010baa066480380408163000406e81531c124754044903300a9027602e80bc80f71594000406f8002003403780cd00f60394209407b880602e203bc0010ba214c4844881700b101be000800d0a621a0406c806b07660ec408185d71bf601bc03b807b1c62118c098823d1d86526492b407b800214c441880590c4208d421b4077800237ec081800d0a6207a4217842501a24954a498041236637e2023c1af0225010e4cb83350de20272006c0010a621a0402385c5001a029402186751c22205a021c00100861612006c001008e171432a807b008601dc006868102963bbc2a9855100e205240268dd11c220d9c20083af2316032c0588e6d009603146768e95093e33da058c0010b8a1a0477785530cea07d41b38e111ba637442a886550a62182c7bc88850222015474a80c51ac2127c6a94047808e0002051cee51bf6091203dc0010d0201ec2e2809b0caa052c03b80b10efe0034298804d1f0a37446e986751c22325c31084370146029406593dd02923de497d83670a9e1e1c45987d901660314a5181271afd02ce5c5800080f701ec03b86810cb602c60008071015a154c059407b8002010c7778551285a356c13b8d5080870004021804780ee40cc95a8070808700043408077001a1714021809b02ce104427d84f5009a03741bc867100f6034421a8237047a168478281fd0b0e53441978cd9035e047c196804703a2515491b821d0c86335c6588ba31996166c841404783ae321c240804680f7032c03b86810b8a0034021809b080a02e2021c0010b8a14c428084fd0086013433a8e1127ba18849f2407780ee02c42e28681008201ec3bf80ad02cd01de0008681016217140608531028e0104759867920aa188421b8093014a03544ec898b06b201da06ac0bf066a0d5c1c3881b103a361c3e48e570b6902fe4c887e3138502c600080b10d0202fa060c14b000102fe020877f0aa602b40c440b1800214c4340814b028e01047348553017e135c27d84f5200e1e4c6f186ed0b8e1c843528321065244a430783ab01121e7405282131b5a07440588b7719b502fe6828001028e052c02090550cbe230c4ec898b024a279a059c379027502be13e8fe680f7000429885c51d6635dc33c404d800214c42e283b880830004038814b028e010446e854b066a2412020c001028e052c4c589d91c4226f402290c313cd00ae0a38000803f018c7374017a21e0002005c0cd03710006057849b0002128c00f8497009a002c2918db31136361c05980170cfa139499582bf0c4a136472b86730056137c0ad83b50241002e13180af09360d0c00f8497002e19f400084a300160c140fb86771b4e18cc44d88a1194246346c387a701c6024c02086730056137c1af854d026a04dc10180a908d61ad4a4c87ab04764bc2020c00109460d8c0bd8fb3049a0584115400b8896007c24b80010946002c80f401f803e00042518017015e126c272867d015a14b4026802b052a19ca00fc0ad09be010400f8676808302bc24d8001095a) (q (ReplayFast.packedGroup 6 0x5fc58a8c63009726c40558986801b019c34b85fb026218240138313021a03fc02581011ed60c9c19083290286236c02b8609001a1f7493a404b81fe012c01588da80971a5c2f7804b0d2617ec2c18cd9065e019c304810d01fe015c00693b90056050a01bc9cf207a2792013c113004e00dc181802705fa0b7c72a862700d2053c0568da10f6e0b844a785b113f501a618080379caa04542d4812e804f04b40048605029e009c0c58e55005644c40ab86270caa0b7c01b806900e100de8988655005603040368070804f00ac07986ad004e01c401b80090c0a1d9416f814f1caa44c4313865500d305dc5068a412946267a01bc14f0182395450e862716e1009e4958009025a01a4049809f0a3a02fc28786050182020489881571e4e009c32a82df006e02b2034c0930c0a002403580d1226201a40968e6e812305740a9405580aa0352043c52d0686152437883670ea23e24a128faf115a22cc3e48d270fb207cc09a4083801206fc94f80fa80df15346c5404b8d2e1a4c2fd9398805f35341508d34802716dc2f28e7700610026004875b00de021c048802f002600fc0928038807f0ad41508bd080732efc1288d3e805f0024037875b005a024408e804e8013021c037802f285a0024048803b029e181c073803f038e020c7b890a5041e00e44e889fb05ee26e201cc03f015a00bc03780910076039c0048087285a071c7b8860701064294107802b0f2e0d6c2fc874f0eaa038c06780bf086a147c20f8627007207143f7403f80de024401d80e7005e181c0a78087285a1d5400480e3142a03ac0e380831ee2429410787a32966313a01cc2d9012a31c2017c06f010e002401781ef10e2038c048813f037202b401d804b135626bc4dc86970d2a0cd4294802b0c4e19541cd8986805f021c3f9806f0012013a009c0870fe50026009800901f201bc048837d007200b2009c0090122004c73985ab015a000c3bf8dd103d1004e00480f900de00b2004c02b00de02449ee803f000a00240038ead1eae083c111875501c600bc21280d10192056401d8013243a0714968808f162a268a017c06f01224f7401f8045086e02b4111802f000a001c7568f57041e1d3c03d80e3010e034401d80c90c0e17b466785210d5204ec16c8b15038a26c44d489871296269a09dc1ab04720b5a083c4691d8503e6043809100de0492071c08701b900be0438e9d00de02449ee802e815f0db408f40798112038a039c0bd00fe011a017c0911eae00bc0ee8e9d023e0b446cb875e805f00bc55a8eeb005900be55a804e805b041c0168281020d00960128073019a00bc05c4073805e02240e3402f80e602c40449447005e0342039c073011202c4a16803b1dfe1a52039c0cf011200940e3404f8296094c1508ce6805f018c0ad4025804a008401d402580f60ed423c8091011201e430a86130b8a1a4c212852080430edc044807b015e1a5a006c13b007600bc006806f011203049758697062a216c205840501f21a040128c3b1a16013c010868105c620f43d98072805f1a04006806f0112030407c92eb0d2e0c5442d840b17122ec42cb802f04e5003604480f9027601fc037803b01ba1a5c9758405062a216c0068c4282771034613400d97ae353c09d87b1107600a400682e28277013c0108073005300a40534139805204e45e28281179d04e612882831a9500a6116802919f2350408dc0410b4a50b46f280bd000a0ef40588046805309445de8029049e2f2a014c13901623d5c5cc859309762e4c25c8d71095e021c05e84990bb63b0c5c08e0d00522e7c0d980310fce1f7c0a8826301d22f54755811a81d31ca40744139a88e2e1c77f844517a504961e683cb0ae604f208ec40d0072088c7f386970075041e0838d4c820b0074066813b1afa02e206bc3351b7501b64c88a15294627fa01bd337006e26aa028c9df1b02265a00ec0d7003a0344020842f007e109c0288f571ce20ef49ee85730aea01ac70b815f1c1a0f2c1d2806d097e00ec0608125025a015c0cd8313020a06e40a240518166035c00e80d1085e04740358eff00a10476059942d0213085c0844011939e267400889e4803b035c08e8f6700d23794a2380bd003a387c21280518d2200ea00ec11d288e01a46f28f6700a200ac060803b024a1a440968627003a0b2c50d899d14a60d642958fde803b0074509411d842e01465e6805104a201a46f281a681d31a640c940d78076055409d80cf003250b409c80d900c60334067802b0182015c07480bf086a383477b81ad1f023bcc08e851f0a3a1084313812d099e237406b93ab02c2051c11289dd13ca1ad44f340d7808237fc9ad80d70035058606c81391dee4eac0a3801d059611cc6508a52803b28d451b801d1329057e7068ef703b5056e05983cc829733841408cdc8273052c09c4155808210cc28e804682a70164143848a8297093c13b81911a6505260208db8828f0bc412782a11a71051614e81b0827702f406a4139827234c41408d368273094c1508d4481f74eac767400181f6000209bcdf1000104ce1e0800082630784000409f813e0002097c3a10001040e0818000825b45bc00041299c860002093c1bb00010496771800082471c5400041199006000208aceaf0001044e73480008223401c000410d9f3a0002080cf69000103fea3d800081e7) (ReplayFast.packedGroup 6 0x265a02acc190209014e0828047801a01c200bc99d001f002401381048017267c94f8645131a1a4c1778834800700ec001805b0016003c0844015a7ee014a007c00300aa0104039800300ae009c02d800b00d617bc00c85a500b2109c048815d002e003c0d78015253e16bc06a853b0d2619540528133008e0e94840920a808f0a7416f807101ae237200ac05b0016009c001806b003216941d981af237e003c42d831500ae17bc38d8059084e024458a81a900ea0142007c0030082037405e80468007016c005800303de00f400181af004a003c060800d00fe0024020807b18261a5415586972662174402e8fad1e4e191421293ab00c21482007c02b0006016c0e0807b007a0024060800f035e0c54189807f0006009402d8f27014a0284068801508d2052484f8724807b000c02d800b0059000e06081af007600f4004805b0016000c2e28ebd038d000e0d7803b007a00240348ebd0b8e172c01293dd000e3ab49fb80630106000c02d8b1506260c5410c8b9d276a2b04121811700ca0342034c1af007600f402d800b038d000e004806d031a01a4001406d835e009402d800b007a3d5c0e340698c4e00240d780690f4a10d479a913880d3169c0048f43007b102c01a40038006002400581af0d0200f4036806919d233e42d38e6d08823402036c00900b606bc0dc861500fe03740074069835e16b4004805b001601b40be8f271eb607bc0348f0280db06bc004800b00da3c140a6406da3aa082c0d7805b001607bc67387cb23e211042218cfb216a173411f867b01de1ee201ec05b0bb61c9200dc441174d003e040801b00b6002c007806d007a06840cf807d00ee000a03ec1af00f901b602d800b035e01b42e8819f00fa06bc0368f1f031a32645c281bd053d01f60f78f2d028101de0d7818d1e062af464c81bd255500f61b881b9162a08a412185a70b8e325a007c00f00ee0204005807d036e00f2007c07700b6002c00b81af010a480c840800f000a022c42d807d80fa3332045c0f7251d021603b808100b6002c0b88003021e070c2208cfa80ef016c0058017035e4dcc0368ed701da01fc43b8e6d00ee003c08381ee8103016c5d7406d835e06e47b18b1480bb016c00581af03de05040dc83b11e4e029403b401b835e0174036800b199a006c03ec44119a9006e0058ccd00b606bc9b9807d0816006c2d380fd162901f60d780fd037101b60d7805d00b6002c666844119aa3b5c7e98e6d03710146028807080c700240364035804e17bc2fd803480b7002c06680b8809b0104039403d9966110465c401b850e161c026400b80b602040d7801b007a01f400581af00c60ffc06a81031fa1018603084688103016c00d81af007a01f4005808102aa101c7e84081808201cc6fd407d8b92100405f8435083e17fc781403d8036016c01e8401080a055202cc04100b2107c3b840618626037c06d8ac1043100f6030805a8037033c02d801b001600f403f8dfb1fa1018600686950b9e304c998403d80160354081920a806b010402c8a7b0c1d006e02d84050016006c08180d480370f3c905400b835e002c79380a50016016c1ff801b2316035200dc1af1e4e192401d400b835e016c030800b006a15cc1e283c7166a00f485580bf0a3e108400d80d91ede226496e802b04ae03848f882c1023d006e0d78573078a0f1c01e8b350b9e002400d8f5b272e1a54034c21d0989006e0d790ab017e108428f80c1062a0c4c0b991f1058221f400d403d966a10d409490f5007a01a4210818102fe002400d827b0412038416080af062500d60d7805b006a018402c85ad086a01a4203807f1bf61c9201ac0410069018602085c90802169c02c8035883e35dc85580be8017016c0d7803500c2002c3cd84030e6600ea030cf270b720362005c05b035e0294030811923aa20c42eb800b048900d602d840700fe00d202dc1af00fa2c9c02d8e0d0e4901f602d8e0d266d01b6012850680b706bca1685c9017a016c2d3806c80b7016c309406d879e3834905406380c63be2034c0cf01b1019e0048f4880b7002406a4019882a0062025c21f026e021201bc50702090036015803700d20034033810d004e01b42fd85ef0c121a2c098831510b604443c982330642016c0208649272e00040398b150095016e29c805a80db019c0868037005601a400680ff004e015c03f806d018a0c3c321809f215202ec322804b823e1b9404b804b18e501b634a866b018e0034033803700d203fc3c580410c821924322815d0d7e0d44353923e806f00ac02b8069001a03fc013807d0c12020434a809d013e00dc0458df91e4639f201bc05700fa020404e809f05be182434a8655001a065c15c80c70c4e019c03f84d700d2043407f8027008a190401b806d084a42e435f8455012a0402036c2df0d2a195431381ef00da37ec214808d03b614841428455012b0d4c04a8995131e267c4608990812b02ac1c48095274e389450140ab816e285201bc0371339027e0408609001a03fc9a0869b1cf90276033813105f6061a04ac9830fde2b9c5408c11160d01f6034800d004e019c3208131013901b610d80d080d301b406e400d81820034015806900fa12da034c0670d2e17ec0988069023e01b603f805680d3003403386970bf604c4304802700ba0c4c07f8f8300ae01fc20880d1014a)))) (q (q (ReplayFast.packedGroup 5 0x3ffa003c005020a00ec058800b19d9001601d85a5020a00242838f5727ee088c9ee895301a200ac0608007000a005434985c51ece011c0648ebd03ae0484007800300123a7c17d8071139e270c4e38909137d005608280450012141c2128ea50005003e0148be28003003c0828001001e041406680b90806004a007c0cd001e110c603400f801e101c676400f8006006c00783a304a60074017400f8006006c6718015001d006e02f80090976006a00ec01d0822094c676401d80020412009c03b003e1a52001c00300263bd401d83cf0d29006e0ad80368027004c001801b005e00ec06780cd086a303c34584451aa1006e0098003009e033c06680430075004e001801b19da0074059822300250076001801b001f33b4007803a803704145a6801581660472009c28119fd000e00e8c6d0006004c12882a1177e176c0168009002a141c7ab849909722f747068e171fa22e8475580e917b5005605983ca8027000c00e8c6d04a2176c01685d30bae173c2bf8bd917422f741508685177e00545ed858f0e5200f400940158ae615fc0048483209a1b842838539026e109425a400380462f4400e800918da006c0018015178e38346f2942d0e6a2e84024849901662f7415880310fd61f1408580d3074a2e4200ac02317a20074004801b01360efc00781c7017a02cc06185a51d7a00549ee8f5727ee029c025809917362e0c1008df5139e27444e386b517b5006e2e285c900362f6200ac11b0012059c00780bd0166030c00a84d4800706bc00185770c25008e0118025056a338a012c283023633b2011c2b5007200b400e8c6d0046511c77f8c15088a0832011c02d017a02cc25c84af1d863d5c6b590b917da32a47068139199216641008022803f013406c801f0825008604481271bfd003e0108033004207e4005c00f006e0414005807b04f9002e0078037020a01ec48e800f006e041403d8479004a052401080d1018200ac054869301d6011c02981d100163fb44e48a15132e153421891048017003c00588ef1429002e50a806f0015014e007803701d6008406880a900560304082802512a6075c16f802915b201bc531402980520a0c1188c98808f08f484f4021801e00dc082802500f6011c23c8483090a00840ea81d326860a744a990b901d6014c4e48c99053a023c135826d128a30a2029c0c1001e2c7456888ef011d00860078037020a0084023c0cd077e013c067804380861a2c21a404384a611042218c0a8017005c006800b132e048c05a4017801e2674021807080170414060801700a61da44c883350016011a029c0c11322267c0298055132a005c79c8105009a) (ReplayFast.packedGroup 3 0x1c4060800b001e0044217801381a202a48518faf02ca1f4ca6f94dd145e23ac51f40118076000ca3980010026006434580a2801f00ac01d801700e2360400180270022014404389e6801700ec00183af001601e400986cb0c1200d2005c003075e0224020800100e6008407a904a800f00ec349800300761a5c2e280070016039420080cb0171002e001803b25d61eec00380cb0d2e019c05c40078d2e000c8c5843508160352002d07901e204aa001c00100060014a168006800b001401f80388007041400384bb0005001e00081c7000b001c00280010059001e0828b23000500160828005016250b400340099152)) (q (ReplayFast.packedGroup 2 0xe6c87184472145002600080c100562642002c005000d00060038001000b191401d400180060004006803a8003001c01d86490006009c038862700820304015800100e6005c0058089000a024c0094005800600ec0138335000a46343e38a5300122902005c02b007601040018073002e00040038649004e) (q (ReplayFast.packedGroup 1 0x1c00080c1000a2874001803b142a00340138071010e286a003c0010182001450e83430a5a001c3138003017a01fc84e889b1b0e002401d800d00e2) (ReplayFast.packedGroup 0 0x4060802b1322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32978 : (runProg 6 (evenMask 217) (s32978,get4 s32978 0) p32978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h39 h64 h72 h76 h78 h80 h88 h102 h103 h104 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u40 := (R (R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104) u128 128)
  have good : Claims4 f s32978 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3559,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1114,(R (R Z4992 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1847,(R (R Z7112 u24 24) u88 88),Z1847,Z1847⟩,Z2669⟩,⟨⟨(R u72 Z186 72),Z3848,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1341,Z5301,Z1341,Z1341⟩,⟨Z2175,(R (R Z7382 u64 64) u128 128),Z2175,Z2175⟩,Z2840⟩,⟨⟨Z524,(R (R Z4109 u12 12) u76 76),Z524,Z524⟩,⟨Z1446,Z5549,Z1446,Z1446⟩,⟨Z2285,(R (R Z7678 u24 24) u88 88),Z2285,Z2285⟩,Z3029⟩,⟨⟨Z933,Z4726,Z933,Z933⟩,⟨(R (R Z1627 u16 16) u24 24),Z6726,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2514 113),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1161,(R (R Z5014 u12 12) u76 76),Z1161,Z1161⟩,⟨(R u109 (R u102 Z1906 102) 109),Z7186,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u72 Z285 72),Z3876,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1359,Z5353,Z1359,Z1359⟩,⟨Z2199,(R (R Z7530 u64 64) u128 128),Z2199,Z2199⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z562 u76 76),Z4308,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1484 93),Z5607,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7720,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3049⟩,⟨⟨Z980,(R (R Z4936 u12 12) u76 76),Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6817 u64 64) u128 128),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2549 113),Z3325⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1195 u88 88),(R (R Z5045 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 (R u39 Z1983 39) 40),Z7242,(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,(R u102 Z2772 102)⟩,⟨⟨(R u72 Z332 72),(R (R Z4063 u12 12) u76 76),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1392,Z5408,Z1392,Z1392⟩,⟨Z2230,(R (R Z7596 u64 64) u128 128),Z2230,Z2230⟩,Z2973⟩,⟨⟨(R u80 Z758 80),Z4446,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1509 29),Z5689,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2385 45),(R (R Z7762 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3075 u64 64)⟩,⟨⟨Z1005,(R (R Z4954 u12 12) u76 76),Z1005,Z1005⟩,⟨(R u39 Z1770 39),Z6849,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2590 49),Z3422⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1304,Z5212,Z1304,Z1304⟩,⟨(R u109 Z2116 109),(R (R Z7320 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u39 Z2801 39)⟩,⟨⟨(R Z455 u77 77),(R (R Z4083 u12 12) u76 76),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1414,Z5469,Z1414,Z1414⟩,⟨Z2248,(R (R Z7646 u24 24) u88 88),Z2248,Z2248⟩,Z2993⟩,⟨⟨Z883,Z4583,Z883,Z883⟩,⟨(R u29 Z1566 29),Z5775,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u40 Z2446 40),(R (R Z7832 u64 64) u128 128),(R u40 Z2446 40),(R u40 Z2446 40)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z1041 u88 88),(R (R Z4974 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u40 Z1824 40),(R (R Z6971 u24 24) u88 88),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2646,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1127,(R (R Z4998 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1854,(R (R Z7127 u64 64) u128 128),Z1854,Z1854⟩,Z2673⟩,⟨⟨(R u1 Z206 1),Z3857,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1346,Z5307,Z1346,Z1346⟩,⟨Z2180,(R (R Z7501 u24 24) u88 88),Z2180,Z2180⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z531,(R (R Z4114 u12 12) u76 76),Z531,Z531⟩,⟨Z1454,Z5577,Z1454,Z1454⟩,⟨(R Z2293 u76 76),(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3033⟩,⟨⟨Z953,(R (R Z4922 u12 12) u76 76),Z953,Z953⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6753,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2519 113),(R Z3237 u61 61)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1170 u24 24),(R (R Z5018 u12 12) u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u102 Z1960 102),Z7210,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2736⟩,⟨⟨Z300,Z3880,Z300,Z300⟩,⟨Z1369,Z5363,Z1369,Z1369⟩,⟨Z2211,(R (R Z7556 u64 64) u128 128),Z2211,Z2211⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4350,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1490 93),Z5633,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),(R (R Z7729 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3054⟩,⟨⟨Z985,(R (R Z4940 u12 12) u76 76),Z985,Z985⟩,⟨(R Z1735 u38 38),(R (R Z6822 u24 24) u88 88),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u113 Z2553 113),Z3335⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨(R Z1199 u88 88),(R (R Z5049 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2003 39),Z7248,(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u102 Z2776 102)⟩,⟨⟨(R Z352 u103 103),(R (R Z4069 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1396,Z5412,Z1396,Z1396⟩,⟨Z2235,(R (R Z7622 u64 64) u128 128),Z2235,Z2235⟩,Z2979⟩,⟨⟨(R u80 Z813 80),Z4466,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1530 93),Z5701,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2395 45),(R (R Z7781 u64 64) u128 128),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3080⟩,⟨⟨Z1019,(R (R Z4960 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1811,Z6863,Z1811,Z1811⟩,(R u113 Z2604 113),Z3452⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1317,Z5235,Z1317,Z1317⟩,⟨Z2133,(R (R Z7338 u24 24) u88 88),Z2133,Z2133⟩,Z2817⟩,⟨⟨(R u14 Z476 14),(R (R Z4095 u12 12) u76 76),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1420,Z5500,Z1420,Z1420⟩,⟨Z2256,(R (R Z7655 u24 24) u88 88),Z2256,Z2256⟩,Z2997⟩,⟨⟨Z908,Z4671,Z908,Z908⟩,⟨(R u93 Z1580 93),Z5782,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z7841 u64 64) u128 128),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3158⟩,⟨⟨(R u29 Z1057 29),(R (R Z4978 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1828,(R (R Z6991 u64 64) u128 128),Z1828,Z1828⟩,Z2653,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1140,(R (R Z5002 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1864,Z7154,Z1864,Z1864⟩,Z2677⟩,⟨⟨(R Z244 u77 77),Z3861,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1350,Z5321,Z1350,Z1350⟩,⟨Z2185,(R (R Z7506 u24 24) u88 88),Z2185,Z2185⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z554,(R (R Z4118 u12 12) u76 76),Z554,Z554⟩,⟨(R Z1463 u76 76),Z5581,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2302 45),(R (R Z7696 u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3038⟩,⟨⟨Z960,(R (R Z4926 u12 12) u76 76),Z960,Z960⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z6763 u64 64) u128 128),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u49 Z2525 49),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1174,(R (R Z5037 u12 12) u76 76),Z1174,Z1174⟩,⟨(R (R u102 Z1971 102) u104 104),Z7225,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,Z2747⟩,⟨⟨Z317,Z3884,Z317,Z317⟩,⟨Z1380,Z5378,Z1380,Z1380⟩,⟨Z2218,(R (R Z7567 u24 24) u88 88),Z2218,Z2218⟩,Z2949⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4362,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),Z5646,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7734,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3061⟩,⟨⟨Z991,(R (R Z4946 u12 12) u76 76),Z991,Z991⟩,⟨(R u102 Z1750 102),Z6829,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u113 Z2557 113),Z3353⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3733,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1267 29),(R (R Z5053 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u40 Z2047 40),Z7275,(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u102 Z2780 102)⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4074 u12 12) u76 76),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1406,Z5437,Z1406,Z1406⟩,⟨Z2239,(R (R Z7637 u24 24) u88 88),Z2239,Z2239⟩,Z2985⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4506,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1552 u78 78),Z5713,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2409 109),(R (R Z7793 u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3087⟩,⟨⟨Z1030,(R (R Z4964 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1815,(R (R Z6873 u64 64) u128 128),Z1815,Z1815⟩,(R u113 Z2614 113),Z3460⟩⟩,⟨⟨⟨Z139,Z3774,Z139,Z139⟩,⟨Z1327,Z5252,Z1327,Z1327⟩,⟨Z2151,Z7346,Z2151,Z2151⟩,Z2828⟩,⟨⟨Z495,(R (R Z4101 u12 12) u76 76),Z495,Z495⟩,⟨Z1428,Z5516,Z1428,Z1428⟩,⟨Z2270,(R (R Z7669 u24 24) u88 88),Z2270,Z2270⟩,Z3005⟩,⟨⟨Z924,Z4688,Z924,Z924⟩,⟨(R u93 Z1590 93),Z5854,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),(R (R Z7848 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u93 Z1077 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1832,(R (R Z7056 u24 24) u88 88),Z1832,Z1832⟩,Z2661,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1145 u88 88),(R (R Z5008 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1868,Z7174,Z1868,Z1868⟩,(R u49 Z2682 49)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3868,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1355,Z5345,Z1355,Z1355⟩,⟨Z2189,(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),Z2189,Z2189⟩,(R u49 Z2895 49)⟩,⟨⟨Z558,Z4247,Z558,Z558⟩,⟨(R u29 Z1473 29),Z5597,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z7712,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3044⟩,⟨⟨Z969,(R (R Z4932 u12 12) u76 76),Z969,Z969⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6801,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2529 49),Z3318⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1191,(R (R Z5041 u12 12) u76 76),Z1191,Z1191⟩,⟨(R u102 Z1975 102),(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z2764⟩,⟨⟨(R Z321 u8 8),(R (R Z4054 u12 12) u76 76),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1384,Z5400,Z1384,Z1384⟩,⟨Z2223,(R (R Z7574 u24 24) u88 88),Z2223,Z2223⟩,Z2962⟩,⟨⟨(R Z750 u13 13),Z4415,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1505 29),Z5667,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z7751,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3068⟩,⟨⟨Z998,(R (R Z4950 u12 12) u76 76),Z998,Z998⟩,⟨(R u102 Z1757 102),Z6841,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u49 Z2578 49),Z3382⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3741,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1287 93),Z5193,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2089 45),Z7307,(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z2794⟩,⟨⟨(R u65 Z440 65),(R (R Z4079 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,Z5458,Z1410,Z1410⟩,⟨Z2243,(R (R Z7641 u24 24) u88 88),Z2243,Z2243⟩,Z2989⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4527,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),Z5745,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),(R (R Z7822 u64 64) u128 128),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3094⟩,⟨⟨(R Z1037 u88 88),(R (R Z4968 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1820,(R (R Z6880 u64 64) u128 128),Z1820,Z1820⟩,Z2626,Z3465⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3829,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1333,Z5271,Z1333,Z1333⟩,⟨Z2164,(R (R Z7361 u64 64) u128 128),Z2164,Z2164⟩,(R Z2836 u103 103)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4105 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1440,Z5531,Z1440,Z1440⟩,⟨Z2276,(R (R Z7673 u24 24) u88 88),Z2276,Z2276⟩,Z3018⟩,⟨⟨Z929,Z4716,Z929,Z929⟩,⟨(R u93 Z1594 93),Z5867,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2509 113),(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z1091,(R (R Z4988 u12 12) u76 76),Z1091,Z1091⟩,⟨(R u40 Z1836 40),(R (R Z7095 u24 24) u88 88),(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2665,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1116 u24 24),(R (R Z4995 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1848,(R (R Z7113 u24 24) u88 88),Z1848,Z1848⟩,Z2670⟩,⟨⟨(R Z191 u76 76),Z3850,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1342,Z5302,Z1342,Z1342⟩,⟨Z2176,(R (R Z7489 u24 24) u88 88),Z2176,Z2176⟩,(R u40 Z2843 40)⟩,⟨⟨Z525,(R (R Z4110 u12 12) u76 76),Z525,Z525⟩,⟨Z1448,Z5567,Z1448,Z1448⟩,⟨(R Z2290 u76 76),(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3030⟩,⟨⟨Z934,Z4731,Z934,Z934⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6730 u64 64) u128 128),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2515 113),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1164,(R (R Z5015 u12 12) u76 76),Z1164,Z1164⟩,⟨(R u109 Z1917 109),(R (R Z7187 u64 64) u128 128),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z3877,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨Z1360,Z5358,Z1360,Z1360⟩,⟨Z2205,Z7533,Z2205,Z2205⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z563 u76 76),Z4318,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1485 93),Z5611,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z7721,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3050⟩,⟨⟨Z981,(R (R Z4937 u12 12) u76 76),Z981,Z981⟩,⟨Z1712,(R (R Z6818 u24 24) u88 88),Z1712,Z1712⟩,(R u113 Z2550 113),Z3327⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1196 u88 88),(R (R Z5046 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 (R u39 Z1984 39) 40),Z7243,(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,Z2773⟩,⟨⟨(R u72 Z334 72),(R (R Z4065 u12 12) u76 76),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1393,Z5409,Z1393,Z1393⟩,⟨Z2231,(R (R Z7604 u64 64) u128 128),Z2231,Z2231⟩,Z2975⟩,⟨⟨(R Z776 u77 77),Z4454,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5693,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2386 45),(R (R Z7767 u64 64) u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3076⟩,⟨⟨Z1009,(R (R Z4955 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1789,Z6850,Z1789,Z1789⟩,(R u49 Z2591 49),Z3424⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1307,Z5216,Z1307,Z1307⟩,⟨(R u109 Z2121 109),(R (R Z7332 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u39 Z2804 39)⟩,⟨⟨Z459,(R (R Z4084 u12 12) u76 76),Z459,Z459⟩,⟨Z1415,Z5471,Z1415,Z1415⟩,⟨Z2250,(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),Z2250,Z2250⟩,Z2994⟩,⟨⟨Z894,Z4662,Z894,Z894⟩,⟨(R u29 Z1567 29),Z5777,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7836 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3102⟩,⟨⟨Z1042,(R (R Z4975 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u40 Z1825 40),(R (R Z6973 u24 24) u88 88),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2648,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1128,(R (R Z4999 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1858,Z7133,Z1858,Z1858⟩,Z2674⟩,⟨⟨(R u65 Z221 65),Z3858,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1347,Z5309,Z1347,Z1347⟩,⟨Z2182,(R (R Z7502 u24 24) u88 88),Z2182,Z2182⟩,Z2867⟩,⟨⟨(R Z536 u12 12),(R (R Z4115 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1457,Z5578,Z1457,Z1457⟩,⟨(R Z2294 u76 76),Z7688,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3034⟩,⟨⟨Z954,(R (R Z4923 u12 12) u76 76),Z954,Z954⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6754,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2521 113),Z3255⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1171 u24 24),(R (R Z5019 u12 12) u76 76),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u102 Z1967 102),Z7212,(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z2738⟩,⟨⟨Z314,Z3881,Z314,Z314⟩,⟨Z1370,Z5368,Z1370,Z1370⟩,⟨Z2212,(R (R Z7560 u64 64) u128 128),Z2212,Z2212⟩,(R Z2942 u125 125)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4354,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1493 93),Z5642,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7730,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3055⟩,⟨⟨Z986,(R (R Z4941 u12 12) u76 76),Z986,Z986⟩,⟨Z1736,(R (R Z6823 u24 24) u88 88),Z1736,Z1736⟩,(R u113 Z2554 113),Z3337⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1200,(R (R Z5050 u12 12) u76 76),Z1200,Z1200⟩,⟨(R u40 (R u39 Z2035 39) 40),Z7254,(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,(R u102 Z2777 102)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4070 u12 12) u76 76),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1400,Z5414,Z1400,Z1400⟩,⟨Z2236,(R (R Z7633 u24 24) u88 88),Z2236,Z2236⟩,Z2982⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4490,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1531 93),Z5704,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7782,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3081⟩,⟨⟨Z1023,(R (R Z4961 u12 12) u76 76),Z1023,Z1023⟩,⟨(R Z1812 u103 103),Z6864,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2605 113),Z3454⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3769,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1321,Z5241,Z1321,Z1321⟩,⟨Z2136,(R (R Z7341 u24 24) u88 88),Z2136,Z2136⟩,Z2818⟩,⟨⟨(R u14 Z477 14),(R (R Z4096 u12 12) u76 76),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1422,Z5501,Z1422,Z1422⟩,⟨Z2259,(R (R Z7658 u24 24) u88 88),Z2259,Z2259⟩,Z2998⟩,⟨⟨Z920,Z4682,Z920,Z920⟩,⟨(R u93 Z1581 93),Z5844,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),(R (R Z7842 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z1065,(R (R Z4979 u12 12) u76 76),Z1065,Z1065⟩,⟨(R u40 Z1829 40),(R (R Z7021 u64 64) u128 128),(R u40 Z1829 40),(R u40 Z1829 40)⟩,Z2654,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1142 u88 88),(R (R Z5005 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1865 u104 104),(R (R Z7157 u64 64) u128 128),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2678⟩,⟨⟨Z247,Z3863,Z247,Z247⟩,⟨Z1351,Z5322,Z1351,Z1351⟩,⟨Z2186,(R (R Z7507 u24 24) u88 88),Z2186,Z2186⟩,(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,⟨⟨Z555,(R (R Z4119 u12 12) u76 76),Z555,Z555⟩,⟨(R Z1464 u76 76),Z5586,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z7698,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3041⟩,⟨⟨Z962,(R (R Z4927 u12 12) u76 76),Z962,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6774,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2526 49),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1186,(R (R Z5038 u12 12) u76 76),Z1186,Z1186⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z7227 u24 24) u88 88),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,Z2749⟩,⟨⟨(R u39 Z318 39),Z3885,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1381,Z5380,Z1381,Z1381⟩,⟨Z2219,(R (R Z7569 u24 24) u88 88),Z2219,Z2219⟩,Z2953⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4366,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),Z5652,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),Z7735,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3062⟩,⟨⟨Z992,(R (R Z4947 u12 12) u76 76),Z992,Z992⟩,⟨(R u102 Z1751 102),Z6830,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u113 Z2558 113),Z3359⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1278,(R (R Z5054 u12 12) u76 76),Z1278,Z1278⟩,⟨(R u40 (R (R Z2056 u8 8) u38 38) 40),(R (R Z7277 u64 64) u128 128),(R u40 (R (R Z2056 u8 8) u38 38) 40),(R u40 (R (R Z2056 u8 8) u38 38) 40)⟩,Z2782⟩,⟨⟨(R u1 Z408 1),(R (R Z4075 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,Z5438,Z1407,Z1407⟩,⟨Z2240,(R (R Z7638 u24 24) u88 88),Z2240,Z2240⟩,Z2986⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4510,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,Z5715,Z1553,Z1553⟩,⟨(R u109 Z2411 109),(R (R Z7796 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3088⟩,⟨⟨Z1031,(R (R Z4965 u12 12) u76 76),Z1031,Z1031⟩,⟨(R Z1817 u103 103),Z6874,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2615 113),Z3462⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3793,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1328,Z5253,Z1328,Z1328⟩,⟨Z2152,Z7350,Z2152,Z2152⟩,Z2831⟩,⟨⟨Z505,(R (R Z4102 u12 12) u76 76),Z505,Z505⟩,⟨Z1431,Z5522,Z1431,Z1431⟩,⟨Z2271,(R (R Z7670 u24 24) u88 88),Z2271,Z2271⟩,Z3006⟩,⟨⟨Z926,Z4690,Z926,Z926⟩,⟨(R u93 Z1591 93),Z5856,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),(R (R Z7850 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u93 Z1082 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1833,Z7059,Z1833,Z1833⟩,Z2662,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3614,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1147 u88 88),(R (R Z5009 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1869 u104 104),Z7175,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u72 Z276 72),Z3873,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1356,Z5347,Z1356,Z1356⟩,⟨Z2192,(R (R Z7521 u64 64) u128 128),Z2192,Z2192⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z559 u76 76),Z4250,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1474 29),Z5598,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),Z7715,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3046⟩,⟨⟨Z970,(R (R Z4933 u12 12) u76 76),Z970,Z970⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6805 u64 64) u128 128),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2530 49),Z3319⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1192,(R (R Z5042 u12 12) u76 76),Z1192,Z1192⟩,⟨(R (R u102 Z1976 102) u104 104),Z7238,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,(R u102 Z2768 102)⟩,⟨⟨(R u72 Z328 72),(R (R Z4055 u12 12) u76 76),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1385,Z5401,Z1385,Z1385⟩,⟨Z2224,(R (R Z7576 u24 24) u88 88),Z2224,Z2224⟩,Z2964⟩,⟨⟨(R u80 Z755 80),Z4422,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5668,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2382,(R (R Z7753 u64 64) u128 128),Z2382,Z2382⟩,Z3072⟩,⟨⟨Z999,(R (R Z4951 u12 12) u76 76),Z999,Z999⟩,⟨Z1758,Z6842,Z1758,Z1758⟩,(R u49 Z2579 49),Z3384⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),Z5195,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2107,(R (R Z7308 u24 24) u88 88),Z2107,Z2107⟩,(R u39 Z2795 39)⟩,⟨⟨(R u65 Z441 65),(R (R Z4080 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,Z5459,Z1411,Z1411⟩,⟨Z2244,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),Z2244,Z2244⟩,Z2990⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4547,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),Z5746,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2424 109),(R (R Z7829 u64 64) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3098⟩,⟨⟨(R Z1038 u88 88),(R (R Z4969 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1821,(R (R Z6882 u64 64) u128 128),Z1821,Z1821⟩,Z2628,Z3467⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3830,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1335,Z5274,Z1335,Z1335⟩,⟨Z2166,Z7363,Z2166,Z2166⟩,(R Z2837 u103 103)⟩,⟨⟨(R Z509 u76 76),(R (R Z4106 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1441,Z5537,Z1441,Z1441⟩,⟨Z2279,(R (R Z7674 u24 24) u88 88),Z2279,Z2279⟩,Z3023⟩,⟨⟨Z930,Z4722,Z930,Z930⟩,⟨(R u93 Z1595 93),Z5868,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2510 113),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z1095,(R (R Z4989 u12 12) u76 76),Z1095,Z1095⟩,⟨(R u40 Z1837 40),(R (R Z7106 u64 64) u128 128),(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2666,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1117 u24 24),(R (R Z4996 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1852,(R (R Z7116 u24 24) u88 88),Z1852,Z1852⟩,Z2671⟩,⟨⟨(R u1 Z195 1),Z3854,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1344,Z5303,Z1344,Z1344⟩,⟨Z2177,Z7496,Z2177,Z2177⟩,(R u40 Z2846 40)⟩,⟨⟨Z529,(R (R Z4111 u12 12) u76 76),Z529,Z529⟩,⟨Z1450,Z5568,Z1450,Z1450⟩,⟨(R Z2291 u76 76),(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3031⟩,⟨⟨Z936,Z4732,Z936,Z936⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6736 u24 24) u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2516 113),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,(R (R Z5016 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u102 Z1956 102),Z7202,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R Z2731 u125 125)⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z3878,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1362,Z5359,Z1362,Z1362⟩,⟨Z2209,(R (R Z7551 u64 64) u128 128),Z2209,Z2209⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4322,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1486 93),Z5615,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),(R (R Z7722 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3051⟩,⟨⟨Z983,(R (R Z4938 u12 12) u76 76),Z983,Z983⟩,⟨Z1727,(R (R Z6819 u24 24) u88 88),Z1727,Z1727⟩,(R u113 Z2551 113),Z3331⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1197 u88 88),(R (R Z5047 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 (R u39 Z1987 39) 40),Z7246,(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,(R u102 Z2774 102)⟩,⟨⟨Z340,(R (R Z4066 u12 12) u76 76),Z340,Z340⟩,⟨Z1394,Z5410,Z1394,Z1394⟩,⟨Z2232,(R (R Z7617 u64 64) u128 128),Z2232,Z2232⟩,Z2976⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4458,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1527 93),Z5697,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7776,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,(R Z3077 u64 64)⟩,⟨⟨Z1017,(R (R Z4956 u12 12) u76 76),Z1017,Z1017⟩,⟨Z1799,Z6851,Z1799,Z1799⟩,(R u113 Z2602 113),Z3427⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1310,Z5225,Z1310,Z1310⟩,⟨(R u109 Z2122 109),(R (R Z7334 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u39 Z2807 39)⟩,⟨⟨(R u14 Z465 14),(R (R Z4093 u12 12) u76 76),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1417,Z5489,Z1417,Z1417⟩,⟨Z2253,(R (R Z7653 u24 24) u88 88),Z2253,Z2253⟩,Z2995⟩,⟨⟨Z906,Z4666,Z906,Z906⟩,⟨(R u29 Z1568 29),Z5779,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2468 80),(R (R Z7839 u64 64) u128 128),(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u29 Z1044 29),(R (R Z4976 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,(R (R Z6979 u24 24) u88 88),Z1826,Z1826⟩,Z2650,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1131,(R (R Z5000 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1859,Z7138,Z1859,Z1859⟩,Z2675⟩,⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1348,Z5317,Z1348,Z1348⟩,⟨Z2183,(R (R Z7503 u24 24) u88 88),Z2183,Z2183⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨Z550,(R (R Z4116 u12 12) u76 76),Z550,Z550⟩,⟨(R Z1460 u76 76),Z5579,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2297 45),Z7690,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3035⟩,⟨⟨Z955,(R (R Z4924 u12 12) u76 76),Z955,Z955⟩,⟨(R u80 Z1638 80),Z6755,(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2522,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1172 u24 24),(R (R Z5020 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u102 Z1968 102),Z7216,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z2743⟩,⟨⟨(R u39 Z315 39),Z3882,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1374,Z5376,Z1374,Z1374⟩,⟨Z2214,(R (R Z7563 u64 64) u128 128),Z2214,Z2214⟩,Z2946⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4356,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5644,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7731 u64 64) u128 128),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3056⟩,⟨⟨Z988,(R (R Z4942 u12 12) u76 76),Z988,Z988⟩,⟨(R Z1737 u38 38),(R (R Z6824 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u113 Z2555 113),Z3339⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3724,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,(R (R Z5051 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u40 (R u39 Z2036 39) 40),Z7258,(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,Z2778⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4071 u12 12) u76 76),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1402,Z5415,Z1402,Z1402⟩,⟨Z2237,(R (R Z7634 u24 24) u88 88),Z2237,Z2237⟩,Z2983⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4498,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1533 93),Z5710,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7786 u64 64) u128 128),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3082⟩,⟨⟨Z1024,(R (R Z4962 u12 12) u76 76),Z1024,Z1024⟩,⟨(R Z1813 u103 103),(R (R Z6868 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2612 113),Z3456⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3771,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1322,Z5242,Z1322,Z1322⟩,⟨Z2140,(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),Z2140,Z2140⟩,Z2820⟩,⟨⟨(R u14 Z478 14),(R (R Z4098 u12 12) u76 76),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1424,Z5502,Z1424,Z1424⟩,⟨(R Z2266 u12 12),(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z2999⟩,⟨⟨Z921,Z4686,Z921,Z921⟩,⟨(R u93 Z1582 93),Z5845,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2494 49),(R (R Z7845 u64 64) u128 128),(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u93 Z1070 93),(R (R Z4980 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1830 40),(R (R Z7026 u64 64) u128 128),(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2659,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3595,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1143 u88 88),(R (R Z5006 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1866 u104 104),(R (R Z7162 u64 64) u128 128),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2679⟩,⟨⟨(R u14 Z255 14),Z3864,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1353,Z5335,Z1353,Z1353⟩,⟨Z2187,(R (R Z7508 u24 24) u88 88),Z2187,Z2187⟩,(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,⟨⟨Z556,Z4199,Z556,Z556⟩,⟨(R Z1465 u76 76),Z5588,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2313 109),Z7703,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3042⟩,⟨⟨Z967,(R (R Z4930 u12 12) u76 76),Z967,Z967⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6778 u64 64) u128 128),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2527 49),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1187,(R (R Z5039 u12 12) u76 76),Z1187,Z1187⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z7234 u24 24) u88 88),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,Z2762⟩,⟨⟨(R u39 Z319 39),Z3886,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1382,Z5381,Z1382,Z1382⟩,⟨Z2220,(R (R Z7571 u24 24) u88 88),Z2220,Z2220⟩,Z2958⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4374,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5653,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7740 u64 64) u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3066⟩,⟨⟨Z993,(R (R Z4948 u12 12) u76 76),Z993,Z993⟩,⟨(R u102 Z1755 102),(R (R Z6838 u64 64) u128 128),(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2574,Z3372⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3737,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1281 93),(R (R Z5055 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,Z7284,Z2083,Z2083⟩,Z2787⟩,⟨⟨(R u1 Z414 1),(R (R Z4077 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,Z5442,Z1408,Z1408⟩,⟨Z2241,(R (R Z7639 u24 24) u88 88),Z2241,Z2241⟩,Z2987⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4513,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1554 29),Z5716,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),Z7820,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3092⟩,⟨⟨Z1035,(R (R Z4966 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1818,Z6875,Z1818,Z1818⟩,(R u113 Z2616 113),Z3463⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3794,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1329,Z5254,Z1329,Z1329⟩,⟨Z2157,Z7351,Z2157,Z2157⟩,(R Z2834 u103 103)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4103 u12 12) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1437 u12 12),Z5526,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2273,(R (R Z7671 u24 24) u88 88),Z2273,Z2273⟩,Z3008⟩,⟨⟨Z927,Z4703,Z927,Z927⟩,⟨(R u93 Z1592 93),Z5865,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),(R (R Z7852 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u93 Z1083 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,(R (R Z7067 u64 64) u128 128),Z1834,Z1834⟩,Z2663,Z3528⟩⟩⟩,⟨⟨⟨⟨Z35,Z3615,Z35,Z35⟩,⟨Z1148,(R (R Z5010 u12 12) u76 76),Z1148,Z1148⟩,⟨(R Z1870 u104 104),Z7177,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z3874,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1357,Z5349,Z1357,Z1357⟩,⟨Z2197,Z7522,Z2197,Z2197⟩,(R u49 Z2907 49)⟩,⟨⟨(R Z560 u76 76),Z4254,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1477 29),Z5602,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),Z7716,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3047⟩,⟨⟨Z971,(R (R Z4934 u12 12) u76 76),Z971,Z971⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6806 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2531 49),Z3320⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3696,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,(R (R Z5043 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u40 (R u39 Z1980 39) 40),Z7239,(R u40 (R u39 Z1980 39) 40),(R u40 (R u39 Z1980 39) 40)⟩,(R u102 Z2770 102)⟩,⟨⟨(R u72 Z329 72),(R (R Z4058 u12 12) u76 76),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1388,Z5404,Z1388,Z1388⟩,⟨Z2225,(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),Z2225,Z2225⟩,Z2965⟩,⟨⟨(R u80 Z756 80),Z4426,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1507 29),Z5671,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),Z7756,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3073 u64 64)⟩,⟨⟨Z1003,(R (R Z4952 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1762,Z6843,Z1762,Z1762⟩,(R u49 Z2586 49),Z3385⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),Z5204,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2110 109),Z7317,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2796⟩,⟨⟨(R u65 Z446 65),(R (R Z4081 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,Z5462,Z1412,Z1412⟩,⟨Z2245,(R (R Z7643 u24 24) u88 88),Z2245,Z2245⟩,Z2991⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4565,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),Z5770,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2433 u103 103),Z7830,(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R Z3099 u128 128)⟩,⟨⟨Z1039,(R (R Z4972 u12 12) u76 76),Z1039,Z1039⟩,⟨Z1822,(R (R Z6883 u64 64) u128 128),Z1822,Z1822⟩,Z2639,Z3488⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3835,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1336,Z5275,Z1336,Z1336⟩,⟨Z2171,Z7364,Z2171,Z2171⟩,(R Z2838 u103 103)⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4107 u12 12) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1443,Z5545,Z1443,Z1443⟩,⟨Z2280,(R (R Z7676 u24 24) u88 88),Z2280,Z2280⟩,Z3026⟩,⟨⟨Z931,Z4723,Z931,Z931⟩,⟨Z1604,Z5869,Z1604,Z1604⟩,(R u113 Z2511 113),(R Z3209 u125 125)⟩,⟨⟨Z1101,(R (R Z4990 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1838,(R (R Z7107 u24 24) u88 88),Z1838,Z1838⟩,Z2667,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1119 u24 24),(R (R Z4997 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1853,(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),Z1853,Z1853⟩,Z2672⟩,⟨⟨(R u1 Z200 1),Z3855,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1345,Z5304,Z1345,Z1345⟩,⟨Z2178,(R (R Z7500 u64 64) u128 128),Z2178,Z2178⟩,(R u40 Z2852 40)⟩,⟨⟨Z530,(R (R Z4112 u12 12) u76 76),Z530,Z530⟩,⟨Z1452,Z5575,Z1452,Z1452⟩,⟨(R Z2292 u76 76),(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3032⟩,⟨⟨Z941,(R (R Z4921 u12 12) u76 76),Z941,Z941⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6743,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2517 113),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1169 u24 24),(R (R Z5017 u12 12) u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u102 Z1957 102),(R (R Z7203 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2734⟩,⟨⟨(R u102 Z292 102),Z3879,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1368,Z5361,Z1368,Z1368⟩,⟨Z2210,Z7552,Z2210,Z2210⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4330,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1489 93),Z5616,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7726 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3052⟩,⟨⟨Z984,(R (R Z4939 u12 12) u76 76),Z984,Z984⟩,⟨(R Z1734 u38 38),(R (R Z6820 u24 24) u88 88),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u113 Z2552 113),Z3333⟩⟩,⟨⟨⟨Z87,Z3718,Z87,Z87⟩,⟨(R Z1198 u88 88),(R (R Z5048 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z1993 39),(R (R Z7247 u64 64) u128 128),(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z2775⟩,⟨⟨Z343,(R (R Z4067 u12 12) u76 76),Z343,Z343⟩,⟨Z1395,Z5411,Z1395,Z1395⟩,⟨Z2233,Z7618,Z2233,Z2233⟩,Z2978⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4462,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1528 93),Z5699,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2394 45),Z7778,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3078 u64 64)⟩,⟨⟨Z1018,(R (R Z4959 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1801,(R (R Z6855 u64 64) u128 128),Z1801,Z1801⟩,(R u113 Z2603 113),Z3451⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1315,Z5230,Z1315,Z1315⟩,⟨(R u109 Z2128 109),(R (R Z7336 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2815⟩,⟨⟨(R u14 Z466 14),(R (R Z4094 u12 12) u76 76),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1418,Z5497,Z1418,Z1418⟩,⟨Z2254,(R (R Z7654 u24 24) u88 88),Z2254,Z2254⟩,Z2996⟩,⟨⟨Z907,Z4667,Z907,Z907⟩,⟨(R u29 Z1569 29),Z5781,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2474 80),Z7840,(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u29 Z1056 29),(R (R Z4977 u12 12) u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1827,(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),Z1827,Z1827⟩,Z2652,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1139,(R (R Z5001 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1860,(R (R Z7144 u64 64) u128 128),Z1860,Z1860⟩,Z2676⟩,⟨⟨(R u65 Z232 65),Z3860,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1349,Z5320,Z1349,Z1349⟩,⟨Z2184,(R (R Z7505 u24 24) u88 88),Z2184,Z2184⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨Z551,(R (R Z4117 u12 12) u76 76),Z551,Z551⟩,⟨(R Z1462 u76 76),Z5580,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2298 45),Z7691,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3037⟩,⟨⟨Z959,(R (R Z4925 u12 12) u76 76),Z959,Z959⟩,⟨(R u80 Z1644 80),Z6761,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u49 Z2524 49),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1173 u24 24),(R (R Z5036 u12 12) u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u102 Z1969 102),Z7224,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2745⟩,⟨⟨(R u39 Z316 39),Z3883,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1376,Z5377,Z1376,Z1376⟩,⟨Z2217,(R (R Z7565 u64 64) u128 128),Z2217,Z2217⟩,Z2947⟩,⟨⟨Z724,Z4358,Z724,Z724⟩,⟨Z1500,Z5645,Z1500,Z1500⟩,⟨(R u109 Z2356 109),(R (R Z7732 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3060⟩,⟨⟨Z989,(R (R Z4945 u12 12) u76 76),Z989,Z989⟩,⟨(R u102 Z1749 102),(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u113 Z2556 113),Z3352⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3725,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1255 29),(R (R Z5052 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 (R u39 Z2038 39) 40),Z7262,(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,(R u102 Z2779 102)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4073 u12 12) u76 76),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1403,Z5426,Z1403,Z1403⟩,⟨Z2238,(R (R Z7636 u24 24) u88 88),Z2238,Z2238⟩,Z2984⟩,⟨⟨Z830,Z4502,Z830,Z830⟩,⟨(R u93 Z1535 93),Z5712,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2398 45),(R (R Z7790 u64 64) u128 128),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3086⟩,⟨⟨Z1025,(R (R Z4963 u12 12) u76 76),Z1025,Z1025⟩,⟨(R Z1814 u103 103),Z6869,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2613 113),Z3458⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1323,Z5248,Z1323,Z1323⟩,⟨Z2150,Z7344,Z2150,Z2150⟩,Z2822⟩,⟨⟨(R Z483 u12 12),(R (R Z4099 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1426,Z5504,Z1426,Z1426⟩,⟨Z2269,(R (R Z7667 u24 24) u88 88),Z2269,Z2269⟩,Z3003⟩,⟨⟨Z923,Z4687,Z923,Z923⟩,⟨(R u93 Z1583 93),Z5846,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2496 49),(R (R Z7847 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u93 Z1076 93),(R (R Z4981 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1831 40),Z7042,(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2660,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1144 u88 88),(R (R Z5007 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1867 u104 104),(R (R Z7169 u64 64) u128 128),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2680⟩,⟨⟨(R u14 Z264 14),Z3866,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1354,Z5342,Z1354,Z1354⟩,⟨Z2188,(R (R Z7509 u24 24) u88 88),Z2188,Z2188⟩,(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,⟨⟨Z557,Z4206,Z557,Z557⟩,⟨(R u29 Z1468 29),Z5593,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),(R (R Z7704 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3043⟩,⟨⟨Z968,(R (R Z4931 u12 12) u76 76),Z968,Z968⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6794 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2528 49),Z3317⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3684,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1190,(R (R Z5040 u12 12) u76 76),Z1190,Z1190⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z7235 u24 24) u88 88),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R u102 Z2763 102)⟩,⟨⟨(R u39 Z320 39),(R (R Z3899 u12 12) u76 76),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1383,Z5399,Z1383,Z1383⟩,⟨Z2222,(R (R Z7572 u24 24) u88 88),Z2222,Z2222⟩,Z2959⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4381,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1504 29),Z5658,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),Z7748,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3067⟩,⟨⟨Z997,(R (R Z4949 u12 12) u76 76),Z997,Z997⟩,⟨(R u102 Z1756 102),Z6839,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u49 Z2577 49),Z3375⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3739,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),(R (R Z7291 u64 64) u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2792⟩,⟨⟨(R u65 Z434 65),(R (R Z4078 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,Z5449,Z1409,Z1409⟩,⟨Z2242,(R (R Z7640 u24 24) u88 88),Z2242,Z2242⟩,Z2988⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4515,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1555 29),Z5744,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),Z7821,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3093⟩,⟨⟨(R Z1036 u88 88),(R (R Z4967 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u40 Z1819 40),(R (R Z6877 u64 64) u128 128),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u113 Z2617 113),Z3464⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3823,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1330,Z5256,Z1330,Z1330⟩,⟨Z2159,(R (R Z7352 u64 64) u128 128),Z2159,Z2159⟩,Z2835⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4104 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1439 u12 12),Z5527,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2274,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),Z2274,Z2274⟩,Z3009⟩,⟨⟨Z928,Z4715,Z928,Z928⟩,⟨(R u93 Z1593 93),Z5866,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2508 113),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u93 Z1088 93),(R (R Z4987 u12 12) u76 76),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u40 Z1835 40),(R (R Z7083 u24 24) u88 88),(R u40 Z1835 40),(R u40 Z1835 40)⟩,Z2664,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3616,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1160,(R (R Z5011 u12 12) u76 76),Z1160,Z1160⟩,⟨(R u109 (R u102 Z1905 102) 109),Z7185,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u102 Z283 102),Z3875,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1358,Z5350,Z1358,Z1358⟩,⟨Z2198,Z7525,Z2198,Z2198⟩,(R Z2916 u61 61)⟩,⟨⟨(R Z561 u76 76),Z4266,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5603,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2322 109),(R (R Z7717 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3048⟩,⟨⟨Z979,(R (R Z4935 u12 12) u76 76),Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6813,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2532 49),Z3323⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3706,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1194,(R (R Z5044 u12 12) u76 76),Z1194,Z1194⟩,⟨(R u40 (R u39 Z1981 39) 40),Z7241,(R u40 (R u39 Z1981 39) 40),(R u40 (R u39 Z1981 39) 40)⟩,Z2771⟩,⟨⟨(R u72 Z331 72),(R (R Z4062 u12 12) u76 76),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1390,Z5406,Z1390,Z1390⟩,⟨Z2229,(R (R Z7587 u64 64) u128 128),Z2229,Z2229⟩,Z2970⟩,⟨⟨(R u80 Z757 80),Z4442,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5688,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7758 u64 64) u128 128),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,(R Z3074 u64 64)⟩,⟨⟨Z1004,(R (R Z4953 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1765,(R (R Z6847 u64 64) u128 128),Z1765,Z1765⟩,(R u49 Z2589 49),Z3417⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1299 93),Z5206,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2115 109),Z7318,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u39 Z2797 39)⟩,⟨⟨(R u65 Z447 65),(R (R Z4082 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z5468,Z1413,Z1413⟩,⟨Z2247,(R (R Z7645 u24 24) u88 88),Z2247,Z2247⟩,Z2992⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4567,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),Z5774,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,(R (R Z7831 u64 64) u128 128),Z2435,Z2435⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z1040 u88 88),(R (R Z4973 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u40 Z1823 40),(R (R Z6947 u24 24) u88 88),(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2645,Z3489⟩⟩,⟨⟨⟨Z183,Z3843,Z183,Z183⟩,⟨Z1337,Z5298,Z1337,Z1337⟩,⟨Z2173,(R (R Z7369 u64 64) u128 128),Z2173,Z2173⟩,(R Z2839 u103 103)⟩,⟨⟨Z512,(R (R Z4108 u12 12) u76 76),Z512,Z512⟩,⟨Z1444,Z5546,Z1444,Z1444⟩,⟨Z2282,(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),Z2282,Z2282⟩,Z3028⟩,⟨⟨Z932,Z4724,Z932,Z932⟩,⟨Z1606,(R (R Z6719 u24 24) u88 88),Z1606,Z1606⟩,(R u113 Z2512 113),Z3211⟩,⟨⟨Z1105,(R (R Z4991 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1846,(R (R Z7111 u24 24) u88 88),Z1846,Z1846⟩,Z2668,Z3542⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32978 ok32978)
