import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s23828 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087653934) (lf 57349) (lf 57349)) (node (lf 1062952877763674252) (lf 92365419823144) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12544200348022960848916) (lf 1130494776001740822) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 140204310421719)) (node (node (lf 11342520453) (lf 112155286552604) (lf 11342520453) (lf 11342520453)) (node (lf 135801968320663) (lf 9372080991117006307372) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338135) (lf 1130538759554515012) (lf 6510338135) (lf 6510338135)) (lf 3187075)) (node (node (lf 954862087049461892) (lf 14227767324) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 565315) (lf 963870382258569270) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 135249057988616) (lf 7986798663) (lf 7986798663)) (lf 3457357)) (node (node (lf 100617059377319) (lf 954875276826345502) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291179273090748661770) (lf 1130485978969063432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503516619794991923246) (lf 936839987327336486) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 100066497314844))) (node (node (node (lf 1089541) (lf 963877534855512118) (lf 1089541) (lf 1089541)) (node (lf 385069) (lf 7895990184446622285868) (lf 385069) (lf 385069)) (node (lf 65426780905495) (lf 1044925283906158628) (lf 65426780905495) (lf 65426780905495)) (lf 66528440295481)) (node (node (lf 5167751181) (lf 92365419511836) (lf 5167751181) (lf 5167751181)) (node (lf 1007679) (lf 9371864819434403758126) (lf 1007679) (lf 1007679)) (node (lf 193520556802128) (lf 1130531063778312272) (lf 193520556802128) (lf 193520556802128)) (lf 3277079)) (node (node (lf 1237141) (lf 1144050653250650140) (lf 1237141) (lf 1237141)) (node (lf 97926681115943859833552900) (lf 13690847308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 57731139051561) (lf 8707610877302113878028) (lf 57731139051561) (lf 57731139051561)) (lf 3473761)) (node (node (lf 31338833174565) (lf 1135024762163740702) (lf 31338833174565) (lf 31338833174565)) (node (lf 121510062301381) (lf 1130538755527983112) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224480056519836713138) (lf 108864805060676) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 112161125400606))) (node (node (node (lf 11074117765) (lf 13690830883) (lf 11074117765) (lf 11074117765)) (node (lf 31339638464533) (lf 9150404810258172526636) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608356753915930) (lf 1044926383417786406) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2056435)) (node (node (lf 43432789794823) (lf 819750793317302300) (lf 43432789794823) (lf 43432789794823)) (node (lf 2056347) (lf 138550143057966) (lf 2056347) (lf 2056347)) (node (lf 1925283) (lf 1130534363923857512) (lf 1925283) (lf 1925283)) (lf 3162407)) (node (node (lf 10551960982613777399830) (lf 918828887084204062) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 963880284776317062) (lf 14362001486) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1049465172316979368) (lf 82472901722126) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3211631)) (node (node (lf 128104447402149) (lf 9150359772062875484200) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028331806735) (lf 1130538755796418572) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104933028053) (lf 134154378182736) (lf 139104933028053) (lf 139104933028053)) (lf 92369916264488))) (node (node (node (lf 9597689991) (lf 138549404860512) (lf 9597689991) (lf 9597689991)) (node (lf 1098977826827436180) (lf 1116987273641574444) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810525) (lf 138005084799032) (lf 1810525) (lf 1810525)) (lf 14093884496544902529118)) (node (node (lf 12013707411) (lf 100062001020956) (lf 12013707411) (lf 12013707411)) (node (lf 4228309039) (lf 12080382004) (lf 4228309039) (lf 4228309039)) (node (lf 15638241477) (lf 738665109437841416) (lf 15638241477) (lf 15638241477)) (lf 3359035)) (node (node (lf 95119098552453) (lf 1144009971319816222) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595147973) (lf 1117010363385905238) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639757) (lf 107762206408726) (lf 139104127639757) (lf 139104127639757)) (lf 3539325)) (node (node (lf 15772016811) (lf 7896026211044618059816) (lf 15772016811) (lf 15772016811)) (node (lf 14027423944) (lf 10403037198) (lf 14027423944) (lf 14027423944)) (lf 69827109511255) (lf 11544059948)))) (node (node (node (node (lf 1204357) (lf 1144021519413788718) (lf 1204357) (lf 1204357)) (node (lf 3154436111) (lf 116559507521576) (lf 3154436111) (lf 3154436111)) (node (lf 134705007206597) (lf 16845553686) (lf 134705007206597) (lf 134705007206597)) (lf 140204310323383)) (node (node (lf 1006739467) (lf 6442696732) (lf 1006739467) (lf 1006739467)) (node (lf 1107986125593821334) (lf 7822239238048180518958) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376054863) (lf 16845946950) (lf 6376054863) (lf 6376054863)) (lf 3350935)) (node (node (lf 30238650327047) (lf 14362001436) (lf 30238650327047) (lf 30238650327047)) (node (lf 1614019) (lf 1135007169977778230) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1152999579327774732) (lf 16577798375) (lf 16577798375)) (lf 3539279)) (node (node (lf 127005875314855) (lf 1135019264605519902) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053954476615417994) (lf 1130494775062216712) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1144045712696983726) (lf 108862791794726) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 286748))) (node (node (node (lf 4630585349) (lf 1116999922186387510) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 7379508371979579588652) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 1130538757407031332) (lf 135804653068487) (lf 135804653068487)) (lf 141303956300009)) (node (node (lf 94567463469188) (lf 1144006672784883740) (lf 94567463469188) (lf 94567463469188)) (node (lf 1548459) (lf 1116988373153202222) (lf 1548459) (lf 1548459)) (node (lf 106994141370981130044981282) (lf 1130537660848177232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490077)) (node (node (lf 10067542152) (lf 819747494782369822) (lf 10067542152) (lf 10067542152)) (node (lf 7822338331541218279556) (lf 9371900864724097204300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807751456828358694338600) (lf 140746884055052) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162467)) (node (node (lf 31338833174537) (lf 139646433230878) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510062301325) (lf 1130484879725854732) (lf 121510062301325) (lf 121510062301325)) (node (lf 68727597867061) (lf 130855037943876) (lf 68727597867061) (lf 68727597867061)) (lf 10939531294))) (node (node (node (lf 13221798021) (lf 117660831105102) (lf 13221798021) (lf 13221798021)) (node (lf 64324987297813) (lf 9150485875051465343020) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056413) (lf 1130534359494672422) (lf 2056413) (lf 2056413)) (lf 14020088513050675216444)) (node (node (lf 95667109314694) (lf 95663954444316) (lf 95667109314694) (lf 95667109314694)) (node (lf 4094074909) (lf 819754094670823476) (lf 4094074909) (lf 4094074909)) (node (lf 1876069) (lf 140754334613612) (lf 1876069) (lf 1876069)) (lf 3457321)) (node (node (lf 352291) (lf 11543085086) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 16643981390) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 1153012773601722382) (lf 7449976939) (lf 7449976939)) (lf 3482023)) (node (node (lf 127554691580068) (lf 6715398561528040243240) (lf 127554691580068) (lf 127554691580068)) (node (lf 61029271330887) (lf 1130485979371716622) (lf 61029271330887) (lf 61029271330887)) (node (lf 136905641074869) (lf 1153051260938453072) (lf 136905641074869) (lf 136905641074869)) (lf 13087604776))) (node (node (node (lf 10134610055) (lf 16644333688) (lf 10134610055) (lf 10134610055)) (node (lf 65424767508531) (lf 116559775957036) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510321693) (lf 17181925432) (lf 6510321693) (lf 6510321693)) (lf 141304358953199)) (node (node (lf 29139004465171) (lf 1144014369366392860) (lf 29139004465171) (lf 29139004465171)) (node (lf 8523341871) (lf 9298276004821570879540) (lf 8523341871) (lf 8523341871)) (node (lf 15906676901) (lf 7674593206973476683784) (lf 15906676901) (lf 15906676901)) (lf 3350935)) (node (node (lf 125905424130181) (lf 963869282075574302) (lf 125905424130181) (lf 125905424130181)) (node (lf 128106595147913) (lf 139652339056726) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590573) (lf 8560036937906308562980) (lf 139104127590573) (lf 139104127590573)) (lf 3441023)) (node (node (lf 3020201997) (lf 9371765736944066543656) (lf 3020201997) (lf 3020201997)) (node (lf 5839167571) (lf 1071941932995690510) (lf 5839167571) (lf 5839167571)) (lf 69826975162455) (lf 1144008871808172067)))) (node (node (node (node (lf 1204359) (lf 107214464090164) (lf 1204359) (lf 1204359)) (node (lf 131403384971431) (lf 11275075624) (lf 131403384971431) (lf 131403384971431)) (node (lf 990909030104334484) (lf 1107970730551590934) (lf 990909030104334484) (lf 990909030104334484)) (lf 9372063017957968363702)) (node (node (lf 11476787339) (lf 139646432690204) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136309) (lf 9150404811357684154414) (lf 66524279136309) (lf 66524279136309)) (node (lf 6375989279) (lf 1130534361642156102) (lf 6375989279) (lf 6375989279)) (lf 3514795)) (node (node (lf 12282159251) (lf 786460) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 139650191573046) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 7674521151578461880332) (lf 16040911047) (lf 16040911047)) (lf 3424599)) (node (node (lf 127005338427527) (lf 639006) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535388872717) (lf 1130512367248523272) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712696983726) (lf 13153894456) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 139648916504604))) (node (node (node (lf 2483200005) (lf 963880284506996808) (lf 2483200005) (lf 2483200005)) (node (lf 16308936883) (lf 98967589650476) (lf 16308936883) (lf 16308936883)) (node (lf 1108007568553951382) (lf 882796796832153638) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 136905708437736)) (node (node (lf 918828891447050372) (lf 954857684640038940) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564843) (lf 9150539919346505515054) (lf 1564843) (lf 1564843)) (node (lf 1876163) (lf 16846258284) (lf 1876163) (lf 1876163)) (lf 3440927)) (node (node (lf 1269907) (lf 11274616862) (lf 1269907) (lf 1269907)) (node (lf 1630279) (lf 13690994764) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 9076734909961325903884) (lf 136904835915945) (lf 136904835915945)) (lf 3178857)) (node (node (lf 7046766629) (lf 1144050653250650142) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132676) (lf 882790748511567884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 112434528969722038816768052) (lf 114362497499206) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 138549404860446))) (node (node (node (lf 2617319431) (lf 14228676692) (lf 2617319431) (lf 2617319431)) (node (lf 99517816152213) (lf 7822338316140471222316) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056415) (lf 140754334040102) (lf 2056415) (lf 2056415)) (lf 139104664527069)) (node (node (lf 122893) (lf 1144009971319816220) (lf 122893) (lf 122893)) (node (lf 8389107741) (lf 9298077846437966217268) (lf 8389107741) (lf 8389107741)) (node (lf 7047258149) (lf 5239505895649074839560) (lf 7047258149) (lf 7047258149)) (lf 3391797)) (node (node (lf 1400995) (lf 810743593928343582) (lf 1400995) (lf 1400995)) (node (lf 57729796874311) (lf 1144052852273938510) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726091) (lf 114358739402766) (lf 15906726091) (lf 15906726091)) (lf 3449251)) (node (node (lf 127554691563656) (lf 95668786282536) (lf 127554691563656) (lf 127554691563656)) (node (lf 100949364644900102929432590) (lf 85221681070094) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 134705544077493) (lf 17181818990) (lf 134705544077493) (lf 134705544077493)) (lf 810742501865848876))) (node (node (node (lf 13355901063) (lf 17046986878) (lf 13355901063) (lf 13355901063)) (node (lf 65424633258023) (lf 11543511084) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369933) (lf 1130517868833275972) (lf 8389369933) (lf 8389369933)) (lf 9445881521099733975230)) (node (node (lf 46732801122309) (lf 13690830876) (lf 46732801122309) (lf 46732801122309)) (node (lf 2089151) (lf 918834385984782390) (lf 2089151) (lf 2089151)) (node (lf 9003074085041038983332) (lf 936823494652919816) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293509)) (node (node (lf 8412526040113757855906) (lf 1135006070465789982) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035209) (lf 1135043453861691488) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413930598572) (lf 1062939679261130788) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 13086867491)) (node (node (lf 95119232770189) (lf 7896107275837910876200) (lf 95119232770189) (lf 95119232770189)) (node (lf 16309215443) (lf 140747891392526) (lf 16309215443) (lf 16309215443)) (lf 136905775538391) (lf 819750800632234030)))) (node (node (node (node (lf 1335435) (lf 1144013272338382900) (lf 1335435) (lf 1335435)) (node (lf 1071952929991475342) (lf 9372062974519473537064) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269653250196) (lf 882795697320525860) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9372058511608756486326)) (node (node (lf 1946263563) (lf 900812289282998300) (lf 1946263563) (lf 1946263563)) (node (lf 11511308765289750364200) (lf 109962840309806) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1585320401457348688) (lf 140754334302278) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293449)) (node (node (lf 14429905047) (lf 16643981340) (lf 14429905047) (lf 14429905047)) (node (lf 46734412128261) (lf 13422411848) (lf 46734412128261) (lf 46734412128261)) (node (lf 15503777959) (lf 1153011673955860492) (lf 15503777959) (lf 15503777959)) (lf 3473755)) (node (node (lf 8486322021408760414342) (lf 14227767326) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724082885) (lf 1130531058946473992) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443662515) (lf 140751447654456) (lf 16443662515) (lf 16443662515)) (lf 95668450738206))) (node (node (node (lf 10000343173) (lf 112163272900684) (lf 10000343173) (lf 10000343173)) (node (lf 8929043885775664726162) (lf 7527091331768779194412) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778333) (lf 936839992360697894) (lf 778333) (lf 778333)) (lf 1024123)) (node (node (lf 2080497671) (lf 1116987273641295900) (lf 2080497671) (lf 2080497671)) (node (lf 1466523) (lf 11677728814) (lf 1466523) (lf 1466523)) (node (lf 1892547) (lf 16846340214) (lf 1892547) (lf 1892547)) (lf 3178789)) (node (node (lf 10478164998020038606860) (lf 783720896249823262) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 127008023060679) (lf 139651667968076) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474212521) (lf 1153051256375050252) (lf 128108474212521) (lf 128108474212521)) (lf 3342697)) (node (node (lf 7046766601) (lf 7379472340983537303592) (lf 7046766601) (lf 7046766601)) (node (lf 8707854107422429315212) (lf 16845471756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104664576213) (lf 135253218738246) (lf 139104664576213) (lf 139104664576213)) (lf 783718705078321192))) (node (node (node (lf 4764852231) (lf 1335392) (lf 4764852231) (lf 4764852231)) (node (lf 134702322458773) (lf 9371864818334892130348) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 2056248) (lf 1728667) (lf 1728667)) (lf 9445872513899808129212)) (node (node (lf 663565) (lf 1135006070465789980) (lf 663565) (lf 663565)) (node (lf 12685058221) (lf 963869282746941492) (lf 12685058221) (lf 12685058221)) (node (lf 7852564517) (lf 7674485120582419595272) (lf 7852564517) (lf 7852564517)) (lf 3424567)) (node (node (lf 88255274414894044227608610) (lf 963865983540641822) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 44535120437257) (lf 139652204838996) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 1153049057485979662) (lf 1941613) (lf 1941613)) (lf 3391869)) (node (node (lf 11745468587) (lf 7379508369780556333096) (lf 11745468587) (lf 11745468587)) (node (lf 5436465225) (lf 891797947900542990) (lf 5436465225) (lf 5436465225)) (lf 9150688575524852891828) (lf 954857689941966892))) (node (node (node (lf 4899282953) (lf 94560953024540) (lf 4899282953) (lf 4899282953)) (node (lf 93696104730989123407855638) (lf 138550008840236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353237) (lf 1130531062973005892) (lf 16980353237) (lf 16980353237)) (lf 17249067261)) (node (node (lf 117110136283283) (lf 639004) (lf 117110136283283) (lf 117110136283283)) (node (lf 2105535) (lf 100062001217590) (lf 2105535) (lf 2105535)) (node (lf 7047274535) (lf 114358336749576) (lf 7047274535) (lf 7047274535)) (lf 3293511)) (node (node (lf 30239724216359) (lf 12214255646) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044949476249747592) (lf 85221681618958) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 114360215797796) (lf 1957999) (lf 1957999)) (lf 92369915805724)) (node (node (lf 130303739076749) (lf 7822338313941447966760) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 1130512368053829652) (lf 1744981) (lf 1744981)) (lf 140204444672183) (lf 107214061289518))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1116988376039227438) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 11274928168) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308438262509879316) (lf 137998776074262) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 140204310421687)) (node (node (lf 13490004101) (lf 5234737180) (lf 13490004101) (lf 13490004101)) (node (lf 855784546461073558) (lf 7896017207143898185774) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510338127) (lf 936857584546742342) (lf 6510338127) (lf 6510338127)) (lf 3260675)) (node (node (lf 1237015) (lf 1135023662652096540) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 117659958689846) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 17180983304) (lf 7986798631) (lf 7986798631)) (lf 3359055)) (node (node (lf 96218610196615) (lf 963882476215304222) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772262603) (lf 738675560167014408) (lf 15772262603) (lf 15772262603)) (node (lf 140203773485231) (lf 1044926379994841126) (lf 140203773485231) (lf 140203773485231)) (lf 116559171977244))) (node (node (node (lf 872488965) (lf 100066497658934) (lf 872488965) (lf 872488965)) (node (lf 385065) (lf 95669054717996) (lf 385065) (lf 385065)) (node (lf 12617996332616565440534) (lf 1130533259848810532) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 66528306077753)) (node (node (lf 42334217805837) (lf 11274616860) (lf 42334217805837) (lf 42334217805837)) (node (lf 94905178124558540946620442) (lf 963865983540903982) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 843877) (lf 1130533262801600592) (lf 843877) (lf 843877)) (lf 3326231)) (node (node (lf 10134659209) (lf 1144052852273938460) (lf 10134659209) (lf 10134659209)) (node (lf 117111747322053) (lf 1117004865827618892) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282196222757368004680) (lf 1153012773467504652) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3490145)) (node (node (lf 3825541159) (lf 1144031961552699422) (lf 3825541159) (lf 3825541159)) (node (lf 130306155323589) (lf 140747891343368) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007157) (lf 114362363281476) (lf 2007157) (lf 2007157)) (lf 10939383838))) (node (node (node (lf 13221601413) (lf 13691805772) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864357) (lf 9297978762848117375020) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827037) (lf 1130531060959739942) (lf 1827037) (lf 1827037)) (lf 2056427)) (node (node (lf 43433863667727) (lf 95662746484764) (lf 43433863667727) (lf 43433863667727)) (node (lf 9224227824150015983770) (lf 139649654702126) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990851) (lf 1108013062084804712) (lf 1990851) (lf 1990851)) (lf 3260711)) (node (node (lf 10551960982613777399822) (lf 94563234840606) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1035937878814244998) (lf 786510) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9150634525732254580904) (lf 9076473702282449567758) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244399)) (node (node (lf 128104447402121) (lf 9297933724652820332584) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028197556295) (lf 140747891376140) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028021) (lf 135253889826896) (lf 139104933028021) (lf 139104933028021)) (lf 107213658783784))) (node (node (node (lf 10134560903) (lf 139648916504672) (lf 10134560903) (lf 10134560903)) (node (lf 9002857884217955877012) (lf 1135001672419491884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321749) (lf 135247849521179) (lf 6510321749) (lf 6510321749)) (lf 14093884496544902529086)) (node (node (lf 12013723795) (lf 12214255644) (lf 12013723795) (lf 12013723795)) (node (lf 4228309023) (lf 1135006070466150452) (lf 4228309023) (lf 4228309023)) (node (lf 15638241445) (lf 90169080578056) (lf 15638241445) (lf 15638241445)) (lf 3391803)) (node (node (lf 125905692598437) (lf 819754091852234782) (lf 125905692598437) (lf 125905692598437)) (node (lf 110514274869385) (lf 1144031961552781398) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127639725) (lf 114359276273686) (lf 139104127639725) (lf 139104127639725)) (lf 3359103)) (node (node (lf 1417261) (lf 819747497601056808) (lf 1417261) (lf 1417261)) (node (lf 1712332) (lf 16845488142) (lf 1712332) (lf 1712332)) (lf 69827109511223) (lf 13087637548)))) (node (node (node (node (lf 1335429) (lf 819754099167117364) (lf 1335429) (lf 1335429)) (node (lf 7449468967) (lf 117659019165736) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 1130531059885998102) (lf 121510330671253) (lf 121510330671253)) (lf 140204310192311)) (node (node (lf 5033271307) (lf 245788) (lf 5033271307) (lf 5033271307)) (node (lf 1107989974220062870) (lf 7896026214343152943150) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8523604055) (lf 1130531063107223622) (lf 8523604055) (lf 8523604055)) (lf 3416479)) (node (node (lf 47830836371463) (lf 1117010363385823260) (lf 47830836371463) (lf 47830836371463)) (node (lf 1630403) (lf 1144014369366736950) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 6051198665889813790732) (lf 15638257863) (lf 15638257863)) (lf 3391829)) (node (node (lf 127004935774343) (lf 1144026463994478622) (lf 127004935774343) (lf 127004935774343)) (node (lf 1679437) (lf 85221278416904) (lf 1679437) (lf 1679437)) (node (lf 131407344877742) (lf 114360350015526) (lf 131407344877742) (lf 131407344877742)) (lf 1335324))) (node (node (node (lf 1409392645) (lf 1135007172595253302) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 7527082324569524437036) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 140748494503963) (lf 135804116066455) (lf 135804116066455)) (lf 141303956283625)) (node (node (lf 112159649513604) (lf 819749693805658140) (lf 112159649513604) (lf 112159649513604)) (node (lf 1548443) (lf 1135002771931119662) (lf 1548443) (lf 1548443)) (node (lf 1892581) (lf 15570526312) (lf 1892581) (lf 1892581)) (lf 3522845)) (node (node (lf 1269787) (lf 954855485616750622) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 963882476886474828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196222757367775272) (lf 1153030365653811212) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3195235)) (node (node (lf 57728185999399) (lf 16643981342) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306155323533) (lf 1130493675819008012) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528305913909) (lf 134153572876356) (lf 66528305913909) (lf 66528305913909)) (lf 13087014942))) (node (node (node (lf 1105927) (lf 1597518) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337380) (lf 9298059827641410191404) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810587) (lf 1130537658029604902) (lf 1810587) (lf 1810587)) (lf 14020088513050138345532)) (node (node (lf 11678113930) (lf 11677319196) (lf 11678113930) (lf 11678113930)) (node (lf 8389107765) (lf 9297978767246163886132) (lf 8389107765) (lf 8389107765)) (node (lf 7315726437) (lf 1130537662861443182) (lf 7315726437) (lf 7315726437)) (lf 3309867)) (node (node (lf 417827) (lf 1116987273641295902) (lf 417827) (lf 417827)) (node (lf 44535120453701) (lf 16912449614) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742795) (lf 936826793187803150) (lf 7315742795) (lf 7315742795)) (lf 3195253)) (node (node (lf 1044928033423917192) (lf 7527055300772736909352) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 61028197523471) (lf 738675560569667598) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664461525) (lf 1153052360450097232) (lf 139104664461525) (lf 139104664461525)) (lf 1116999921246863400))) (node (node (node (lf 11208351879) (lf 16644595832) (lf 11208351879) (lf 11208351879)) (node (lf 31339772698647) (lf 9371900847131911159852) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820749) (lf 891820488761327684) (lf 6241820749) (lf 6241820749)) (lf 141304358953183)) (node (node (lf 46731190509587) (lf 13422362652) (lf 46731190509587) (lf 46731190509587)) (node (lf 8523341855) (lf 9372080995515052818484) (lf 8523341855) (lf 8523341855)) (node (lf 16443547845) (lf 91268592222216) (lf 16443547845) (lf 16443547845)) (lf 3547567)) (node (node (lf 99517413499013) (lf 98962489376798) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035269) (lf 16643981408) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307497500845) (lf 8707610890496253411364) (lf 130307497500845) (lf 130307497500845)) (lf 3473791)) (node (node (lf 7315234853) (lf 7527172394363048755240) (lf 7315234853) (lf 7315234853)) (node (lf 14430150867) (lf 1130534357884059662) (lf 14430150867) (lf 14430150867)) (lf 69826975031351) (lf 1144008874291871788)))) (node (node (node (node (lf 1335431) (lf 12080930868) (lf 1335431) (lf 1335431)) (node (lf 131403384938639) (lf 136350717116456) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 1130538756467507222) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9372063017957968232630)) (node (node (lf 13624270987) (lf 774711497837576220) (lf 13624270987) (lf 13624270987)) (node (lf 66524279136297) (lf 9297978763947629002798) (lf 66524279136297) (lf 66524279136297)) (node (lf 8523603999) (lf 1130537660177088582) (lf 8523603999) (lf 8523603999)) (lf 3383707)) (node (node (lf 14429642899) (lf 136347495694364) (lf 14429642899) (lf 14429642899)) (node (lf 46734412161093) (lf 9372080996614564446262) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 8707538819708075819020) (lf 16040911015) (lf 16040911015)) (lf 3359067)) (node (node (lf 6715398561535624495238) (lf 136347495546910) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928820162573) (lf 10402988040) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986913395) (lf 13288128568) (lf 7986913395) (lf 7986913395)) (lf 92369915805726))) (node (node (node (lf 4630683653) (lf 13423108168) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 9297969755648862617644) (lf 12282388627) (lf 12282388627)) (node (lf 1108003719927611542) (lf 1130511269750145062) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 140754200477928)) (node (node (lf 112161729912964) (lf 963864884028997660) (lf 112161729912964) (lf 112161729912964)) (node (lf 1564827) (lf 117659421818926) (lf 1564827) (lf 1564827)) (node (lf 1876131) (lf 16846274670) (lf 1876131) (lf 1876131)) (lf 3473695)) (node (node (lf 1269899) (lf 1116985074618007582) (lf 1269899) (lf 1269899)) (node (lf 47834058006599) (lf 1117004865827766348) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608430249) (lf 1153035863212032012) (lf 128108608430249) (lf 128108608430249)) (lf 3211625)) (node (node (lf 57728185999397) (lf 1144052852273938462) (lf 57728185999397) (lf 57728185999397)) (node (lf 8117504253868195217548) (lf 1130511268005314572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104933028083) (lf 1153035867104346182) (lf 139104933028083) (lf 139104933028083)) (lf 139648916504606))) (node (node (node (lf 4764803079) (lf 1144030864524427348) (lf 4764803079) (lf 4764803079)) (node (lf 134702322573477) (lf 7896125292435443646508) (lf 134702322573477) (lf 134702322573477)) (node (lf 1826971) (lf 138001863180344) (lf 1826971) (lf 1826971)) (lf 9445872513900345131228)) (node (node (lf 122889) (lf 963869282075574300) (lf 122889) (lf 122889)) (node (lf 1548469) (lf 98962489589812) (lf 1548469) (lf 1548469)) (node (lf 7852630117) (lf 7674476113383164837896) (lf 7852630117) (lf 7852630117)) (lf 3424565)) (node (node (lf 1466531) (lf 819750793317302302) (lf 1466531) (lf 1466531)) (node (lf 44535120453641) (lf 14227865684) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726059) (lf 8560226076996030562318) (lf 15906726059) (lf 15906726059)) (lf 3187075)) (node (node (lf 1400875) (lf 9297942731852075089960) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 137998239203342) (lf 1712209) (lf 1712209)) (node (lf 9298276040563618513108) (lf 135256305746036) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 819749701120606252))) (node (node (node (lf 13356032135) (lf 17047249022) (lf 13356032135) (lf 13356032135)) (node (lf 65424633258007) (lf 1116987273641721900) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241755165) (lf 13154607172) (lf 6241755165) (lf 6241755165)) (lf 9445881521099197104318)) (node (node (lf 10182981059645083369476) (lf 1135019264605519900) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819292335) (lf 112162400469046) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 1044909887320424456) (lf 1892455) (lf 1892455)) (lf 3342661)) (node (node (lf 8412490009117514285188) (lf 1144013269854748702) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044949476249747652) (lf 138555109113976) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1067481769849749676) (lf 1107975676205924388) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1597475)) (node (node (lf 130303739125925) (lf 109962437656616) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430134419) (lf 140754333843470) (lf 14430134419) (lf 14430134419)) (lf 136905775538359) (lf 878301994572759086)))) (node (node (node (node (lf 1597579) (lf 900827140072210486) (lf 1597579) (lf 1597579)) (node (lf 1071961176664260750) (lf 9372080988917983051816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 891802896575283236) (lf 1761367) (lf 1761367)) (lf 2039929)) (node (node (lf 24740957888523) (lf 92364211552284) (lf 24740957888523) (lf 24740957888523)) (node (lf 1405189058262892584) (lf 9150485876150976970798) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 193520556818524) (lf 13959913552) (lf 193520556818524) (lf 193520556818524)) (lf 3457297)) (node (node (lf 118209782145171) (lf 16912449564) (lf 118209782145171) (lf 118209782145171)) (node (lf 97926090784102505085681668) (lf 1144024264971239496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266164902) (lf 747674507715854348) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3318163)) (node (node (lf 8486322024707295297670) (lf 1135023662652096542) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323595) (lf 1130533257969762312) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577880275) (lf 16375513144) (lf 16577880275) (lf 16577880275)) (lf 107214061027358))) (node (node (node (lf 11074084997) (lf 954875282128011340) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 7822239236948668891180) (lf 1482805) (lf 1482805)) (node (lf 761939) (lf 1130517866820010022) (lf 761939) (lf 761939)) (lf 1040507)) (node (node (lf 3154370575) (lf 1135001672419213340) (lf 3154370575) (lf 3154370575)) (node (lf 2056371) (lf 1116988373153349678) (lf 2056371) (lf 2056371)) (node (lf 1892515) (lf 2097307) (lf 1892515) (lf 1892515)) (lf 3195173)) (node (node (lf 85837127663780156267462668) (lf 810742494416699422) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118210990497927) (lf 9372062994310682837068) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835670185) (lf 1153055654421626892) (lf 136904835670185) (lf 136904835670185)) (lf 3195245)) (node (node (lf 57728185999369) (lf 7822194198753371848744) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898083468) (lf 1130531059214909452) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104664576181) (lf 17181491270) (lf 139104664576181) (lf 139104664576181)) (lf 819747502097350696))) (node (node (node (lf 2617434119) (lf 786499) (lf 2617434119) (lf 2617434119)) (node (lf 846776247694688404) (lf 954857684640317484) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056395) (lf 127553751547960) (lf 2056395) (lf 2056395)) (lf 9335178535360133824700)) (node (node (lf 663561) (lf 1144013269854748700) (lf 663561) (lf 663561)) (node (lf 16980091061) (lf 117659824472116) (lf 16980091061) (lf 16980091061)) (node (lf 6778560549) (lf 78074452492296) (lf 6778560549) (lf 6778560549)) (lf 3178809)) (node (node (lf 88255274378863047984037892) (lf 95663954444318) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259970569) (lf 9372062998708729348180) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478765) (lf 17181081620) (lf 68726792478765) (lf 68726792478765)) (lf 3416479)) (node (node (lf 11611234443) (lf 98967321215016) (lf 11611234443) (lf 11611234443)) (node (lf 6510223439) (lf 1130512367651176462) (lf 6510223439) (lf 6510223439)) (lf 9298262528114529304756) (lf 963864884028997667))) (node (node (node (lf 9740205152082650513412) (lf 95660598870044) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 135801968418983) (lf 139649520484396) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353229) (lf 1130533261996294212) (lf 16980353229) (lf 16980353229)) (lf 17249067257)) (node (node (lf 12147925125) (lf 138546787237916) (lf 12147925125) (lf 12147925125)) (node (lf 2105533) (lf 12214452278) (lf 2105533) (lf 2105533)) (node (lf 7986864231) (lf 8560226073697495678984) (lf 7986864231) (lf 7986864231)) (lf 3342663)) (node (node (lf 88858040197222780681601030) (lf 1135007169977434142) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1044949476249731208) (lf 2056219) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826438324271) (lf 127554355527716) (lf 69826438324271) (lf 69826438324271)) (lf 94568939094044)) (node (node (lf 846771849111306380) (lf 112161460944936) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327135158293) (lf 16845537300) (lf 64327135158293) (lf 64327135158293)) (lf 136905775440087) (lf 954858789453594670))))) (node (node (node (node (node (lf 1106053) (lf 1135002774548742190) (lf 1106053) (lf 1106053)) (node (lf 1062952877763625100) (lf 1116985074618318888) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134704470319301) (lf 1130512368188047382) (lf 134704470319301) (lf 134704470319301)) (lf 135805995245751)) (node (node (lf 13490266249) (lf 116553869934620) (lf 13490266249) (lf 13490266249)) (node (lf 1107989974220161190) (lf 98967723868206) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8523620447) (lf 1130517868967493702) (lf 8523620447) (lf 8523620447)) (lf 3293443)) (node (node (lf 30238650327059) (lf 1144030862041055260) (lf 30238650327059) (lf 30238650327059)) (node (lf 614467) (lf 12214599734) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 7674485122781442850828) (lf 6912794663) (lf 6912794663)) (lf 3408207)) (node (node (lf 127005338443943) (lf 112156629106718) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980235) (lf 1130493675550572552) (lf 13758980235) (lf 13758980235)) (node (lf 140203773452463) (lf 140748628885542) (lf 140203773452463) (lf 140203773452463)) (lf 10939531292))) (node (node (node (lf 1409359877) (lf 12215148598) (lf 1409359877) (lf 1409359877)) (node (lf 368681) (lf 9150368781461153497132) (lf 368681) (lf 368681)) (node (lf 12618104422856248672278) (lf 1071946881670430756) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141303956300021)) (node (node (lf 112711552835723) (lf 1116985074618007580) (lf 112711552835723) (lf 112711552835723)) (node (lf 1564861) (lf 95663954706478) (lf 1564861) (lf 1564861)) (node (lf 827427) (lf 1071971070926241872) (lf 827427) (lf 827427)) (lf 3375389)) (node (node (lf 1237129) (lf 783718697226534942) (lf 1237129) (lf 1237129)) (node (lf 125907571875973) (lf 116561923440716) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196222757368004648) (lf 936825693676175372) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3514795)) (node (node (lf 2751782921) (lf 786462) (lf 2751782921) (lf 2751782921)) (node (lf 114912724033677) (lf 140754333794312) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727329415221) (lf 1153035866970128452) (lf 68727329415221) (lf 68727329415221)) (lf 13086867486))) (node (node (node (lf 11074183301) (lf 1117004870861127756) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864341) (lf 9371765739143089799212) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810643) (lf 1130533259983028262) (lf 1810643) (lf 1810643)) (lf 2072701)) (node (node (lf 95667109314694) (lf 954858784151683100) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548349) (lf 9372062977818008420398) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 1130534364192292972) (lf 1990819) (lf 1990819)) (lf 3309863)) (node (node (lf 303139) (lf 954857684640038942) (lf 303139) (lf 303139)) (node (lf 8486466154191170060422) (lf 136347495694414) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129196200) (lf 90169483231246) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3285391)) (node (node (lf 128104447385737) (lf 9371720700947792756776) (lf 128104447385737) (lf 128104447385737)) (node (lf 43435743043599) (lf 140754333827084) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641205973) (lf 17181573200) (lf 136905641205973) (lf 136905641205973)) (lf 11274616867))) (node (node (node (lf 11208302727) (lf 139651063988320) (lf 11208302727) (lf 11208302727)) (node (lf 1098981675319459988) (lf 1144008871808450604) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510321741) (lf 135250333057080) (lf 6510321741) (lf 6510321741)) (lf 14093884496544902398014)) (node (node (lf 7748434236364146507923) (lf 1116992771199516700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523341879) (lf 138550545711156) (lf 8523341879) (lf 8523341879)) (node (lf 16443613413) (lf 8560027915313891016712) (lf 16443613413) (lf 16443613413)) (lf 3506491)) (node (node (lf 99517145063557) (lf 918833285130780702) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107132035271) (lf 136353804124246) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307900154029) (lf 17181098006) (lf 130307900154029) (lf 130307900154029)) (lf 3383707)) (node (node (lf 3020251173) (lf 100066832859176) (lf 3020251173) (lf 3020251173)) (node (lf 1712328) (lf 1044920335231418382) (lf 1712328) (lf 1712328)) (lf 66528440148023) (lf 1116987276527599660)))) (node (node (node (node (lf 1597573) (lf 107214463942708) (lf 1597573) (lf 1597573)) (node (lf 7449468943) (lf 9150548923247225389096) (lf 7449468943) (lf 7449468943)) (node (lf 134704470204565) (lf 1130534358420930582) (lf 134704470204565) (lf 134704470204565)) (lf 135805189939383)) (node (node (lf 9597722763) (lf 136347495153692) (lf 9597722763) (lf 9597722763)) (node (lf 9076653868811560468630) (lf 819750796135940142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054815) (lf 1130533262130511942) (lf 6376054815) (lf 6376054815)) (lf 3449251)) (node (node (lf 47832447049751) (lf 1135024762163740700) (lf 47832447049751) (lf 47832447049751)) (node (lf 1663171) (lf 136351656640566) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 7674512144379207122956) (lf 15638257831) (lf 15638257831)) (lf 3539285)) (node (node (lf 100617059360903) (lf 117653516173342) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710733) (lf 137997836550152) (lf 59928551710733) (lf 59928551710733)) (node (lf 139654017663150) (lf 1153035864956862502) (lf 139654017663150) (lf 139654017663150)) (lf 548892))) (node (node (node (lf 2483134469) (lf 1144014371850010678) (lf 2483134469) (lf 2483134469)) (node (lf 12282405043) (lf 7822230229749414133804) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951430) (lf 140754334023716) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1153058410315284712)) (node (node (lf 918828891447050372) (lf 918828887084204060) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056381) (lf 1144009971320078382) (lf 2056381) (lf 2056381)) (node (lf 1925349) (lf 16846225512) (lf 1925349) (lf 1925349)) (lf 3359007)) (node (node (lf 237595) (lf 963862685005709342) (lf 237595) (lf 237595)) (node (lf 8412670170696942895236) (lf 117661435084876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196222757233557544) (lf 114358605185036) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3228003)) (node (node (lf 3825541157) (lf 16912449566) (lf 3825541157) (lf 3825541157)) (node (lf 130306960629957) (lf 1130494775330652172) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727329300533) (lf 135253084520516) (lf 68727329300533) (lf 68727329300533)) (lf 548894))) (node (node (node (lf 1006706695) (lf 139651063988302) (lf 1006706695) (lf 1006706695)) (node (lf 93091568025198314593337364) (lf 9371846803936382615596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827027) (lf 1130538757541249062) (lf 1827027) (lf 1827027)) (lf 114852565098911132447113276)) (node (node (lf 11678113926) (lf 1116988373152940060) (lf 11678113926) (lf 11678113926)) (node (lf 4094009373) (lf 918833285265195060) (lf 4094009373) (lf 4094009373)) (node (lf 7852597349) (lf 1130538762373087342) (lf 7852597349) (lf 7852597349)) (lf 3244337)) (node (node (lf 1351843) (lf 1135001672419213342) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 17046683726) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960523) (lf 140747018272782) (lf 7449960523) (lf 7449960523)) (lf 3252619)) (node (node (lf 1044928033423917192) (lf 783718699374067752) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100948774286038799349235726) (lf 747682759824424974) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664461493) (lf 135255768875116) (lf 139104664461493) (lf 139104664461493)) (lf 1134999476013858856))) (node (node (node (lf 13355835527) (lf 16912769148) (lf 13355835527) (lf 13355835527)) (node (lf 65424767508519) (lf 117659287601196) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369941) (lf 1130512371275055172) (lf 8389369941) (lf 8389369941)) (lf 141304358887647)) (node (node (lf 29139004465157) (lf 954875276826345500) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564855) (lf 900819986267308086) (lf 1564855) (lf 1564855)) (node (lf 16443547813) (lf 8560036922513145774088) (lf 16443547813) (lf 16443547813)) (lf 3178821)) (node (node (lf 125906229502117) (lf 12080021534) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455598217) (lf 16912449632) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127393965) (lf 11006312484) (lf 139104127393965) (lf 139104127393965)) (lf 3506559)) (node (node (lf 7315234829) (lf 900812289685913640) (lf 7315234829) (lf 7315234829)) (node (lf 16309199059) (lf 1130537656418992142) (lf 16309199059) (lf 16309199059)) (lf 113038991888536552793096246) (lf 810743601377476654)))) (node (node (node (node (lf 1597575) (lf 13087703092) (lf 1597575) (lf 1597575)) (node (lf 855780147877691534) (lf 138549740404776) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098995421161226388) (lf 90170355810340) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9150697582724241866934)) (node (node (lf 7453250302387237781643) (lf 783718697226534940) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279119913) (lf 9371765740242601426990) (lf 66524279119913) (lf 66524279119913)) (node (lf 17114587351) (lf 1107994370387132486) (lf 17114587351) (lf 17114587351)) (lf 3178761)) (node (node (lf 12282159239) (lf 138546787385372) (lf 12282159239) (lf 12282159239)) (node (lf 46734143692805) (lf 112163608428616) (lf 46734143692805) (lf 46734143692805)) (node (lf 16577781959) (lf 1153003977374351372) (lf 16577781959) (lf 16577781959)) (lf 3391835)) (node (node (lf 8486322024707362447522) (lf 138546787237918) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928551661581) (lf 16845438984) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 13959299128) (lf 16577896691) (lf 16577896691)) (lf 94568939094046))) (node (node (node (lf 4630814725) (lf 13423370312) (lf 4630814725) (lf 4630814725)) (node (lf 16308953267) (lf 9371756731943835041836) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553853078) (lf 891803996086911014) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 140754200461544)) (node (node (lf 1171471) (lf 94564442800156) (lf 1171471) (lf 1171471)) (node (lf 2056383) (lf 9150548926545760272430) (lf 2056383) (lf 2056383)) (node (lf 1925351) (lf 16846323828) (lf 1925351) (lf 1925351)) (lf 3490079)) (node (node (lf 10478164980977407000588) (lf 1134999473395925022) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 98531217785703672605851654) (lf 136353133035596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899593) (lf 127552744914956) (lf 136904835899593) (lf 136904835899593)) (lf 3228009)) (node (node (lf 3825541129) (lf 6641602578033813061672) (lf 3825541129) (lf 3825541129)) (node (lf 8707800064226900869260) (lf 1130512367516958732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905641320661) (lf 127556637229126) (lf 136905641320661) (lf 136905641320661)) (lf 139651063988254))) (node (node (node (lf 1543626759) (lf 14362894422) (lf 1543626759) (lf 1543626759)) (node (lf 134702322573461) (lf 112161729380396) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728715) (lf 138001997414456) (lf 1728715) (lf 1728715)) (lf 9445872513900345131196)) (node (node (lf 663567) (lf 98962489376796) (lf 663567) (lf 663567)) (node (lf 1548461) (lf 12080234548) (lf 1548461) (lf 1548461)) (node (lf 7315693637) (lf 76974940848136) (lf 7315693637) (lf 7315693637)) (lf 3506485)) (node (node (lf 1351717) (lf 900815587817930782) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 136353669906516) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 1153035863346249742) (lf 16040943819) (lf 16040943819)) (lf 3219847)) (node (node (lf 3154485291) (lf 9371729708147047514152) (lf 3154485291) (lf 3154485291)) (node (lf 5436465229) (lf 882790748645785614) (lf 5436465229) (lf 5436465229)) (node (lf 9298276040563618513076) (lf 17181868148) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 918841537910636588))) (node (node (node (lf 7305658333200028598407) (lf 1144052854756982908) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 65424633159703) (lf 1135001672419639340) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369885) (lf 16845930564) (lf 8389369885) (lf 8389369885)) (lf 9408965512754617893054)) (node (node (lf 12147925139) (lf 116553870327836) (lf 12147925139) (lf 12147925139)) (node (lf 17114325175) (lf 9371864823832450269238) (lf 17114325175) (lf 17114325175)) (node (lf 7449944167) (lf 107761266884616) (lf 7449944167) (lf 7449944167)) (lf 3162439)) (node (node (lf 8412526037914533249156) (lf 918834384642424862) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 936859236700815496) (lf 139654620758136) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1135037413930401964) (lf 107763145932836) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 10938990620)) (node (node (lf 103915460010125) (lf 9298059825442386935848) (lf 103915460010125) (lf 103915460010125)) (node (lf 16309182611) (lf 1130493676355878932) (lf 16309182611) (lf 16309182611)) (lf 140204444672231) (lf 900827139535339566)))) (node (node (node (node (lf 1335443) (lf 918834390481076278) (lf 1335443) (lf 1335443)) (node (lf 1071961176664227982) (lf 6715398563727063498796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426781003847) (lf 11007123492) (lf 65426781003847) (lf 65426781003847)) (lf 66528440393833)) (node (node (lf 3020136461) (lf 954855485616750620) (lf 3020136461) (lf 3020136461)) (node (lf 516157) (lf 112161863598126) (lf 516157) (lf 516157)) (node (lf 1585320401457348688) (lf 16846028880) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522833)) (node (node (lf 118209782145159) (lf 17046683676) (lf 118209782145159) (lf 118209782145159)) (node (lf 97926681079912863791333380) (lf 138551887888456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 7674593209172499939340) (lf 1908841) (lf 1908841)) (lf 3375457)) (node (node (lf 1384489) (lf 117654187327518) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 1130534357481406472) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577880243) (lf 16509747256) (lf 16577880243) (lf 16577880243)) (lf 98966985670686))) (node (node (node (lf 13221568645) (lf 954875284275494988) (lf 13221568645) (lf 13221568645)) (node (lf 64324987412517) (lf 7896026213243641315372) (lf 64324987412517) (lf 64324987412517)) (node (lf 761931) (lf 11141341222) (lf 761931) (lf 761931)) (lf 2072827)) (node (node (lf 5301854223) (lf 1144008871808172060) (lf 5301854223) (lf 5301854223)) (node (lf 1400987) (lf 1144009971320225838) (lf 1400987) (lf 1400987)) (node (lf 1990891) (lf 2097403) (lf 1990891) (lf 1990891)) (lf 3309861)) (node (node (lf 10551816850382935736334) (lf 819749693805658142) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 127008023044231) (lf 9372081008709192351820) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117020816129425608) (lf 7674512145478718750734) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3244397)) (node (node (lf 89464347826474012186542088) (lf 7895981175048344272936) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 61028331806791) (lf 1130533258238197772) (lf 61028331806791) (lf 61028331806791)) (node (lf 134706483601589) (lf 127557308317776) (lf 134706483601589) (lf 134706483601589)) (lf 900827139132686376))) (node (node (node (lf 4764917767) (lf 1597536) (lf 4764917767) (lf 4764917767)) (node (lf 1098981675319574692) (lf 963864884029276204) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1663131) (lf 138004279394360) (lf 1663131) (lf 1663131)) (lf 2089087)) (node (node (lf 1225023080049508360) (lf 954863182198259740) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 16980091053) (lf 9298122882434240004148) (lf 16980091053) (lf 16980091053)) (node (lf 15906709733) (lf 1152999579059339272) (lf 15906709733) (lf 15906709733)) (lf 3211577)) (node (node (lf 88255274414891845003001860) (lf 11677319198) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874249) (lf 9372081013107238862932) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 90170020102166) (lf 68726792233005) (lf 68726792233005)) (lf 3441021)) (node (node (lf 15772000427) (lf 7379517376979811090472) (lf 15772000427) (lf 15772000427)) (node (lf 6510223437) (lf 936833944174329870) (lf 6510223437) (lf 6510223437)) (lf 9298276040562678857908) (lf 94568939520044))) (node (node (node (lf 11342520455) (lf 98959536406556) (lf 11342520455) (lf 11342520455)) (node (lf 135801968418967) (lf 9298276000423524368428) (lf 135801968418967) (lf 135801968418967)) (node (lf 138553297895628) (lf 1071964473856475204) (lf 138553297895628) (lf 138553297895628)) (lf 17249050873)) (node (node (lf 14295408773) (lf 139646433083420) (lf 14295408773) (lf 14295408773)) (node (lf 17181425852) (lf 116560447045686) (lf 17181425852) (lf 17181425852)) (node (lf 7449927751) (lf 1153035862943596552) (lf 7449927751) (lf 7449927751)) (lf 3293515)) (node (node (lf 88859811084653856798556166) (lf 109956397858846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 138004547862555) (lf 5302231115) (lf 5302231115)) (node (lf 69826438291503) (lf 135250937036836) (lf 69826438291503) (lf 69826438291503)) (lf 95660598911004)) (node (node (lf 1062952877763674276) (lf 9371864816135868874792) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327135043605) (lf 1130537656821645332) (lf 64327135043605) (lf 64327135043605)) (lf 136905775440055) (lf 95668451147822))))) (node (node (node (node (node (lf 1138821) (lf 1144009973803499566) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 1134999473396236328) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 10403102742) (lf 117112149942421) (lf 117112149942421)) (lf 140204310323415)) (node (node (lf 900812293645844612) (lf 117653515780124) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1107989974220161174) (lf 819750794927980590) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510338079) (lf 13288824902) (lf 6510338079) (lf 6510338079)) (lf 3326211)) (node (node (lf 47830836371475) (lf 117654187327516) (lf 47830836371475) (lf 47830836371475)) (node (lf 680003) (lf 1116992771199860790) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 78074720927756) (lf 16040927463) (lf 16040927463)) (lf 3457359)) (node (node (lf 100616656707719) (lf 13690830878) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772246155) (lf 747682759421771784) (lf 15772246155) (lf 15772246155)) (node (lf 139654017663206) (lf 107763280150566) (lf 139654017663206) (lf 139654017663206)) (lf 13087014940))) (node (node (node (lf 2483101701) (lf 13087719478) (lf 2483101701) (lf 2483101701)) (node (lf 167128854790184) (lf 9371729710346070769708) (lf 167128854790184) (lf 167128854790184)) (node (lf 135804116164807) (lf 1130537657895387172) (lf 135804116164807) (lf 135804116164807)) (lf 136905775554793)) (node (node (lf 112711552835717) (lf 1134999473395925020) (lf 112711552835717) (lf 112711552835717)) (node (lf 1548467) (lf 11677581358) (lf 1548467) (lf 1548467)) (node (lf 942183) (lf 1130534362313244752) (lf 942183) (lf 942183)) (lf 3391773)) (node (node (lf 1220745) (lf 810740295393411102) (lf 1220745) (lf 1220745)) (node (lf 125908377247941) (lf 9298113888429124780108) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282128667113555558440) (lf 1062926485121597452) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539297)) (node (node (lf 7046766631) (lf 136347495694366) (lf 7046766631) (lf 7046766631)) (node (lf 130306960662733) (lf 666609718919331852) (lf 130306960662733) (lf 130306960662733)) (node (lf 68727597867093) (lf 127556503011396) (lf 68727597867093) (lf 68727597867093)) (lf 116559171977246))) (node (node (node (lf 13221666949) (lf 1144026466477916236) (lf 13221666949) (lf 13221666949)) (node (lf 64325524299797) (lf 900814488709169196) (lf 64325524299797) (lf 64325524299797)) (node (lf 1810635) (lf 1071947981182058534) (lf 1810635) (lf 1810635)) (lf 14020088513050675347516)) (node (node (lf 9597698182) (lf 963865983540641820) (lf 9597698182) (lf 9597698182)) (node (lf 4094074925) (lf 9372080992216517935150) (lf 4094074925) (lf 4094074925)) (node (lf 8929278100447367282850) (lf 1130537662727225452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326247)) (node (node (lf 319523) (lf 963864884028997662) (lf 319523) (lf 319523)) (node (lf 1035945575395639430) (lf 139646433230926) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117020815994978472) (lf 7674593210272011567118) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3309935)) (node (node (lf 92919873962120) (lf 6641611585233067819048) (lf 92919873962120) (lf 92919873962120)) (node (lf 61028197556239) (lf 698139315632504846) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905641205941) (lf 1153049061915164752) (lf 136905641205941) (lf 136905641205941)) (lf 11275624488))) (node (node (node (lf 13355786375) (lf 16643981347) (lf 13355786375) (lf 13355786375)) (node (lf 1499191) (lf 954857685445673004) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 138005219033144) (lf 8389402717) (lf 8389402717)) (lf 14093884496544365527102)) (node (node (lf 1220629) (lf 1135007169977434140) (lf 1220629) (lf 1220629)) (node (lf 4228243487) (lf 139650057355316) (lf 4228243487) (lf 4228243487)) (node (lf 15906676933) (lf 747672308692598792) (lf 15906676933) (lf 15906676933)) (lf 3522875)) (node (node (lf 125906229469349) (lf 98961281417246) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912455614601) (lf 138552827412566) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127590605) (lf 91270471270436) (lf 139104127590605) (lf 139104127590605)) (lf 3408255)) (node (node (lf 7315234859) (lf 9150404808059149271080) (lf 7315234859) (lf 7315234859)) (node (lf 14027423944) (lf 1130531059349127182) (lf 14027423944) (lf 14027423944)) (lf 69826975260759) (lf 1135001675037114412)))) (node (node (node (node (lf 1138823) (lf 98966986031156) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 9371909852132142661672) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269653364932) (lf 1130537656955863062) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9372063017957968363734)) (node (node (lf 13624254603) (lf 138546786844700) (lf 13624254603) (lf 13624254603)) (node (lf 31339772813353) (lf 100067235512366) (lf 31339772813353) (lf 31339772813353)) (node (lf 8523604047) (lf 1071965573368102982) (lf 8523604047) (lf 8523604047)) (lf 3482023)) (node (node (lf 10256777044238822162438) (lf 1144031961552699420) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1728707) (lf 138550679928886) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 8707529812508821061644) (lf 16577847527) (lf 16577847527)) (lf 3359063)) (node (node (lf 127005875364007) (lf 6443089950) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162629) (lf 1130511267736879112) (lf 59928820162629) (lf 59928820162629)) (node (lf 139654017630382) (lf 17181229094) (lf 139654017630382) (lf 139654017630382)) (lf 1597468))) (node (node (node (lf 4630618117) (lf 1144021519950659638) (lf 4630618117) (lf 4630618117)) (node (lf 12148170899) (lf 7896017206044386557996) (lf 12148170899) (lf 12148170899)) (node (lf 999917328870719638) (lf 137999849816102) (lf 999917328870719638) (lf 999917328870719638)) (lf 140754200477940)) (node (node (lf 112161729912970) (lf 94563234840604) (lf 112161729912970) (lf 112161729912970)) (node (lf 1564851) (lf 116559910174766) (lf 1564851) (lf 1564851)) (node (lf 1990885) (lf 15838961772) (lf 1990885) (lf 1990885)) (lf 3408159)) (node (node (lf 253979) (lf 92365419511838) (lf 253979) (lf 253979)) (node (lf 8412670172895966150788) (lf 9371909871923351961676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835915977) (lf 9002947933666353479692) (lf 136904835915977) (lf 136904835915977)) (lf 3309923)) (node (node (lf 2751766537) (lf 17046683678) (lf 2751766537) (lf 2751766537)) (node (lf 130305886822541) (lf 137998104985612) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329169461) (lf 17181474884) (lf 68727329169461) (lf 68727329169461)) (lf 1597470))) (node (node (node (lf 1543577607) (lf 116561319559252) (lf 1543577607) (lf 1543577607)) (node (lf 93091568025196665124454420) (lf 918828887218683948) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1827019) (lf 140748628738075) (lf 1827019) (lf 1827019)) (lf 141304224719085)) (node (node (lf 95667109314694) (lf 1135002771930857500) (lf 95667109314694) (lf 95667109314694)) (node (lf 8389107757) (lf 112162266251316) (lf 8389107757) (lf 8389107757)) (node (lf 7047258181) (lf 140754334629998) (lf 7047258181) (lf 7047258181)) (lf 3375413)) (node (node (lf 1368227) (lf 1144008871808172062) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 1144050653250650190) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 107761669537806) (lf 16040960235) (lf 16040960235)) (lf 3342711)) (node (node (lf 127554691580040) (lf 7822203205952626606120) (lf 127554691580040) (lf 127554691580040)) (node (lf 100949364644900102929465358) (lf 1130494775464869902) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664330421) (lf 17181802604) (lf 139104664330421) (lf 139104664330421)) (lf 783720904101576748))) (node (node (node (lf 11208417415) (lf 16913031292) (lf 11208417415) (lf 11208417415)) (node (lf 65424767508503) (lf 9371909854331165917228) (lf 65424767508503) (lf 65424767508503)) (node (lf 6241820701) (lf 936856485035114564) (lf 6241820701) (lf 6241820701)) (lf 9445881521099734106302)) (node (node (lf 46732801187861) (lf 963882476215304220) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564847) (lf 109963377180726) (lf 1564847) (lf 1564847)) (node (lf 15369543845) (lf 1153012773199069192) (lf 15369543845) (lf 15369543845)) (lf 3195205)) (node (node (lf 6641602578041397330052) (lf 1116991671687872542) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595131529) (lf 17046683744) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930598604) (lf 1044925280483213348) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3539327)) (node (node (lf 59926403915789) (lf 7822320299542938452008) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 1130538755930636302) (lf 14295916691) (lf 14295916691)) (lf 140204444672243) (lf 819750793317302307)))) (node (node (node (node (lf 1204363) (lf 1135006073083625524) (lf 1204363) (lf 1204363)) (node (lf 1071961176664260774) (lf 139649252048936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002017000365523092) (lf 137999715598372) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9372063017957162926262)) (node (node (lf 1155085) (lf 819747494782369820) (lf 1155085) (lf 1155085)) (node (lf 1405154423445291048) (lf 900815588220796974) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1585320401457348688) (lf 1130538759688732742) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3211529)) (node (node (lf 14429642887) (lf 139646433230876) (lf 14429642887) (lf 14429642887)) (node (lf 55531042086981) (lf 963880277192065096) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781927) (lf 8707601870102859120652) (lf 16577781927) (lf 16577781927)) (lf 3440987)) (node (node (lf 8486285992611741450374) (lf 139646433083422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939109294114947084) (lf 1044920334828765192) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443662547) (lf 1044949469739221048) (lf 16443662547) (lf 16443662547)) (lf 107213926793246))) (node (node (node (lf 9463472261) (lf 1144024269602144328) (lf 9463472261) (lf 9463472261)) (node (lf 16308920467) (lf 7379517379178834346028) (lf 16308920467) (lf 16308920467)) (node (lf 9076798001593970114710) (lf 1130512369261789222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056315)) (node (node (lf 2080497675) (lf 11543085084) (lf 2080497675) (lf 2080497675)) (node (lf 1466539) (lf 9371909855430677545006) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 16510050422) (lf 1990887) (lf 1990887)) (lf 3522847)) (node (node (lf 10478164998020038606868) (lf 1144006672784883742) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 98531217821732469624815622) (lf 138552156323916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899561) (lf 17181016076) (lf 136904835899561) (lf 136904835899561)) (lf 3309929)) (node (node (lf 7046897705) (lf 6715389554328785485864) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898132620) (lf 10403020812) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905641320629) (lf 134153707094086) (lf 136905641320629) (lf 136905641320629)) (lf 774711505823563816))) (node (node (node (lf 2617368583) (lf 786467) (lf 2617368583) (lf 2617368583)) (node (lf 134702859460773) (lf 9298077842039919706156) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056403) (lf 1269816) (lf 2056403) (lf 2056403)) (lf 9445872513900345000124)) (node (node (lf 106505) (lf 12080021532) (lf 106505) (lf 106505)) (node (lf 2072765) (lf 1135006070466002996) (lf 2072765) (lf 2072765)) (node (lf 7852564549) (lf 1152998479547695112) (lf 7852564549) (lf 7852564549)) (lf 3359031)) (node (node (lf 29140078370853) (lf 95662746484766) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874309) (lf 138552693194836) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224444023324234301610) (lf 17181032462) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375485)) (node (node (lf 90068884478223274941366282) (lf 6715425583125804515368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412361) (lf 1130511268139532302) (lf 53331750412361) (lf 53331750412361)) (lf 9298276040563618382004) (lf 107213927071788))) (node (node (node (lf 1122313) (lf 92361661333532) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855654) (lf 136350985551916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832804045) (lf 1044942876092203076) (lf 14832804045) (lf 14832804045)) (lf 141304359002361)) (node (node (lf 14295408787) (lf 6443089948) (lf 14295408787) (lf 14295408787)) (node (lf 17114325167) (lf 963870381587415094) (lf 17114325167) (lf 17114325167)) (node (lf 7047274567) (lf 108860778528776) (lf 7047274567) (lf 7047274567)) (lf 3227975)) (node (node (lf 1368103) (lf 100062001020958) (lf 1368103) (lf 1368103)) (node (lf 1044945627757707400) (lf 139654889193596) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135037413527748780) (lf 108862657576996) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 13086474268)) (node (node (lf 130304812884133) (lf 9371846801737359360040) (lf 130304812884133) (lf 130304812884133)) (node (lf 8929188018558074372242) (lf 137998641856532) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 140204444672215) (lf 918829992434565166)))) (node (node (node (node (lf 7158066364012550996100) (lf 954863187500105782) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 7379481350381815316524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003799) (lf 16845668388) (lf 65426781003799) (lf 65426781003799)) (lf 66528440393785)) (node (node (lf 5167620109) (lf 963862685005709340) (lf 5167620109) (lf 5167620109)) (node (lf 1007677) (lf 9150503890549486485550) (lf 1007677) (lf 1007677)) (node (lf 193520556818512) (lf 1044949473161969744) (lf 193520556818512) (lf 193520556818512)) (lf 3277077)) (node (node (lf 963870385950048390) (lf 1135043453861691420) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681115941660810297348) (lf 139651399532616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738633) (lf 91268860657676) (lf 66527500738633) (lf 66527500738633)) (lf 3408225)) (node (node (lf 2751782949) (lf 14362001438) (lf 2751782949) (lf 2751782949)) (node (lf 130305886871749) (lf 1107970729612066824) (lf 130305886871749) (lf 130305886871749)) (node (lf 16309182643) (lf 2097208) (lf 16309182643) (lf 16309182643)) (lf 100066497314846))) (node (node (node (lf 10000375941) (lf 112163273048140) (lf 10000375941) (lf 10000375941)) (node (lf 64324987412501) (lf 100067101294636) (lf 64324987412501) (lf 64324987412501)) (node (lf 778323) (lf 16845684774) (lf 778323) (lf 778323)) (lf 2089211)) (node (node (lf 5301985295) (lf 810743593928343580) (lf 5301985295) (lf 5301985295)) (node (lf 2056363) (lf 136351119769646) (lf 2056363) (lf 2056363)) (node (lf 1925315) (lf 1130533264412213352) (lf 1925315) (lf 1925315)) (lf 3326245)) (node (node (lf 10551960965571011592206) (lf 900814488306286622) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1035945575462789314) (lf 14227767374) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1117020816129425576) (lf 7674521152677973508110) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309933)) (node (node (lf 92919941079177) (lf 94569274638376) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523106831) (lf 1130537656284774412) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104933028069) (lf 129756331606096) (lf 139104933028069) (lf 139104933028069)) (lf 918841537642201128))) (node (node (node (lf 4765048839) (lf 136352529055840) (lf 4765048839) (lf 4765048839)) (node (lf 1098981675319574676) (lf 11543363628) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9224371956932425629850) (lf 138004682096696) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 69826975227999)) (node (node (lf 1543675923) (lf 963870381587218460) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 9371909858729212428340) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 82472499068936) (lf 16443580645) (lf 16443580645)) (lf 3277113)) (node (node (lf 99517413531813) (lf 1116988373152940062) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455614661) (lf 14362083414) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429720636300764741676) (lf 8707601875600417259542) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3506557)) (node (node (lf 11745452171) (lf 819747496393097256) (lf 11745452171) (lf 11745452171)) (node (lf 6510223433) (lf 1130517865209397262) (lf 6510223433) (lf 6510223433)) (lf 2023543) (lf 107213927219244))) (node (node (node (lf 13490004103) (lf 100059182252060) (lf 13490004103) (lf 13490004103)) (node (lf 135802505322663) (lf 9372062976718496792620) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 1130534361507938372) (lf 1826911) (lf 1826911)) (lf 141304291885304)) (node (node (lf 14295670933) (lf 116554675683356) (lf 14295670933) (lf 14295670933)) (node (lf 1597507) (lf 9298113876334496874550) (lf 1597507) (lf 1597507)) (node (lf 7449927719) (lf 127552476479496) (lf 7449927719) (lf 7449927719)) (lf 3342667)) (node (node (lf 88859811120682653817520134) (lf 1117002666804314142) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7181279307) (lf 1130481580922486792) (lf 7181279307) (lf 7181279307)) (node (lf 69826438094895) (lf 17181212708) (lf 69826438094895) (lf 69826438094895)) (lf 95668450738204)) (node (node (lf 1062944631225090188) (lf 963862685006020648) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308438262509879364) (lf 1130538756333289492) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 136905775308983) (lf 11678277678))))))
set_option maxRecDepth 524288 in
private def p23828 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x140c73e852887ff0ffc38f870b8eb61c2a205c02900f5101e2058406863f0c0418f417f828e05fa770c14709f23b8275dc1471dde083c75d4ec58cd2183a3acc4e51d891c5e0a387588e231c443a887169daf133c27a85268eab153c33485868e8310a476b4071861601c421583448e57160425487410eaa1caa350c05b0d413bde23b84129cc31214730474d848a187c3a6473b8eaa1cea3a6c1a904da1b0428147438e9a1d0a26ac1ed09aa0e5476f4ef5802e033a2eec2750842177475f46e18eca1b841514ef38a6e131a765c50b1d953bc62ca860e9d9f13747674eef89fa0f2c19a4eed84d63afa2ebc14f0bad39562ff82888833053c72a4415882a111420c4eeb85aa07ea774c5ff08650cb6184832c9dcf142429f4ee588aa113c2164ee3856e0852252c4a509463b86135817e9db30c240218ed88a07051c2814edf8a92157a76ec4b90976007a76dc30304ea3abc75f8eb99d721be234bc69700f53b661d7832a9d9713847654ed7884e117a76ac03f015517be286853e84ff17bc263427b84f609fc161436186c215023a7c6e90e9d3b4e3aa872b095106660a781989da31be42c0871b0e8d3a2e0a380510a07140c7454ecf8a9e15ca766c20b0b013b2e1b0853c9d930c04014831e9d8f153c2c54ec58b2a193c2e94ec38d4e1aba760c1e105853afe0a3850502fd3af638f84989d771be475c817c8e731ce43634eb98e361b1275bc50f0cd23a6425e85908eb3082c0be443586160d8c3ac44338866113421a4e3580e638d275ac3eb08613ace2ca84eb098d1ca618487289d6300fc74a474584ea1d1239cc6e90e721492757c50108420cda756cea900a63aae39b869980f60a2e38d869885130a24157828a8063051401845778ba608c42bb4745828e1d12710c14704da06ac0bf8e7d0a551d1627c805b02fd0cfe185833e8d43051c06f826b02fe177608786c306871d14350426580da0d0a130c265054e09822ebc0731c4115de2ee84af0bad15d62bb84ad0ae93aa627b8528880f101c22f4ea7811a02a2752c5950ba93a8e17982829d4336f46e086231b293a7e2ca8e988c2f023406240ad811a02b2309c613096e185a0cdc14f0a2e066a74ec2ef1c591dbe3b786e785461bac3734e9b8ed21b663a886d89d33143c33486109d2f07f410281db01550a06308860f050210ba74ac08d01553a4e09980aa9d230fb42d0474b8eaa1d2a747c08d018d3a360a881db003d3a2e136817e9d13004c2634dd38a0a0cd618183349b3b374c3118d9c9d0f0c0c02f83369d0b08b41614e83829e144c2634e8180c239ba366c7350e9a1b3273fc52702fa39f62c687309ca700447294e7b83b208525fecc6104822ff23acc03d0659166e26386410b36117a3a9c5070a7d1a2e3ac868b0e3e126a18ec30106391bd63a986f482b705140ad4e79842a162a323c6390596191a73bc5070a79165e32085969ceb0c042678357063939ce2c581d9058539c6336867e8b2f165c22f403184821344018815c8d830a6436087530db539be0ec8091018902ce2e78656815f02bc00380b29cdb11dc19183b2818704bc17380c3028539ae2e585b9098d39a6167855d0c95399e17886728d1b109434686b08cb311ec32c4e658c7a195c32c859509ca131a2aac5550711398e31f85ef0ce211342d04e61893a199c72fc7630e39397617b86749cb7138c0e085409cb313d42954e5789a2056a204c2f50cdd1016202840908bd395628681989ca7005c0634e51846a0b0a727c5c90c61393611682849c971aec36e46758c7e19d236fc7450dbd3926184814d0092007a723c3eb08bd095e1298257058539161b08e3c97d32fac5f4845e9c871aec3994e4189de012419546f18e361bc235dc7550d7538fe1b28e3d8a1638e235fc0e105851a2634486be812b04cc04a4e3b8126031a1a0c30b068138e618583429c6b0c2c71a4e3182c2007a356ce310d591dae2bc821a8d271a4c35647078ed61c1a71bc63f0336144c28b86749c6b14641a14e33829e066a381c7031c631d9438e4e2f81ee03f400f4e2d83b2086a715c47708210d1e18583469c53386c24e4e27829e14640cd469f8e8a1a7a39ec74d0e7938962ca85d29c4718f432c46ef8eaa1bba710c51903311c3e3b2870e9c3f1a9c38f468f8d1e1c1a349c6931c3b1c7424e4e1b9bc61c7a346c68d0e213866378871b0d79385e16a8dfa9c2b14ec1bd4e138a7618ca337c63f0cdd384637787550e65383e09980c69c1b16a416586489c171b4c3a8875c9c13076410b454783b215ac0b181fc8a8b151425585469c0f12dc25e85869c0b12ac25685869c0707ec16181550452092a700c6910ebd37fe04b85591bf537de1648df69bfb05440a982c29bf7076410046ed8d821d4c3764df98c7a0b742b6865a9bcf18e46f34df78c7211d42d486488d4f1d6c3534df582be0b640fd46d18eb61b426f9c30d061e117a6f8c3e9084937be07385a3082537b61168deb83b20b641614de9825a11d409b4de788ea1922394c4eb0659163e35c858d8ea61b02066c58d096a163a065c0cb001e0332340c6810e5212a23b5c7490ed537961f584129bc71d6c3ac4de18eca1ab26efc76d0d6b1c9435a47638eca1d8a6eec0970401376e15382849bb30b640fe4dd78906121c4c946918d221aa2250c4830939127e2508439093d) (q (ReplayFast.packedGroup 6 0x19927d3c1fb1f4b13a40ba4fa385a211d42ac864a9f43057c7ce8f9f8c9e07f27cec15f04b93e6e1f5842e9f33178c11581790cca3a6e74d82769f2f168c12f4f9580d6007a7c9c2eb0cca3e466ef81429f1f143c3074f8d8a2a0cfa7c5c09702aa07ea7c4c0970ab208027c3c57f0ccd382e705824c9f0b199c38383ce9f070adc0fe4f818af22a3c05a8e9c9eff0ac40fe4f7d88da169c3244f7b8b4e379a7bcc2ef04353dde2f586649eeb0b947b9c5e30cc908f611e86e082770b1c23580a301de04ea7b8ce051db53dbe28a8efc82e313b40b84f6d83f607742b74f6b89ca17547b4c4bd0add3d9e08185df050d3d960c082149ec71a6c3594f6189c63d7e01d81729e7b06b479e434586d20d121b0c4e106c1392e0ae82431c953b8626f8ee09ebb14140be4f5b81c208e277ac0691dea047a770c5070c5614fa75cc06d1dc1135e1fe84d684af106c1338eb88123001c048825702e91d9603587649ea313bc7a84f59838205d27abc59904713d5602284ed04b205d27a9c4ef00920cba2aac08f0aa93d46024832c9e9f384418e4f2383e20b0a755c35f08811ca62678eab0a4d0e5e26783968e4701a406346ff89c20dac2204047808e1ca2220c0430e450e5e18f831d08d60fa41cb86ff08811c5e0e08f2289ff13fc38b4e4580e639120aec24302b93d3626f862b0a793d2e26d831c84cb142c132415d89b205727a4c0ff04bd3d1e1c185569e8b08b41434e4b9c960a627a1c069018909961b282649e8314640cb4f3f8696383279ec02d03d2056a79dc033048205720bfc05b04d605fa79cc03b1e6f13b40ba4f35806a0d340ae8e431d513cce11682f3050d3cc622184309e5f0b646fd4f2d81fe3792795c11301c93ca627181729e4f1aec39985268537392c14d4f2584660a1a791c50d09c63c860cc819702ea37b40b94f1f89de05d278ec4ef02e539f60338e3c9afb0a2413589e0877713e473e43b5876a111c1dd4d758cd235d2363c50500be082c1de86c68ecb084c3b24d5d9afa357275dcebb1cad3c6e2d984c69e331c7424d46e389361b8c38f4f17845a096a78ac2351d213c4e0f084c69e231ccc2914d7b8a1e35ea787ce050ea53c3628384dd0a7d39d61c78e749e17137c28486270a7d3c2626585229e0f139c1974e7f80b639fa706c0571c1939f673e8eae8e9f1654312874e9e0b133431185289caf00bc72b44d789ae0c7a75cc17f1d720cda781c20902f93c0601e84e1065535f62108d7c9a8b351406a8d789dff2a8c0868a869df3070c03280868a5b14243138ef08a57104422a83b286530cac19484eb0825128e29684a30a5535b639885229ad335a46b64729881a1ca21a0c06706811d463108750868b019c1a24eed824e104a76dc5070a813b1628485408bbb037c2ee4385870a025275dce111d5939f673e8eac9d6737840a04eaf80ae082427c817c9d5b133c2934e699d723afa6edcddb05f9395e1c88e749c6f18d42ca86328d8f1b1c6e94e21899a188c2964e0d9e02141410486c69af7381c3074d759c0e1d3a37dcd7706a235ea363c6fb0d8e05f26b4c1b7034635a23b2c513032d1d6e6bb834b1ae91a7e34f8002868b142c1a2475988d2126a140c51705011d4627c8e208e9b0d54756471189f21c423a4c4cb1d891cbe27c8ef88e5b13f475d45dd80be1772392c14f1c6d1c8e1848efe8e3701443a644a580b6129238cc3091d651c5602f8eda8e270c0c757464d80be3bb20a2c1451cad0c8631c8e68816718f40594137825a04da09ec12f0279050e0978142863718e43264159828a05620aec14502b904e60968138827704b409d4135825a04d2180c301063505ee1808320828304bc0a0413f825e04fa0a3c14702f50cde181833682fb051c0be46638c76198a332c63b0cc9198631d86608e0318e470646498c721922325c6390c95199e31d86668dd718943ac46b78dd61ada355c6eb0d551a76375869c8dd31c9439146878dd21a1a365c71b0d951a1638d86848df31c6c37c46ff8e921c02364c7490d911a6e3a4869a8da71d4436946e38eb61b8a341c75b0d051b963b286e48daf1d9436b44a98e5e12a237ec72d0951110638c84408dcb1c4c22046e38e2a11021c0c6ff07011b2e37e838085471b9415146838dc60a8a0ebc6cb03ad000e34180028d0b1a1400146878d0e000a780c50500be0efc19a4eef80b23bba75fc05f1d7d099618582649d2319047484dd380be374a2aac30d0aa9196631e8658818712440614031836600c2733c63f1ccd396e2868e5a81cb04c407245a18c821682338c63f0ce119ce31f8672832f053c0cb4195829e06521c4c30d071105d60a6817482e305340b84173829a05ca0c9c14f03250ca61848328865f0c2419745578c86155a32bc63d0cad195631e86548ca718f4329434586160d1211cc15304710fde18783f682df05340b7465b8c7a196a6f3c2d11bcd0cae184832a80e314540384e2780e6389a720c3091c8137e623d8df89dff0e941954205856e0ac414241ff83fe0aa41024efd80ce38e2388c1a70e213bee0338ee18a2238e276cc4e71db137b61798dec8d531aa415187250dc91b1e37486c69d8b06dc2934e7f83563b822f6c593084209d42f6474f8a1e3b12388c147041639fa351ce7d0a4d17b608785ed0e9e1a8a212c4410e22109277cc1ab0c42) (ReplayFast.packedGroup 6 0xeac8264695819e32bc80890470d2a404435e86890ddb01ac74746bd857a0acc10b80cb0d111a568088caf009a13742a786950ade15c41d581f90d3232bc1d585070a9e162c10386bd04261a2606d86888d7b32bc1d5838b00a62e0c06d8c39209e3d743768f4a8d33036c6bc4695995e40440678133015615b405443c9802a3a221cbc31d1c32056a19bc36b2011033e00290270082010c0108b8307921c4439f83370eaa014c34c839716f201ec06786950dea30921cbc005204e00fc1cb469981a62f42067c0cf0d321af23aac0d317b11cfe00290270086405a388c04d0e7e14340029027001a32bc26e854f0e223a0a39fc755000a409c005800d195e013426e873f000a3fec0698bcc8eab0f240029027008601345c18caf02ee014480b87551ff63ff45e386950b1a13fc0be8505191d2f1e010807a8eab0014813800b001a137439fc54f0a0e131c388c6970a9e002c00682ab0896161c3aa90028d2f15bc0538570879301340028e3f01b6326a067c4db1e7501366579011009a0d2476c9015019d05160a68041003d013602680cfa022033c00280d31d1e2f92067ccaf01b6411c64f404d81b6013480880cf028a0f2434b8145061640ec39f804316f10f26808804d01b6033c0a2830b079240ec0218bc68793404402680db019e0514657813102662f1c72487111af2329461c84d107912f1e7078b7981a62f52388c4e71d550516657904f000a3a4a067c0db009a404465780cf000a01b48238688819f051402680cf0d2f32bc15e82b31fee40b2067c145099e383c0698bcd019e0f260288710828b01341859011207601041e4807300ee0af41598e0f02890f26039873f07911a260698bdc8793034c5f0439781a62f1a0a2c21b025707447a040cf88ba114c22584591c1e2fa2026d01102560134010802901b64144657404d970632bc099804d01b602ac82380a9019e078c0fc86f3072e35e2067c38b1ff2413a026ccaf1706001406780af071601343778ff901b6413a067c041000a2e0c0f1804d0d7605140699028809b1a5c099805300a2013461a80cf17b10e5e344814482574044657845d08a6112c22c80d301b6306c0958be9194a411c19bc0051c1d04ae27b8b83195e04ac8278e93015e0084021804103c630642688f26825713dc0298097170604ac0148ed7099e1ccc39886ef0dea0c7419a833707160f241e18e93072e00147478b7898372e0c6578c8f19060eac8239043015e00840208c6b03c6306c76b8e4302894146749904f87560ebc637504d83f202c2801c45305660ae422c85a10c9e19c27fcc4cf063930965e58eef184931061af8c4098b738a43254c41874639025c1cb83195d30760dc8c5a970706745c19011182b01047fc4b83983a30548018b82970f31045cb8b8703562e2a7fcc4e903f205ca60ecc57209a01940ce9027035a3fe460e504d834630f2825c005006e409a824c373010d411e1d58e929dff083c1e58eff12ad3fe60fc8ff8a08b30e40d38c9ea087010c1d28e92a0830af41558133015602bc02081fca07f0d3c19a503d806e021a81dc1310266053c039801ea073124c0a15037994a13fc61c503588ea0b443254c11821a17ac6084f4180e63d02819c4750c9531060d281b9188140c635587610c951d563aa8e64a05f082c547469f8506068c13589c881e71a7c079502d8a223b1a815c3a30401404e2fb842ca0232edc808902700c2404c5db495992b202fc4c650299c1e2f2a813cbb701a2383c5f0502588620d02655cc7319560d34643500789ce00f41b690069ff300ec7fc5023823217fc14350218cee195a7fdc2bd05663fea80fc14f038d407663983591935406e08c81289ff7085c7fd4bb1804600a45d84c15835e06d460a4c5b836a316a80cc5070b0d405e639834f190d40561ad8c72a02703445f0501181ae2e4a807c50f0ea940360298336a017153c741500989ce401e1d1832a835306a403d4edd826204cc76e49d784da275a802c1ed14a91cfe09980cf8426033a378c73f0de20c72801c1ad171540062438fd6832f14340cb4fff841620027fecffd041a08246234ffd88ba114c2258459179a082c5f44ffb8266033a7fcc13102663fe273cc2bd056639e27fcc173029a12c400f4ff79c1e08527fac51d039d3c9e7938144816711e416d80b29fe7028c09c4ff18302073a7f7c30f061610ba7f6c151029e08527f5c1df04353fa62dd85cd098d3f9e2428f731cbe126a7f2c4b7095617627f1c4691fa53dce1728f729fc311a47e98e1f09353f7e1ed84831fbb11a47e98fdb9c3e1272393c0bd07b6050c356849e8d3b1a743934fd988aa113c2184fd782863f56356849a9fa70b3404e81388aef15dc12d421d8bee12543384219843a0ac410c4fd183020a227e1c60b1f853f3e0c08205840a085a7e6c51703293f2e23387009f930fcc0724fc785ae388a7e2c06b03253f0e08c82869f830bac24986669f2f039c7cb476f8c76178c115876f0cc93efe2ce8f5a8ed702d43b54fbd84560a441254f73890a3dca190c4710641382e2d78e0a9f77170c32b4fb9831a3a8a7d4c48b1f513ede3b08f7a9f6b0b2c2d786489f67057c0e34fb1845a097a7bac4931ee93ebe07f84129f5b05dc13b4e0b8596382c32446b18db21ac27d5c7630ccd0fbe1f780e48e1b1aac3864fa98bc2))) (q (ReplayFast.packedGroup 6 0xeb617781d91bea057c5ea83ad21012f560af82d903b207f42ac804d0392382429b85310a9e41ec3208f96875b07646fa803702be0b640fe8185024e096c1d6854f17a9420e00f80a50add42060e8862b19360984118822f007e41ec3aa507f83a2072483ec065033541ee0af85370a6218ac263854f0e7d41e66ef8fc0a0df0bdc83750779bea0adc12d4fcd88e20e4c3254d6d8d0235b20c9cfcd1c4e064c0378432a0eb182c33a4b4589222d1221cc439027141ce2e4907181fe09821d6d047075a0982837c5850b063e5a836c16504b541ae2e78e789f0f123c7c34b33922617d4599443988721992834c11f0251419e08b833b08652d1e6f08491168d2f5615782b717a9419661290639bbe05027b3cc251ece0502830c44508aa0ee282fc1531f39417609181c68ed73f043b59038a0b7025c82cc64b1c021cb282bcde30d4e11d4396864b012e15647974f899bc61a9c16c847518421cb432582b71f11415632181dd0585414e16c816d0b8e0972828c48b133939862498e60a09f0184043504d94e23a24488504b911202ec464504782da171c130503f84521b8281ec2e7028540ee098822f1bd540de23a82d1205a04da818c16b01f6098277ec0bb05ce3bf2064c06b019140b67008de695e323842fa8af0a053174c12f501d911223de24888f6a02f0adc10b501584c230f420a5009820604a2801c2d9056e09440fd4ffd856e0aa415e8f129ff70adc154825c9fef03d400f4ff38242097a7e1c3a306ed3ed629d86349f5f08c42d048ff84ba097c022817290b3216442e84c688db168c2e486491bce11b447f4f9d845e007a7cbc2d91bd637f411884c69d5f11dc1918eaf081d3e4e7c986a49f2b0b3c23a90311d113e4e6f081429e1318247844f77842e3d7410d4f6585ee18fc30486031e2737f478982c29ec330f41bb4f5d80d606627acce6f0c2e37d27a5c2310585398605d81428c2b12bc255861484c739841314aa5858637f40ee84c6931f263c55280bd12b53cfe55d8b450186269a4c7c0bb017e263a79dc043065d3cd61d583e29e4f01940c94491817a12440a14f1d8b0a131a784c603098d3c0e0ee8f469e03379c07385a308293bf624681429d77160c7a34eb3821a12340a04eaf88aa0ec2751c0ff08293a2623a8fd29cf30c8c20a4e61856e080a71fc5f30bfa131a706c15f03a137c60ec81fc812304cc0484d9d8c763982393c4830e4d06a602881a889b7136c79a4d9b86ae3aea1ddc357077535162408df0995f13d47844cab80a640fa652c2f51f85327e2498f9299370b647ce4c8f80ae3c0a0ebc14903ad0e0618283808d970c143654c83859a11ca612c4931849122e172848a96f30b6c5bc472d85a21cb234cc0670d3131f602f8f5c98ef018470744d788da3ed21b0c50b06c100ce01984d698df138c7ac4713834e3aba02ec05d0e2531ae1e584fd041a15242c04c479b3a18743108d9a8d4709543514c3d80923c7261cc1c51ec130d61b78f0098630bac6f08763092630940a085df020610c2239c4731fe53096175866498430b4423a86a71bc604dc7cb8de69837168c3128de7050e1d5c0818eb298330b6c07f85cf04bd2fa60c08ea28917122c7bb4be588de3f4a5f0c4931bc21d8c0a0826f0cc917d623985f497b317242094bd5845e1d525dbc4810eb11a365dc8bb708bd03ce34681408113022401580f297a3121c31d849d1cc21c742bc8de11d3a02d40a14bcd89362f2e72f8664978f0bcc7b24bb1888611345c1c5c91f5d2de62e18654904f0adc153815f03f91d5610b821b011a3e5239fc2d91f060972396c47502711c462b686588beb027c09c43ad8b6e131a13fc5f504fd0e7e1cf83ad08bd1af6272900a8d4703847ab469986ce40f20a2c13102660512344c5110b0d17de0028e38872f1a8c0be43378b0e17dc7c6415b8b82195a026c04d17261a648138e8f0d32409c8258caf0d7a1a241a48e93075e04cc05481e30716411c5c18337072e056a34cc07f0d1340448258caf0266411c05486bd1db2078c34c8edd0096019c03280611a8a1c4465585070d111c4609980a903c63a4c1c58b83072e1c4234cccaf20963b6435e90470e5a1cfc0438699061640ec0e446999d2632bc09980a903c60e2c35e8b8319561a646108c77072f136c1cb473fa0963a4c6578133015215940f190470096019c03280611cf21a22396d04b1d2632bc09980a90ad6150403e8caf20963a4c09980a90ad614f477e8ef90262114c15982b908b21cb400f873f0c5210b4142811f0cf61ebc42a8827182221ca39fc2ab05660bf2396c2ab05660bf4657813301523a4c2b5853d0262114c15982b908b218a42168285023e20946038c3d04d609d4632471198d631bc6188e0d17a91a6609980ab071602a40f18699099e0e5c707815a8d33383c19b4397806a0e5a34ac05f0e591a265c18695195e04cc05481f90d111a5622e8453089611646238c7d194a323c79f8be88d13056c19b80cf0d72163427f903701aa2f3219bcc6f01aa2f520adcd7901aa2f2a067c03509b6056a026d011009a0d246578ed9203a32bc0679046809b033c0269011208e32ba026c04d066e036c6414337a0220cdc7478688866f01b4344404da02232bc02680cf0d2a0cdc0138699195e033c35ec13303f202a219bc027005204cc19b8bb11832) (q (ReplayFast.packedGroup 6 0x97a47fc25d09d223fa7c2c0911eff326c55c4f278bf20a1a533c0e701fe3edc5334edd88ee0ec272ec5150c2138b628b86109ab31a443b64d4d845a329264dc22114e131de8168e8886371aac18d49a985ce0ba44d44c1d825a1aa260dc44308212f5622b844908212e5e35282e91bc239825c5cf8716852d1e283909e961717941f480f3891a03ca55ec48f1f091cd639e873494030184032821490cb04547dc46eb856e094c0fe409181220b64432815f0dd60bbc0ec82fd1f4237d40fe82310ad215b432782611d623b5410d82150036402a375c2d9012221940af8a0105fa1bac1168c9b04b63e842dd85cd03ba048483e818910b11bae048886505b2280417e815f157a15b43278ffb04c21bac6fa4abd82be0b6441381fd0e7e096c0ee85bb0b9a049c0e381d10a1a0f247194a0182be0b6415782b105da096c7d08df50e221bae3758127038d24be7bf82fc919312e425f858690cb2844048909d03b20b6417782fd0cfa18f44648ded009a15640fe814d02da24bc0c68864925f280458548c9812242740ec82d905de0bf45a386790cfa18f44648abd04622e2c2898199001e0054497900b1e5e07f405582531bf12e2e4d28e9d016a2dac5b78b87993e178c5824b4785b205ac7cf9030957b269483c8b6e9193076416c82c3009a40442ac904103fa029c0b68abd161623243d54b0b9c121d4c5c34abd9402019476e81989403076463b821493c719e417e48c98a1a4292450c5df020641920bcc2d10be9024604882ef02f11e1e0da81b9034a360a2dbc5791f8105e604882f102f106561688de882f3024417682b1055e0b640bc819502be37d464d81fd04b613940af8e270dd615941d583af024e07441ba850d1c6614f42db83c8832b02441768179142206547e28f270a1a0be46a646eb9daa003c71981270a1a074235ec3f10be216dc7d7417981220abc0bc82d902be2f540e3446d8c5619fa0bcc98f02f10966092843282f305e484d8abc82f32db404882ed14222c1416f82f902f2426c4ad88c904b240e21d6c2eb0926418c7e0409193c61bac5b6809103b20b640af81fd0ab201340c182fd20b637d40a78787075a19fc31f8e8f1bd638b411886bd20de098426e812703a1024637589e308da063404882d905fa053c33f863f10cb2174843446d96da1bac16c82fd114202444f181d90cfe18fc23681991eee0054032892f20de1d4c3d5cc1d172e06dc5c5446d8dd60b6417e867f13c62db42c285171d3a397405a847f134a11b40a182e3160911b635790831221024616c86eb05fa19ec4f1814f16da02440c6818f08da190c25f908688db08b482982d908da0a1c090825f0b6e131c3d5878710ca0bac2498c1a88db08b416c85df1ab21eac3c3908b10c9024637582d905fa19ec4f181d916da175c048821b0af2144c0cc801500de01944978e070b0e402c32181fd140210cc5b78b0505ca2c2c3b687630d6a11b480e4b0b9f824142500c61902520944789845908a610ba048c9e30bae1bac16c82fd0cf607645b6806b1eba12ac28b850d1d1e07ec0488b0a84b337842364091818e0244500812904b218c2048c017023e18c4048845708a210b2500c0b5024a10cc4d28b5f193e17ac58249e385b20bf483b82d90dd60bf45b68b470dd638240ec8215211a2db433f863f0b0616140ec821500d241f403080151c1222844978753170e3e5a497c005001e0b640b681fd03f615ac05548a1925e278c4508a0105c60b4424890570d5d423633f81d905b218fc0638e0f1d1e006c0fd816d20dd41e61759078968f0b6417e908d0cf62d1a846c22d050a428c83e4b47a11a2c2e4d48b0b122e0b8c5a3846ca11b38242bc908d08da1d8c7e089a4a11b238444482e320f1420e1689056a0fb08b41415059812e423a825c2d108ea41627acd02d0e590c6e3b0831a9a871d8c2454d41824a071a375cb6d05b20bf4841909d02be416c6a0822d030e326c16c822d04b61e1c09080fb01fe03d41438e8d0dd607f26a0c15f05b20bf47138d4103a21434719806b00de057c16c904b111223847ac8c9b04b6423431580ff1226174c2ca8433120e04342f28d429eb3001400782b70462209c6fa84dd015615941e44d419c4e41f40328f592096222447081250866241c0868d40a14f2e340db8b98a14b14fc846c2d92119420e16c82fd213a41de0af81c720ee072282dc15f05b20b4482d8c9b04b6168c0738de71c0237a282dc47505a20adc4138df50ab2416a83bd07702be0b6403e8085024e096c1308153056e08bc413862b09be37d429e84b9096a420a851c22d05b218947f9446d88ea0b4416c86a50eae37a4396846d0c96039c04b825f0ab20adc10050a18ea614fc84fc5090ce939be73786170401427655c909b8446284283bc15f05b200e401b9076a11b05b426f825c9ab308b48464d4d931e33746ac81bb1a99422e1758493211505e60bc8ab89b0b1424308417982f236141498b6a9f6f0b446f486ab1f6d42661fb845e82f305e45825097891a0bac245810d20c542561748fa8a12715fc5a1509181ce04a2847c6910e5942368298e3ea117199461087669f130b447c45089806e07ea843cded207604cc0269011003e15640539040a0f3076410a8e09016a15e483c9038a10b143410b508184360854289907b80ca06625eac12704b5) (ReplayFast.packedGroup 6 0x29c0fd50b385e2421e33d82fc887310e45b7459f8b3e0fcc11c4f8b8e5a3e2c125507785ba15b48168df89d370bbc16a9076887310e45084e43846a0a125c3c18105e641e2599c18105e638221fac3f50b412bc669b80d71a0526a6042853c930b390c29249179aaa034c67e476b8472167431846d78c8208dc1614663802e002405544399352048c04882ef210e10e446a888912260814175907911c2245c0bb822b05223a6c6124439a10e0b5481c82ef012242cc33f8ae103b20b2421c86630daa1a94599827115e11b566f087630ed5198e1648977134e2614172822b0522178c2fa86a50ec61b5c33182770af205dc70444398ada37e46fd8df10b46025c0aa8b87059225dc4d382e504560a442f1824b0d9e1b543b186910871421e17782d5215a421c5b650b3840a26925c5c55902aa37c24d4cb6f157226944d48e610d6a1db45c550b18b8237e26edcde91bce039c6ed4e01a0a6380426b473582c202040e8455f8e6a157a857c14d029e07220adc47902b5424e8498b6ea15b19f417e50ab82c2029c0ff5093a1262ae2852c037015509c62f182709eff37843b18f911f8202d47bf507586920f927d6c47b20e93dfe2bc821e84e30b94148822b025e124c6128c9f0ede1da405a81d30db23eb410a4123942209c48528f7f0cfa19e44d28b6f040a048a854c5950c2142967bf827121470b5c81c50758ace16fc3294f1b85ea41d232cc47b0cb2195c2b085671e35427e17682fca11f142c26350178b2a3f94308447384561aa4239427184e22db2108c181178e086415b821084e309c4488420585e6060480b86b50eda30947e085df0af2081280bc2eb09263e440a080b50206423c5e34ddb8b463792138c27114e1326e09f81031fa22fa4334901684e3326c4d282711609326e1348ddb1935423e15b8be89bb73a243558761211e0bd42fc867b04422ae40c08dda99373a243528c9b134a2ae4179908316dd1ac616886b0a13b08cc5f4509b83ca1b82847d0651bee2daa134c269142142360c6821484d309a45b6508b83b237ec0fe905780820a56271817484d33f1482b82fb213a09a417681d9211618fc33d809115c224445b582cb052a37dc2d4875d0ebe1b4c348872d012e4044701508ba13a415c17d826905da421a1bdc12706f5421e48889a520ee2dba82bc26905da415c17e50839bc21d8c7b382b70ed541de0ec8dff0ece1abc3b5506d8bfe046472a8f41086541960488ae085470b4423a812d0c721abc35a8de30c96379c2ac823f0402074c151506389c607fa82ec6ab0ec237da82dc3e51af109a6134905785aa3f12569c48f15a517162e28634a0a70b2423780ef026d382e23a80ef1c1537fe16884750d4e378c6ff426996da09a4582476b85d61daa134d09d12223f148288de104d22692759c2e31d65414616884750d4a1d5c6ffc72d1bfe192a826c6a7026d3c7e0248f1e8d631a9c6f18de9048a379a13cc10d091a09e43588140a07f137c2ea503985de0bf2818c5c5098d0c6e23a82d106361cb2816c20103fa010479b50218032002c055501d836206bc6794ffb861e0c242074f85808200fc12d4f1d8b063c7247fc5130b0d14b616d88ff0cb5048e4d28b8716dd02467c282ef02460b6c4f18f8505de048c16d80911ff608b45f48181024a048408c82851fe214b412f4ffb96de3e1409182db05de0bf433e89a5170f2dac5a180bd170d3fce00d800d015102460488fc49fdb124c17581409fd70b6c2e784790cb52f861758be09f2b049c7604f9185d640e27acc4770772115420b4ec18c1200ec12d4d5989c6137c1304d1b8af202d410c4a7587d629ce1918e2a94cf13942b842118cd2084245ac151029e085a33ac4950ce91f7e7e082eb09263e42332c21b0dda085a330c0c71fd9182612d8f9f02e5180e27485708b6f15e433044f18c863b02108c211050909ce1f584770646103a138ce890d4a3784134c48f1685079e3b185b70c760b8c0978de10ec640e413980b50dc2074c10d41239f0a024416981e7045a3f145f481231ff6168c7f9412385de08b40c0828517d20b4c17e87df024619fc31f86690c06182410b8ffd02ce41747cf412385de08b40c0828517d20b4c17e86250c52097c09181ce83cf024413482711ff62db4582891116d641342d185a70c720b3c0968f950d4a2d4c0f382d301fe269412f82e3207d123e171849084d313c41348271013a2442138c09114e109a61698f8505de0bf433d80911f8a40447ac85a314e22db45b7885d160a244431c904d059e0b940968f950d4a079c3b186e1091608a45af825d0d7a059c5a1848f0cca09a41388baf1a360614789427385ca124c6128273028113c61698f8505de0bf40488097015e356433d8fc5203a3d642d1902d1d4e02a47f6821b003604cc04785830b0a3d2c263816704c222d45b6891116d6169c7ca8b530ab211dc19384f1076214e41f248b594ea29cc53388b49ab302447c282ef204240b475380a91fd615e44d28b6d16de41346ac8fc09e9719047a5502d807e01041305021812e02442d18f599ff63d6280ec2b703be02a401f906c922f244c47085e3122d3fee5b68c7712213d6653a8f5911693f16508822514e13ee610d82150a2606627d7c2db0b864082723c4771c8d3e861f9845e9ecf124c1758de10ec63d9a7cfc25b09da)))) (q (q (ReplayFast.packedGroup 6 0x34da762c34902f63b1287ccd031b760d4c6e24e879d0e36ea87bcd031b5e0d646e250f59a060d3c6d74e879b5e0d2c6e24de59bca0cfa378c5051d0d16c60e28c1489ab0e5401786f109a9129e2d884a702fd43ce6bc8dc11ac6420c6c550f183d6033a6cfc6291b3d43be1f28dc4a1db0f946cc50eb88aa111c20750e987be0f7458a4bcb890a2f2a70cc477081d24be2ff85d682f705ec31484e31b3e06b46bf431585aa24ba0bdc6290c4e14d427184dd09c214dc87490eb0992186c4f98daf02f6282418a8d7f1baa367c2d7829a82f736bc1c583f91afe37546cf803502ba38640bd50eb93f6373c6bf8dd51b3e157412189bf0e7e276a14dc29b02b943a629b862709ba18a450a82d70ca9098e16c815f04c5439e23a84971c36379a872c22d1e91244e33e8912a1970bdc3374f478ac23d1a835c2eb1f513e1e16481369d7703fc83543bb834e0eea2dfc2dd0b7d3a7e3128e9e97a3078475d43f585d23e1a15ec23707e90aae15e804d0ab20aac10048b585d62f423aac8b50ea91dbe172876e9f330a3c7cc4d7d820635f22f6c05f0bd9316e2338c5a8daf04c436b4fab85c60bac54a4f3b890a3eac24d4cffa1963cec67a835719fd438e4738fe7124543861678648a1bf0b3409c4ee982323ba286ec485090e24da795c0f51e55268e24284870902268a197c4eb065d398605d8e60a1b7308439682b71bb940f605d903c8a87407c2a150ad81a6034406a8cd299a3036c06c8cd09a0f42b424e4cdb8a32131a66ac4870d4a1a9c6f0871f0286035424e44e799aa336c06b8d06875f0ebc2735029a0523542866d0cb19ea433467f4cd581a2034c66a50d988aa111c20950d785b6196a5e5cbcb09393eae7d5871ca1ab067c0d78ce8a19f053486750d3856e08b47bb40f9801208bc07c86089f0702ac0b58f831f0942fe11890bea14f429c0da81b918b943463498f90a197432c6d3834f1b69433e0a881fca19b0d3467b50cb86aa0d6c6d050c98ab20132795c3f31e5542660f58d78a0fb046483e49eb87be27aa6b3c4df09c60972679c2ed05de389a476c46908ca118c4764ced8bc6237a375c2d90dd5339e16d8fe90cb52f362428bcc8f0f1e1c67681a7036e339a676c78719da068c6794ceb845e0aec118909899c7359c675819f19c5359e0d781a51acd407e0a6901ea18f027c43c50c5890e1a4c09f50c38656002c2634f5f89d23d7a795c22f1e553f562438fd5027d43062e8825c91e7119c234846511e542fe2de8e90954b0b64552490388ce11a42318902a17b1a9c09c4ff7807e3fda79dcdb11b7a0d5467c44e789ce3cea85dc4871c5142d6033803b010d42b63568140a13b121c7ea81409103028404e8880a10709ac72550658076413a828c481093540ce0b684df0e7d40c6034806b20f93e766fe8f9d058540a606980d519f13f5e25b84ab0ba53f16034806102513e2e24e86ad02853cfe0d38c7c9cc30b9c8004e03890e380a4f5c3dd13d5380e1718fd68b2b097c2ca8de99f3e40a25c5c6e9093d2dc60088005020116d62da9030968b01bc21746d985a21a9c6f1872d2066025c85d42778db209da4bbc22b11ed045608a818d051109f617882fc849713b42ea40e384fa038a091c9770496048a584c4e902ea2c1e0038005018d2be600b801101892b8e11c82c28b7f15a42df865495a70ddc1f249a9839226a40e340e381c62b262ce823884f30b8c13c4abb88f2103a546c1112139269e2e48f4882472dbc048812315c109a61648270824724444bb81230e222cc416485f50d4a378413481d905de1b544d2426995720ba44d34123824609a24d3ce611349263e1748e6092ef048c7e2496b85e6420a4adc18f0511245616b82ed2159244e16b815a82470674091459b8a2a166a47bc1d5058e1a0a126c6af0da20932450c2f303020bac2498be911420a12388c2dd0e2123860b090b491ab0b742d986568cc30064009866091130b7416143b79dee04f622a8477077204f41db46cf89d61762323c4e90add10e6052820285c3006400980c4827b0c8c1f241238872048c09e867904970bc4151413d824610e409e8a1105aa0244859897705c22354489891511c222242d4822b05220b8c1258de111ed092e16586cf0eae092c5c5864685c325dc16a809112b62b8c4b58ac905c241424adc97705e20b54859895b131e2dc41488b08931f41446f0898f05222c124adcb6d03b218fc4d385a91bee1d7c348872d012e40444ad49a7a0a237844c7c9a7160e0b8c5a2497785e20a8c0ec82d503022f1c59986691fa20a1408a812502a608d40638e8f1fe2006c6fd84dd1e3904f621c82f1024604f433c82a385aa0bf209ec439024604f4151891092b70b2c70182010da615643ae864685472db4151906485c3378456942a385a218e409682d521660a8c55d895b151a16a46fb822b05c60a443ab875d0ebe1b84369869103a63e2a151c2d10c7204b417882d50c7e263c3968de9012e404415185a91bee1d5c3ae8de10da625dc170822b05221b840e98e0292ef25dc173849115f10a8e4d382a31e7d263e35286ab1bc2263a85dc55903fd42e62cc85d4827b244409e9064931f1d846fb8f3e85470b9c151413d8872048c5b682d52166380455c898f134a2dac5a982e71bee1d5c6f08efd028604f45af847f020642de3058eb4a16b) (q (ReplayFast.packedGroup 6 0xaec22b8c75069e0e6414285890c1e14ec41b881b0bd610b4418460f85760ad4142819d0c7e30fc136882f105217841884589857e0ad462687f5042e3ffc66643998732190431f85058c1e046430843119cd21bc212bcbf318b2016c0a68b9909c60c444058257171d0c465c482bf056a0aec2848507050a2e8410b85891739095e1888c2d17222e243218641098e1d145d0817f0a0a017c0ce86410c7e1fcc30782570c211fce3148ba48e8b2e2432182b50c7e0aec2ef828518761fcc3a24c3b862205fa616c6430c820c2c8474ba98c4632d23a6c4cb0e99008e01180251751304e28581ce8feb18fc46447f3857e0ad431f85790416085c3f988090fea178c29d886a97e7016c7fa4bf18e6e0a2c2054bc5987630cc61b8c411889208631f86888e8b161c5ce440b86b6102a39cc4cb0a4918866568355172905f615d82b50506016c2288457029a073c271817d0e7214c4283850b086e32e415a82bb050618843a282bf056a085c31f8c37192209b45e24745857e0ad410b8821180209bc3a248218c7e09b44108c0d178b082c5488a8b0bc22a52410c26d0e8b10845814621857e0ad410b82bb050630bc6018c5518be09d421086208e73053415d82b50506016c0e784e302fa190c320880b098e0c2c15d82b5050605fc39c853b18b230fc185845108ae10dc604863f04d620bc41088290bc232e239cc45108ae0c2c21b82bb056a0a0c31f881b106220dc394c5eb18ce31341358c1282ff2e54644834f18e905f6321864108a218fc28486191fde131a02dc19d037e016c1a48729024a05fc7b7817c8db731d41ab8c9c82fb0aec15a8283057e1904228863f08ae2e8c21781470c26186430d850f042e31640be8c37180a3244135902e82fb0d4461f85f702fa017c32684ff181905fe394805b037e067436d8ba3028e05fc64446db824a016c1a4845108ae4092310c20b15151626136902e82ff0d4461f8c59197217dc02f86210a0605f62658738828f32241a68c7480b707140df817d033a1b6c2c68c5d1886016c0928c0a80b7190c31f805b02fe09ac27f84f3028e1644660417d8db616340ce86430c7e04945e284f91812016c0bf874502fa13fc62f8c67040e16225e2c1bf187d2f0e3108c588db707140df819d0e621b6c656480b8c8619040a6830909de131a394c1c51959164610385908db7190c22d82c108a211240a686db06161ca4277859b18b21d2e251862119711ca6321863f0e52314c76b868918bd1ca6185864308b61904160845108920534394859b098e13cc288852918fe32043108e588a53133c76b85290c423332394c4e909da1ca427c8e2118951ca63a48f05198d1b6e321863f0db61ca45d1880b040e2f0c5e2874b0a1e161a5e2cbc51d5a31b25e2c6410c7e017c79f86c50df21bc420d8bc509461d4430d8f8f19012f1602f863f099e1294397861b1af632e25e1c63d0c7e315462984a50c3619fc6344ba389ee13e461b45898a1e1622405c63f01991d2e61b8c33189a188425247298c8619040a6830909de131c2878729185e313431084a28e53322436ec05f18b21d4465c46db991232cc27b8ed70a4e132c63a8627987e1b1c2fbccb1200e327226cc1a700be0e5a02bc057034e08241cb44a780ca00ec0df8086894b133c1a68ea88397141c28981ca880f189c752439789f20e5a1d0c63f20dd0cfe24384671f150a6e2438c5a85330b546ff4265805206ec27b8728804318a476282990042070c6c740218c52008413290f51b750996314834900420a6487b8265067e38d467742998c3618a43138d9f1d8a008414c83491b5e37546e2829b21ea340c6dd8265067f034c6ab429b833a07146bf803502ba1ae42c6829b00e236ec2828c7d191e081c0658d568537420c6b24299833a0d241e990f71d0e07140e180711b1e36bc6ea8d7f1aca00d4135805b02ba1ae42c684ff028e37441048eb91aad00867628629053600846c781c31c8a43e2010c6290536008487c83491d8a07140ce8d9f0c4e37546dd8d7f0486136414c86b90b1a19340928d648533056479e81eb1a6e3b646e740218c5232ec314862707323754010834900e23594762819d1b3e05ec284861b1afe05347a88e4107f20a641228d5b067e0c242f884290742131a14cc26b05321b6c203858d094900866cf8629069201c46b2826b1d8a06740bd861b04861364010832d07f20a64203c6dd0db61d2c2c684a687430e0c20340218042392a1ccc62919790cde135880a85370c241a4817b0a1218a437f829b04ca0e841cc82b5055a190415f864317e60cdc26390c3199e05340a783a3040630b4628821f199207bc10787ce87330a6c13286ff0c520e645f880d31746019c813439986920a6c1cc829b069214242fb43a185361bfc31483a11c8a348a1d0c6ff0c52367c1a4829b00e234545e186271a762f14762819d0c3609ac1cc80210092392c68c43999a5605ec3138509065a0cac1d08399080e3792695c4291f190a6e37f8ec5033a367c313862921fa3afc0e29007053634ec6958d191a72348c12184d903d6056435c858d0c9a049468a429b9d7e3b140e28629053600b46bf429b9d7e3b1431486271b3e067487d8dd50c36090c14d50fb9d8a07143148d7e9d7f3afc31486ff21f53afe3148d028d831b0475f50fd8dfe070c57850fb81ae) (ReplayFast.packedGroup 6 0x1440178295031631d462c81b718b22dec26684f70c6e3c1439987310e6e1bbc37a828b0066013c5fd81271729013e27b80291d92013c8068cab063a0fa4244837d08d6109214ac02f197232d427682750c4a32f2137c9f513de16bc4ec4265884209bc4f0402f98ea062c0178cb3099e0144321863f18b2099447f8c3e84cb017c397402f831631d42678265095615e428085df00a20094321845b08a2112431e845718b20a5460a856f0d1a0e2c01781b71e9e14a214ac05103162f0c6588caf0e62316463a84cf08a20cc42ef8457085a0f4c01281b70a020c0c31b863d0c7e285c50a8a110f8a282c32f8467092e10742f3871d0d0215242a68b7d0dc9062e0c58cac84cb14042ef818b06620c0c028845108ae32b463a842d099e099427484ed196232d42a485930c3a148c3998ed30c62219a132c4cf00a20094321845b0c821144224863d0c7e115c0a684c704ca32c460a856f0d1a0e2c017831d10e6215437785e11e2109962a4877310e621542f085e71ad9062e132818b09c60cc401286430c82114415a863f0576115c0a682950bbe10b414b8275196a316430f81b5143228343e585eb098e279c2868284852f138c01286430c82053414b4399836a316214ac2650316138c01286430c82053414a82978a5e131c62c81b50f910a5627180251dce32e213ac0250c8218f47aa8bd50ba5099601284e31db6014415f82b51cb6085c4f982231531092e58c857f163d062e5ca84e30662009432182bf0c82114415a845700760dc476d9065010e018c253821f0792142412540658a5e131a028c06500a20d240c58f5102fd0706012845b08920ecc60a83b0831707040c58025008a03fc14a4209841232220e0c18b069200940e0854484132e541a98c9c83830194028802503823c7c0bf41c18892115c5ec418b8316019402886211915062e0328051172a0d54644406580a2009401d8065052a3c7c0c581471915062e01280651e3e00ec14a80510316051c63c418b869a32b20b4c20d154d019615a816900c2018c032801500a2190c15f8641057605340c58bdb186e30140e08c8b09c6131c10a850904120a3464b8275150e02f44a941c182d2018c0288c0500ca30dc0308bdb004a0ad415d8c59035609ac1418929017a277a0c5c1690476018c032818b18b230fc0d58c090c9a09ac36186df052d062e0b482b500c21144031806500a2009415f8457042a062c0e085090a0e092e21b82b505760a341258c01181a300c5e482090796068c4e6424b84ca2f3c5e9824b17dd09961328c2f189a3124210826f041a2a2a132ceff18be3334125c1a3084235f20e0c2b5057e08545f38c430412302c62182b505761a7c62e418b82d200543218641029a131c2718cac82d3009401d80ad8692021a028c34900a202b202ec1a704162742028c05d00b6014463c805b0731014602e834906ba05a40c581b900a1062e63a8bc308a20c2c0a684490c86116c16084ef02fb166c65c4051866200940a68c75187a13bc4058e4103c601ec2798511071605f4659880b09e614940288e410716009461e81e30e661cc439d858d1dbe0cc427f8c41196105f65e28c490a92157c39c416980ba0c2c19883490c86116c16084510892053426485210996147c03d859b178a31d401282b505763c7c7a885050b920a1462c8cb904da279a02ec05d06b60d24056c0ad1729014e5ce8b89057e0ad410b81a700a502b601290b480bb32b402dc14d09c630b2029c20b139100960be8053069238d40128c8880a705a4012817d00a607046458c5500ba016c0ce86410c7a02b40c58e0d0496128c39987370dde0a2c2c4804f07f230142ed812119260ff45fc424b8c8218f430d86230496324a0c5c169004a014c06b8bb50082034c7538bda815b05a4012805302fa035c5da804101a62f6c02e81c11916133c62a8029033a13b40b18c93015a188c1c58f4f094505a602e805302fa07040ce814d00f613b40b181690316035c0698bbb1d4e2f9a0c5c0d701a609940c58c5884cb2efc7538bec809f013c205418b8052188c25187330dde3fe41c58bb9015a2f8a02ec05d00a600940be814d18da01ec0b1816901ae034c5d98ea717ad017602e8053004a05f422882bb08ae0534277880b00f606140c4818b0a2e321421680d701a62ed45ed83a51d62023477a80e51c9101ee32186410616336a02ec0db00a7016c5ca402580b62e54012817d038232b2012c17d033a0d54132880b0a2e31643a5817d04ca202c28b819d06aa1cc437a87370516014c03d802500ba04845fd405d9812017465c426586aa0674362826518a63184376816502be1bc4252861b035231a2378c0290e661bbc7fc838b01ae034c5d780ad17a5099663a835500a60992376c4ed0c8218f412585db0c360fe42528e110b111b160be86c501ae2ecc06986ed17ad1b160ce835500a62fc427b8f0518b1183e320863f1cb900ce1a680328c07190c31e8dcd178207e43014589899e0d6c76444ff8e2613fc6538c851d722f7a282c4cb099a331c6548c4119250e6627780d717763aac06d8ca082fb016c0e7817d0a62095e65e81a98c7a18fc33f417d829a138c616825718b205f402d86430c82202c263839918da00a40bf819d0c8218fc0d485050c5232620d4cc37192e3a2c362828b03510e6622882b50c7e))) (q (q (ReplayFast.packedGroup 6 0x19406c8bb480af00042778029086a202c027851708a2115c2168b410c7e2d340198053031e2bec2f580d90c05014e1118aa6809f009415f82b5009e085c029863f142e280c4e8857f1965014e0258048809f00042778029086a012440580510a1e322436e8c3e8097069c0db8c2e809300a4000804906de32b2024c001004a3c7c7a880ff055a0aec12f85c90a8a32b2014c0290002202c2778309004a190c22d82c108a20ad422482bb029a036c5c88b8d00b601ec2cd851117322e241428ba104da014a014c33107a6000440580490a1a00a2024c0011016012406d82bf056a2e245cc8507042e2e741de804a8093014402480db17122e740d386c68093036c000880b0a1e01445c48ba100be1d445c640338002202c2778025029a036c019804900ae013c5c8405797320afc15a807b0a222e245ce821700b9013e0128001187a156415f82ad0402014418484ef1016036c01980491732132c02b808d09e60cc402c8b89009e069c26c850f040e2e8438a8f4317010166198803301b6012400083d309de0c2402886430c823a0c5ce83bd06f22c6202bcb990c860afc32082b516fe015c5c485191d062e445ce821b02fa05a2024c025000230f42ac82bf055a08040248063063901260128001187a156415f82ad04020ad40248063043605f455382231405012602c804919210166012800106c642d2024c0330ab200940008c3d057e0ab4100804906c6322c032805914050196000804906c60f045ed806380c23a3a024c025216a083a019c0250002036c40584f30092014422882b50c7e0aec02d85070a121434027836f1ea2021c83280631d6a0a34032803302fb0efc1de8bea80cb2c5c58d8aed212e25f2027cb91173a2e242a483bd04163b446e9402f885e184a014c37900a2009485389f28003000406d8028800300a41e981c1005e0afc156814d0002138c02d8c6d172230e40c58c8d04020e3c0278c9116420c0c0be404f8c8619042838843098d00060178001172200a40178c6d1916062c646803b07a607040288025009e2ed40328c3707763a545ed4065805e0094028802918da322c0c58c8d009e2ed41e981c100ca3244181828b02fb0f045ed4065805e0094014876501aa2f6a027c4cf09aa03440278c910eca2f6a027cc37174605f2000c00100ca013c0c58643104233120c5c02907a607040c5417d834e366a027c029004a013c63d8c1501b22eca027c4f500520144267804f0a461ccc3778e57004a116c228844908ae0a52027c61b009e0c2c321845b05821144224814d196232d4274861d02f901960008029004a32fc60a80d917750006032821f195a31d40a6800100f613b401480250622332c3b280d517d90c460a6800100f613b422b8449081e00a41c783d303820c441fe812717f50c4601289f904eb06dc62c400180520e3c1e981c100a2009413a8c3f034e13e428884cb0c8618fc29387330dde39d40008591072d09d662481a713f5087e10f802880cb00a4032821f971e0e3c1e981c1004a429c4fd406580520f4c0e08051004a00ec65684cb00ca0e3c26a821f1d2a2ee210fc9fb0af20afc15a821b1e822a74106831080cb132c2bc82bf056a019474a821b17ae3d0402b8c3280cb156415f82ad04022ecc1c990048067083c648402980ca016c6568029193a087c0178c890c8618fc01986891739087e10f802f00ee1474028802518aa06ec1bb89f2843f00a4321863f0d1232ca107c03b0af2014401282bf056a129c8278c3717b6087c1078a97017a2552019c025006500a664e802500ca00cc63a851d214e2e540288c9d1dae1ccc37780291ff20e2c1f14065805e322202cc1b718a900ce1b390b4805f09d4321863f00b2406402c8033066a0e3c1c8802f0382062c65f806506390cd601781c1066201441b98b14863b190c15f82b50c7e161c066851304290196032802f066200943b2831d00820df40dc833517110df60d38064866b0184824431d834e2eb2188cbe7034e2f3a181c03b1d29016602c8331005e00cc0e080510c861904228863f08ae05340c58cc5071e0c0c66084e310862ce458a84c70a1214bc6668b350bc210b4596430380b2019414bc1b718bd016601781c100660cc402c83bd00a20dcc58c4059877a190c320814d09c60a5c27183bd0c8618f4286856f05160afc15a821700b10a2e1c78b2080b33114025c20b154d00ce01781c10c8618f40198c7909c60a2c0178c71062231fc1de831118fe13f4017805918e207040288b2106060e4c3a38bb30df2023419a804b018d0c4602c80250eca30cc03281a318a50c0e0198c7909c6053418184f30a0e143463f8c330a923b32181c6430c820a5e42584c680b300cc63c802f18e201445eb83bf00b20a5c37b405980b2190c31f83351dde13cc2c38c7e852f190c31f874318d6406463f4033806601960328296851715bc63d4065851600bc02880250c8619040a684e30606019464085090f92131a181cc710c8619043de84c70a0e31fc1de89ec80cb138c01286430c820534032802500a20a2c271863f0c36285c2f785e30bc20c4461940658f920194509428b805e0704012828b04ea0e3c4fd4297805e0cc4028802506e627ca14accb1182a1a32145c02f0382062c6584275805e32720c5c6430c7a191a027c4ed04e900ce0db8c52805f) (ReplayFast.packedGroup 6 0xc24145837282d3098c24c408b811621540e0886f02d2214433b878f08d2120432e827520a61a9c1318ebc86230f8c6e24033836200ca187cd4105050c0e0008f2085ff414c386840285eb0b4c7d842c185b6097a14ac22d05ea3c9a13cc5e504f10a366d283951a6509f6176828284eb2054439826d85a609f2131c3db1095083e38f8de309ad070e34584d6838301443c741bb87ba12720a5c5c91d45017e02f886e806b00d441a40ad8bb618d2031c7af0176200202fc8430aba1f8a02cc2ef1cf500d6131830920ea06ec1a484b9096214f4184814b015a098c83a81bb038600d46c3826d038a083c0ce81c11b5d00d6184826320ea02b40a581bb04da071410781c3033a0d2425c830b069600d46c5805f04ea36fc74380591e9a370c0318dc084eb098c83a814b015a0c240dd81c30696362c13681c5041e067487886b90b1a19340928d6284db36441a58d9480c7018c281426386920c2c0a580ad04da36240e18db50612098c6d0426d861602b41848da120ea36c41ab8db51b2609d46bb819d069236ec25884b90a7a186c18583091b4200d47a686291b6e36e41368e4a84230bd410842758692052c18583091b4202b40e28db504c70d5c1f28db0841f0c2c184875b1af102b60068015015a052a0ddc1bb1b460d346de41bb86a20d2c6d3414b86920f940a5417d892a117a0b4c5c106120c3c55d408b892a022a0a5c30b0612052c67a8cf7069633e20a5c30b061206ec18583091b460d3c6d84079890e0b8c68340638b1e0572028c05100f20f7c13a807902fa052c0318e01041d01e613a814b00f205a4028830b1b620d3c67c834d1b7a07146bc80351b2a070c1848e87033a0a3430d862b024a43ca0b4c309093e1c7c3538de302d2098c3969035012e0c4213ac3090296368c18583091b4201e40a5805106a20d4c0ce8349097212c418583091d0e33d46d381c5038636443ad8d870a7a0706184861b0c5600846d58dad048609b4360407980a20d2400a800d010e052c028807919f20c2c0e0834b19ed07061848cf480f3052c028830b0612070403c871f093e06ee1ac83531b4101e602883090d4e378c0dd872d206a025c2ac83b500f21efa0e0c05100f21f0a0ddc3090376098c6d1414ba0ea01420a4c14902961a0a028c05104e9062e05e8f9081170c2c187901280a3070423a82c10316022c02883090e3e1a9c6f18169032a1cb46f3903501ce025c2d185591eb221420c5c05103161c7c131c6a71bc61cb41ca90348317070423a82c08117070424f805106121c7c0b4830280a30a540e0847506120c74028818b0e3e022c13a405180a22142045c31b0939014618e8295038211d40968639061a0c24700831f0716083c18d849d0e3a1c7c3538de3032a1cb46f3903501ce00ac1fd80eb012e156437283b90116152c224844b0b46186c25f84b909620c2c17f84c3061236bc6d083350ee20e044068fe10d0e1f5c02f826104c601446c3433586160c246d084bf0972006c1e183c51b52353c2c3858b0e4619a41098d611b5a361c28085ec863f0fe418e8645061211f463a8c731be50c760e08475025a18e41868309088611fc13a849d0e3a1c7c3538de3032a1cb46f39035012e15641dc831d07f61b941c68839097e12e418583091b5e36841e18da90cda161a18ec30908fe070423a8275093a1c7c0c5885086370c2c187848109061214424901310990c462ac83b50607062c41e4295852a070413a84750e5a1a9c38f82c0852b025c13a8303013e0a52181c1c108ea156481a875f0dd20b0624e848709061e9214ac1c104ea0a54160847710d6127c168871f1bc63df442842c1838209d414a8645061211f424f818b0e3d0a5618683090772211414a80e71f6e065441e86ab0ec2379c2d18ffa852b0a5414bcb8b0ebd0a561688309061e379c7be85a3082e20f2146c85f08ea191425884c30612083c0488e010e021754427875f082a1a4407381948383070441a4063909e018c41f428b810a14fa0e0c3d30382087c1078e0100c6213a10fc21f108509d625f84b90962130c42c421f87aa212a107c091102107061e983090382083c38f86a71bc606ec3969035012e15641da884283830f4c184830b06ea11fc0e0848309022122107c475093507060928fee83770b443538de31f9a1cb20c5c6a71bc63c040ca417d87220e3c82541698d4e378c0ca83fd1bcd01ee2d180e7206d019604b904a80c70c34184830f08ee103c76e83b30b46156404b831a80bb153c2a9821a80b712ac25a857280b30d2426e8509004214f2028c14f098e0f240068f20809f0fac60d8f9a8093173c8724033835a365a014c3a307c1009601a831e800300a40008c9c804717ec2164001806600940008f1f0046172412b4023804a000478f803318b23d5432082ad0c7a0aec7a88f531bd20db41b5835f074a0e8c30d8b95195a3224658802303761d32019c001004a30f415f82ad00663d4c1d2902a806700940008f1f055a0aec7a4402980920004405804f0a2e012c000880b009e145c2878515005200cc0288c890c4e32ca02bcbc31971013e027802500023c7c024851d1c9e32e45e182751425013e0148025000213bc18486430c8210d40278e8300ae280c02c8cb280af0004277804f0092190c18486411d060a5c00084ef005210d402b8059877a)) (q (ReplayFast.packedGroup 6 0x51e006827e828b00340a240cf801a402a038c00d1c7d019e0068e2e80af00347f4404b801a3a32023c00d1d0500de0068e6a80630034732402f801a131a00fc00d003d00b633f81228053119c2428356804f00fc7534025804a00a401380370002116c228844908ae307c62c84d1036600bc644804b1d521ccc35d803117f6011c65a820902ba0564016868d1db20ef2012c029004e00dc63a8e350002307c62c81b309a2190431e8c890096136c754823b04121ccc37786bb004a033c1fc85db09ca0ef2025c64108a218fc22b861b0502015a017ce35004d00a601b802718b200a42d180670002133460f81b3041238d464484f7130a32241a8851d0c42000460f83bf02b100a662c8cb5005238d40a34029801a000460f81b309a2053c321864109d6011c2638bfb09e6145c01880571309009e01b851d0002012c01781cd033e0d7461f8c59004e2e5400082bf08b60ab422884490576115c1ad8c1f196a31d427580470052110412d8bfb1962080c346824103de26d2013c0010a3a07345ca800105760ab42d1825d00960d5460f8c89004e08240ae817f0d7201c42c68e7f1811067e01b851d000200bc0e6804b13e5019e5d48c58805f00dc28e8cbd0002012c0e4824313e600f415a82bb024a0a0c000851d0392012c2288457048a00bc0cf842f00ce021a0cfc2bb007a0ad41418641089218fc22b86190956067a122c51d00ae09143188a12848b115c2288431007a0eec28e80010c860ab431e82bb008e299c12d8329068231641228397074a0d3c1de86fa848b18fc4db89c5137a26d42f583c084870ad415d8cbd006e049414180010a3a07240258643057e0ab431e8243005e09140a386db0d3207ec5338397137d00be228863f08ae1894307802e848b18fc4fb82b505760a0c4ee845108ae10c439489f084870ad415d8037024a0a0c000851d0392012c15684490c7a115c12e840f048627741378c61189609ac6074243800200dc28e81c90096051c03382430072021a121c00105760ab412e824513b508261218c58833f3bb4196417f85760ad41428c59187e32e40d089d6806f32b401b863d0c8232f40cf83130002190c15f82ad04ae09240bf84dd03fa00041048c59183e0ef44da8243848632d2104c00107322e340d68b8482ff1904321824902fe12ec2a0417f801a190432182491db618f461684c70a1a05fc1dd83d507760afc15a850d042e19043218249072a0d1410486ff072e0e644df43458a1a0afc15a82170c7e0d120bfc2bf056a3b6c10b863f02fe0d161258cb28493003480f83c2833f003400086430c820ab415d825d1ace18ac0cf84c70a1a071c2a2419f8976150a01bccad197a114415a82bb08ae04940938249006e3be4141839308620d140cf43138c5640fa0cfc00117f6307c6448c09187e32e40cf85dc8493000415d82ad04b632f432182bf08b6112431e863f08ae07ec1ea839707920f2c61a841106b2137c1228a29145a0c4c63a42458002092460b8c27048a2fd21acc63d0c82000415d82ad04b6115c22484110bb60d64518824997fa090c1248bf687ab13742b843cb8892115c22d82bf055a00040fd82bb04b632f431e863f072e0f2461a8a57145622b42088e0114a10f261dc84e1007a0cb42368412833f06b40cf8c2e878714c477943c1800230a41208bfe872718a41c943bf8002307c0f585f7028d0d765ca835d19390ef60f58cb08653112422b8328869f0d3c651439780020ef41cb8c22877b07ac0f48bbc8777000415f82ad03f63b6418f439783da2eaa1cac00117122e145ce8b9b03d6082c511424b84962a621c9c6410c7e36121c8c3db09410e3e006820103fa0234718438d801a0bcc0ec822d1bda40ec09982ab1f0a007c818908c87030bc433a436f82f6150218ec3af0d9e196a151c00d09d2402a13ac00d028a409a131cd0d19a634bc6928d310e363472061c3f51bbe030a0b4c3df093d022e1168f6680c7177c6a24051853a04e200dc67d0e2100561768f44801b003425c801500a2006c71982ed0546022c42e831d04ea098c1b7405180a200341be880110ba1e3c3d7806308d2121c17381431bc21c740b4430d85e20c320b4c85d0f5e121c0b4437d85de382200dc00d00a2005400d80c71d390dbe24e871d1bc21d8c0068051002a006c0638e9d06de213440480c30f690dbe1b787a5131e1fe21b7c18b07ea1e6a1a9c48503750c2e33c8e66861319f45bc428d88ce4382006c85d04ea003442e87970eee3f7c3d2400d801a0f4c42e8487093a1c7c35387e31fa61e3a0d8cd69035a06c40cf8d82851738a4380427588d21e3a10fc6d51c39017e2438fe0806b0bc4337400d851600d4184830b06e612fc2588573043e003402f8dbe801b087c13a830906160dd461c8d79097e12c42b9867d001a0c2400d8dc901620a341a98d3286bf0ba42bf80bf15790d660008c1e86af1a2c325435383de1f521a7c00121310c7e15f831e869b43546bc434b83d63462045c67901150cd685e871e863f00040fe41c185b63eea045c1c110dd01463c7805110de217404588c90cf21c444258fdf0fc5022e1f1808a863b121424387b48637000415f82ad03f9022e42e88c9011609d401a430d85ae278a13ac30b061209d2145c4bf09620c341848ff307660ed423d857084eb0dd425c84b10616) (ReplayFast.packedGroup 6 0x53c0a9827c857708ac70542b98a7618c2156c00b003202a43889020853335746bb42938232395213cce390865099611282230f9e0bbc33042638f6e02743bc4251888e155a124c17f0811089e0408161038d086e2e78f2c83df060472641cda15a334466c80d71a0905b61ed8a5e82d7028404f88bc828b081c0f1816b05560aec177903b03b20b4c15c8f8502b20bf4128825f04b6057c770814514020ef40a6838d1d3e07bc3d5821502da19ec0488a0b13ca1794499835b140905b674f857908a60ae422c82d302da073449b89e9141e3acc2f286af1432308433e8a1a842b114c22c842c839b3a7c2298459039a24a42f5842d125907be3d5804d173e330c64a8c6506aa13dc3a486cd044d07362bc845308b20eb47e081030eda10dc35a81cd1822062c4ef41cd831627fa0b6c8a910ee225c1d69097020610dc44f416b85760bbc81d81d91bd637b40b58097012208546ec86eb02da01040ac857903de07346fc821b04c62474242824884c711a413184851b3a127414e833484c711a4132871f04c60a645894265893a121c1c8899684c71c7438f8de1053226cc2478b508493092412ac46908ce246a124c49d0e3e1a9c1248b7705322472124cd9d053a0b9409c88e284370f6c5a688f913223a6c5a541cd83b20aec6f6816b05de37ac10a88271bb201040e6421585de0b4c17e825102d607e413081d91e96139415d80cf042a09547474215811a07e413084e50c9e07642a786971f8a0922067c21b019e08520e6ce95001e3ee20dec56d0cfd05ae17782d303b237d40fd8265057637b46fe8f4b1e5e13a413181bd02d613a4177871706fa153c28381cc84c70ab42eb837c837b0bbc15d8deb05a607640fd825305fa3cbc6fa82790c62098c0928433037909e6177900f06fa145c86941bd85de0b4c0ec8df5057637ac1328ded1f7202d4797822905fa024413c81bd04ff0f6c4c841bd85de0b4c17e82bb1bda37ac1148f2f03b237d41328fb903f602d4048827904a606f449988771d42127c1f1871f0ada0a6449a41bd85de0b4c17e82bb1bda37ac1148f2f03b237d41328fb9016a024413c89ab05de0b4c17e82bb1bda37ac1148f2f03b237d41328fb903f605ac12b80b504c601dc0488279010e40ec049825302aa3d2c1288ea106da0f8c20a856d074e0fdc675867f04fe127c335837d0e42311c0bb86c9037a0a4c4bc427984f20c7c1a2835b85c61c9a1a2c8e316060d1424f8af30e3e15b41ad8b0e863f2bec24382e30286378438e849d08d223e213cc3db1692280c5a08afb052609e2131c2bb05de0b4c0ec81fb207637d46f682651f7237ac1298f2f09d23d2c12882fd04c6033c7ae85d70a2e0efc1bd83790c6202d40b584e9063e0cac67f84150252040c04890e911da3a84862897e877f0e04834426385760bbc1698dfd03b207ec6f582531e5e13a47a582fd06fa0ab40f7900f06f60c7c1bc82ef0f0e07646fa8251012224c44f5907904c627f404f88a886f70f8c7e183e484cb0bbc16981d91e96095415182511f89095674e806b06f909460ec82bb05a60bbc128900305560b0a128c2bb05de40ec0ec82d305fa00fc0ac82551bb2433c0b6815f04a20e34161814514020ef41bd87530c52048422c8453085a2e4c62b8c87180e32dc0da826486f70bbc0ec82551bb20b4c15d8251058605141de8a0106f6410c56943bd80da01cc10a437b83b209546ec82d305de0aec12882c3028a112c1bd845d076228040b6803f06f203fc196437b85de076412a8dd905a60aec12882c302663e0a12ac2bb0ab201346f682ef03b20954255856b1d6208541bd800f03310dee12a84dd024e38320d6c1ad06f606dc0da8ce486f706b46b781b919c106b60d6901c84ab0bbc15d8559009a37ac12a81d905a63d2c01f903b02b20bf42a781cd03de011c287850700b23a5418fc56d0c6219fa15dc2ef05a60bf415d863d0c820afc3218001004a097412d83bd063e07ec27283bf0ba60ebc315856f07560dea1dfc2d305760004177825d05fa18f431f85c90cfd0ef616982bb0002096c12e8643057e190431e863f05de0bf41de80270436085402385c70cfd0ef615d82d3000209742d1825b0c8618f431f82ef05fa19fc2368a670b8e0e5c1de80010c8619040e490af030a00ba1dec0e70c7a0ef409390a6877b270c81b8892801f003c00280aa8777052c7209072874306fc83d433389120f6419983d0873307847a3439589be38921c9c18b0d5a0e42018c0310ce10d76240828486b71a9c7f18299147d0d663038601005d0d5e243903c8387121423181c28547076410a8dfb054607ea1a2c3dd091a119424e871f1bc61a9c38e87631bc20d5c58882eb068a3ea451f8b0d064219f458743578cf22c3c0bc88e286a31a9c6f18dda869f0c8c57743459f22263c7c08fc085ff1a9c6f181951bde19220fbc46f01de0bfa0f9c1f303ee0b0a1a0c08300fe007a194c261187a3d62189c2dd11aa16fc7118563005d00c62878e230a9e00c2156c54f0a2200ba142c463093502260ca80890e590a062438d0684ff0e6c738845e801b0034552426f801a339a12bc00d20bd09260068f9c848b00347fb4243801a16d2104c00d0cb1080e0068f1c83df00341d041cd801a3e5a0d9c00d1e25067e0068ffc82ff0034784415d801a3d920acc00d0ea9))))) (q (q (q (ReplayFast.packedGroup 6 0x17c4017417f88f2195c32982a70ace15840bf82491d22080a183c5690cb50c161838305025e121c371438f89060f3200ec467003a1c020f6c47903d907de2e78df8819316ac0fb4065864603242d18eaf21d615640328e6c871b182c21940f38bca0b8c08680f286f70b4c742435f86be02fe05f80bb13210d7e55380bd12b90a6e14d887c858308b4160434b869610f41af437180620db670f80b086b7057c83f435388e20d4a064c477206e379c073875f20b214aa046c213011a03221acc9ab017a2d221aac2ed17d23f440c082b70bbe16dc10b434b85d20f6c2bf8d9c806311941a9400b85e20b5c23d800b006107b600581ec8417002c1054249801609221a0c00b06810d1600583588627002c189433780160e3a137c00b04dd091600582448487002c121420980160822101c00b040505fe005817e828f002c0a34071801601c2033c00b00cd015e00580568153002c38c4037801600da017c00b005d007e00f800b8152002a19ac46709060f5c145431f88ce0e42187c1631be10bee1f58eb5125e10ba022cc3d008a1052170cb3d0bea248a162c2331f910ab62f98235050d0a960bd85c4804318bc010863483eb07d40f8827a8537223c26b8884806700cc6bc427d892a09f2146c2f3056e08d406741f3800207ca00cc2e3003109f608c90b684d7000438b426585aa40e2131c2ed1c99012616d804884b7137c203419f8562067a120c5651e0508f61b38efa843b0abc869420d89ba40ca0cfc2bf033d082e24a81ed85ae0bc401841eb87be27ca018c67900620c2a0f4c49f1cbe41aa0f2c469114507561ed8a0282a7119c23488a682a30bc433d821c829b41cc61e814a815302a44368151029a0b540fd8097219e1564825878a829f18f4444413b85ee0b0a054c63d00160c7c17c82ad015102c616485f4815305440a682d703f6002a051c0e72099007670d90508033043458540139f22346c7e0400b82a6053400982a50016096c00c801305de09943dc82210f6d0066093901e8017004c1768825003204bc00580a300260b7c05487e1003a204a054c01305de1ffa00ec22b059618e426084bb096613140ea86e70ec20a3442c401980260bbc3ca82210f31002e009800b05de1e643ca879d03aa0b1c176879f05be08ac17887b30c761ea43ba812d0d523f8a005c01305de0bc400587eb0442201a005c013092604bc17682df0016006400e80a9131e08ac31d86af0d6a23dc3b687e51ee61f7200cc12f0926002c00982ed003a0064054c2210fa5007611087d0803318ec097822b0482004c17682df016223dc48981ec8017004c17780190c760bb416f800b003a05343e788050fda1fc4163822b0276244c3fd81010efe02a45f2809d01de09aa09dc2ed05de1fc417884bb098a053430881e5100502c641587e712ee205a051c01305de0bb417882df014602c43f38875102e1ec44158263100902c6058801305de0bb417882df0c7207a4097813b10321fac41688070596075411586830d5e0d5a09dc1e90162119c00982ef05be04ec3e7877f19aa3a2209dc1e90276004c177814f03d63f04170820d041635220f5c1e90eda1ad44c741e9827602c4233863900260bbc17682f105be053c0a687950f3a1ecc3cf8799059e121411581d503d21d5c325823d0cce1d9c47b81eb185508f62bf87a283d31d8c37086670416313a09dc2f9002502c6051801305de0bb417882df0fba218c3d488230ffa203c43081d504560b2c097863b0dc21a9474487848147168c0f4867d0016006400982a50cae11ec058801d1226040417782ed05e20b7c0f6823d103220b43d98807108e1e4442982c7045604bc0ea813b014603bc3528ba70dc108f600e800b020208f411087ec847b18ec163823d0f421e9c3cf87990eea04ec11581d5183908f6163863b025e08f43c187fb103e20ec0ea8472847b04bc163863b029a09f43f8881d0f02075409d80a301de1a9411e8d0a84fb04bc163863b029a08ac131877f0fee414c07780a304d71a9484d8d0a84c708ac097863b11ee0906357898e83db004c17782f10fd61f443ca87cf0fb21dec5cb905283d3004c17782ed05e20b7c25d84b3029e05340f487eb0fa21f943e987cf0fba12147cc89a90f6d07a6262801305e20bb425d861110d20bc417682ef03d221c44128485029a178c409829118c607962f182c705221dbc0f28d7283d3218c3d488230ffa203c163812f092607543b7401380261f84259863d0982002c00c80a90ae20e5a009c15102a6004c16b81e880271f8412082fb0026098c0a681ed0695098e0058019015109060a8815303d30cd41614013809a37f4009901f04ca1edc11086610f71004e169814f029a07a400981b10f8d004e0058013010e00640548371024e049413e826504c61de43e687bb0f821e4c120872d05c6121c06a8f9283d309ac16982c5029a0bec18780d91af207a414d430f80160064054814f02a60534042830f024a049c120812307be20ca120c14f029a35e468e8d251a220904686426b8016006405482d3058a053c0a9814d07a60cdc0928127061e09ac68b8d211a4e344c1208d0e84d7053c0a6829b03d202746b58d711abe09ac3c0429b8fce1f7414d8794866f130425985708483090419b43358016004c00c80a9204d0c7e0a8815305aa433c86482c284fb) (q (ReplayFast.packedGroup 6 0x15fc040807d08e2044c0e486290a6209e20e4c073010215fc03e847102260fcc0ce81510836049c0728237046615c40e48163019a0f9426d8255848200bc279835f1a7e352c69e86a11a8d01ce065857f00e618ac31485370a62157404b80a7014a09c409484b91fb20f9407382710cfa0cb475a847f09b609541d8c49d0e3a1c7c6f086a7026a143a196c32d076212c435e82bd020101ce01282d51c1a07440e7873502c6157405281f104e204a417c858f08e204040c380731f3610cc22985288b1f04c435f458d9eda07fa2c4ce3d086515fe06583e70aef43a426545719c4e066c21940d781ae102c495892709ae24d206bc9cf13a6135c4e340ad9c6e02b2068c0d119ba035c68440d181a6034466b41a3834633a22b4ce131f6a14ec83f80d989da0e5a023c2ef05aa3a7402c80d91c0e3814278804681b30bbc0ec8fb91d3a004406c44e9840213a40fd455f853a093a095c12b06ed15761f281cc8ab71024258400783b2031c747800703f608047d284e90ade153c7e7445788ae167c161454b890e127438e8de1218a3fb405e8aac8a87128c29e88f3081514f64c883d1135d14ae1ee8a9c8a530e5c56490548a470f744fd40238b8607042918445088617ec011862d06720cf471e411d88f2086a08dc11d023611c2293c0ff14e914961c387408a4704245bc4521819a090228fc5150a120de2282c6690a0912262e88488887f10fc14244d189a218c228ec89106ae234228cc3dd11e1143e44583571195141612083448a07039c53a4297852e3dea280ce01169513fe1ed8ad480f709cc03d8a748697259c4b9834b12a113f64c989b10696257a27cce8f09ef029c23844f599e2034c6a544eb95d62d74829892289bf14f427181c689b70f6c1ef8b1889b3010474a44398226045c138804b087113560988fa0874f0e9c22f44d185ba14bc31584ad8212196a238c471014a007a09dc63f03b204ea0d2ccf1034a3602255c4ab095e12b411c8e72899f0f9c8748dc4899b121c7c544cb86be3542264ccf901ae34b2263c35f1aa9131625183108987049c57844c199fa032c0698d54897f08e425b819889773ba471a82928973111479844b38aae00ba258c56b0aca00ba238c471003d10767d2841c8953064c03a44a58b8637e2201c5a70805128e1ed83dd164112866aa8dcb1b661a546c6424b819a092c6e54095812a3f641c383968933012c04a44978a5e14d4017448d8be204221cdc39b039912261938e1888e3012c1c244419c6a3ae470443e187e216821ebc27102510f5608c8f3284e3045c1384331866210ca1e5c1d903f50f261578fc8867f0fac23b8b8284e3044c00f426982ee09940bb80790e220cfc1f183c882ef2d7c0bb80790cf224242348a6d16d2267c7e982eb19a905de03c867d0cf20be41e581d9028a05dc56c899d16c62d8448382c90daa09c43528b0101622e1c83b8b2a82ef05140ec867d0cf20b5c0bb890904d215b46fc907716662f1c54682778e9e045419b426988d2268c19f849d0e3a1c7c353826912d625a41b8898284d32cbc0588ade82ef05dc4cf8b6915b62d941348b0282ef221c48588df121e110446982e31ee60a4411590790ed205dc13b43cb96be267c48484691cc22aca1e4c3e1019635521a1c39b07c50cfe1ea8b5e83670604721407180e218ba0a3c18f0365043e0a390ca8007043c1a18002821315a42b1802e80f301e45b340d99c0e08e203ccb5f01b20f2c03c890908e2119c24490b307ae2d041538fdf128e0f2419f90c505c6040c5f481088913267c2398b6888e3282c1128a6c87972acc18fc22114d903665af8471028a0b541e5831f01b2242456d8b6520ba1cb2238c46705aa0f5c484899f08e211cc2438b69093a42cc38e871f16ca37846f186d9207a1c040af8a8288e7121c23382eb19aa1cb406c80d121a111c6559822314150d4e0bc8e1f06a511be164813888db0d5c6f0871d090e06ee23281ba88d713ac2bb445d801e3a3a22dc55920c110967b5902c8793251c05e8a5c82132bdc7ef8a3c820b0a7c76f407987ae0f24233899f093a242438f82d116ca3f743538de30c9205bc38087db032a168c51780e705ea28f41718079020a0424044833e8793121c212431f88ce0f246ff871f063e1274243898c8793119c44390bb07910fee1fb83fa8797099433d899f07962da2228c3910d5a123a190c467093a386c19044498d4e436a220c90b19da243a21ac3df1fb91096241898c883b3c7c1dc43e187c2256220bcb9702f1103e20780a1013e22ca207ca53013a23ba205c4870d260d5a1fac3f5128d0ff62c0874307f910263208e50853f1cf41fe4089853e0222001c29f0005101e14f868687fb0a7c37e43fb853e12a21fbc29f0d090fd6537818b14b90f8605d80bd15450f667c88f6301b90f5e1ed8b4087930f2448543d587ba2cb21e8c3db06950f3614f82cf05d6119c24e8d9d0e3a1c7c6f087631bc6062c61290e10c96164c27d84d30ab61caa1e5ce9b12110f2638088d2878737fc38f4211845a30820b8c181042202d464d416f9efa386c142404582de05c402243c1845a22821dfc6af0ece30947f683058bbe0b060818014853f0a7c3d642a18b860b0214fc78d10b611a4182829f090e126c38f86a702720a840689000877b11e401b8652875b172417a43978bf6) (ReplayFast.packedGroup 6 0x18d43c381b101063cda043c2d501960544066909f1c2614ec2b4808504820f8c043404f801a0b5417e82af00c2269c84f815107ca136c027819300ba068c092808d0c6a3ce40d8404f87ca032c06680950a6e14c40df8241015a01f40928127186a38f402740ad87ca130204ac6330c6a1cd42fd82a5048609041958087024a049c7b7804e810f07340e7800f0335018600682d50196054406682fd056a0acc15882af213e0184111819300ba021c12080950a6a125c1cb86bd07c2080481680ad03460eac06840ad87b6094c57d828f15a9025606c81b0810f0d2425183e308fa068c0928127010601fc7e4801f015a14d41008369072e02541c385570b62021a056c6330066068429280d880c3003416a8151213e0f9426d80ad032601740d18125011a071403040ad89b60f9400682d501960544066909f015a14dc2678241072e245c03e81250b11068e0d281b5034506860d08634844714ec05641c585aa0bf416f81510c6618d471b85fb0b4612c418a80d9048215e448181c504463674563896111a2121c87340ad8c660d6c3198635015a13b483f425387b62d2c57d88f915aa0aec59f42518c8212c418d424b8caa123431741a186e606841bc41bf872e090c31741ab986a0494093804f06d2023206cc63301b218d2046c08d0bf60dba0d0c03d065d01866cc8d8d00c206ac6e340c584e6090412140879af236646c681a1094101a62df86331c6e17ec1cb810906260774128403ba1f2092a006c15105aa00ec00681d9028a0bbc04380c5037e2c1c0e486651d1e3814036806902ea10cc80781fc8393076416a8fa71c2d06fe04382ef03b20b5429d8547010a07440e780010426061403582411c1e00bc1cb82c30b3218c2062c087028a076416a80c508ba385c58481fa818b021c29d81bf010a00040e8408785de05140ec815105aa3a7402c8513010e381c7028587019e0a8c32181fd014e02940ba827103060214094858f08e1021e02c8e9d0a260bbc0a281d90cfa054416a8073001e381c7028587019e190c82081fd008209ac1818bc701890036065800c808f26b481a888a801b011c01d867d02a203340e4800d048241b403f8083032611c41f98f2b0226021c3158629057a125a043c05d00ee06c47d28f371e3e18c413985df120609640438367085e110c227847f083a127404b87210d36094a043c3b5012e021a12cc3db04fe2d341af8c9e810f088c1af895d07b22b0a006c1c9008e00ec33e815111e6128c0308087093a1c8434d800d0c5208061b48258801b0f8c8368193010601dc33e82d50362411417c8127024a0804006809704a70d7c06e420186e63c7c7a98bb11f350036000833906c6080421486311e6e13b435e800c840300041298625084e105423e845f057207742a8820085730e241cb81db09d1094e000863109723f6479b84ed0b2e0036129800c839305440668047007619f40e4824120da01740c987870c5618a424b827320ce0af44818471014e07341e983650866040c1af90c5055b14f44ae429383f607fc15f839b074d07260a8867d11e60f8c25181cd012e021c2a183b112ba039c804854a82b3010c192858c810f121424389ae80c3148c030405d83aa0722023c03b019614ec04281d102c6073c70687350cfa054416a80cd008e0cec7138cf30bfe046481182b9055a04a411985db081a11c41f18e14808f0ddc1bc83e3074a09041d18397040210cc8338113009500ee25d802500ba056416a82ef0076011c0a281d902a2021c729829300d612fc70782c285270df47b88786810f009402e815905aa0bbc01d8047016a05140ec867d02a207ac0a990dd093a1c7c7298441010e0b0c5648f57047218c425784b70a81021e099845908a640442178153020609c48628041126a1b6443b403b83b22804043803b2111011e25d805905de05140ec81511f72045c0948b71008e114c17d41598196056213ccde10e3a1d620acc3e502b107164818931081622544e9847313a9056633e805d0aee41b40c981c50c52136c0e48159039a0d3405380a520ae138c1388f2b0a8210cc19e8470838b136c17c81510cfa01742bb906d0326009416a80cd048207140938125039200cc822803b216a021c21980110bf617c41cb84b109de411c1da8ac91e4507260a98931081627420e2c193039a1e1c04b80a7014a43740a9827121220ec20acc125011b39f4219406191e624c4205889513a627541a989ca80bb009403082ef00ba06fc0e280a7014a394c13881d902b2007c220808d00fa10cc31481ce838b0b542a382ef03b2385c80883cb0aca0b0c1cb8e53028a054425d82391eae381c3188e5b06f906fe177814503b219f416a81bf001e3a540048735044e0cdc29b81810ab215bc02684bd047213c20dfc2ef03b20b5470b9011079613a42b782c3097a153c599837d04723d6c0df81130251017617781d9004a0b5474e80590a26060c02e81c5014e029423882710b1e1b5c09484b1094e37c20e2c1d907960a8c1c281610dae007a02ec1d9178e01641778145004a19f416a8073018a14dc72d805d1be1031639a8e9301560b0c00b8f570ed501ce17781d905aa385c274805d80ba15ba030c02505aa15fc03981c900c22be47408e6f018a185c2748df503f6159409981c5037e0e5c14986311eae0be416141c980e6))) (q (ReplayFast.packedGroup 6 0x119445a402583b20b540274017809a40442ac9040801f003c0438025001a00fc06583e300a60d9c093812500fe020c23883f31e5610bc00b849520ee19fa029c3e301960be416a80530cfe37e402e81ad0f0e3d5480d819280bb11ec6fc856d06ca0dac78590671dca10cc1dc811309ed014e0298f41032604641c64053892a18fc1f1878706ca2d1c29f856b09c6014c02e83a9014e1354238843900e901a631f817c80bb0f8c1a1839d03fd00fe065802503ca021c007800d07c601a424a803f06ce049403f8083085e0fcc238403f83ca01a433c805d14ea09f407b80fd024211c419d803e80bb01a424a863f07a6127c38f84e71bc60e741d480a7014a035c26a847104e2353419d84a8801f032c007405389ba418a025c3390a1210ca00bc2b701ca012a007c095001e0f6c029400f801e0494093808700fe020c04a8025001a005c23883f31e563f2415b9077015219fa00bc00f024a021c041809505f2009400682d50102429474981db002e19fc02e814f086616740478445088610ba047c0ab0a123c2c2564017801e00340128087012a020485281db002e020c749812505f20b5431f84950cf20b0c02e84331f36182c3038ac9011e0dcc106853e8103049416a8081015219fc02e8433085e110c05585091e160c1c29f40ab80660dcc78f821b1ea502a624a805d085d020603f808308aa0fcc040405d86d2017204ac02503aa132a034c1d500d1020624c8340801f021c012800d039a025c04a800f014e0294138812901ce02041ed827f154e23e41ab84691d8604d2040c4f5034606dc7a0808106ea13842f7400f839a128c27a81a3036e02040078196812b00940ea9028811f3d4c0ac8f071d2d021e0658086811b2854451817913f5021e1f28086807337843538de30071021e012800d010e151426d805c810f07ac2654069810e102c498405d86be354c0db8d4a8073240c03481b100ba00e40c5872d1555021e4e689d507262492040ccfb01a6354a012c0cb004900f624f869d01b900ee3068288806f0fc43084025804a021401b8025010e00dc012809507d60674006841b010201f4092812708e215c47158ef71e563f2411b832721720f9426d8679019a095201cc1bf119900de04a803708f200941f58039010a049c20884130b960caa01cc03d0072104201bc025012a003433f8495010a049475a8f6f1f35009604a82f9001a009401d80a90cfe37e42b690ab0236061c3068521006d00ee04a8025001a00ea034c35709fa0d2c7e58043932a0f444d9403b87d60be416a8043039a40441f28273064629cc3519055007600dc19c853306ed00ee80881cd0cfe125401d8293039e057c1b2825b0859010e05380a504e204a4033803f0676023201fcf9b086601d424a851721520312012c095001a02b417c82d5004a09f433f83e308f209f416a81cd023200fc74980cd025604a407b80ab0096023c20480430a3e0ce429981890a35010e23c81090cb6155c01b4025804a0f9c0e6827d0cfe11e408c803f1d26066c21984790c0a183408480690cb609ec0ee8036807f0fac021803f082102b604a800d015a07d417c82d507c6073474980e30c7a19e423c80cd02c23b5400781a5002e076c0af81f905863d5c32d416188f20fac20984110c9e05841bc8533006e42a40ee8ee50aad05867138ecb039d038e1f5867f0c7e125401d81cf038e14e40af81f1058642e40718f9b1d6a3b2c7df841481c70fac09080e3082a3b2c21640ad801a0f9c05681cc812b06ac04a8161010f0464040808682c302540d582f9001a0714054867f019a15b485582410236061c302860d005e14e40d040a9892a3c6c30580a90236061a054c1612156072c7634095812a02140e240958356025417c800d038a074409480a90cf237e423d856d019a09041008e0d0a6609ba100cb71202e15c42198365039d02a600682d509ce3cd405441f5800a05840d241d1822e044c0d2816108e107161f28094837f233c38088be83630a6c396846f12e106ae1f18094834b07440e385331c65061e1448187050d06860b181d0830f08cc0c38470811b389c04640ad801e009417c80ad096e066c0d085090a0e143410a8381044e071c7d9867f015607c40a780170471068617c82d50e6a07447068e93015607c400b8ae2833738d404640e187b60f7456640d9867601d2043c07d010d02a685580a504e204a40d08b7102be38347d9873f1c4e0e54219409585f2003416a809501b2066c05380a5010a09c405480e102570cec0c3807481c302a404280a5014e09c40948471048a04c40708ca520aa0a1c141867f0a3e181431e847b005e0c740fa8539025502a604280a5014e09c409481a10676419c5b883750a3e3adc0af83af048202a439f41a1814e11c42b881c7000207c42c7419b812a02140e640d9812a02142519028818b37e433f40ad9c6601a204ac4db099502366098068810f049c162847080d3137c0e74061839e071c2718e7680bb1474396813905922baa01dc4950e4a389c5a2400d85aa003481c803a809f385c26c81fc8077013c006871105aa0bf4158815109460f8c066806900ba17ec297850b0866049401d405d8b7e0c4c223824b0b661944259404f801a0b5484f815105fa0abc0668061134e013c043819300ba023429780c509460f8c0d581a2811b) (q (ReplayFast.packedGroup 6 0x1c7438f8de118423acc1168a90801b000c01c808b0032016423390510e3e0b4c006805908ce414438e8de11d661c7c6f188c121ca168c324829d0055006602c846720a21c746f08eb30e3e001c16980191bc63dec610822d1511006623390510e3e1c2c24382d30c8a231409d8019015a0a7411680e7213a1654160408b800600e4044c48714463f84465403985a6119c04480391fc221ea044c93900b2414438f800d10f5015602a8089026d000e4ae80031581006600c88c68007000c186808b156a2334562909708d20bac5e68a91060a4272045c30d0006121c465846909361c743b1808b00b241ac561408b890e11a424d871d1bc2056404584871fc228847598a1c80571c9c4614003861a2afc08e802b090e126c38f86a70e3a378420d800702b20bac7f38bcd1f223fb42ef8055020600544608a890fde000c50e402b88d2118c4624003859a437c04d81370056000a00cc8c500322302045c2ed011505665138fe111a1053e23d808680cf019c466413b919a05bc462406780ce2aa209ac71f06b904c60b390c082570b3c7be890082371cb481a809708b5044e1748fa91231043e6f186a705a21cb40ca864b012e039c2ac83288203162c288842c81fb119c23488d881ef17845e640eb87b623e203ac48500e903965318fe311f5038e5ad892117ca29fa06fca7d1fc6247a06ec9231fc62a0206dc3db169503661c88703066500260888f24800b0024002811e81af08cc07b83ee81ab08b46b3853f0bde142413140d38bfa256a068c0d102fe15842b385b904060922068cbd102fe0ef42e585850491000e0758002819b0bdc33b8fad019a082415380d104060e6401740d18cee16cc73140cd896a161408740718b8601c2062c0f501f6007a011c6bd004502b61f4840281570b4417f40a99d3a199458381c88113037c044409d813a28e2053c1df003d02961788171207101fe0ef807e81430adc154825e812b063c1be408f9a861c72046c48b10fd021e33e81c081073f4c52a408187ba0c8203fc2f31d0901d62418a6480e70b3c0b7406d8142431a035c483090a265a034c8e919062912033cfdf1449018617981b280bb0bb41bd4059800e09a2029c1d9178d013e17981ee80830b441a8403f85b6015c32b403b86320c5c1fd40398906255a006cde300190046168816e801b3e8c2244007801a001c132400d819600ec0088007001a0b54041807f024a049c23883c905f9004600383e509b63712006c0cb007e001c01d8711001a0b540688011012e029c052839d07520f4c84f827107ca064c06c847102620fcc7958069007203dc53a403f800e00ec006803f01960b5417e82b111c20bc4042871101a2004404b80a507560f4c13883150252058c0af803904e6019c7529066807f0b54003803b01960bf415782b111c200fc0204039893e1c7401c871e8083032c1f28010807f0494093807d1f9211c201dc007004b032c1f18024806f102c7d58280806700dc21940258946131a00bc2ed0811004648b80db01aa3372007c0b9016e0fda003c00d001e001c00881d905aa005c1be806b1d1e385c27481bd0a0a0e0200bc00d001e001c00880b5028a0bbc0ec82d50af2084c00b867f037a18f46fc90771c2e07f42d184ed11c2025c052815504e2381c74785d900fa01b41f58061085e10cc7e2832306ea114c23f8e9901ce0f4c1618229004a10f4234803320f2236c47e83cf0e0a1c2436886b7049e0a740a14033910622441e7870706a9009624e871d0e3e1d8c35386d106aa04d444888db0abe133200bc00f001a001c0088213028a0bbc0ec82d5092a19a4583801703920294138843108b20a2422b4017801a003c00380111ca619a433c84950c7e02d40a281d905aa151c10183f10862045c7078e3b066e391c2ac80250206005a012c3db15aa2cfc5a58e0111f1005e481849f218a1c7c6f1804680233a7402c8513028a076416a80110cfe38140de8e071bf241dc70b81fd0bb22f1c4708183014a0e8403383d68023016474e82ef05aa00440c68ca5046a08cc27b82a280230b541778e9d00b2005c28981d9002212c41f88fb90bae045c027401783b2238400b40119d3a01642898251028a0bbc0ec82d51c2e07f405380a504e2005c7dc85d702ea004402784590955005e0ec85470306080c36b8470800f003c0a282ef03b2003416a8017007e0464204803b00660094084867f0c1604540034033807e003c02c818d1d3a0b5400b81d905de10241518bc7023200ec00680330b0e19fc702856303fa0104181403389460f8c0078e9d05aa005c0ec82ef007e10241518bc7001a19e424f871f0d4e014c0fc8f0d00660232029c00d094600fc13e8679001e005c16a813b046605140ec8bc7084a0f8c74e82ef08120a8c04b811903fa422c02081011d4204a403b83590079013e24a8669086d00fe007805d004a014c00b814505de076400682d50cfe053c327845d07c6128c5838e5303f608e4703837d18de3a84027803e80bb003c74e8053002e051417781d9001a0b5433f814f1c0e08e433182a280a7003c00b814503b20b5433c813b00a6009422e8e5309d23da411c40538cf2003c00b82d5092a05140ec82ef08ae3a7403983e3094619a42aa806908fa3ad409290288077063c01d404f966a2dd44d58465072500fe5918b4f1326) (ReplayFast.packedGroup 6 0x974000803480cf066c46e403f890e00f41168f671d82004431f8034807b28ec4558f7b1481008e002802300f201dc16982ef05fa049409380c71d820adc11682311402420404f80b5042e3a642198fd9097208f475c83691d1e0ecc01f803d1a6a347c0d385228047008c240849b0e3e1a9c6f180671336223c5f2894c80cf12044cc806711163dec4a5404b8b46405201fc06d11022502019c2e3021a03cc21d909c804f0f6c05e84cc800b0b4c17782fd000a032c31e82d3006a048401f8027010200cc3c38545009614fc25785cd09ba184425c90d68067175c04f8191086600cc71690a9088608c42964081800a032c31e82d3006a048407d803f026605da002c12905a6032c01f806f000a045c013815d1ab202043a980a680df0bbc31e822d10ca3ec478b80d51f3e16ec3c38275028d00fe065863d05a6009c03780ff006a00fa037c0cb004e04a486e809300de047401f409382520b4c11688651e2e046461e80d501260d1c0c7851504c5032e169802705de06ca063cc3d08d60982053c2ef160e031c304817303be087484281ac813f175c0c6819880df0b4c002c0050c120abc117806e812743341bb81aa806b08b4432807f0189009e18680f901fe047c09080fb01ea00d416982f705fa054c24a8189013e175c3c385451e52032c850836506c20cec10e825709ba0d3405386690126128c01384b90771027e01a80f901fe03ec09082f705a60bf40a98189092a047c04f817f0865054e08f8079026704cc0ac87868267175c04f8f290bde185414c81af02c1027e04f8f610359047e0d888a303aa282414b813281f304a401a82d305ee054c0d280f900de062408b815f033235643c3406f800a047c3048fc500de3b8a0d2c03502a60b4c17b81b502bb1e1c0d6809f0bae3d820a9c2d30362228c0ea8133052e28240a9807907d605740afc2f702be0bf20aec5d11ab212241f18ea08267375c7ee89c0806b0b4c31f822d10ca01fc0628fb11f3e04cc2dd8203061600d4229815c826708b443282d30c7e01fc0628f9f1e2e3ec409985bd018e080c17b863f04ea051c10c413381aa353403c8481045a219431f807f018a3c5c61e8fb11fae0d1c1bb90cd013e06aa034c06915e9027e26d83e5013d00fe86e8133050a1c7438f87630d4e00fc0d28fe1112e3dcc45441a5938a3dcc4db403f834a270201ac67905de00d433885850b06110c01f41b38cfe0bf20a9c48102a6126c38e8de1036506d66ac853f0bde12dc0808de8836724c475989e4826722747f089ba80ff04cc03f41b1940e229c7ef89c2835726e47f08898834b3f8c45241a395fe122c5ae41a188ce11a448f419f88c60d741f483fe813f027c67881b91b2d027e0db81b519f5027604f809c80c7040c031419d8e4e29920cdc5a711c9065e4488fd3129d06562418942832706140174187921a3acc473415f8312057c85f8186831b145c219415f85ee19a4300815e831316143038380830f080c1c0417f8cd20874065417da09a1c7a0bac67716f105c633d807082c7061429881ce82c3340466f842119ed057e0cf8f7682b33ca467140a7814e3ee2098c2b70262067a09dc34907be43ba080c2b70462080c10b40cb9ace4282041cde30d4e020c87088ab11723f9c45e4083a1c6037a040cf0f08320862019c033085d01c6169903880d719e40594067859e019a005c059001a002c18f403994fa3f9c5214011950222f40088a7e8017003401c846d001500e6006800704422522008c01114d5002e035800d001600e4479811d11d900e60038487207a102c35785190d4e020a005c00d00d6002c01c8071067e149c33f80cb09b60f9405d8d5480e3240c04082e7090e0d7c13c8142807301ac006800b023a00e4730400b801a1254005863f019604041f5847701fe149c20980711c56136c1f28383080a02ec5ee410192063982056c487013709e41ab408181d6102a038c3eb092a12241a28101070101ae0068071000e0544035407180e21974003806a80e3001c0388221128101c64d7849500160204038408998ee26ac2d3899880e3001c4d6803709b6264424f80710e3e0fac23b80ab1115020624a800b000e149c040899100e3120c038894b10f200444a24081800e02044a6406b80d60222045c48512923f84445408992860f444a74081911e3f7c4ca406b80d609fc7ee888307a22242038c2cf0906019e4d5816f1331015616884872002427424d8e1f00a900e62348463120a030c47a403788ce11a4447402b88d2118c442402388ce118c4cd401988d2118c480400d950a000e001801912ba2b0c006846700720b4c02c8023005608441df402ba12e2a3a011c06700b1005611689a6801b00e4006812d08d2008c4ae8059006e00ac1758485212e2f2c24e85df0e3a37847f68103002a2a4c4898a88806f01641f482eb090a18ec84b909d20023cec5e686e30206177c1e38015150d008e006846900722584563867d0612053c2df80230ac62a8455b807107ba2a540868036801b00e4468887b001a0164231806785d6425c84e8bcd0206177c00a88c0807302244ae402b8a56053c5604019800619ec136400d919e244c4624003800600344af82d300562ac44668039144a016400c8bb68073121c0408fdd153e0f4c1ef8065153500ae169806700b2233424382850033)))) (q (q (ReplayFast.packedGroup 6 0x8c44a085a30ab224f48388fe702ce065c0808bd103250126234801f0026001405981770902012413f8fdc809301244a5893d00d63f9c4a7401f800a04740008071009a19fa009c005003e004c01ec0ff0b92127c2518e7909b5004e002801f0b9203fc17a803d000a007c0a6803f00f21c746f08eb30e3e03fc03781710026291201fc0ff067e0eec29d80851c9e04a421583e306f1004e17782d30ec6378436a8013030a00fa00fc067000200f400280ff00e206a433f82d3009a01e402b8f1700fe08b45468865003d015e828846708d2068401988e6809b015c026857480cf1c746f08001007a121c03480670e3a378438f8001007a121c00280ff00da01bc1718eb3028201e408183eb092a04a4218842f010a01f43038e3880df1a9c7f188e280db00f403640678e3a3784000803d090e019c034c06d05a60292033c067007a0004002806d05ee1c7c6f1871d1bc20b4c02680791d66290c4558de7184240d42d182310ab241c45e88167005e0614080404d8c7e03fc1f5849500ae38ac2ac804d073d019e38e8de1000200f424382d300e2019c052867e80cf00f438f86a700e215d438e8de100020014036805702ee3acc52188ab02f228e202bc0ff05a6062401f805720e2097c86c81670462080c259405785ee17442de8203005e085c7bc8557030638ea01fc1310b7a028201ec0051226001401e8001000a173c83880ff01423064157823102ce0474059817700923fac38e8de11d6600fc2b0802f030a3dfc0358b10807f001408e80b302ee1c746f08eb30e3e1a9c2e780ff01423064157804900d61b54034403d893e00f475d84da807b128c24f403592f626cc24589a080231c9c52d4005807a252401e88b7002200140498067090e11a424d871d007a00d451f8de11d6629bc5f0867d029e02bc2078d28806b00440028067090e11a424d871d007a021c33e814f015e11142218d37186205ac52c4005890e11a424d871d0e1e00f40088077006a00fc11682f31ece29ac5378005000100fe04482ef000201c40bb80570066291201ac011007a01dc243846909361c7401a82ef0002015c52282e3033900d616d863d045a0bcc01a803f1ece3b0403789c4811329fc1778057000100f6044888b0112004401e89af090a3f82049c2db0c7a00d4150408980be240402f807700ab118c02a40578ec6378436a801303be07840c2818300ae03140504077807a0042033c2f70cee170c7d780cd02ea110c3398ecf0c6900f633c8070803f059400f4011811200e44818011007a22c403388bb0c72121c24d871d0e1e3784097815100f23acc1f488e30dca0a5408184231faa0f14457403d811200e4243890309361c7c38e8077007a01e4049822d05a60bbc1088f671501024e243849b0e3a37847598a3e807b01dc01c8089090e240c24d871d1bc2004401e80930726123c522409394c611cc532408980ee00e4243890309363f8438e8de1011201e475982ef11c608b47b3891c811300e4008803d090e3f84481849b0e3a020e6f0809311c501de17b801105a6421a036c67f00e1019e45e8393115d018e53d839314bd015648e804f872623e201ec5ff07a900e6445894900573f7c4c8401192060004177802b090e126c38e871f0d4e00447f08039007a038c06f83c1059e079c472403d800200ac0088039090e3f84481849b0e3a1c3c3b18de10e3e0bbc01e8079007e438c04180670b4e3dd4482403f830241f201eceb320d623a400289048073121c7f0890309361c7c6f1871d1bc20b4c052803f00ed0046481802b090e126c38f8de3002222ec45888b91efa0a7439388ae8023240c015848709361c7c169801114fa3084116804a8023240c015848709361c7c6f18001009e00441e08fe7007a00e2027c23b0056240c243849b0e3a378438f8de300020b4c02782e3091e298c243849b0e3e04bc31c82d102de052402a404f890e029401e8b0e8057222c0158089135900ae4a28879129a252c168819502dd0016116804f00c62fa2000c005000200ac07f8feb0b9e3d7c130402b8056121c04e800105b6006438e8de1000a18f4036809f091e3f84112889a813f121c7f088e2813b00ac243800105b6006438e8de1000a18f40368a3f091e297a015c02b129209fc24f871f0d4e3f4c04e8483110502767f0822510ed006600c849a80ef23ec22888e68097068453084511481008e38f83911285000600080ff000a0b4c760822d00ee121c011804b1fc2239c17180818e4e23ea025ca4305c61c9c5314023890e03fc233849b0e3e378c011804b21c1008e243846709361c7c07f82d31d8208b415b82ef00460b8c80080b52101008e6f186a711561cb46f38023013901de03b8935044a253203bc00101fe252480a85a318ee222a011c5a3021d00060118487000a240c24d871d0e3e37843b186a70002037c03b82ef01023f8404f822d1a9a3d9c491409f890e240c24d871d1bc2239c049c48f11f1020600282d31f2a008c24380011206126c38e8de10e3e1a9c1168a43091e039203bc48700f23acc83580dd0c7e01dc0c38fe1148501de169806d845a00d4760400180460004002403f82562462000c00105a63e5448182e3200202d413382ef056e4202007c00f03ad000617782d3090e240c24d871f1bc61c7401f8fe121c2168c033822d05ea) (q (ReplayFast.packedGroup 6 0x87a011c48508d2019a002c1e30009002e11d800a803f0f747ed81788023001400f80011292121c00881bb0e3e1a9c0118179116d0046002801114a9008e45d80b11465007e00f86790022131200fc039000a0044243801f05d600ac0008a31004e008c457402b88d211944564011802600f403c8039006e00ac2348011000a000401f815104fa012c020807b04e629d45198a631486168c07382c9008901065238451146d00f601c8487002600ac234801108ee001400080410646013c38f86a71bc601a4010805d146500861918f8708de039c04b80211cf2139401e404f88d2013a020c03f002600dc0158469000a00045148a4714960e441ed801d0e3e2924358867b21d900fe01c8013006e00ac2348011000a0104191848708d200fc027c49d07220f4c0328a62807f11dc38e871f1bc21a9c6f1805d00bd004e01b802b002211dc0028001007e28c4009820b14d9004e009848708d205b4020849d0e3a1c7c6f086a707ea140c7c34041948e0e4c526401388d2000449d8943128e24fc1648391002629d201fc2d7002200dc015846908ee0014828871d1bc22524759803f03da19e42268e231dfa0104539816d009d010651b80d1143d00fe0008005002200ac23480371226414438e87630e3e1a9c4a4838b07f201c48358a350fd229945268f8708de00fc19180e701da03a404b8099080e00f420a86f30c9e0c046d74037805611a40088477000a010401b806300f20fac0358073090e09f424d871d0e3e37840558a63091e290a039c46900ea126c38e871f1bc202ac02f407194c20e4c53f406b800224ec4a68943066a252a031c02b08d200140388063129100de015804108d2001401b8a79090200041ef8a77051628c201bc02b176e1c743b18041000a01c401b894880830044489802b08d211dc002806900f2054403a804107be1272020c71d0e3e3784020805f129901a60088913005611a40028bb70e3e29e46f186a708ee0b44396864b0156025c2ac813c80bf298c0c58a80806f29dc8358a7a8057001445b40219cf229cc1f685d4800b00ac02f80050042191401b802b0022000446b8919003a3f2c03c875704fa020a010c00512360044010847903da19e42268fc700d229cc075804e80d31464188404f9b8a3cd42614005806e00ac48e891911f203ac0f480bd0316242464f8de10bc61c74471811900090116148822b049a123a01bc02b006e00440108487008a013c7ee405d823602aa022c011006e244c022404f87a6019425140459fbe2d2a01bc02b0022121c01b891d0cf603ac0228467093a23e438f80271bc60b8c87088e30b4617e43174037805601a4233804e804300dc0108fdf163100de0158487086a0086475803708ce00ac243800111ae1e241ef805d093a247438f8de30e02438448c85a30cf6008201bc8eb006e00ac034891912360f7c24f871d1bc21d8c1ab88cb061a24747b9820511c501a600880459226246a01bc8eb0002004446b88a307be01140ab905a8027028c38f401180260044534400f9bc204bc1758f91001e1b82011c371149d007e45e8037003d00460118013002222dc02ac2c900d1008e00980011276118c43c90530d4e008a009c01312023f7c59f401380e601f4243805500d601dc700801316e501de039807d090e015403582c7123605bc48c406b800201aa02ac07d00e601dc163805502a201e4026806912350156039807700aa3f7c280405580aa01f6000807312da222c70089ac80e701f416b8463000201cc03f808500263984465804f123a19e481c408592323f7c5a4407f9356004c445407d805601dc03e82c700d2118c73088ca80fb19f48514077800201ce46b8fdf15a900ae015888a80d3118c077806880e319e409d406f9122070c447406d91220234443406b9fc2235a034c48702fa126a033c6d51e310176243840b0799016e4d68999009a25b202bc54d0b021b2c3a3400585d602f41ed84910722327c359843d0bbe1a3c002404d841e0d72024c11101ad010e47384d711b900fe060810b1fa900f68308e2a806f0f7452c401f88d2000452c8a3506da1272009d0530d4e1c7c21f80c880230004518400586620e3a000c0050022004c23080011f5e00da000c01308ce118400880050002000c043804280270b4c00290b304760004005848109361c7c35380110116065a008c01104760014000800b0836021c2258443029e19f418485c30c7a18bc31a817b1d9e0c2c02d8573097a154c02e8618800b0014445823b0002002c0268949000b0014008c0010006004c234846705ce0202002c23b000a01ac0008003001639842348efd0d6a1db4089891c800b08ec000800b0902001400f8011110a223443c8073111d007e11d8001001600440028003110a22341ae871d0ec6425418688908023000400182210026118c000800305ce0042009c0011cc2000a002c23b0002002c2408005000202b400140059fc22522000c0010026222a000c0050002172407f82f5003e00140008913029a00fc03c8469002605c401e871d0e3e1d8c353806f0916065a00fc0050002244c0a6803f00f2004c07f83ad02e200f449e808f135d0006009888b003e012403c8001009b12047f04001803e012403c84690002004c002894d12960b4482882d305de1c7c3538de3184205e4324864b045a) (ReplayFast.packedGroup 6 0x385c0fd82ab09d207cc146800f00460dc44c48041037a17f40c78289024a2c1c0b181c8801f000c70b82d503b213a417981fb055607cc14680b504ca00244d982e1027e01040de810301a5003600180250902003c0058467001a126a005c88f05d60202002c00b000a000c1778011004a076400b8469176e008c38e871f0ec61a9c245846f012e385c2b68036802f0044003800303b20bbc24280170e3a007a00bc00300121d8c00e40058006004401282dd03b200142348bb70e3e1a9c23780971c2e0994155856d002e04240c7837d201e0a2425183e3024a1322002c0030022076416e8007000a01240058265003237e42b69077166609dc02940198006146424f800d8e3a25ac445400b800a003c0058469000600240088025176e1c7c353846f012e244c70b856d01622cec57a80331315002e00182f3001e11a4008802505ba07645db871f0d4e11bc04b8e1704ca0aac2748563002e00bc067818f06fa403c2838289160e04947f881c8800b000c004800512060034005848509361c7438f87630d4e0064164802508de414c04b81a3002200a42ac8e1680330014481800b090a126c38f8de30e3a1d8c006804309160092006c0051206002c242849b0e3e1a9c0069053000600440ec8903090a126c38f82f305aa008c6ff899a801b002c0028903090a126c38e8003001a25ac442400d800600244b5806e80170014004800b004a00345ac400b80122414491804d00490016002800b00360094001801908d22edc38f86a708de025c01380108033121400c871d000600440ec841b00121d8c177801d8daa01b200dc0250006001420d801480170094005848109361c7c35380050006004416e81d90ada0074007401585ae002400881d9003637e42b68fe5205a0c3c77880610bb10016001800511da008403c848109361c7c35380150022076438e87630916378c00482ef00620b5402186d51bfe00d2018c02100f21a9c00a8de30006004416a896b053637fc1b8800d164d005600484eb009a0052002c025000a00c4001801103b223b4242849b0e3a0bbc36a876309160084004806d006f0dc44ba403191da0014242849b0e3a000c48a896b00fe22141b88980800b23b4012848109361c7c3538009006200144c5403191da0094240849b0e3e1a9c007800900aa02c459440278ada385a00fc49b093e11a407540158012191401080790902119c594801f1209003e004891c801b00dc829400b801211a423189048007002400182ac800b02c44484003800a000416c800300160b9c1ab846d0d5e378435a86a71bc61c743b6835d02d2003484b8fa9001e00540fb8027134e052c116834e804f00fc5b9401588da0d5c35a876d1bc21c741ae86af0d4e378c0b4800d212e0b9c7d4800f00020b6457e8b55094a2d5c1088900801f000416c8af3164a005459a400d8002002459c8b59163e03fc0fb832314e62ddc08d891c800b0014006800f004a0e2c0138aaf00622b042338393154d00c60188469119500c617580f7157e42c4008402785d618ec243812f08c60fa41c98bcd20023cec37185e9016e015a007c03d001b00141ab86b50eda00341e88e61001e11a4233801100b2044c858891a801f118c59f400d80120034234891c801b0b9c004802716990016243812f0072003429580050c72119c165849d0e3e378c324864b0b5a169401e82eb07262f2c6ce814909f615241fe4005807a2a74006802106e2231c018871d1bc23fb429582eb08ca13346ce8bcb09f6179c20f80b7017200341b888cf08ca0bac07b800d06e2001448988cc800b00140978465090e00c438e863b0dc60dfc6f08fed020e1c7c385800d06e223143be803b0802067c078823f048e003a01ec009158500e6010800906ae11b405d86af0d6a378c3b680390c8a119c03c8b39159e210464f8fc1059600142f385e90af6192432585ad020900e61ab8de10e3a02ec2368039193e2cdc59685df0bd617841ae816900222bcc59a8b25162a0b740ad85c108f23c54268403988da002459c40378d4e04d2010c007002100761648ddd0271004e17880410b0a0252004c01100260514186801105aa42cc009801d002213fc0038079090203f424e871f00120b546ff88d68013004400380790902007427f80fd093a1c7c353871d1bc2004c16a82f111b22ba44b88ad7006e1c9c84f80a5053a00f42fa85851aea0024568401d8026007433c826500210076010801300220b5485988f300b2414438f801d0d4e37fc0588b36803b246c00e89188043004416a8059216600e4009801105aa42cc17880208013045400484f90083076416a8e170556156a01ec1d901510086008805909020b5401e85790042119c00e849b07862462010c23b1696246c05e846900aa2edc06c8b570e3e2c743538020807b076402c823b1d3a199405a8b0703922ccc01e81a11c062c3201ec01d00662c3a01cc9ad003a26aa012c0590021004e00980390cf20092009c0390cf21c440094039802200e401e82d52166001c03c800d003a2afa01fc4671cc100f601c8467007a03ac205888a807b004401c800700f21204233801f05a2026c13f8987093a1c7c3538de30e5a04dc0238de7012e039c2ac85a3007a3e244b6403d84760edc02d40399582246c4d6846901b6102a01bcacb00662b72015c48508d2))) (q (q (ReplayFast.packedGroup 4 0xa7a015c0c3003900a6004867d002900060009092804f000401640258002215a011c00116bd008600089a4803f0004538401d80022d0a00dc001166100660008b52802f0004582401580022daa008c0011421003e0008910801b0004570400b8002048a004c00116d9001e0008090800b000455c400396de00060028001028a000a002c007000a000c008800900163a6c4b64007800a2b94003800b0012000c00882d503b200941778913001a15b46fd809708d200140018bb700461c7c4b786a700a203da006c005004a00440018009001611a40ec82ef01c24144015800c800f002c003800f0021001e00584690012121424d871d0ec600140018011004a001c0ec848b05de008c00b8971002a258a00bc025000a003638e876309161c7c353897112ca258c2fa8915053a3ea44b7400b800a235a004c00500122b9a002c005001a000c0048011004a001c0ec800b176e1c743b1801705de003c36a8034802f002c0128bb70e3a1d8c6f08011000e00240078b131d6600d2005c0250902000c00881d9002e0bbc005846709361c743b186d50119005e0128481001223a4491846709361c746f08eb31121003e001805905aa0f0c5db400d80060bcc0028009002200940ec82d509020994006846905922edc38e871f1bc21a9c6ff846f012e) (ReplayFast.packedGroup 3 0x14008801700060b9400580130042124c0078143193e1abc2f186a700523a6c744801e8027007405e8020800302fc00180210fbe081c0004011801e008400880130056000a009c011004a00540058021000e003433c80091bee38043ab80191bc209f477e80228023009400a800b000e00340028011000619e40048df70b521d7c63b8691003e02c4396801b012e004a008c005004a0084003800d0cba25ac10280270d4a0044058801b044a007c0ec9076804b002c0108007001a009430d867b0052000c23a802d000a25ac74d86a51fa6007a016c98f0176088420b86af0fbe378c2bd857d206a379c2698edf0b4a)) (q (ReplayFast.packedGroup 1 0x2423a82d10c72004400b800b0cf60054003800d045637dc2d4875d0ebe1d8436986911f7a055401082e31fa61cb4373801f012e074c77540018002) (ReplayFast.packedGroup 0 0x4007812d061a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23828 : (runProg 6 (evenMask 217) (s23828,get4 s23828 0) p23828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h56 h64 h76 h80 h92 h96 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23828 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4408 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1145 u88 88),(R (R Z5392 u103 103) u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2158 u44 44),Z6244,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3037⟩,⟨⟨(R u76 Z181 76),(R (R Z5064 u78 78) u79 79),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1406,Z5508,Z1406,Z1406⟩,⟨(R u45 Z2383 45),Z6564,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3318⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5174 u56 56) u78 78) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5693 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z6867 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3675⟩,⟨⟨Z967,(R Z5278 u79 79),Z967,Z967⟩,⟨Z1894,Z5968,Z1894,Z1894⟩,⟨(R Z2810 u56 56),(R Z7580 u92 92),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨Z35,Z4492,Z35,Z35⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5425,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2209,Z6378,Z2209,Z2209⟩,Z3061⟩,⟨⟨(R u8 Z263 8),(R (R Z5083 u78 78) u112 112),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u29 Z1476 29),Z5558,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6608,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3427⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5191 u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1737,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1737,Z1737⟩,⟨Z2644,Z6966,Z2644,Z2644⟩,Z3761⟩,⟨⟨Z991,(R Z5301 u79 79),Z991,Z991⟩,⟨Z1961,Z6024,Z1961,Z1961⟩,⟨Z2942,(R (R Z7734 u44 44) u108 108),Z2942,Z2942⟩,(R Z4218 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4605 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1321,Z5451,Z1321,Z1321⟩,⟨(R u45 Z2312 45),Z6426,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z318,(R Z5103 u78 78),Z318,Z318⟩,⟨(R u93 Z1498 93),(R (R Z5582 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2517 113),Z6660,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3498⟩,⟨⟨(R Z747 u16 16),(R Z5213 u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1813 u103 103),(R (R (R Z5824 u56 56) u103 103) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2677 u120 120),(R (R Z7061 u44 44) u108 108),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3820⟩,⟨⟨Z1019,Z5324,Z1019,Z1019⟩,⟨Z1987,Z6096,Z1987,Z1987⟩,⟨Z2984,(R (R Z7800 u44 44) u108 108),Z2984,Z2984⟩,(R Z4294 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4702 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1357 u92 92),(R Z5485 u103 103),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2329,(R Z6524 u92 92),Z2329,Z2329⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z5133 u78 78) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1564 29),(R (R (R Z5643 u56 56) u112 112) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2551 113),(R Z6795 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3589⟩,⟨⟨Z921,(R Z5234 u79 79),Z921,Z921⟩,⟨Z1847,(R Z5854 u112 112),Z1847,Z1847⟩,⟨Z2768,(R (R Z7355 u44 44) u108 108),Z2768,Z2768⟩,Z3879⟩,⟨⟨(R u93 Z1083 93),Z5357,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R Z6142 u44 44) u108 108),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,Z3005,(R (R Z4354 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4420,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1154 24),(R (R Z5399 u56 56) u120 120),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2179,(R (R Z6268 u44 44) u108 108),Z2179,Z2179⟩,Z3043⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5068 u78 78) u79 79) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1410 u92 92),Z5525,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2393 45),(R (R Z6576 u44 44) u108 108),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3328⟩,⟨⟨Z529,(R (R (R Z5179 u56 56) u78 78) u120 120),Z529,Z529⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5700 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),(R Z6900 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3688⟩,⟨⟨Z971,(R Z5283 u79 79),Z971,Z971⟩,⟨(R Z1920 u103 103),Z5980,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2835 u120 120),(R (R Z7598 u44 44) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R (R (R Z4173 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4504,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1254,Z5433,Z1254,Z1254⟩,⟨Z2232,Z6396,Z2232,Z2232⟩,Z3083⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5087 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1486 93),(R Z5563 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2505 49),Z6620,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3456⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z5196 u79 79),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1760,Z5801,Z1760,Z1760⟩,⟨Z2652,(R (R Z6991 u64 64) u92 92),Z2652,Z2652⟩,Z3765⟩,⟨⟨Z997,(R (R Z5306 u79 79) u112 112),Z997,Z997⟩,⟨Z1965,Z6036,Z1965,Z1965⟩,⟨Z2959,(R (R Z7750 u44 44) u108 108),Z2959,Z2959⟩,(R (R Z4234 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4628 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1327,Z5470,Z1327,Z1327⟩,⟨(R u109 Z2316 109),Z6436,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5110 u78 78) u112 112),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1506 29),(R Z5593 u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2522,(R Z6688 u64 64),Z2522,Z2522⟩,Z3512⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5218 u56 56) u79 79) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1818,(R (R (R Z5832 u56 56) u103 103) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2682 49),(R Z7106 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3830⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5328,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1994,Z6108,Z1994,Z1994⟩,⟨Z2988,(R Z7811 u64 64),Z2988,Z2988⟩,(R (R Z4300 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4710 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1364,(R (R Z5490 u56 56) u120 120),Z1364,Z1364⟩,⟨(R u45 Z2333 45),(R (R Z6532 u64 64) u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3242⟩,⟨⟨Z465,(R Z5137 u78 78),Z465,Z465⟩,⟨(R u29 Z1568 29),Z5650,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2555 113),Z6810,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3613⟩,⟨⟨Z925,(R Z5241 u79 79),Z925,Z925⟩,⟨Z1854,(R (R Z5859 u56 56) u120 120),Z1854,Z1854⟩,⟨Z2778,Z7495,Z2778,Z2778⟩,Z3883⟩,⟨⟨(R u24 Z1107 24),Z5362,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z2084 45),Z6154,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3016,Z4365⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4452 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1187,(R (R (R Z5408 u56 56) u112 112) u120 120),Z1187,Z1187⟩,⟨(R Z2184 u108 108),Z6286,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3047⟩,⟨⟨(R u65 Z232 65),(R (R Z5072 u78 78) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1417,Z5529,Z1417,Z1417⟩,⟨(R u45 Z2397 45),Z6588,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3337⟩,⟨⟨(R u76 Z541 76),(R (R (R (R Z5183 u56 56) u78 78) u112 112) u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1712,(R (R Z5704 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2613 113),Z6924,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3719⟩,⟨⟨Z981,(R (R (R (R Z5288 u56 56) u79 79) u103 103) u120 120),Z981,Z981⟩,⟨Z1937,Z5996,Z1937,Z1937⟩,⟨(R Z2839 u103 103),(R (R (R Z7690 u44 44) u92 92) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z4186 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4568,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1287 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2238 u108 108),Z6410,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R Z298 u78 78),(R Z5095 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1490 93),Z5569,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2509 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3463⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5204 u56 56) u79 79) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1765,(R (R (R Z5807 u56 56) u112 112) u120 120),Z1765,Z1765⟩,⟨Z2663,Z7014,Z2663,Z2663⟩,Z3793⟩,⟨⟨(R u24 Z1002 24),(R Z5311 u79 79),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1971,Z6062,Z1971,Z1971⟩,⟨Z2970,(R (R Z7769 u44 44) u108 108),Z2970,Z2970⟩,(R Z4246 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4660 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1341,Z5474,Z1341,Z1341⟩,⟨(R u109 Z2320 109),(R Z6448 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3201⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z5114 u78 78),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u29 Z1510 29),Z5623,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2526 49),Z6713,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5222 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1824,(R Z5837 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2713 113),(R (R Z7145 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3861⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z5336 u56 56) u120 120),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2002,(R Z6126 u92 92),Z2002,Z2002⟩,⟨Z2992,(R (R (R Z7829 u44 44) u64 64) u108 108),Z2992,Z2992⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4718 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1375,(R (R (R Z5499 u56 56) u112 112) u120 120),Z1375,Z1375⟩,⟨(R u45 Z2337 45),Z6540,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3260⟩,⟨⟨Z479,(R (R (R Z5161 u56 56) u78 78) u120 120),Z479,Z479⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z5675 u112 112),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨Z2574,(R Z6831 u92 92),Z2574,Z2574⟩,Z3639⟩,⟨⟨Z931,(R Z5245 u79 79),Z931,Z931⟩,⟨Z1863,(R Z5866 u112 112),Z1863,Z1863⟩,⟨(R Z2782 u120 120),(R Z7517 u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R Z3942 u103 103)⟩,⟨⟨Z1127,Z5376,Z1127,Z1127⟩,⟨(R u109 Z2121 109),(R Z6166 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3028,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4466,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1197 u88 88),Z5416,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2188 u108 108),Z6362,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3051⟩,⟨⟨(R u8 Z249 8),(R Z5078 u78 78),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R Z1437 u12 12),(R (R Z5547 u56 56) u120 120),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6600 u64 64),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3357⟩,⟨⟨(R u76 Z548 76),(R (R (R Z5187 u56 56) u78 78) u120 120),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1730,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1730,Z1730⟩,⟨(R u113 Z2617 113),(R Z6958 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3738⟩,⟨⟨Z986,(R (R (R Z5294 u56 56) u79 79) u120 120),Z986,Z986⟩,⟨Z1951,Z6008,Z1951,Z1951⟩,⟨(R u113 Z2928 113),(R (R Z7711 u64 64) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4198 u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4592 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1304,Z5445,Z1304,Z1304⟩,⟨(R u45 Z2297 45),Z6418,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u8 Z305 8),(R Z5099 u78 78),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u93 Z1494 93),(R (R (R Z5577 u56 56) u112 112) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2513 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3488⟩,⟨⟨(R Z695 u16 16),(R Z5208 u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1799,(R (R Z5813 u56 56) u120 120),Z1799,Z1799⟩,⟨Z2670,(R Z7030 u64 64),Z2670,Z2670⟩,Z3800⟩,⟨⟨(R u24 Z1008 24),Z5317,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1975,(R (R Z6076 u44 44) u108 108),Z1975,Z1975⟩,⟨Z2978,(R (R Z7780 u44 44) u108 108),Z2978,Z2978⟩,Z4258⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4694 u56 56) u112 112) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1353,Z5480,Z1353,Z1353⟩,⟨(R u109 Z2324 109),(R (R (R Z6508 u44 44) u92 92) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3208⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z5125 u78 78),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u93 Z1531 93),(R Z5638 u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2531 49),Z6740,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3575⟩,⟨⟨Z905,(R Z5229 u79 79),Z905,Z905⟩,⟨Z1831,(R (R Z5849 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2734,(R Z7162 u64 64),Z2734,Z2734⟩,Z3874⟩,⟨⟨(R u93 Z1070 93),Z5342,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u8 Z2037 8),Z6134,(R u8 Z2037 8),(R u8 Z2037 8)⟩,Z2996,Z4342⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z5058 u78 78) u79 79),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1383,(R (R Z5504 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u109 Z2361 109),Z6548,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u96 Z3294 96)⟩,⟨⟨Z495,(R (R (R (R Z5168 u56 56) u78 78) u103 103) u120 120),Z495,Z495⟩,⟨(R u96 (R u80 Z1642 80) 96),(R (R Z5682 u103 103) u112 112),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u49 Z2579 49),(R (R Z6856 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3649⟩,⟨⟨Z941,(R (R (R Z5254 u56 56) u79 79) u120 120),Z941,Z941⟩,⟨(R Z1869 u108 108),Z5883,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2787,(R (R Z7539 u44 44) u108 108),Z2787,Z2787⟩,(R Z4126 u78 78)⟩,⟨⟨Z1140,Z5383,Z1140,Z1140⟩,⟨Z2136,Z6200,Z2136,Z2136⟩,Z3032,(R Z4392 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4410,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1146,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1146,Z1146⟩,⟨(R Z2159 u44 44),(R Z6252 u92 92),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3038⟩,⟨⟨(R u76 Z182 76),(R (R (R Z5065 u78 78) u79 79) u103 103),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1407 u92 92),Z5515,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2384 45),Z6570,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3323⟩,⟨⟨Z512,(R Z5176 u78 78),Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5694 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3680⟩,⟨⟨Z968,(R Z5279 u79 79),Z968,Z968⟩,⟨(R u109 Z1905 109),Z5974,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2828,(R Z7582 u92 92),Z2828,Z2828⟩,(R Z4162 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4494 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5427 u56 56) u120 120),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R Z2211 u44 44),Z6384,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3067⟩,⟨⟨Z267,(R (R (R Z5084 u56 56) u78 78) u120 120),Z267,Z267⟩,⟨(R u29 Z1483 29),(R Z5560 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2490 49),Z6612,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3430⟩,⟨⟨(R u76 Z593 76),(R Z5192 u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1749,(R Z5793 u103 103),Z1749,Z1749⟩,⟨(R Z2649 u56 56),(R Z6970 u64 64),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3762⟩,⟨⟨(R u24 Z994 24),(R Z5302 u79 79),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1962,(R Z6026 u64 64),Z1962,Z1962⟩,⟨Z2946,(R (R Z7741 u44 44) u108 108),Z2946,Z2946⟩,(R (R Z4222 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4608 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1322,Z5452,Z1322,Z1322⟩,⟨(R u109 Z2313 109),Z6428,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z320,(R (R Z5107 u78 78) u103 103),Z320,Z320⟩,⟨(R u93 Z1499 93),(R (R Z5583 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2518 113),Z6666,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3503⟩,⟨⟨(R Z748 u16 16),(R (R Z5214 u79 79) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1814 u103 103),(R (R (R (R Z5828 u56 56) u103 103) u112 112) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2678,Z7066,Z2678,Z2678⟩,Z3821⟩,⟨⟨Z1025,Z5325,Z1025,Z1025⟩,⟨Z1989,(R Z6098 u64 64),Z1989,Z1989⟩,⟨Z2985,(R (R Z7801 u44 44) u108 108),Z2985,Z2985⟩,(R Z4296 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4706 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1358,(R Z5486 u103 103),Z1358,Z1358⟩,⟨(R u45 Z2330 45),(R Z6525 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5134 u56 56) u78 78) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1565 29),(R Z5645 u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2552 113),(R (R Z6799 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3591⟩,⟨⟨Z922,(R Z5235 u79 79),Z922,Z922⟩,⟨Z1848,(R Z5856 u112 112),Z1848,Z1848⟩,⟨Z2769,(R (R Z7370 u44 44) u108 108),Z2769,Z2769⟩,Z3880⟩,⟨⟨Z1095,(R Z5358 u112 112),Z1095,Z1095⟩,⟨(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R Z6144 u44 44) u108 108),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120)⟩,Z3006,(R (R Z4356 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4422,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1155 24),(R (R Z5404 u56 56) u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2180,Z6272,Z2180,Z2180⟩,Z3044⟩,⟨⟨(R u1 Z201 1),(R (R (R (R Z5069 u56 56) u78 78) u79 79) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1411 u92 92),Z5526,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2394 45),Z6580,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3331⟩,⟨⟨Z530,(R Z5180 u78 78),Z530,Z530⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5701 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),Z6903,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3708⟩,⟨⟨Z972,(R Z5284 u79 79),Z972,Z972⟩,⟨Z1924,(R Z5986 u92 92),Z1924,Z1924⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7605 u44 44) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R (R (R Z4174 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4506,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1255 29),Z5434,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2235,(R Z6397 u64 64),Z2235,Z2235⟩,Z3089⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z5090 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1487 93),(R Z5564 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2506 113),(R (R Z6630 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3458⟩,⟨⟨Z618,(R Z5201 u79 79),Z618,Z618⟩,⟨Z1761,(R Z5802 u112 112),Z1761,Z1761⟩,⟨(R Z2653 u56 56),(R Z7008 u64 64),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3767⟩,⟨⟨Z998,(R (R (R Z5307 u56 56) u79 79) u120 120),Z998,Z998⟩,⟨Z1966,Z6048,Z1966,Z1966⟩,⟨Z2962,(R (R Z7751 u44 44) u108 108),Z2962,Z2962⟩,(R (R Z4236 u79 79) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4636 u56 56) u103 103) u120 120),Z88,Z88⟩,⟨Z1329,Z5471,Z1329,Z1329⟩,⟨(R u109 Z2317 109),Z6440,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z5111 u56 56) u78 78) u120 120),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1507 29),Z5596,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2523 49),Z6692,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3524⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5219 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1819,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1819,Z1819⟩,⟨(R u49 Z2687 49),(R Z7120 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3843⟩,⟨⟨(R Z1038 u88 88),Z5331,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1996,Z6114,Z1996,Z1996⟩,⟨Z2989,(R Z7814 u64 64),Z2989,Z2989⟩,Z4304⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4712 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1368,Z5493,Z1368,Z1368⟩,⟨(R u45 Z2334 45),Z6534,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3243⟩,⟨⟨Z466,(R (R (R Z5153 u56 56) u78 78) u120 120),Z466,Z466⟩,⟨(R u29 Z1569 29),Z5652,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2556 113),(R (R Z6811 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3620⟩,⟨⟨Z926,(R (R Z5242 u79 79) u112 112),Z926,Z926⟩,⟨Z1856,(R (R (R Z5863 u56 56) u112 112) u120 120),Z1856,Z1856⟩,⟨Z2779,Z7496,Z2779,Z2779⟩,Z3884⟩,⟨⟨(R u24 Z1108 24),Z5373,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z2110 109),Z6156,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3018,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4454 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1193,(R (R Z5412 u56 56) u120 120),Z1193,Z1193⟩,⟨(R Z2185 u108 108),Z6288,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3048⟩,⟨⟨(R u65 Z233 65),(R Z5073 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1422,Z5530,Z1422,Z1422⟩,⟨(R u45 Z2398 45),Z6592,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3341⟩,⟨⟨(R u76 Z542 76),(R (R Z5184 u78 78) u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1723,Z5707,Z1723,Z1723⟩,⟨(R u113 Z2614 113),Z6927,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3733⟩,⟨⟨Z983,(R (R Z5289 u79 79) u103 103),Z983,Z983⟩,⟨Z1940,(R (R Z6002 u44 44) u108 108),Z1940,Z1940⟩,⟨(R u49 Z2895 49),(R (R (R Z7698 u44 44) u92 92) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4190 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4574 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1292 93),Z5441,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2239 u108 108),Z6412,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z5096 u78 78),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1491 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2510 113),(R (R Z6640 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3464⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5205 u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1770,(R Z5808 u112 112),Z1770,Z1770⟩,⟨Z2664,(R Z7015 u64 64),Z2664,Z2664⟩,Z3794⟩,⟨⟨Z1004,(R Z5312 u79 79),Z1004,Z1004⟩,⟨Z1972,Z6064,Z1972,Z1972⟩,⟨Z2973,(R Z7775 u64 64),Z2973,Z2973⟩,(R Z4250 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4670,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1342,Z5475,Z1342,Z1342⟩,⟨(R u109 Z2321 109),(R Z6496 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3205⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z5121 u78 78),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z5627 u103 103) u112 112),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u49 Z2527 49),Z6723,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5223 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1825,(R (R (R Z5843 u56 56) u112 112) u120 120),Z1825,Z1825⟩,⟨(R u113 Z2714 113),Z7146,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3866⟩,⟨⟨Z1042,Z5338,Z1042,Z1042⟩,⟨Z2030,(R Z6128 u92 92),Z2030,Z2030⟩,⟨Z2993,(R (R Z7830 u44 44) u108 108),Z2993,Z2993⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4720 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1376,(R Z5500 u112 112),Z1376,Z1376⟩,⟨(R u45 Z2338 45),(R (R Z6542 u44 44) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3261⟩,⟨⟨(R Z483 u12 12),(R Z5163 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1590 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,(R Z6833 u92 92),Z2575,Z2575⟩,Z3641⟩,⟨⟨Z932,(R Z5246 u79 79),Z932,Z932⟩,⟨(R Z1865 u108 108),(R (R Z5869 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2783 u120 120),(R Z7520 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R (R Z3958 u56 56) u120 120)⟩,⟨⟨Z1128,(R (R Z5378 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u109 Z2122 109),(R Z6168 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3029,Z4376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4476,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1198 u88 88),Z5417,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2189,Z6366,Z2189,Z2189⟩,Z3052⟩,⟨⟨Z255,(R (R Z5080 u78 78) u103 103),Z255,Z255⟩,⟨(R (R Z1439 u12 12) u32 32),Z5548,(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6602 u44 44) u108 108),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3395⟩,⟨⟨Z554,(R (R (R Z5188 u56 56) u78 78) u120 120),Z554,Z554⟩,⟨Z1734,(R Z5767 u103 103),Z1734,Z1734⟩,⟨Z2626,(R Z6960 u92 92),Z2626,Z2626⟩,Z3756⟩,⟨⟨Z988,(R Z5296 u79 79),Z988,Z988⟩,⟨Z1953,Z6012,Z1953,Z1953⟩,⟨(R u113 Z2933 113),(R (R (R Z7715 u44 44) u92 92) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4200 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4594,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1307,Z5447,Z1307,Z1307⟩,⟨(R u45 Z2298 45),Z6420,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u8 Z308 8),(R Z5100 u78 78),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1495 93),(R Z5578 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3489⟩,⟨⟨Z696,(R Z5209 u79 79),Z696,Z696⟩,⟨Z1800,Z5815,Z1800,Z1800⟩,⟨Z2674,(R Z7035 u64 64),Z2674,Z2674⟩,Z3811⟩,⟨⟨Z1009,Z5320,Z1009,Z1009⟩,⟨Z1976,Z6080,Z1976,Z1976⟩,⟨Z2979,(R (R (R Z7781 u44 44) u64 64) u108 108),Z2979,Z2979⟩,Z4266⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4695 u56 56) u112 112) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1354 u92 92),(R Z5481 u103 103),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2325 109),(R Z6510 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3209⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z5126 u78 78),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u93 Z1533 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2532 49),(R (R Z6741 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3581⟩,⟨⟨Z906,(R (R Z5230 u79 79) u112 112),Z906,Z906⟩,⟨Z1834,Z5851,Z1834,Z1834⟩,⟨Z2743,(R (R (R Z7277 u44 44) u64 64) u108 108),Z2743,Z2743⟩,Z3875⟩,⟨⟨(R u93 Z1076 93),(R (R Z5348 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u8 Z2039 8),Z6136,(R u8 Z2039 8),(R u8 Z2039 8)⟩,Z2997,Z4345⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5059 u78 78) u79 79),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1401,(R (R Z5505 u56 56) u120 120),Z1401,Z1401⟩,⟨(R u109 Z2363 109),Z6552,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u96 Z3297 96)⟩,⟨⟨(R u76 Z499 76),(R (R Z5170 u78 78) u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u96 (R u80 Z1648 80) 96),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u96 (R u80 Z1648 80) 96),(R u96 (R u80 Z1648 80) 96)⟩,⟨(R u49 Z2586 49),Z6857,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3651⟩,⟨⟨Z957,(R Z5256 u79 79),Z957,Z957⟩,⟨(R Z1870 u108 108),(R (R Z5926 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2802,(R (R Z7546 u44 44) u108 108),Z2802,Z2802⟩,(R Z4130 u78 78)⟩,⟨⟨(R Z1142 u88 88),(R (R Z5386 u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2146,(R (R Z6208 u44 44) u108 108),Z2146,Z2146⟩,Z3033,Z4394⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4414,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1147 u88 88),(R Z5394 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2170,Z6260,Z2170,Z2170⟩,Z3041⟩,⟨⟨(R u76 Z187 76),(R (R Z5066 u78 78) u79 79),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1408 u92 92),(R (R Z5517 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2385 45),Z6572,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3325⟩,⟨⟨Z524,(R Z5177 u78 78),Z524,Z524⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5698 u56 56) u112 112) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),Z6893,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3682⟩,⟨⟨Z969,(R (R Z5280 u79 79) u112 112),Z969,Z969⟩,⟨(R u109 Z1906 109),Z5976,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2831,(R (R Z7587 u64 64) u92 92),Z2831,Z2831⟩,(R (R Z4170 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4498 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5428,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R Z2212 u44 44),Z6386,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3079⟩,⟨⟨Z283,(R Z5085 u78 78),Z283,Z283⟩,⟨(R u93 Z1484 93),(R (R Z5561 u103 103) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2494 49),Z6614,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3451⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5194 u79 79),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1754,(R (R Z5798 u56 56) u120 120),Z1754,Z1754⟩,⟨(R Z2650 u56 56),(R Z6984 u92 92),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3763⟩,⟨⟨(R u24 Z995 24),(R (R (R (R Z5303 u56 56) u79 79) u112 112) u120 120),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1963,(R Z6028 u64 64),Z1963,Z1963⟩,⟨Z2953,(R Z7747 u64 64),Z2953,Z2953⟩,(R (R Z4224 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4612,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1323,Z5453,Z1323,Z1323⟩,⟨(R u109 Z2314 109),Z6432,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3158⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z5108 u78 78),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1500,Z5585,Z1500,Z1500⟩,⟨(R u113 Z2519 113),Z6676,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5215 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1815,(R (R Z5829 u103 103) u112 112),Z1815,Z1815⟩,⟨(R Z2679 u120 120),(R (R Z7088 u44 44) u108 108),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3823⟩,⟨⟨Z1031,Z5326,Z1031,Z1031⟩,⟨Z1990,(R Z6100 u64 64),Z1990,Z1990⟩,⟨Z2986,(R (R (R Z7802 u44 44) u64 64) u108 108),Z2986,Z2986⟩,(R (R Z4297 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4708 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1359 u92 92),(R Z5487 u103 103),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2331 45),(R Z6526 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z455,(R Z5135 u78 78),Z455,Z455⟩,⟨(R u29 Z1566 29),(R (R Z5648 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2553 113),Z6800,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3595⟩,⟨⟨Z923,(R Z5238 u79 79),Z923,Z923⟩,⟨Z1850,(R (R Z5857 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2770,(R (R (R Z7382 u44 44) u64 64) u108 108),Z2770,Z2770⟩,Z3881⟩,⟨⟨(R u24 Z1096 24),(R (R Z5359 u56 56) u120 120),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),Z6146,(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120)⟩,Z3009,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4440 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1158 24),Z5405,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2182,Z6280,Z2182,Z2182⟩,Z3045⟩,⟨⟨(R u65 Z221 65),(R (R Z5070 u78 78) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1412,(R Z5527 u112 112),Z1412,Z1412⟩,⟨(R u45 Z2395 45),Z6584,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3333⟩,⟨⟨Z531,(R Z5181 u78 78),Z531,Z531⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5702 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),Z6909,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3715⟩,⟨⟨Z979,(R (R Z5286 u79 79) u103 103),Z979,Z979⟩,⟨Z1934,(R Z5988 u92 92),Z1934,Z1934⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7611 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R (R (R Z4175 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4510,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1281 93),Z5436,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2236 u108 108),(R Z6400 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3099 u108 108)⟩,⟨⟨(R Z296 u72 72),(R Z5093 u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1488 93),(R Z5565 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2507 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3460⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5202 u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1762,(R (R Z5803 u56 56) u120 120),Z1762,Z1762⟩,⟨(R Z2654 u56 56),(R (R Z7009 u44 44) u108 108),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3769⟩,⟨⟨(R u24 Z1000 24),(R (R (R Z5308 u56 56) u79 79) u120 120),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1967,Z6052,Z1967,Z1967⟩,⟨Z2964,(R (R Z7752 u44 44) u108 108),Z2964,Z2964⟩,(R (R (R Z4239 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4648 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1330,Z5472,Z1330,Z1330⟩,⟨(R u109 Z2318 109),Z6444,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3183⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z5112 u78 78),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1508 29),(R Z5617 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2524 49),Z6696,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3547⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5220 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1821,(R (R (R Z5834 u56 56) u103 103) u120 120),Z1821,Z1821⟩,⟨(R u49 Z2693 49),(R (R Z7127 u64 64) u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3854⟩,⟨⟨(R Z1039 u92 92),(R Z5332 u103 103),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1999,Z6118,Z1999,Z1999⟩,⟨Z2990,(R (R Z7825 u44 44) u108 108),Z2990,Z2990⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4714 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,(R (R Z5495 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u45 Z2335 45),Z6536,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3245⟩,⟨⟨Z476,(R Z5158 u78 78),Z476,Z476⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5664 u103 103),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2557 113),Z6812,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3632⟩,⟨⟨Z927,(R (R (R Z5243 u56 56) u79 79) u120 120),Z927,Z927⟩,⟨Z1857,(R (R (R Z5864 u56 56) u112 112) u120 120),Z1857,Z1857⟩,⟨Z2780,(R (R (R Z7515 u44 44) u92 92) u108 108),Z2780,Z2780⟩,Z3885⟩,⟨⟨(R u24 Z1111 24),(R Z5374 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2115 109),Z6160,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3023,Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4456 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1195 u88 88),(R (R Z5413 u56 56) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2186 u108 108),(R Z6358 u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3049⟩,⟨⟨Z244,(R Z5074 u78 78),Z244,Z244⟩,⟨Z1428,Z5531,Z1428,Z1428⟩,⟨(R u109 Z2420 109),Z6594,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3351⟩,⟨⟨(R u76 Z546 76),(R (R Z5185 u78 78) u112 112),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1727,(R (R Z5757 u56 56) u120 120),Z1727,Z1727⟩,⟨(R u113 Z2615 113),(R Z6931 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3735⟩,⟨⟨Z984,(R (R Z5290 u79 79) u103 103),Z984,Z984⟩,⟨Z1943,(R (R Z6004 u44 44) u108 108),Z1943,Z1943⟩,⟨(R u113 Z2921 113),(R (R (R Z7705 u44 44) u92 92) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4194 u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4576 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1293 93),Z5442,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2240 u108 108),Z6414,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨Z300,(R (R Z5097 u78 78) u112 112),Z300,Z300⟩,⟨(R u93 Z1492 93),Z5574,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2511 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3465⟩,⟨⟨(R Z693 u16 16),(R Z5206 u79 79),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1788,(R (R Z5811 u56 56) u120 120),Z1788,Z1788⟩,⟨Z2668,(R (R Z7016 u44 44) u108 108),Z2668,Z2668⟩,Z3795⟩,⟨⟨(R u24 Z1006 24),Z5314,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1973,Z6068,Z1973,Z1973⟩,⟨Z2975,(R (R Z7776 u44 44) u108 108),Z2975,Z2975⟩,(R Z4252 u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4680 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1343,(R (R Z5477 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u109 Z2322 109),(R Z6500 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3206⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z5122 u78 78) u112 112),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u49 Z2528 49),(R (R Z6724 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3569⟩,⟨⟨Z883,(R Z5225 u79 79),Z883,Z883⟩,⟨Z1828,(R (R Z5847 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2719 113),(R Z7151 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3868⟩,⟨⟨(R u29 Z1044 29),Z5339,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u8 Z2034 8),Z6130,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2994,(R (R (R Z7831 u44 44) u64 64) u108 108),Z2994,Z2994⟩,Z4336⟩⟩,⟨⟨⟨Z139,Z4730,Z139,Z139⟩,⟨Z1380,(R Z5501 u112 112),Z1380,Z1380⟩,⟨(R u45 Z2339 45),(R (R Z6544 u44 44) u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3263⟩,⟨⟨(R u76 Z488 76),(R (R Z5165 u78 78) u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1592 93),Z5679,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2576 49),(R (R Z6841 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3642⟩,⟨⟨Z933,(R Z5249 u79 79),Z933,Z933⟩,⟨(R Z1866 u108 108),(R (R Z5870 u56 56) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2784 u120 120),(R (R Z7524 u44 44) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R (R Z4122 u78 78) u79 79)⟩,⟨⟨Z1138,Z5380,Z1138,Z1138⟩,⟨(R u109 Z2128 109),Z6180,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3030,Z4384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4478,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1199 u88 88),Z5419,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2203,(R (R Z6374 u44 44) u108 108),Z2203,Z2203⟩,Z3054⟩,⟨⟨(R u8 Z261 8),(R Z5081 u78 78),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u29 Z1468 29),(R (R Z5555 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6604 u44 44) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3399⟩,⟨⟨Z558,(R (R (R Z5189 u56 56) u78 78) u120 120),Z558,Z558⟩,⟨Z1735,(R (R Z5784 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2628,Z6963,Z2628,Z2628⟩,Z3758⟩,⟨⟨Z989,(R (R Z5298 u79 79) u112 112),Z989,Z989⟩,⟨Z1954,Z6016,Z1954,Z1954⟩,⟨(R u113 Z2934 113),(R (R (R Z7716 u44 44) u92 92) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4202 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4596,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1316,Z5448,Z1316,Z1316⟩,⟨(R u45 Z2299 45),(R (R Z6422 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u8 Z309 8),(R Z5101 u78 78),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u93 Z1496 93),(R Z5580 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3495⟩,⟨⟨(R Z745 u16 16),(R Z5210 u79 79),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1811,Z5816,Z1811,Z1811⟩,⟨(R Z2675 u120 120),Z7045,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3813⟩,⟨⟨Z1013,Z5321,Z1013,Z1013⟩,⟨Z1983,Z6084,Z1983,Z1983⟩,⟨Z2982,(R (R Z7797 u44 44) u108 108),Z2982,Z2982⟩,Z4276⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4696 u56 56) u112 112) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1355 u92 92),(R Z5482 u103 103),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2326 109),(R Z6512 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3211⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z5131 u78 78),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1535 93),Z5641,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2549 113),(R Z6747 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3582⟩,⟨⟨Z907,(R (R (R Z5231 u56 56) u79 79) u120 120),Z907,Z907⟩,⟨Z1837,Z5852,Z1837,Z1837⟩,⟨Z2754,(R (R Z7313 u44 44) u108 108),Z2754,Z2754⟩,Z3876⟩,⟨⟨(R u93 Z1077 93),Z5353,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u8 Z2045 8),Z6138,(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z2998,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z5060 u78 78) u79 79),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1402,Z5506,Z1402,Z1402⟩,⟨(R (R Z2381 u78 78) u112 112),Z6554,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(R u96 Z3303 96)⟩,⟨⟨(R u76 Z500 76),(R (R Z5171 u78 78) u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u96 (R (R Z1654 u88 88) u92 92) 96),(R (R Z5689 u56 56) u120 120),(R u96 (R (R Z1654 u88 88) u92 92) 96),(R u96 (R (R Z1654 u88 88) u92 92) 96)⟩,⟨(R u49 Z2587 49),(R Z6862 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3668⟩,⟨⟨Z959,(R (R Z5269 u79 79) u103 103),Z959,Z959⟩,⟨(R u45 Z1873 45),Z5934,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2805,(R (R Z7550 u44 44) u108 108),Z2805,Z2805⟩,(R Z4133 u78 78)⟩,⟨⟨(R Z1143 u88 88),Z5389,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2156,Z6224,Z2156,Z2156⟩,Z3034,(R Z4402 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4418,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1148,(R Z5395 u103 103),Z1148,Z1148⟩,⟨Z2171,(R (R Z6266 u44 44) u108 108),Z2171,Z2171⟩,Z3042⟩,⟨⟨(R Z190 u72 72),(R (R Z5067 u78 78) u79 79),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1409 u92 92),(R Z5524 u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2386 45),(R (R Z6574 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3327⟩,⟨⟨Z525,(R (R Z5178 u78 78) u112 112),Z525,Z525⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5699 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z6894 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3684⟩,⟨⟨Z970,(R (R (R Z5281 u56 56) u79 79) u120 120),Z970,Z970⟩,⟨(R u109 Z1917 109),Z5978,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7590 u44 44) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R (R Z4172 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4500 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R u24 Z1223 24) u32 32) u56 56),Z5430,(R (R (R u24 Z1223 24) u32 32) u56 56),(R (R (R u24 Z1223 24) u32 32) u56 56)⟩,⟨Z2229,Z6392,Z2229,Z2229⟩,Z3080⟩,⟨⟨Z292,(R Z5086 u78 78),Z292,Z292⟩,⟨(R u93 Z1485 93),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2496 49),Z6616,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3452⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5195 u79 79),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1755,Z5800,Z1755,Z1755⟩,⟨(R Z2651 u56 56),(R Z6987 u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3764⟩,⟨⟨(R u24 Z996 24),(R (R Z5304 u79 79) u112 112),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1964,Z6035,Z1964,Z1964⟩,⟨Z2958,(R (R Z7748 u44 44) u108 108),Z2958,Z2958⟩,(R Z4226 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4618,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1326,(R Z5465 u103 103),Z1326,Z1326⟩,⟨(R u109 Z2315 109),Z6434,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z5109 u78 78),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1505 29),Z5586,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2521 113),Z6680,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5216 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1817 u103 103),(R (R Z5831 u103 103) u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2680 u120 120),Z7099,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3824⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5327,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1993,Z6102,Z1993,Z1993⟩,⟨Z2987,(R Z7807 u64 64),Z2987,Z2987⟩,(R (R Z4298 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4709 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1360,(R Z5489 u112 112),Z1360,Z1360⟩,⟨(R u45 Z2332 45),(R Z6528 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z459,(R Z5136 u78 78),Z459,Z459⟩,⟨(R u29 Z1567 29),(R (R Z5649 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2554 113),(R Z6807 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3596⟩,⟨⟨Z924,(R (R Z5239 u79 79) u103 103),Z924,Z924⟩,⟨Z1851,(R (R Z5858 u56 56) u120 120),Z1851,Z1851⟩,⟨Z2777,(R (R Z7494 u44 44) u108 108),Z2777,Z2777⟩,Z3882⟩,⟨⟨(R u24 Z1099 24),Z5360,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),Z6148,(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,Z3011,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4450 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,Z5407,Z1167,Z1167⟩,⟨(R Z2183 u108 108),Z6284,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3046⟩,⟨⟨(R u65 Z227 65),(R (R Z5071 u78 78) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1415,(R (R Z5528 u56 56) u120 120),Z1415,Z1415⟩,⟨(R u45 Z2396 45),Z6586,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3335⟩,⟨⟨(R Z536 u12 12),(R Z5182 u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5703 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),Z6912,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3716⟩,⟨⟨Z980,(R (R (R Z5287 u79 79) u103 103) u112 112),Z980,Z980⟩,⟨Z1936,Z5992,Z1936,Z1936⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R (R Z7617 u44 44) u64 64) u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R (R (R Z4176 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4512,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1286 93),Z5437,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2237 u108 108),(R Z6408 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z5094 u78 78) u103 103),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1489 93),(R (R Z5568 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2508 113),(R (R Z6634 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3462⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5203 u79 79) u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1763,Z5806,Z1763,Z1763⟩,⟨Z2662,Z7013,Z2662,Z2662⟩,Z3773⟩,⟨⟨(R u24 Z1001 24),(R (R (R Z5309 u56 56) u79 79) u120 120),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1969,(R Z6060 u92 92),Z1969,Z1969⟩,⟨Z2965,(R (R (R Z7753 u44 44) u64 64) u108 108),Z2965,Z2965⟩,(R (R (R Z4240 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4656 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1332,(R Z5473 u103 103),Z1332,Z1332⟩,⟨(R u109 Z2319 109),(R Z6445 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3195⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z5113 u78 78),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1509 29),(R (R Z5621 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2525 49),(R Z6700 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3563⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5221 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1822,(R Z5836 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2708 113),(R (R Z7130 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3857⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z5333,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2001,Z6120,Z2001,Z2001⟩,⟨Z2991,(R (R (R Z7826 u44 44) u64 64) u108 108),Z2991,Z2991⟩,Z4314⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4716 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1370,Z5498,Z1370,Z1370⟩,⟨(R u45 Z2336 45),Z6538,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3259⟩,⟨⟨Z478,(R Z5159 u78 78),Z478,Z478⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5668 u56 56) u120 120),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2558 113),(R Z6817 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3633⟩,⟨⟨Z930,(R Z5244 u79 79),Z930,Z930⟩,⟨Z1860,(R (R (R Z5865 u56 56) u112 112) u120 120),Z1860,Z1860⟩,⟨(R Z2781 u120 120),(R Z7516 u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3886⟩,⟨⟨Z1114,Z5375,Z1114,Z1114⟩,⟨(R u109 Z2116 109),Z6164,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3026,Z4373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4462,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1196 u88 88),(R (R Z5414 u56 56) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2187,(R Z6360 u92 92),Z2187,Z2187⟩,Z3050⟩,⟨⟨Z247,(R Z5076 u78 78),Z247,Z247⟩,⟨(R (R Z1434 u12 12) u32 32),(R Z5543 u103 103),(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6596,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3352⟩,⟨⟨(R u76 Z547 76),(R (R Z5186 u78 78) u112 112),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1729,(R Z5762 u103 103),Z1729,Z1729⟩,⟨(R u113 Z2616 113),Z6954,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3737⟩,⟨⟨Z985,(R (R Z5291 u79 79) u103 103),Z985,Z985⟩,⟨Z1948,Z6006,Z1948,Z1948⟩,⟨(R u113 Z2927 113),(R Z7706 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4196 u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4588,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1299 93),Z5444,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2241,Z6416,Z2241,Z2241⟩,Z3105⟩,⟨⟨(R u8 Z302 8),(R (R (R Z5098 u56 56) u78 78) u120 120),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u93 Z1493 93),Z5576,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),(R (R Z6646 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3467⟩,⟨⟨(R Z694 u16 16),(R Z5207 u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1789,(R (R Z5812 u56 56) u120 120),Z1789,Z1789⟩,⟨Z2669,(R (R (R Z7021 u44 44) u64 64) u108 108),Z2669,Z2669⟩,Z3799⟩,⟨⟨(R u24 Z1007 24),Z5315,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1974,(R (R Z6074 u44 44) u108 108),Z1974,Z1974⟩,⟨Z2976,(R (R Z7779 u44 44) u108 108),Z2976,Z2976⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4693 u56 56) u112 112) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1351,Z5479,Z1351,Z1351⟩,⟨(R u109 Z2323 109),(R (R (R Z6506 u44 44) u92 92) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3207⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R (R Z5123 u56 56) u78 78) u120 120),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5630 u103 103),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u49 Z2530 49),(R Z6730 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3572⟩,⟨⟨Z894,(R (R Z5227 u79 79) u103 103),Z894,Z894⟩,⟨Z1830,(R (R Z5848 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2731,(R (R (R Z7157 u44 44) u64 64) u108 108),Z2731,Z2731⟩,Z3873⟩,⟨⟨Z1065,Z5340,Z1065,Z1065⟩,⟨Z2035,Z6132,Z2035,Z2035⟩,Z2995,(R Z4340 u103 103)⟩⟩,⟨⟨⟨Z141,(R (R Z5057 u78 78) u79 79),Z141,Z141⟩,⟨Z1382,(R (R Z5503 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u109 Z2360 109),Z6546,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3291⟩,⟨⟨(R u76 Z489 76),(R (R (R Z5167 u78 78) u103 103) u112 112),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1594 93),(R Z5681 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2578 49),(R (R Z6849 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3645⟩,⟨⟨Z936,(R (R Z5253 u79 79) u112 112),Z936,Z936⟩,⟨(R Z1868 u108 108),(R (R Z5871 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2786 u120 120),(R (R Z7532 u44 44) u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R (R Z4124 u78 78) u79 79)⟩,⟨⟨Z1139,Z5381,Z1139,Z1139⟩,⟨Z2133,(R Z6192 u92 92),Z2133,Z2133⟩,Z3031,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4486,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1200,Z5421,Z1200,Z1200⟩,⟨Z2205,(R (R Z6376 u44 44) u108 108),Z2205,Z2205⟩,Z3056⟩,⟨⟨(R u8 Z262 8),(R Z5082 u78 78),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u29 Z1472 29),Z5556,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6606,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3417⟩,⟨⟨(R Z564 u79 79),(R Z5190 u78 78),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1736,(R (R Z5785 u56 56) u120 120),Z1736,Z1736⟩,⟨Z2642,(R (R Z6964 u44 44) u108 108),Z2642,Z2642⟩,Z3759⟩,⟨⟨(R u24 Z990 24),(R (R (R Z5299 u56 56) u79 79) u120 120),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1956,Z6022,Z1956,Z1956⟩,⟨(R u113 Z2939 113),(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4206 u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4604 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1317,(R (R Z5450 u56 56) u120 120),Z1317,Z1317⟩,⟨(R u45 Z2302 45),(R (R Z6424 u44 44) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u8 Z310 8),(R Z5102 u78 78),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u93 Z1497 93),(R (R Z5581 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2516 113),Z6656,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3496⟩,⟨⟨(R Z746 u16 16),(R Z5212 u79 79),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1812 u103 103),(R (R (R Z5819 u56 56) u103 103) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2676 u120 120),Z7060,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3816⟩,⟨⟨Z1018,(R (R Z5323 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1984,Z6092,Z1984,Z1984⟩,⟨Z2983,(R (R Z7798 u44 44) u108 108),Z2983,Z2983⟩,Z4280⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4700 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1356 u92 92),(R (R (R Z5484 u56 56) u103 103) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2328 109),(R Z6520 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3228⟩,⟨⟨(R u1 Z408 1),(R Z5132 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1553,Z5642,Z1553,Z1553⟩,⟨(R u113 Z2550 113),(R (R Z6772 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3585⟩,⟨⟨Z920,(R Z5232 u79 79),Z920,Z920⟩,⟨Z1845,(R (R (R Z5853 u56 56) u112 112) u120 120),Z1845,Z1845⟩,⟨(R Z2757 u56 56),Z7315,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3878⟩,⟨⟨(R u93 Z1082 93),(R Z5355 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u8 Z2048 8),Z6140,(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z2999,(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5061 u78 78) u79 79),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1404,Z5507,Z1404,Z1404⟩,⟨Z2382,Z6556,Z2382,Z2382⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u76 Z501 76),(R (R Z5173 u78 78) u112 112),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1659,Z5691,Z1659,Z1659⟩,⟨(R u49 Z2588 49),(R (R Z6863 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3670⟩,⟨⟨Z960,(R Z5274 u79 79),Z960,Z960⟩,⟨(R u45 Z1879 45),Z5960,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2807,(R (R (R Z7551 u44 44) u64 64) u108 108),Z2807,Z2807⟩,(R Z4134 u78 78)⟩,⟨⟨(R Z1144 u88 88),(R Z5391 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2157 u44 44),Z6228,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3035,(R (R Z4406 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23828 ok23828)
