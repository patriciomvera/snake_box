import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s19768 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7084360459103108497438) (lf 90117) (lf 90117)) (node (lf 7046897701) (lf 891809493645049904) (lf 7046897701) (lf 7046897701)) (lf 1908933) (lf 70927023841345)) (node (node (lf 1155085) (lf 105565330604086) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 1062977065811017832) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 8389402717) (lf 3359055)) (node (node (lf 936845489248256140) (lf 1130537656016338952) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 135802102669491) (lf 7305649321597894688782) (lf 135802102669491) (lf 135802102669491)) (lf 7986798663) (lf 10939924496)) (node (node (lf 855771350710796430) (lf 1130531059751780372) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058205) (lf 8707691956389057855526) (lf 12685058205) (lf 12685058205)) (lf 69826975260759) (lf 6420169578360718196752))) (node (node (node (lf 1597579) (lf 139648580960286) (lf 1597579) (lf 1597579)) (node (lf 59926672416805) (lf 1130512370469748792) (lf 59926672416805) (lf 59926672416805)) (lf 59928551661581) (lf 3162383)) (node (node (lf 6346382602072256233604) (lf 12885688384) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564995960976) (lf 6051171642093026263048) (lf 105564995960976) (lf 105564995960976)) (lf 778271) (lf 3408225)) (node (node (lf 810733704834072708) (lf 891797947766325260) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655861) (lf 8781478922788425629716) (lf 3825655861) (lf 3825655861)) (lf 15906726059) (lf 13087506460)) (node (node (lf 794653) (lf 1130531059885998102) (lf 794653) (lf 794653)) (node (lf 12953575583) (lf 9445795912016963928112) (lf 12953575583) (lf 12953575583)) (lf 2105591) (lf 98965710602256))) (node (node (node (lf 11074183301) (lf 9371864818334892130348) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 936856485035114564) (lf 130304007577741) (lf 130304007577741)) (lf 1712209) (lf 3506479)) (node (node (lf 711647915559436422) (lf 17046683744) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64324987297813) (lf 9445480638052814864392) (lf 64324987297813) (lf 64324987297813)) (lf 1925351) (lf 3285391)) (node (node (lf 100065692762246) (lf 792718756098211854) (lf 100065692762246) (lf 100065692762246)) (node (lf 94905178124558540946620442) (lf 7305703376888051138596) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1067481769849749676) (lf 11543085091)) (node (node (lf 1351717) (lf 891802894427799588) (lf 1351717) (lf 1351717)) (lf 869299194305118384) (lf 2056315) (lf 1134986279256850448))) (node (node (node (lf 11208351879) (lf 1135002771931267118) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 1130533262130511942) (lf 61026049777679) (lf 61026049777679)) (lf 104576584825608356753915930) (lf 3440955)) (node (node (lf 5435957261) (lf 792718755695558664) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759956) (lf 9445804897225986129928) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 7852564549) (lf 3473789)) (node (node (lf 1269899) (lf 1130537656418992142) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 8781541981979301953572) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7986913395) (lf 13691543628)) (node (node (lf 1035927981061849222) (lf 936839992360697894) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 13758931077) (lf 9445872513899808129212) (lf 100066027552796)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100066161770526) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832137) (lf 1044931880975925296) (lf 7046832137) (lf 7046832137)) (lf 1712265) (lf 141304359002305)) (node (node (lf 86321394720907) (lf 12214599734) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189365777) (lf 1130537662458789992) (lf 26941189365777) (lf 26941189365777)) (lf 8389369885) (lf 3375445)) (node (node (lf 5570224147) (lf 698136016963354636) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669479) (lf 9002749776382260445198) (lf 135802102669479) (lf 135802102669479)) (lf 15638257863) (lf 878296495806578716)) (node (node (lf 253981) (lf 1130537656821645332) (lf 253981) (lf 253981)) (node (lf 16980091037) (lf 8707908129171172032550) (lf 16980091037) (lf 16980091037)) (lf 13798700558169410289718) (lf 85771570872336))) (node (node (node (lf 1089541) (lf 810742496564248620) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 1130531062167699512) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8117504253868195217548) (lf 3408159)) (node (node (lf 7527046286980775231620) (lf 13690912844) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 6125057697579801018376) (lf 12282405043) (lf 12282405043)) (lf 8657838161) (lf 3162467)) (node (node (lf 98966516703364) (lf 1044920335097200652) (lf 98966516703364) (lf 98966516703364)) (node (lf 4362543157) (lf 8707601875600417259542) (lf 4362543157) (lf 4362543157)) (lf 68726792478797) (lf 810737553727979550)) (node (node (lf 532497) (lf 1130534358420930582) (lf 532497) (lf 532497)) (node (lf 17114325175) (lf 9445795916415010439224) (lf 17114325175) (lf 17114325175)) (lf 2023609) (lf 7527136352371890192400))) (node (node (node (lf 1105927) (lf 1144008871808598060) (lf 1105927) (lf 1105927)) (node (lf 6936768500368374268044) (lf 1062957274601717828) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14027432081) (lf 3391797)) (node (node (lf 783713206178758790) (lf 698134917183275016) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593222676) (lf 7674674271766769500168) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1990891) (lf 3162487)) (node (node (lf 188425) (lf 882790748645785614) (lf 188425) (lf 188425)) (node (lf 1548443) (lf 9445525689442251440164) (lf 1548443) (lf 1548443)) (lf 1957999) (lf 11677319203)) (node (node (lf 1026919682631049378) (lf 1062939682415673380) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1153027620231119024) (lf 2089211) (lf 6346391615862070296604))) (node (node (node (lf 13356032135) (lf 100067638165556) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122137102) (lf 1130538759688732742) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1810587) (lf 3375425)) (node (node (lf 79724190736521) (lf 882790748243132424) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 7674512144379207122956) (lf 1499191) (lf 1499191)) (lf 16443613413) (lf 3408255)) (node (node (lf 6241361933) (lf 738675560972320788) (lf 6241361933) (lf 6241361933)) (node (lf 8389140541) (lf 8781587017975575740452) (lf 8389140541) (lf 8389140541)) (lf 9224480056519836713138) (lf 1597526)) (node (node (lf 2617548809) (lf 1062940781927301158) (lf 2617548809) (lf 2617548809)) (lf 126457193447558) (lf 69826975227999) (lf 112160655638556)))) (node (node (node (node (lf 1335429) (lf 864777996316704798) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 1130534360165761072) (lf 11745468587) (lf 11745468587)) (lf 630859) (lf 3162371)) (node (node (lf 86321394720901) (lf 139650191573046) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288702993) (lf 1130534364192292972) (lf 3288702993) (lf 3288702993)) (lf 1826911) (lf 3539285)) (node (node (lf 7748434236364146507923) (lf 747682759690207244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 8781713106670514438158) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040911015) (lf 864780749122306076)) (node (node (lf 253969) (lf 747682760361295894) (lf 253969) (lf 253969)) (node (lf 4228309039) (lf 9445804913718660546598) (lf 4228309039) (lf 4228309039)) (lf 17114783975) (lf 86871082516496))) (node (node (node (lf 4630683653) (lf 864785692227010604) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 1130534360702631992) (lf 97318390292621) (lf 97318390292621)) (lf 8707854109071898083468) (lf 3162407)) (node (node (lf 3154370575) (lf 9372081008709192351820) (lf 3154370575) (lf 3154370575)) (node (lf 8929043885775664726162) (lf 8560027915313891016712) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 942183) (lf 3228009)) (node (node (lf 5838725143) (lf 1130534357749841932) (lf 5838725143) (lf 5838725143)) (node (lf 106115288719541) (lf 6494001601647080685604) (lf 106115288719541) (lf 106115288719541)) (lf 13429720636300764741676) (lf 918841536971112478)) (node (node (lf 303139) (lf 747687708499165220) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 9445795929609149972560) (lf 1581121) (lf 1581121)) (lf 2007273) (lf 9298023783451228373008))) (node (node (node (lf 4764852231) (lf 819750796135940142) (lf 4764852231) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 1130537660042870852) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 12544308438262509879364) (lf 3522869)) (node (node (lf 26939175854093) (lf 698139315229851656) (lf 26939175854093) (lf 26939175854093)) (node (lf 103916265447589) (lf 9076626821371245559816) (lf 103916265447589) (lf 103916265447589)) (lf 1990819) (lf 3309943)) (node (node (lf 466965) (lf 936833944174329870) (lf 466965) (lf 466965)) (node (lf 1564827) (lf 8707691955289546227748) (lf 1564827) (lf 1564827)) (lf 140203773452463) (lf 12080930868)) (node (node (lf 1368103) (lf 792724804284579878) (lf 1368103) (lf 1368103)) (lf 1614019) (lf 70926889558125) (lf 86871887822876))) (node (node (node (lf 9731907717) (lf 9298023803242437673012) (lf 9731907717) (lf 9731907717)) (node (lf 131403519221903) (lf 1062963871671484496) (lf 131403519221903) (lf 131403519221903)) (lf 2056403) (lf 3227973)) (node (node (lf 114908697059465) (lf 936833943771676680) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424633159703) (lf 8707800028486463782924) (lf 65424633159703) (lf 65424633159703)) (lf 15369543845) (lf 1597475)) (node (node (lf 990878240020267148) (lf 828747553519894548) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094009373) (lf 9445777891021384646692) (lf 4094009373) (lf 4094009373)) (lf 13724936101522781798452) (lf 16912449571)) (node (node (lf 7046832167) (lf 1098969578946330662) (lf 7046832167) (lf 7046832167)) (lf 1712327) (lf 115457138711704186097745982) (lf 10469769244)))) (node (node (node (node (lf 1335431) (lf 10603888670) (lf 1335431) (lf 1335431)) (node (lf 15772016811) (lf 1153059505128341552) (lf 15772016811) (lf 15772016811)) (lf 59928820162629) (lf 3449251)) (node (node (lf 112711552868493) (lf 9298077853035035983936) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783057) (lf 1153059509289091182) (lf 106114751783057) (lf 106114751783057)) (lf 778327) (lf 3359067)) (node (node (lf 5704687637) (lf 828747552983023628) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651826838) (lf 7674584206371291693076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 197919140266084) (lf 89620667432988)) (node (node (lf 6509813777) (lf 1130511268676403222) (lf 6509813777) (lf 6509813777)) (node (lf 8523341871) (lf 9445561724836340236336) (lf 8523341871) (lf 8523341871)) (lf 17249001717) (lf 783705506442493968))) (node (node (node (lf 13221568645) (lf 918828887755554860) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511141) (lf 1130538758749208632) (lf 103915728511141) (lf 103915728511141)) (lf 6376005647) (lf 3457325)) (node (node (lf 96217938927759) (lf 16912449622) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864371) (lf 6494001586253917896712) (lf 64325255864371) (lf 64325255864371)) (lf 1925349) (lf 3244397)) (node (node (lf 100615985488007) (lf 698140415144149006) (lf 100615985488007) (lf 100615985488007)) (node (lf 105565532897460) (lf 8560036937906308562980) (lf 105565532897460) (lf 105565532897460)) (lf 139104127590573) (lf 1135014319085289502)) (node (node (lf 1351843) (lf 828752501791981604) (lf 1351843) (lf 1351843)) (lf 141300197744817) (lf 17248886969) (lf 9664364560))) (node (node (node (lf 10134560903) (lf 112161863598126) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060967) (lf 1130517868967493702) (lf 61026184060967) (lf 61026184060967)) (lf 12618104422856248672278) (lf 3473719)) (node (node (lf 1140957193) (lf 738675560167014408) (lf 1140957193) (lf 1140957193)) (node (lf 103915996881045) (lf 8707908112678497615880) (lf 103915996881045) (lf 103915996881045)) (lf 7852597349) (lf 3375485)) (node (node (lf 253979) (lf 1062934733740933134) (lf 253979) (lf 253979)) (node (lf 2056371) (lf 7674728330355460833316) (lf 2056371) (lf 2056371)) (lf 139654017663150) (lf 107215269396544)) (node (node (lf 127005875364007) (lf 882796796832153638) (lf 127005875364007) (lf 127005875364007)) (lf 1613893) (lf 114852675792889672121417788) (lf 94568469331996))) (node (node (node (lf 9597722763) (lf 1135006070466150452) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 1098992668690514000) (lf 131403384938639) (lf 131403384938639)) (lf 9224371956932425629850) (lf 3260743)) (node (node (lf 114910844559497) (lf 1062934733338279944) (lf 114910844559497) (lf 114910844559497)) (node (lf 93696104730989123407757334) (lf 6125057700878335901710) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7047274567) (lf 864780748316999696)) (node (node (lf 1302559) (lf 1130512368053829652) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 6789194543922755797030) (lf 12953559213) (lf 12953559213)) (lf 16980549861) (lf 17046986878)) (node (node (lf 3825606693) (lf 828759098861748272) (lf 3825606693) (lf 3825606693)) (lf 1630345) (lf 9445881521099197104318) (lf 7527046288075924013086))))) (node (node (node (node (node (lf 155653) (lf 810734800788160542) (lf 155653) (lf 155653)) (node (lf 7046733833) (lf 1130512369932877872) (lf 7046733833) (lf 7046733833)) (lf 1613961) (lf 70927023611969)) (node (node (lf 42334217805837) (lf 918834385984782390) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 1130533264412213352) (lf 1450033) (lf 1450033)) (lf 6510321693) (lf 3457359)) (node (node (lf 936845489248256136) (lf 1107970729612066824) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015777091751) (lf 7674584203072756809742) (lf 105015777091751) (lf 105015777091751)) (lf 6912794663) (lf 13087408144)) (node (node (lf 999903581552459926) (lf 1062934734143586324) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16980091061) (lf 8781478932684030279718) (lf 16980091061) (lf 16980091061)) (lf 69826975031351) (lf 6641530507245635469328))) (node (node (node (lf 1335443) (lf 7527055302971760164908) (lf 1335443) (lf 1335443)) (node (lf 59926672416781) (lf 936849887965347896) (lf 59926672416781) (lf 59926672416781)) (lf 100344827939109294114947084) (lf 3375389)) (node (node (lf 7526974222789667537028) (lf 138551351017536) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105564995944592) (lf 8707529810309797806088) (lf 105564995944592) (lf 105564995944592)) (lf 8523603999) (lf 3473761)) (node (node (lf 85771907383428) (lf 1130512367516958732) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825655861) (lf 9445795896623801139220) (lf 3825655861) (lf 3825655861)) (lf 16040943787) (lf 1135014318951071772)) (node (node (lf 4362313745) (lf 1062934734277804054) (lf 4362313745) (lf 4362313745)) (node (lf 17114341567) (lf 8707800052675719594040) (lf 17114341567) (lf 17114341567)) (lf 17249001657) (lf 7084369458605781860368))) (node (node (node (lf 13221666949) (lf 94564443127852) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884133) (lf 1130517868833275972) (lf 130304812884133) (lf 130304812884133)) (lf 6510223437) (lf 3522863)) (node (node (lf 783705509597364358) (lf 139654889193596) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93089501971846011145191444) (lf 6789194527430081380360) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1990887) (lf 3482023)) (node (node (lf 100066162565254) (lf 1130500273023090702) (lf 100066162565254) (lf 100066162565254)) (node (lf 1564861) (lf 7674638258362913259556) (lf 1564861) (lf 1564861)) (lf 1135037413930401964) (lf 11544059948)) (node (node (lf 3557138469) (lf 1130512369127571492) (lf 3557138469) (lf 3557138469)) (lf 9445602264933595545776) (lf 1024123) (lf 1143993478645809168))) (node (node (node (lf 13355835527) (lf 1144009971320225838) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169894) (lf 1071965573368102982) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1827037) (lf 3473723)) (node (node (lf 44533509398541) (lf 1130500272620437512) (lf 44533509398541) (lf 44533509398541)) (node (lf 9002839869819446395028) (lf 6051171644292049518604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15906709733) (lf 3506557)) (node (node (lf 1286173) (lf 1153059502846640142) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 9076689887159191650340) (lf 1548349) (lf 1548349)) (lf 16577896691) (lf 13691805772)) (node (node (lf 8486322024707295297670) (lf 1130517866820010022) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1026932878448541828) (lf 9335178535360133824700) (lf 7527136358968959959068)))) (node (node (node (node (lf 1106053) (lf 7527136360068471586846) (lf 1106053) (lf 1106053)) (node (lf 7046897673) (lf 1130531061630828592) (lf 7046897673) (lf 7046897673)) (lf 15638077577) (lf 17249067201)) (node (node (lf 112709673787531) (lf 1135007169977778230) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288719377) (lf 1130538761970434152) (lf 3288719377) (lf 3288719377)) (lf 16980353229) (lf 3424597)) (node (node (lf 10134659219) (lf 1130481581190922252) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 9076536752677232869390) (lf 135802102669463) (lf 135802102669463)) (lf 15638257831) (lf 878297595318222876)) (node (node (lf 2080612369) (lf 1130538756333289492) (lf 2080612369) (lf 2080612369)) (node (lf 4362592311) (lf 9445777892120896274470) (lf 4362592311) (lf 4362592311)) (lf 13798732086115580952630) (lf 6420178585559972954128))) (node (node (node (lf 872488965) (lf 9297969755648862617644) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651596) (lf 1062950677531951160) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 8707800064226900869260) (lf 3473695)) (node (node (lf 7527046286980976582788) (lf 13690994764) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12148170899) (lf 6493992579054663139336) (lf 12148170899) (lf 12148170899)) (lf 12987084341976450695248) (lf 3195235)) (node (node (lf 1237015) (lf 1130531059214909452) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 8707691947592964833302) (lf 4362543157) (lf 4362543157)) (lf 68726792233005) (lf 819744752982736926)) (node (node (lf 794641) (lf 1130537656955863062) (lf 794641) (lf 794641)) (node (lf 12819226783) (lf 8781713137456840015942) (lf 12819226783) (lf 12819226783)) (lf 17248985321) (lf 864770298930003984))) (node (node (node (lf 4764803079) (lf 139649520484396) (lf 4764803079) (lf 4764803079)) (node (lf 8707709976289488486564) (lf 1130533261996294212) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027423888) (lf 3424565)) (node (node (lf 1187857) (lf 1130480481410842632) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 8560117987306438590472) (lf 101716973740197) (lf 101716973740197)) (lf 1925315) (lf 3211639)) (node (node (lf 466967) (lf 1130511268139532302) (lf 466967) (lf 466967)) (node (lf 2056381) (lf 7305739405685070168100) (lf 2056381) (lf 2056381)) (lf 8523735087) (lf 11678277678)) (node (node (lf 1026915284114751620) (lf 1071946881670430756) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1153027620096901296) (lf 2056435) (lf 7084261378811794538524))) (node (node (node (lf 1122313) (lf 7527136372163099492404) (lf 1122313) (lf 1122313)) (node (lf 97318524510351) (lf 1153059506604736582) (lf 97318524510351) (lf 97318524510351)) (lf 1827019) (lf 3408193)) (node (node (lf 97316511015053) (lf 1130511267736879112) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339772698647) (lf 7305649320498383061004) (lf 31339772698647) (lf 31339772698647)) (lf 15906676933) (lf 3441023)) (node (node (lf 85837127663780156267462668) (lf 747682760227078164) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 9002947946860493013028) (lf 4094074925) (lf 4094074925)) (lf 2007157) (lf 786467)) (node (node (lf 7046750245) (lf 1130533259983028262) (lf 7046750245) (lf 7046750245)) (lf 1630405) (lf 69826975227967) (lf 10469670940)))) (node (node (node (node (lf 1597573) (lf 105563719991326) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 1098975076504469552) (lf 11611234443) (lf 11611234443)) (lf 1679437) (lf 3187075)) (node (node (lf 112709673787525) (lf 918839882737614912) (lf 112709673787525) (lf 112709673787525)) (node (lf 11215908654132681342992) (lf 1130537662727225452) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6510338135) (lf 3359063)) (node (node (lf 1220629) (lf 1130494775330652172) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 9445795893325266255886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16577781927) (lf 878307490923020316)) (node (node (lf 532511) (lf 792718756635082774) (lf 532511) (lf 532511)) (node (lf 4228309023) (lf 8560118009296671146032) (lf 4228309023) (lf 4228309023)) (lf 17114783927) (lf 6641602564839673528336))) (node (node (node (lf 9463472261) (lf 864785692898099244) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577771) (lf 1098979474550980664) (lf 130304007577771) (lf 130304007577771)) (lf 5436432399) (lf 3375405)) (node (node (lf 81604190059559036492267526) (lf 786516) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1482805) (lf 8707601867903835865096) (lf 1482805) (lf 1482805)) (lf 942187) (lf 3309929)) (node (node (lf 5838921751) (lf 1098963530625744908) (lf 5838921751) (lf 5838921751)) (node (lf 12416639157) (lf 6789149506826970382372) (lf 12416639157) (lf 12416639157)) (lf 13429788191944845393964) (lf 89620801650718)) (node (node (lf 319523) (lf 1130494776941264932) (lf 319523) (lf 319523)) (node (lf 4362543153) (lf 8781713156148537688168) (lf 4362543153) (lf 4362543153)) (lf 16443580601) (lf 9371810759746200797200))) (node (node (node (lf 4764917767) (lf 7527136368864564609070) (lf 4764917767) (lf 4764917767)) (node (lf 8707709976289488437388) (lf 1130538759554515012) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 12544200348022960848916) (lf 3359031)) (node (node (lf 3288473615) (lf 1130484879457419272) (lf 3288473615) (lf 3288473615)) (node (lf 101716973625493) (lf 9445561702846107680776) (lf 101716973625493) (lf 101716973625493)) (lf 8929278100447367282850) (lf 3449251)) (node (node (lf 3825377289) (lf 1130517865209397262) (lf 3825377289) (lf 3825377289)) (node (lf 2056383) (lf 8781478931584518651940) (lf 2056383) (lf 2056383)) (lf 139654017663206) (lf 12215148598)) (node (node (lf 3691372583) (lf 1130500274633703462) (lf 3691372583) (lf 3691372583)) (lf 1630403) (lf 68727329366109) (lf 7527046286976412385308))) (node (node (node (lf 79174032212100) (lf 918833286473154612) (lf 79174032212100) (lf 79174032212100)) (node (lf 131403384971431) (lf 1130533262801600592) (lf 131403384971431) (lf 131403384971431)) (lf 1728667) (lf 3293509)) (node (node (lf 114910844559503) (lf 1130517864806744072) (lf 114910844559503) (lf 114910844559503)) (node (lf 93694038668630720082395158) (lf 8781587004781436207116) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1892455) (lf 734172510832263184)) (node (node (lf 990895282651873428) (lf 1130504671472320532) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107757) (lf 8781713118765142343716) (lf 8389107757) (lf 8389107757)) (lf 13724904574675183108148) (lf 16912769148)) (node (node (lf 3825524745) (lf 1130537658029604902) (lf 3825524745) (lf 3825524745)) (lf 15638077639) (lf 115457101795695841518534718) (lf 138548935098396)))) (node (node (node (node (lf 1597575) (lf 10603905054) (lf 1597575) (lf 1597575)) (node (lf 8633859947400709554314) (lf 882806692436803640) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 44535388872717) (lf 3482023)) (node (node (lf 95118293049477) (lf 12885590080) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751766673) (lf 1130538762775740532) (lf 106114751766673) (lf 106114751766673)) (lf 8523604055) (lf 3490139)) (node (node (lf 46732801187861) (lf 1130504670935449612) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 6789149498030877360148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1908967) (lf 107212853477404)) (node (node (lf 6510092319) (lf 891797948437413910) (lf 6510092319) (lf 6510092319)) (node (lf 8523341855) (lf 8781587024572645507120) (lf 8523341855) (lf 8523341855)) (lf 16577896681) (lf 95667175669776))) (node (node (node (lf 10000375941) (lf 918828888426643500) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 1153059505665212472) (lf 97318390243469) (lf 97318390243469)) (lf 7449747471) (lf 3359023)) (node (node (lf 96217938911371) (lf 17046683734) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987412517) (lf 6789149491433807593480) (lf 64324987412517) (lf 64324987412517)) (lf 1990885) (lf 3309933)) (node (node (lf 819742003734659206) (lf 738675560569667598) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516147) (lf 8707610890496253411364) (lf 516147) (lf 516147)) (lf 139104127393965) (lf 918828887084204067)) (node (node (lf 1368227) (lf 882795697320525860) (lf 1368227) (lf 1368227)) (lf 106115557171377) (lf 2105529) (lf 79171280355344))) (node (node (node (lf 11208302727) (lf 95663954755630) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060943) (lf 1044943975603830854) (lf 61026184060943) (lf 61026184060943)) (lf 778267) (lf 3506487)) (node (node (lf 26939175837705) (lf 1130493675550572552) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322458773) (lf 9445777875628221857800) (lf 134702322458773) (lf 134702322458773)) (lf 7047258181) (lf 3391869)) (node (node (lf 1286299) (lf 1130533258372415502) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 7674737337554715590692) (lf 1400987) (lf 1400987)) (lf 139654017630382) (lf 12886237248)) (node (node (lf 819750800901554310) (lf 1130511269750145062) (lf 819750800901554310) (lf 819750800901554310)) (lf 11953940565911115702338) (lf 114852565098911132447113276) (lf 95667980976156))) (node (node (node (lf 11476770955) (lf 1144013269855109172) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 1130537660848177232) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1810525) (lf 3293511)) (node (node (lf 792713258540826760) (lf 1130533257969762312) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93696104730988573316399126) (lf 6493992582353198022670) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 7047274535) (lf 918841536031588368)) (node (node (lf 2080563215) (lf 936833944576983060) (lf 2080563215) (lf 2080563215)) (node (lf 12953559197) (lf 8560081975002093977638) (lf 12953559197) (lf 12953559197)) (lf 16980549813) (lf 17047249022)) (node (node (lf 3288637449) (lf 1130504673351368752) (lf 3288637449) (lf 3288637449)) (lf 15637995657) (lf 9408965512754617893054) (lf 774706003769131038))))) (node (node (node (node (node (lf 286725) (lf 98966650126366) (lf 286725) (lf 286725)) (node (lf 3825606665) (lf 936845489918836784) (lf 3825606665) (lf 3825606665)) (lf 15637979273) (lf 70926889394241)) (node (node (lf 81000833945388945089052676) (lf 112162400469046) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719405) (lf 1071984265065775208) (lf 3288719405) (lf 3288719405)) (lf 8389369941) (lf 3539279)) (node (node (lf 936845489248239752) (lf 1130538755527983112) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135802505339063) (lf 8560027918612425900046) (lf 135802505339063) (lf 135802505339063)) (lf 16040927463) (lf 1144003925214478352)) (node (node (lf 999903581552459918) (lf 1130533258775068692) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12684992669) (lf 9445561719338782097446) (lf 12684992669) (lf 12684992669)) (lf 13798732086116386390070) (lf 7084252365015470014480))) (node (node (node (lf 1597587) (lf 95669054717996) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 1130517868027969592) (lf 59926403915789) (lf 59926403915789)) (lf 130306155323533) (lf 3391773)) (node (node (lf 7527046280383705464964) (lf 139650862661696) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 6124994647185017716744) (lf 1466419) (lf 1466419)) (lf 17114587295) (lf 3490145)) (node (node (lf 98966516703378) (lf 936833944040112140) (lf 98966516703378) (lf 98966516703378)) (node (lf 4362543159) (lf 7305649325995941199894) (lf 4362543159) (lf 4362543159)) (lf 9224444023324234301610) (lf 1144021518205829148)) (node (node (lf 6509797393) (lf 1130533258909286422) (lf 6509797393) (lf 6509797393)) (node (lf 12819292335) (lf 8781587028970692018232) (lf 12819292335) (lf 12819292335)) (lf 2023657) (lf 819734303461523472))) (node (node (node (lf 13221798021) (lf 11543511084) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 1044942876092203076) (lf 130303739076749) (lf 130303739076749)) (lf 5436448785) (lf 3326257)) (node (node (lf 783713206245908618) (lf 138002668584987) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93091568025198314593337380) (lf 8560081958509419560968) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1892547) (lf 3195253)) (node (node (lf 188437) (lf 828747553117241358) (lf 188437) (lf 188437)) (node (lf 1548467) (lf 8560081973902582349860) (lf 1548467) (lf 1548467)) (lf 9298226494919463764140) (lf 13087637548)) (node (node (lf 88255274414894044026257412) (lf 1044925283906158628) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1153027620231151800) (lf 1040507) (lf 138548129792016))) (node (node (node (lf 11208417415) (lf 138550143057966) (lf 11208417415) (lf 11208417415)) (node (lf 91277957880799342247591950) (lf 1130534361642156102) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 1810635) (lf 3506491)) (node (node (lf 3288473609) (lf 828747552714588168) (lf 3288473609) (lf 3288473609)) (node (lf 9002857884217955877012) (lf 7674485122781442850828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15638241477) (lf 3359103)) (node (node (lf 1946329101) (lf 698140415546802196) (lf 1946329101) (lf 1946329101)) (node (lf 4362575925) (lf 9445624768634053771300) (lf 4362575925) (lf 4362575925)) (lf 16443662515) (lf 1597524)) (node (node (lf 3288653861) (lf 1044926383417786406) (lf 3288653861) (lf 3288653861)) (lf 1630279) (lf 2089087) (lf 864776896805077020)))) (node (node (node (node (lf 1138821) (lf 864777995511398430) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1062946279485440048) (lf 1400875) (lf 1400875)) (lf 1908873) (lf 17249050817)) (node (node (lf 95118293049483) (lf 1144014369366736950) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416622097) (lf 1153059508886437992) (lf 35737416622097) (lf 35737416622097)) (lf 14832738461) (lf 3473749)) (node (node (lf 12013707411) (lf 698139315498287116) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 9445471634152094990350) (lf 135801968418967) (lf 135801968418967)) (lf 16577847527) (lf 810737553593761820)) (node (node (lf 4362330141) (lf 1153059503249293332) (lf 4362330141) (lf 4362330141)) (node (lf 4362592303) (lf 8781713119864653971494) (lf 4362592303) (lf 4362592303)) (lf 17114783987) (lf 7084261372214724771856))) (node (node (node (lf 4630585349) (lf 819749696624312364) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307602444) (lf 1130533261190987832) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 8707854109071898132620) (lf 3490079)) (node (node (lf 1171471) (lf 138552156323916) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 6789140484234552836104) (lf 12282388627) (lf 12282388627)) (lf 876645) (lf 3178857)) (node (node (lf 5838659603) (lf 1062934733606715404) (lf 5838659603) (lf 5838659603)) (node (lf 466997) (lf 8781478923887937257494) (lf 466997) (lf 466997)) (lf 13429788191944845590604) (lf 864780749256523806)) (node (node (lf 794689) (lf 1130538756467507222) (lf 794689) (lf 794689)) (node (lf 17114325167) (lf 8707908152260916215888) (lf 17114325167) (lf 17114325167)) (lf 2105589) (lf 864770299735310352))) (node (node (node (lf 1543626759) (lf 98967723868206) (lf 1543626759) (lf 1543626759)) (node (lf 8707655931444491223180) (lf 1071964473856475204) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 5839167571) (lf 3473717)) (node (node (lf 9346855575561) (lf 698136016694919176) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517816152213) (lf 8707691939896383438856) (lf 99517816152213) (lf 99517816152213)) (lf 1925283) (lf 3252619)) (node (node (lf 3825393673) (lf 891797947900542990) (lf 3825393673) (lf 3825393673)) (node (lf 1564851) (lf 7674674287159932289060) (lf 1564851) (lf 1564851)) (lf 13503584176538450182190) (lf 864790095440904244)) (node (node (lf 1026919682161262724) (lf 1130534359360454692) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 565315) (lf 2056427) (lf 7526983236581629083676))) (node (node (node (lf 139273) (lf 864790090944610356) (lf 139273) (lf 139273)) (node (lf 97318524477583) (lf 1044949473161969744) (lf 97318524477583) (lf 97318524477583)) (lf 2056415) (lf 3178821)) (node (node (lf 114908697059469) (lf 891797947497889800) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424767508503) (lf 7674593209172499939340) (lf 65424767508503) (lf 65424767508503)) (lf 15906676901) (lf 3473791)) (node (node (lf 103914386137229) (lf 1130494775867523092) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074909) (lf 9076734923155465437220) (lf 4094074909) (lf 4094074909)) (lf 68727329169461) (lf 1335392)) (node (node (lf 3825606695) (lf 1071947981182058534) (lf 3825606695) (lf 3825606695)) (lf 15637995717) (lf 115457138711704186634747966) (lf 10469687324)))) (node (node (node (node (lf 1138823) (lf 9298023791147809767454) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 1107982275759226928) (lf 15772000427) (lf 15772000427)) (lf 59928551710789) (lf 3318163)) (node (node (lf 95118293082253) (lf 918839882871832640) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751783085) (lf 1153059509154873452) (lf 106114751783085) (lf 106114751783085)) (lf 794719) (lf 3424599)) (node (node (lf 3557007381) (lf 792718755963994124) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651925142) (lf 6789140490831622602772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15503777959) (lf 918841536836894748)) (node (node (lf 794655) (lf 828747553654112278) (lf 794655) (lf 794655)) (node (lf 8523341879) (lf 8707691961886615994416) (lf 8523341879) (lf 8523341879)) (lf 16577781943) (lf 7527046280379342618640))) (node (node (node (lf 10000343173) (lf 105564659515436) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 1130537659237564472) (lf 130303739125925) (lf 130303739125925)) (lf 7449747527) (lf 3391789)) (node (node (lf 87420906365067) (lf 17046683732) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638579237) (lf 9002749773083725561864) (lf 31339638579237) (lf 31339638579237)) (lf 106994141370981130044981282) (lf 3178861)) (node (node (lf 47832447049751) (lf 1153059502712422412) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 7305658340891777351716) (lf 12953526455) (lf 12953526455)) (lf 13429788191944442740780) (lf 107212987695134)) (node (node (lf 352291) (lf 792723704772952100) (lf 352291) (lf 352291)) (node (lf 70922862534705) (lf 9445795942803289505896) (lf 70922862534705) (lf 70922862534705)) (lf 2007225) (lf 112159850332176))) (node (node (node (lf 4765048839) (lf 864786791604420654) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 1153059506470518852) (lf 1433647) (lf 1433647)) (lf 12544308438262509879316) (lf 3408183)) (node (node (lf 5435957263) (lf 698140414741495816) (lf 5435957263) (lf 5435957263)) (node (lf 134702591025317) (lf 8707800026287440527368) (lf 134702591025317) (lf 134702591025317)) (lf 1876069) (lf 3187075)) (node (node (lf 466953) (lf 1044920335231418382) (lf 466953) (lf 466953)) (node (lf 1466539) (lf 9445561718239270469668) (lf 1466539) (lf 1466539)) (lf 1144045712696983726) (lf 918841539252813888)) (node (node (lf 88859811120685952352403462) (lf 828753601303609382) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1663171) (lf 68727329366077) (lf 774704903586414620))) (node (node (node (lf 1138699) (lf 112162266251316) (lf 1138699) (lf 1138699)) (node (lf 131403384971407) (lf 1071971070926241872) (lf 131403384971407) (lf 131403384971407)) (lf 2056395) (lf 3162439)) (node (node (lf 97316510998665) (lf 1044920334828765192) (lf 97316510998665) (lf 97316510998665)) (node (lf 93696104730989123407855638) (lf 9445804899425009385484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7449944167) (lf 878287698908119056)) (node (node (lf 990895282651873420) (lf 882790749048438804) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8389107741) (lf 9445795905419894161444) (lf 8389107741) (lf 8389107741)) (lf 16980549875) (lf 16913031292)) (node (node (lf 7046897703) (lf 1130538757541249062) (lf 7046897703) (lf 7046897703)) (lf 14027382921) (lf 9445881521099734106302) (lf 139648446742556)))) (node (node (node (node (lf 1204363) (lf 10603986974) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 1130511270958104632) (lf 1417261) (lf 1417261)) (lf 59928820162573) (lf 3547567)) (node (node (lf 112710479093893) (lf 12885606464) (lf 112710479093893) (lf 112710479093893)) (node (lf 105564995961004) (lf 1153059509691744372) (lf 105564995961004) (lf 105564995961004)) (lf 6376054815) (lf 3318163)) (node (node (lf 99516339626131) (lf 882790748511567884) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 8707655917696434176020) (lf 1515577) (lf 1515577)) (lf 7449976939) (lf 10469269532)) (node (node (lf 237585) (lf 1130517865746268182) (lf 237585) (lf 237585)) (node (lf 12953575607) (lf 8707908134668730171440) (lf 12953575607) (lf 12953575607)) (lf 2023669) (lf 7084360451406527102992))) (node (node (node (lf 11074117765) (lf 112161729380396) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 891820488761327684) (lf 130304007577765) (lf 130304007577765)) (lf 7449665551) (lf 3408175)) (node (node (lf 96217938911367) (lf 1144052852273938518) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638464533) (lf 8560036922513145774088) (lf 31339638464533) (lf 31339638464533)) (lf 1876163) (lf 3342701)) (node (node (lf 86871553228934) (lf 747682759824424974) (lf 86871553228934) (lf 86871553228934)) (node (lf 516139) (lf 9445480653445977653284) (lf 516139) (lf 516139)) (lf 1135037413930598604) (lf 918828892922937388)) (node (node (lf 1400995) (lf 891802890870751259) (lf 1400995) (lf 1400995)) (lf 141300197728433) (lf 1908921) (lf 9664380944))) (node (node (node (lf 13355786375) (lf 11677646894) (lf 13355786375) (lf 13355786375)) (node (lf 25841409253391) (lf 1130531063107223622) (lf 25841409253391) (lf 25841409253391)) (lf 680011) (lf 3359035)) (node (node (lf 44531361882121) (lf 747682759421771784) (lf 44531361882121) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 8781713103371979554824) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7315693637) (lf 3416479)) (node (node (lf 1302683) (lf 1071941932995690510) (lf 1302683) (lf 1302683)) (node (lf 2056363) (lf 8560181053094384680996) (lf 2056363) (lf 2056363)) (lf 1144045712696983726) (lf 13087801408)) (node (node (lf 1035927981531652258) (lf 891803996086911014) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 11953940561512599404548) (lf 9445872513900345131196) (lf 810733701276532764))) (node (node (node (lf 11476787339) (lf 138550545711156) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 1130538760359821392) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6510321749) (lf 3391821)) (node (node (lf 936828446616682632) (lf 1071941932593037320) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107957927) (lf 6789140487533087719438) (lf 101717107957927) (lf 101717107957927)) (lf 7449927751) (lf 89619862126608)) (node (node (lf 86441664369572064459407374) (lf 1130517865612050452) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980123837) (lf 9445525690541763067942) (lf 16980123837) (lf 16980123837)) (lf 16443547829) (lf 5829873768000938803216)) (node (node (lf 7046832165) (lf 882802294390292528) (lf 7046832165) (lf 7046832165)) (lf 1712325) (lf 2105473) (lf 94568603549726))))) (node (node (node (node (node (lf 155659) (lf 7084369466302363254814) (lf 155659) (lf 155659)) (node (lf 7046897713) (lf 1130517867491098672) (lf 7046897713) (lf 7046897713)) (lf 1908945) (lf 17249067261)) (node (node (lf 81000834017446539126980612) (lf 12214501430) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416622125) (lf 1130534363923857512) (lf 35737416622125) (lf 35737416622125)) (lf 8389369933) (lf 3244369)) (node (node (lf 3422740499) (lf 1153059502443986952) (lf 3422740499) (lf 3422740499)) (node (lf 101717107859607) (lf 8781388847497343172622) (lf 101717107859607) (lf 101717107859607)) (lf 16577798375) (lf 878288799225069596)) (node (node (lf 8191210140077751713934) (lf 1071941933398343700) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091053) (lf 8707800042780114944038) (lf 16980091053) (lf 16980091053)) (lf 13798732086116386258998) (lf 7526974222785304559632))) (node (node (node (lf 7158066364012550996100) (lf 7084360466799689891884) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90671650296583557193433100) (lf 1044936279022436408) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 8707854109071898132676) (lf 3473693)) (node (node (lf 7527046286980976582794) (lf 13690896460) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 8781325793804024987656) (lf 3691421747) (lf 3691421747)) (lf 8657838175) (lf 3514795)) (node (node (lf 98966046916740) (lf 1130517865075179532) (lf 98966046916740) (lf 98966046916740)) (node (lf 466999) (lf 7674584207470803320854) (lf 466999) (lf 466999)) (lf 1941613) (lf 878296495940796446)) (node (node (lf 6510092317) (lf 1071941933532561430) (lf 6510092317) (lf 6510092317)) (node (lf 12819292319) (lf 8707908139066776682552) (lf 12819292319) (lf 12819292319)) (lf 16577798329) (lf 100065222246416))) (node (node (node (lf 7231862348606289805445) (lf 1135001672419639340) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304812884109) (lf 1130531062973005892) (lf 130304812884109) (lf 130304812884109)) (lf 1513262256791060496) (lf 3375413)) (node (node (lf 783713206245908614) (lf 138004279394331) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93091568025198314593337364) (lf 8707655911099364409352) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1892515) (lf 3309941)) (node (node (lf 1543675913) (lf 1130504671069667342) (lf 1543675913) (lf 1543675913)) (node (lf 1548459) (lf 8707655926492527198244) (lf 1548459) (lf 1548459)) (lf 1135037413527748780) (lf 864786796906020910)) (node (node (lf 810742502000967812) (lf 1130531060825522212) (lf 810742502000967812) (lf 810742502000967812)) (lf 1153027620231151792) (lf 2072827) (lf 139647641436176))) (node (node (node (lf 13355901063) (lf 139649654702126) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122169870) (lf 1130537660177088582) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 2056413) (lf 3350935)) (node (node (lf 5435957257) (lf 1130504670667014152) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424645268) (lf 9445372553860781031436) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15638241445) (lf 3383707)) (node (node (lf 4093878285) (lf 1130485979774369812) (lf 4093878285) (lf 4093878285)) (node (lf 4362575917) (lf 8560226089090658467876) (lf 4362575917) (lf 4362575917)) (lf 16577880243) (lf 138551552344148)) (node (node (lf 3825524773) (lf 1130531060959739942) (lf 3825524773) (lf 3825524773)) (lf 12027736550504384708614) (lf 70927023792239) (lf 105563585773596)))) (node (node (node (node (lf 1204357) (lf 864777995645616158) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 1071953478740197424) (lf 3154485291) (lf 3154485291)) (lf 1044949476048404616) (lf 141304291885248)) (node (node (lf 112710479093899) (lf 138550679928886) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362477613) (lf 1071986464089030764) (lf 4362477613) (lf 4362477613)) (lf 16980353181) (lf 3490133)) (node (node (lf 12013723795) (lf 738675560435449868) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 8707800029585975410702) (lf 135801968320663) (lf 135801968320663)) (lf 16040911047) (lf 819744752848519196)) (node (node (lf 6509813789) (lf 738675561106538518) (lf 6509813789) (lf 6509813789)) (node (lf 8523358271) (lf 9445795906519405789222) (lf 8523358271) (lf 8523358271)) (lf 16577880247) (lf 7526983229984559317008))) (node (node (node (lf 4630618117) (lf 100067101294636) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292645) (lf 1071957876786708536) (lf 97318390292645) (lf 97318390292645)) (lf 8707854107422429315212) (lf 3326245)) (node (node (lf 3154255887) (lf 139651667968076) (lf 3154255887) (lf 3154255887)) (node (lf 16308953267) (lf 7674584199774221926408) (lf 16308953267) (lf 16308953267)) (lf 876647) (lf 3211625)) (node (node (lf 3691241495) (lf 1071941932861472780) (lf 3691241495) (lf 3691241495)) (node (lf 532537) (lf 9445795897723312766998) (lf 532537) (lf 532537)) (lf 13429788191944845590572) (lf 878307491057238046)) (node (node (lf 6510092305) (lf 1153059503383511062) (lf 6510092305) (lf 6510092305)) (node (lf 17114325151) (lf 8781713142954398154832) (lf 17114325151) (lf 17114325151)) (lf 17248985273) (lf 105562780467216))) (node (node (node (lf 2617368583) (lf 819750795464851502) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488486540) (lf 1130534361507938372) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 64327135043605) (lf 3506485)) (node (node (lf 1140973581) (lf 1130481580922486792) (lf 1140973581) (lf 1140973581)) (node (lf 134702322573461) (lf 8781478916191355863048) (lf 134702322573461) (lf 134702322573461)) (lf 1990851) (lf 3277175)) (node (node (lf 172041) (lf 1130512367651176462) (lf 172041) (lf 172041)) (node (lf 1564843) (lf 8560118002699601379364) (lf 1564843) (lf 1564843)) (lf 140203773485231) (lf 98966985932852)) (node (node (lf 8412526040113556504708) (lf 1107975678689460260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 581699) (lf 2072701) (lf 711654509474201628))) (node (node (node (lf 9731907719) (lf 105565196386356) (lf 9731907719) (lf 9731907719)) (node (lf 131403519221927) (lf 1130531063778312272) (lf 131403519221927) (lf 131403519221927)) (lf 1826971) (lf 3195205)) (node (node (lf 97316511015049) (lf 1130512367248523272) (lf 97316511015049) (lf 97316511015049)) (node (lf 65424633258023) (lf 7674674273965792755724) (lf 65424633258023) (lf 65424633258023)) (lf 16443547813) (lf 3506559)) (node (node (lf 846763051944411276) (lf 792718756500865044) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8389107765) (lf 8707908128071660404772) (lf 8389107765) (lf 8389107765)) (lf 13724936101522781798484) (lf 1597536)) (node (node (lf 3288653833) (lf 1130534359494672422) (lf 3288653833) (lf 3288653833)) (lf 13356277897) (lf 115457138711704186634616894) (lf 1134992876326535196)))) (node (node (node (node (lf 1204359) (lf 112160789856286) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 1153018272033013808) (lf 11745452171) (lf 11745452171)) (lf 42336231399437) (lf 3350935)) (node (node (lf 112710479126669) (lf 112163071557696) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318524526737) (lf 1130538762373087342) (lf 97318524526737) (lf 97318524526737)) (lf 8523620447) (lf 3490135)) (node (node (lf 5704491029) (lf 1130500272888872972) (lf 5704491029) (lf 5704491029)) (node (lf 9076626847213796245654) (lf 7305649324896429572116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1908841) (lf 107212853379100)) (node (node (lf 4362330129) (lf 882790749182656534) (lf 4362330129) (lf 4362330129)) (node (lf 4228243487) (lf 8781478938181588418608) (lf 4228243487) (lf 4228243487)) (lf 1144050111280365750) (lf 94567664025616))) (node (node (node (lf 11074084997) (lf 918828887621337132) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125901) (lf 1107986673805738040) (lf 130303739125901) (lf 130303739125901)) (lf 5436399631) (lf 3440941)) (node (node (lf 87420906365063) (lf 786518) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638579221) (lf 9445471630853560107016) (lf 31339638579221) (lf 31339638579221)) (lf 1892581) (lf 3195245)) (node (node (lf 100615985488019) (lf 698139315632504846) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526453) (lf 7674593222366639472676) (lf 12953526453) (lf 12953526453)) (lf 139104127639725) (lf 10940039198)) (node (node (lf 417827) (lf 1130500274499485732) (lf 417827) (lf 417827)) (node (lf 96718788228421268288241712) (lf 9445804952201567518828) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 2105577) (lf 79171280338960))) (node (node (node (lf 9597689991) (lf 105564793733166) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 936857584546742342) (lf 26941189316623) (lf 26941189316623)) (lf 65426780905495) (lf 3424567)) (node (node (lf 44533509398543) (lf 738665108095590408) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702591025301) (lf 8781587002582412951560) (lf 134702591025301) (lf 134702591025301)) (lf 7315726437) (lf 3219847)) (node (node (lf 237595) (lf 1130531059349127182) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 7305793448880598712356) (lf 1466523) (lf 1466523)) (lf 131407344877742) (lf 105564055797824)) (node (node (lf 100617059360903) (lf 1130504672680280102) (lf 100617059360903) (lf 100617059360903)) (lf 1728707) (lf 114852675792889672658288700) (lf 774704904257503260))) (node (node (node (lf 1006739467) (lf 12080382004) (lf 1006739467) (lf 1006739467)) (node (lf 131404458746023) (lf 1130534362313244752) (lf 131404458746023) (lf 131404458746023)) (lf 1663131) (lf 3211591)) (node (node (lf 114910844559501) (lf 1130531058946473992) (lf 114910844559501) (lf 114910844559501)) (node (lf 93696104703966975552176150) (lf 6051207674188580175886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7986815079) (lf 878288798419763216)) (node (node (lf 8117414155484147122316) (lf 891797948303196180) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 9445804912619148918820) (lf 12953559221) (lf 12953559221)) (lf 16443662517) (lf 17046683683)) (node (node (lf 7046750217) (lf 1153059504457252902) (lf 7046750217) (lf 7046750217)) (lf 1908935) (lf 9445881521099733975230) (lf 7084324430306089467934)))) (node (node (node (node (lf 1335435) (lf 138549069316126) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 891813891691561016) (lf 26941055082509) (lf 26941055082509)) (lf 59929625468997) (lf 3244301)) (node (node (lf 112711552966797) (lf 1135012667535835200) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318457409680) (lf 6789032397843495747592) (lf 97318457409680) (lf 97318457409680)) (lf 1040479) (lf 3375457)) (node (node (lf 99516339626117) (lf 1130511268005314572) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 8707691946493453205524) (lf 35737953558581) (lf 35737953558581)) (lf 16040960235) (lf 10940022812)) (node (node (lf 532509) (lf 1044920335768289302) (lf 532509) (lf 532509)) (node (lf 12953575599) (lf 9445777897618454413360) (lf 12953575599) (lf 12953575599)) (lf 17249001705) (lf 810727104206766096))) (node (node (node (lf 13221601413) (lf 9298077842039919706156) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511117) (lf 1130512371275055172) (lf 103915728511117) (lf 103915728511117)) (lf 12322920488879407054862) (lf 3457327)) (node (node (lf 6420178585566483398790) (lf 16912449632) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325255864341) (lf 8707610875103090622472) (lf 64325255864341) (lf 64325255864341)) (lf 1876131) (lf 3162479)) (node (node (lf 100066162565266) (lf 1130494775464869902) (lf 100066162565266) (lf 100066162565266)) (node (lf 417835) (lf 6789194542823244169252) (lf 417835) (lf 417835)) (lf 1135037413930598572) (lf 918841537910636588)) (node (node (lf 1466531) (lf 891802896575283236) (lf 1466531) (lf 1466531)) (lf 141300197695665) (lf 1153056760913526968) (lf 9664462864))) (node (node (node (lf 10134610055) (lf 11677728814) (lf 10134610055) (lf 10134610055)) (node (lf 34637770711055) (lf 1062958374113345606) (lf 34637770711055) (lf 34637770711055)) (lf 679963) (lf 3391803)) (node (node (lf 3288473613) (lf 1130494775062216712) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 9445795890026731372552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7315693605) (lf 3441021)) (node (node (lf 1269907) (lf 1130534357884059662) (lf 1269907) (lf 1269907)) (node (lf 2056347) (lf 8707755005684329529380) (lf 2056347) (lf 2056347)) (lf 1990771) (lf 112163273048140)) (node (node (lf 1035923583015338118) (lf 1130512369261789222) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 11953940565910645915652) (lf 9445872513900345000124) (lf 98966515908636))) (node (node (node (lf 7453250302387237781643) (lf 139650057355316) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 1153059507275825232) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 6510321741) (lf 3457357)) (node (node (lf 7674638247921714299016) (lf 1130534357481406472) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 101717107957911) (lf 7231862345302922264590) (lf 101717107957911) (lf 101717107957911)) (lf 7449927719) (lf 107212048171024)) (node (node (lf 105014031999119) (lf 1044920335634071572) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058221) (lf 8560118003799113007142) (lf 12685058221) (lf 12685058221)) (lf 2023543) (lf 6346382602065745772560)) (node (node (lf 3825508361) (lf 1130511270421233712) (lf 3825508361) (lf 3825508361)) (lf 14027366537) (lf 70927023841377) (lf 95668115193886))))))
set_option maxRecDepth 524288 in
private def p19768 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c9c02983f916b50bb61768aae8ccb03bc039427788c20d0413b869a85db0fe40f0c2ed00922d6c55781e11632100c5ac85b517d62daa0f0c2ed155e00d463c82ed03c21b445ad42ed83c2316c5a642778d4e19920f0cb3716d231440f0867b0d3a1acc0248b5b09f20bb2139c05b03763064288827304ee31ea628cb4d155e2c6401a805b16b631dc6294b6d8a22154a5b4cb3700922d6c27c8c7f03c219ec34e86b300920bb6176851883c32abc63e8b6d00b606ec5ad83cf06322c9c18381e103b614446288b6898ff05445a64c7d80b61b5a63dc1e105fb0bf41b04c79964e01640858bf70666049a629cb4300e603bc6294c77840e0122176caaf0092136c1764c7582ca0212639c0ef01811b4602484f9079e16a42da8b6d16d6158422b86d106312fae26c84f907bf0f3c018844f07be19ce5f5867298a32abc09f8141001e01cc05c8c5098a72c0c0dd8c53087a077c2888b6898b707d40244b678b420f22557caaf0092082c5a681f7166e2d9c4158149164d2d9e0248b5b155e07dc59b81bb04162d345b38b4318e6316c5934c7382922aba638c1bb0612144c0ee4547891a151a36bc1bb0dad31b61e683de846714841194c5b860e019462981da83c701940dd830f03c5314e136826f18a520ae0dd882a96cf2abc104804890570c1c41546d78a26316a35bc6d70d6d15ce270844f0ae5188636a86208d57088c26e842118cd1976373865d068101265b386ab009216f40348b3700ba2abc0f98b4c8da30bc436842ed88062d62024cb670d5616f40248059169a052c593404996b62abc5a68c6d169a0f3c0248b270b4a16c45b68b6b0a02115c17683190ac21b42637c4e318b931b603281f3166d31ae0dd882a8d571aac557840d16cd31a601a80728da319ec368858898cf14742984c6584da2fe2631c4c5098e009a630c2ff06c108ce135823300fa086a626c58d09a51aae6268b66896b1b5c35584b48da31a743684c558376078230ac6150ce51b2636a86c8989b0fdc5ad8c4d0a162cdc0f98c54989b16f45a681f3040a2cdc5a181bb189a077a62fc07901d6030a62ec51f0a81316e18481e098b30f3401683de98af147c2ab4c558b7a2d322c5c21906c1161e2c584b10b0d3136626826d18a72da4628c43d1605313e2858bfc989b09bc5fc4c4b875e31262528182847f08fc1188360988f19ec5f5c5190d3a1aca18cc50108ae0f9a18bc317069a0c62438c03301d230c2173c00f001604ea171c2e7068a0b8a415c06917d5209e415887106e6209a415c36906ca0d9c4154143806601cc00a80a4827f050c00b813e97f7164c5fd4c4589ee13642b085190d5a1b543648584988706e401e81c69883042c0904547803a023c35445438a8e12e42a14c3f8dc218e63618638987b083c133430589e2073a180c30506020d8261dc3a5062130e6085813c9783099c2e28bc0986f11144554c358216049a619c079018530c603c80a4985f06440d5881c83c7144c0f14c05873e3012109c0c3042601e41284c2d85ea30ae37586578da6195a614c191035606a4408417582b605d22b1c1ab0ac5028e0b0815b01451b1636b86c4984f06f41098026984b0e7c1e04c238032134a610c5110aad307e1378556983b0f3c02a83e6983706ec28884d29833144402d81de982f084413d468b8da61a2a60ac789031a1e42600c19d1801304e1c683b687bb0f341ee46758daa19d2608c46908ee10a2607cc0d11aa05144684c0d829e05244b24c0b879a136c1ee4c098216048a055c4a5075e17e2053c0a7001a02aa603c3730a5617620c1c15d03053016108829504fd300e1d185f8980306443e845e19142230430088be8ac706740d487e48253122c2f041258b8e177c2f0856309d2134a003c125001e04a2001c0070006106c04243cb837200dc27782d503990f261e5834307912ffe372869e97ab0a545ea4bfd83760c1c0f04bfb875217d25fcc1bb0a16077a5fbc10b028117ee2e485fa8d8f0f440dc8045004d1afe36a86be8c2b1854363495d92be257423c4bf58d3a19ca317c10d06c1185e30b862e80ff058403f4bc589da1502341cbc50d052fce2e481e30a22144c2fd43e987a60fa25f8c3d30a2a0fa25f3c15b17cd2fbe1bd83c697cb19c430fc6cd0c3d1ae60ad8be48d031b9c34046518d9a1ae230ec61d0ca12fb62e385e08cdf1b5c3374beb8a2a078234bc6b90d9a19c2349c6e70d25186e30d86828c6b1b7431a46958d4e1a5a30cc6190d292fa634b86a70cb52f7e0ad8bde97cf12345f2c37b02e92f8e245842e977312345dc4bdf891e2f7a2fac5c90be92f860ae816101812f7e1c4817497bb147c29f4bdb8c961b4c36f4bd9842209f25ebc4b70972154a5eac37907812f4e04e817497a306f40df8360979f0844127455b8b86156a318c38b0c61189636e8624979b2f1c1db4185817a0612324c6dd0c910f5e1ea83d708f12f2e22684549793113422c4bc78db619aa354c17502e20e040934631854e0bd22adc4890bad156636a8630818f1564260855a818b031400a80c68c87187432146138c261aa425a4bc1978217c25e2c6c30dd92f0e1338bc18dda18fe361863e8c771b9c31d4bbf8216009a5dec15d03091b6e36e86da8c5b1a9c31646e58dce1b925ddc37707812ee60ad809f070a05d20b9c15b02e51496292835b08f1) (ReplayFast.packedGroup 6 0x17da63fc37b16ad31ee1bd83c48ccf13bc27685e28c9f025c5f342c9845a18dc164445f858e191c327865d0cce117c22a4c7986fa18345924c7787122fb263ac4870d1d18de325863698cb15b459a44238822108a62fc4e918b9316e34584549877075c61d4c538dde1a1c627c443095530fe1b7856d0bad300e58b84588d2311ac216461d858e18743484b3586de2cd42eb4be58a2207725b1c1e916f512862508b6297b713b40e64bd587460de430483c704832f7c247824117d92efe1ba84890a4e176258cc379052a2c625ddc09517bd2da6208843e85c7044c1714b6580c2009a371c6e30d0e12aa5b1c0b102f92d861d18b5f8c160f1a5aec39d066a0f025adcc3f0451197e15381d30cbe18fc1314b57873a0cd41e24b4b86fa2c925a0c54b0be12cd65ed82c6964f15ec2ef4b2585322c661cf83c68bdf160c2f74685817209fa321c6430d092c5e34a86ee961713bc0e44b03812a05d257fc39d06622eea57dc041038d2bde27381c895d707240e384b70016077a571c4e7006e072a4e1c05f177d09de22682769383043415849bd84ce18fc32f47bb889e2d9206bc06101ad1a9e02086a68acb159415842db808213bc16d81cc87c713c402283e28dcf086c1b046dd8a46086a1f4c06907d11b3e08582d3024d1ac61368c5e8d4f139c34dc2d30399188628a81de887308bc1b0443389de0732218c09902cd10ae27381ca84e7106c3da425f89e2073212ec37907820d3c127424789e2072a11bc23b0395086602c807282db00dc0e341698caa0bd20b3c42b08ca10c2083c10b0d3630e206bc2790d4d000e26d8c028003000c00083f91602035c57b8053081a100c5828aff09f2136c0838afd18fa2c2a083c0010092000c1fc8b010d8610345828b4d1631035e000800300b6103458280d70a222d3462a8afb060e081c57e40d7800201241fc86c3160102ce11b852102d101d631c865e80a30864269400196d201440b3810707f2270c4df804909b6035c001805b04ba31f45b184f70a321abc356866f0c421b54575803304be1444581827318aa09541838b25009a05ec05980750002302c2098419028a2d7c58b824702da02a212fcb270091097628b82830d9d05a603d821a82cf0fe42068b5c820f000c02d81070092000c02d86a907f22c9a083cbf11681000e0838af900062bec20681f1160904b61d083c6820f2da4083410989ba01dc0178223010e2f941ee4107881a000c1fc86e681ab1064605405187f22f52004c03101aa01dc20d8c748007103402483f900062be45828b0116b60144201800915fd013e1d483608013136c33986d515c61464356867507ce1a6402c8af703ea115c5b08afc80070fe40248403166a10dc0278b5b16ba26f44e08b5701aa07d45a58c4f164a05ec2198439025a03d457580770daa002433686710212041c310861f0166000c12f825d02ce05a413b412d964a035426d86dd0f7604b40048aeb0a321ac43308447082610640a1824116bd00261e6804f03660022628c3bf0545313e5ab8b5d09b62d6c02c869918062baa60cc34702e9301e26b8518980719cc36a4bfd85fe05025f9c6af0a312fae28783e897ab100c5ab4bd3875e2dae2528bbc801301dc01780088dab00bc36a4b69886e01225b2c4e118d92c2e28c8b0b0d5a19d418c4b618b522c2a59ac43716691b7625486dc96b713ec2818b5c96b30dec0b94b3f87420602360c6c1169e2ccc0f88b3e8013002436a4b4d80b61aa25a1c6610ce12cde3568518964f10ec21b8b6088f326fc4e184789633081c57d4009801219b2367c6cf16951b9e5ae8b3503e22d0236ec5bb16c91b5620d8c0a8da716942d8856909a51b3e5a0820716b91b3604480268d8710dc21a8b068d831b045a281ed16711b060fa820716611aa613786a78a22077a352c15b0d511a760dd8bf28a4b1734292469980661a72332c0570cc90c661e783188d1f170c60345db891a2f4a0e2c5c30bb506c60d881c482d7055c0b543db879a0f6a318c31f0c6105f60ac817c83ab06cc0ea43e7879e0f9a0c2c3ab030917b62e285ec8be717142f945ef8b8a17ba2ebc5c30bad17662e185d88be317142f846878d4e1a92333c6a70d1d191633386448cff1b0c33f464b8da6192a308c6dd0c2119f636e867c88c31b9c23046538dce194a331c6c10d9d1986366868680131b5400444618d3211821a0c6610681197e33183408c23197c1a040098c220022182c1b906092c0e0dd8c188253171c0944aaf873e2f52359c5c9180519ee0328bfc8223057c08845698b9615a210dc1bd043517de2e485f68bf317242fc41df8376077a0eec1bb03b905be0ad816e82e3056c0b8417782b605da0e7c1b9039d07360dc81cc839306e40e441cb8372072a0edc1bb03b50f8e1e883e28bbf171c2ef45dd8b8e1772158c1bf0561071e0dc81c6830f05740c3418182ba06022f1c5c70bc5156e1ba855a85db01946274233837a08ca0f0c06118c902ae2e480aa80a3014402a8af8809319ec5ad81e100aa2cdc0288b03155e0bb402c8049163203bc3598b43060e081c5a64b198cf62d6c0f08055166e2abc176805900e6003c01a814116320c1c63f46d1804e13140ef46b3837604fc05c81da8d3b03d4039469b816a009a33dc3f9155d094e02d81bb04da077a126c24d068e094a176c2ed155e)) (q (ReplayFast.packedGroup 6 0x1e0ad80068527056c3e9803502ca25ba021c3ff06920d6c127847708d2010c4968293085e292417688f9006e329403884df081229c226fc0e308361e52176c04306920d6c12782ed04122a02176c1fb1392139c0f78205039227a4515850b05cb0ccc62a4293808a00e44e481b183f623e2078c07701a2021a021c1b106920d6c12783ff05ca088c23b846900860f64210842f02ba1fe40ad87d3031e20ea021c34906b6093c1ff80f103620a4c172822302b6137c474804311a2037c0b282ed0efd1ad60fc81fd11ca16f447a42ed838203ec39f827919590a4e1728039006a0a4c26f897503ca07e40fe814513b2286c52282ed132d0a4e2348477007210bc11182928a4b056c65a42e5919200e401b8035194a243c0fe89290b622434487891d06920d5c49982e5104506c60d880f1041224a4282892906920d6c12781ef03f60814488890f123231542738333039106c607883ff0362149410489550e7e09e4322c1ef13c914961048525148a01142afc1fb1389149606d810889cb10841ee4293884220f20d8c1fb036201ac656822307fe0d241ad824f08ee057c23481610d8e0104273842f040a0a4c65181ef13b225ac4f8842107e7113c41b429383de27520d8c20501e2141406d834906b6093c0af816101ae31540d886c715ee0ccc4a28a1b0213108408441b18b7a26e2078c3ff0022004c1a4835b049e11dc237835108d20d5c2398525036209f407881fb04120814272829313962a141f98a2e89cb0d5c239890f125224641f9c4e70a161b5c414429388d211dc1ff846f08e614941ad8351036209f407881fb04120814272842f005200440098349049e088c06d855f0d6a0a4c2108cb107e628f2149c2230f2a0a4c2de8a1a8527088c0ae87f902b61f4c35586bd0c8a0a4a35ac15b138a29140208421196a25fa2afc55f148a137435584210c2f1aec5fa83dc8abf13f41e782230a3a142c30b89b91436139c26e86ab0842134c35a873b0abe184a30bc50b06ae11cc17686d70c2e139c414c4d3194615a230bc9bb131e273c210845710711396008801306ae11cc02289c509ca26e2078c35b06a206c413e846908de11dc239852507fe0044009835701e2185c1ec84df03fa07e447a88e509cb142c27286d709a616cc2b4461781e22324111834906b6093c1ff8351036209fc30b847702b611a40b0815d085e23a435584210d7a1f4c3fc864501820a4e12a80cb031a0a4a078c34906b6093c1ff8351036209fc23b8469007200dc2178ca5105203c4658883c905305840ae835b06a206c4060827e9047113c16088288c2f11dc0ad8469125e23f41118039006a10bc5268987084232d226fc4df008a00e446c44df91d200dc4dd42e7860e0b9a0d8ccb30362137c46c8cad0412077c28589c489bf06c46598cad03f607f40ef850b11e906c665981b1121e07f40f2892917f224420d8c46908ee0ffc01c842f06920d6c1278cb313da329401c81b1137610844118259108226c20d8c03903fa07940d88421148a2fe44ec41b183ca137c01a851d0052056c3e985310d7a185c42081b1022a25aa4f6c9cb03fa07944f64cb387fe0d241ad824f08ee057c0ad846902c21b1c020842f1966293449789870842088c65ac1650fa527b64f68bf9150932ce234847702c2057c363842f07fe00dc1a4835b049e32cc46481ef1222077c2858209125132ce0b0815d044632d42108823108203246594841904611bc1a881df0a2617ec2a58840996b23a40f789d903be142c1048a448da306ec3684ca5996a32944964cb5843e088c4e44cb39966096c12b89ec996711dc237846908e624f412c895c8e7f05840ae80c887ff0d241ad824f08ee057c23481610e7e283448a8cb3136a32d421683ff085d32d64da822502be058439e841d084228144fe83ff87a2009c0dd89d107fe07a44704cb386920d6c1278ca782be0584659473f994e0d241ad824f02be058439f82210446243c659c1cb037212f4013473f86920d6c127815f02c21d0c3a280268e7b057c0b0873d0e7e009a658ccb1083a106448e4cb1924a10845204caf99561014656ccad03ca07ec46e4cad936207bc46c4cab995607f40f889b0995727140f289e499531d0c0134ca782be05844968ca7004e06e44e4821f06920d6c1278742994f0d241ad824f194e27a465481e5139132a625e81ca994f11dc0af846902c206ec01383d1097a10bc653892d1952072c4e44ca987a2292410f873f083629c40fe8a8103f6102c47c4ca7994e08843a24ca7897a329c1118744994f072c4874ca58442243a651c2d503912f065ef803b1929108e23f84228513083c05782890732152c5e04ca1874e04e40c04c9f993e1e140c7878c993f06940cc87ca993b1c440d286f899370e242ef4c77891e31da64ac48f19291b8e5598b6f03ee2cea347c47f0dc61a3a64cc285041e08aa2fcc3ad0bf1325e04b8bde992b0e240b94c9387122f7c212812884cf02c42a582669923025c0b8462b8cfe18aa5e1c54b178617ca647c51303b932362b682c6991718341e24c8986fa2fb262dc06103b5192e62d86de858b192c1624c87874618241e24c85873e0a641e04c8389da072a321c2670c8610fa4e0c567138130ae61585f28c67197431982288c6f0cdc1e2422d86d60a9c19081c3058618dc1164c818b26) (q (ReplayFast.packedGroup 6 0x1444003851f08ee11a402681bb007210a4237835118aa137c494858789c6161c29e44df81ba010c06080d7121201340dd815f02c2137c01b802707a610dc49044df83fa243a060c735009a010c0dd80dd02be058426f8a6d01820f4c01380370b3f07f402440c18e6a137c5368a75009a010c0dd892501ba167c1ad815f0692056c0b0815d14ae10f44a880c100e20fcc0138c55097a1cf43848707040e09240c98a23039a0cc4389473d82be056c0b2812312f51c5e0cf871689bf013402181bb0072001c0af816109be13b401b81cd07e6009c62a83d315fe1cf43aa841b0efd1d561e987948e7b11dc234842902b6057438a8731031a1d5226fc0dd009a010c39a859f08ee11a40dd80390852001c1ad834904921cf43fc84df104729140fe89ba8f2b1e5451e473d82be058401384bd099615022cfc21d0e7e167c39e473f806e329a2cfc73f07f2167a3fcc90f03fa24a239fc3e50efe087c21a89ca8e7b249410f80488e6b103402647178c8a0574397818f0eb119160ad815d0e0e1c6c0cd87128b3f11dc237846908e6248410f84788073057c0b083d10072009a021c0dd00861914026847708de11a42398cab07f627740f284788087167c021871706b6010c23b83490c8a09242cf804d01ba11a465784290e6a106c39e8679043e137e03884de8e7b1cf410f8679886e24ea021c64501ba19e4655800706920d6c3228249008519e61ad83510cf11cd621b89488e2f10dc48446458b3e05840af86c708ee11a4214804d01ba1914488840d03e224a235ec71b03121cd2322c16102be06e401b80270d8e19144ec86bd03e216f452246bd83da286a322c15b02ba106c38a81890e61167e4f08925009a03740af815b02c207c40f281ed14da012451181b90d8e00dc35383cb004e29044bd8a79089e059438b43e18aa616e42fb404d8d7a0f8447880dd009a191439f82050b7a288a1f0c59f07c11dfe3bf892087c30f8420980dd009a1af4322873f000e0d6c0af834902c22324476841b11d21b1c1248c6f0ff10f8600380dd009a1af4322873f08ee057c23481610b3e0f8446c86c70852208c282851f037223b42ab8437119a09e446e87630ad207b447243e18b3e0f82411c7f911d90f8632288ed07c21fe621a88fc87c30d241ad81c10492232406e821f000e013435e86450e7e057c0b08c6f18220f441f08ca88087138c28f80430a7d1dfe21a892e8b3f03740fd80dd0d7a0134322873f000e11dc1ad834908de11a4239877f049211e427184351396147c637853f1822167c65647d3949a1f4c4a4477f8d7a037402686450e7e08143bf47d381ae27623bfc5bd0efd1e5621a8a4c8eff057c0ae82e712e204f40a389948b3f0f441a4846906ae11cc2cf8c1a8e7f23d40af816103f62714363840e8c8b2fc4322473b828e267a369c5750bbd16ce2de88e48ad3138c1ab84730a3e134c2d985a70ad119161fb86448b3f15d42b4859f0bbd191602680dd0c8a23d235ec04d080e037447a81fb040a271451386bb029e25fa35dc15f02b6010416981208cf309f439f466383f608144dc45e586920d5c2858af7194e31542bd804106660b82021c34908d2010a2c3c5530c0e3202139c205144d03fe2828552809b0374104804d01ba1aec47488c908ee11a41f888f10852106c07181050f69013606e804d11fa23b40f888dd037610f4466815b02ba10d45f088f1089203fc13987d1032a1fc2139c8c906b6057c1a481610106059446881a1108a1dbc1248041004d03fe0ad815d0fd2205c0c788aa809b1aec06e80070a3e07c410388dd11ca144462a80d70dae19ec17488cd1206235402680ff07e223b422b83190cf2154c33185e50b0d03fe46488cd01a223a423b846911e210a407f82728d7703740af81610d8e0f9e0fe88d88097012c1f342e782be056c020812285cb147c60d40dd81ba282448a815d05ca1aec50084f90d7a238401c803713fa26d410081eb081227e44e88a0518fa1b541738a150cda264c33a805308ae0f9a35ec203041607dc4da89f913a201044b7815d05ce198235dc2e501ba28241fc88e104061aec4da804112dd1aee10581f713f227444158661828e264a1ecc4c10a810b960af81610cc2009c25e83d901ba282420488e107e6082c10181f713f226d44e882e50399198606e866114110f6606e8a0902be05841ec80270cc306e40dd83ff936a07ac4e843d9940a0374504891508ee056c234815d07a227f4214841b0e2a1cc436a86710cc2106c070818f088d037648a847702be11a40b083d907fe009c1e889fd080e2814214841b081a238406e81050df50ffe00384e306b60d2423481b9099a092429f80438b62010a1f9c15f02c2318a176c2ed14010f660088013000e101c50283f714020f642828435141d0f66271835708e610d4507851f0da50bb650284371281010e2db85de800f0ffc021800713fa011401c89b511c2080c0ff8a09008f16f44fc40078086245450683ff000e08944da804112de00dc0a788e0800f11a423b83d9085e010c48a8a0d08420ffc1a4835b049e001c01b804111c2011c17689f9041616c450442ed808e0a4e2778ca2808f25bc1f98a12800f11a423b83d9085e010c48a8a0d08420ffc1a4835b049e0a4c02382ed000e0b5c2f18a13107e17442dd8a1685db23844da81ff13f1) (ReplayFast.packedGroup 6 0x264c0fe899e8767091439f42538012057c0ae81b104a6263c02c813c84a7094c004805700b6017402c89391322266c0f5831b933e0c6c21e89a684a700242de825286b7167c310425382be057409e899f03d626445a689a717e2266c12981db04da0d6a129cb4d134e266c1d9825306b50ece4cd89a702c205741f981d900e202fc1adc43d127106c601b80a0801306c400442ed8b760eca0d8c00b006a01c40a283f9081225dc5f0897b086e24da062c5bb0bbd002623b8469081206c40048665018a1a64039835b07c2100c21480c10a820a5c1f981df05da188403942ed87a6315c26f8569081a0bb402440c182be058406043e185360efc1d9840318210ece1a484690a86150427485de86b7057c0b084cb099a009a062c0090cca102402e805b036210341ad82ed076610dc06289dc876725540f5893c86b711bc23b846908e6012433c847885db27840f58a6c801306c4004805b0b7a0fb2004c1b1081201cc00480e905da10341f642ed87e60d6c0af846f06a205840dd86d703be009c13f83d30996000417681fd07c20eca1f6ccab07fe28220d8c4ed039a02840e582d3048a010c02d814512d625bc0f885bd12fd031652d81eb137d028611e8c82800f001c53880c5014227240038a71080e1dfa050c00714e202842038a808143001c53880a1018b102447c40a1800e29c405083f114bd028628b87350412082c5068a2b0d76260c0508a8f087a1c244ac40a18d5201943c54007814225643c0800707de23e406280a10f59001e05089590f021cf4220846908ee109c003892d03620fb406288f887db0d6c1a4815b02c200cc07a824b0151031639e80c5139106c6220846908ee109c39e89c9000e24b4051803311f2031610183f71501028639e89c9000e24b4220847708d205840ae80a1141a03ac0628063036202fc213826d014627a401981e911f103160508a0d000e24b4075815d07da09c406243ed87f6297a0d8c007125a028450680eb0e7a27240b0815d00c602fc13689e907da07ac54040a18e7a2724003892d08820d6c1a482830496028407481b0814311dc0ad846902c2029c050803f084d1cf6003892d088211dc0af815b08d2058401e873d13d21d543638427014602a411d8a0d0f2a03a40f788f88f2b001c4968161007a057c3aa81b9004e0f4c3d647558f2a297c3aa8007125a00f40ad81610fa62834075823b01411f4e02b88f90e7a07bc4f4479580ba23e439e89e9000e24b42208795047607bc506473d8e7a018403487ad8f0225623cac03d08ee056c23481610152091c213473d800e24b401e81b902be058401383d314be1cf43aac43712b11cf6003892d02c200f40af81b9004e0f4c52f80d707f710d4547400781020fec4ac873d000e27a239ec73d11f207440f987350eaa28aa3c5c14713451d563aa86a713061cf40a788f88eab1cf447c89c90eaa1dfe1018a80800f0184003870984da1c223aac9c90e7a23e41fd895903f628340f081e913d11cf61fd8959010205840ae805718e6001a1fdc15f02c21dfc47c875513d210dc52f83d300ba0fec540878b004e06e439e478b806e1cf23aac77f11f2020402d8007169a1d523bfc0810efe1e2c02180690f011e2e3bf875504de161c3c0c43714bd1dfe4f481f30e6a16f4515475588762a3a39ec1eb13911cd64f481f715011c5e5a183dc8e1305840ae8061019103760ad815d182a056c0ae80dc8d6b12241ba85d88c8b15a426f462182be0584038802702b605742d3c5a70e2206b438c45a7833e0624396459f8e2e19122c3c0690c4115a621d843714c514964e582031509137e23b846f08d211cc4a8895d086a25321d9c9550e1229b212bc25713a208244f2425783de07dc504421f8b6a177a069c0430016238406988cd00c2087c1a4835b04ae093c2158cac84af087c02180d3119a018c030805f11ba23841ad835103da239418d88fd04fa09642d382568637006400d85050ad1087e02180d3119a238410f88f484af235446e88ed06a20d5c481831b08ae0bc4427421f80c207c446e40df8bbe150a069c04301be019446a80ad11922384069834902b60d440ae80fb02f61df435a816511b2234435d83c111ca0ecc3c640e38cba1a7a06fc0ad11c20d6c1a888dd04f6095c069815b02ba03ec3c081890f15034e02180d3122a036406788e100ae2502069c0e501be034c46480571211037664f87ac818312f425f8026809b272c21e893a80870024204804c807318341e34009809a001c23b8469008606ec01c84290182144400480dd14da161c62a40dd809a010c00480c10a2203740038c5501c613b401b81cd040e0ccc51140e38012167c06e40098012010c0608549009a06ec01c81d101c628f421b87d281c705840af80430376087c01380dd0182035c26f80e308ee11a402680390852106c08086fa843f002406e821f0086013406080d7006e07f449d8437137d002606e821f000e010c23b8469009a06ec01c84290182144462a858701ae137c0af816107a6009c01b80350a4a1b54338861f03fa24ec00489688a4b00dc411421f800e010c23b8469009a06ec01c84290182144462a858701ae037426f835b02be0d240b08a4508361cd41e98027006e00d412489c512fe087c292473592aa1c2621b8a5a8b0f144428f846f06a2161a26fc0430182)))) (q (q (ReplayFast.packedGroup 6 0xec61843e783062ef402f80c285970dfc165843887c300740a043b597721fc21d9c2cb06c10d6e25283af0bf50d5e2a884d2869302b45de431b874e0d82140c3ab050108de01e823683b3134c18d81d906250c6e2c7859509a50c661c08172860b00342a341b1874206c217cc4f5180d0a2622184228213127c14440d181a20422120c38704810bde0878bfc848b0e54122416187060582177c0610d610bb62428c3e85cf0df4643403180621eea167c3851605014e029831884e7056c2ed418582ba0612051c2cf0145091e022824684af123c64d4253808a0c12122c49b0bdd087e233817683f71b942f885ed08b60bbc32e41b185360f1a0b2c4a5075e17da0b0c57b0bb904a613e827f00f22d9206fc48d02e9037629d812881a7164462640c585f20cec17b40c18a3a1532051c10d0ac9028602c8bf680e3143c2a94047813214f2021c3b50eb900fe00d8c228013001c01f804700120284276806f0086002c03881cd05a6095c03280a304121cec4bf40a3808e002412b80a100de010c276800b00e2073416980650cc225ba050c0a11412080c4da40a18412157a004c0470012034c47088f500de0f9a038c071041608244fc407184e62822023c04700de010c00584e3039a16f41a483570b620b9c170406f807a0912023c009008e238446c800903f216ca023c047136a16f4331404783fe07ec023405d808a028201fc00700120d241ab803f00de13b4050823d0082072417085b100e21c2402e4071814623d446e81f511c9017623b805d08d201bc0508045007a10a4005803f00121aa403881b1018a0304511820b14d90316517820b1509030621d895504162512038c23d0bca150a037c03f00ba0024026870900de23c446688e500e223d41fb843711d901be02e8009007e0134384806f07c2251451183f7086e287a037c05d001200fc026870908ee11bc234847303fe01bc02483f708f20d6c361404d82ca236446e81e711c900fe02e8009007e03042de804c818311dc1a4846909da028411e803d194601142148c5101bd01360bd8709009a1aa40d8852507da10ec062404d82f601a402688f111da10dc466404d87da094c21b80c4807f00fc00580a100ba00242de817b00d201841ad804d01810316024820314d9030632288f0807f01740af834908d20584060803f014208f43638ca301ba03142a1403f8b7a0174004817b043e077c2c383f3001205ec38480fd007e103a10fc5bb001205ec02e87090376057c0b0821f07a2009c01f80fc843f00240bd81bb00ba057c0b0821f004e0f4c207421f852e01741a4846901ba087c2a141b191e2233421d88fc8183017400484b7097213ac27184ed01820374176817b876606c447a40dd88ee11a4049842880bb002402e817b07f6101c22480dd00de0ecc1f0831b096e12e4176c1df052e0bb218dc3fb080e05ec06e83b3001201bc1f0805d08920d24234840d052e077c260831b0a791036203817b01ba002403783e100ba11241a484690a860c6e2da80c481bb017422483f1080e05ec079834908d213b411e8c5d0a86037465180c481bb0c6c10580dc87ff18542b943fb82f6017400580a101e6101c1f883b304a60d6c292843d07db2554101893a86b714441378c5684a7296c10189be82f701740798009119a101c47a83f1089223b40bd88d903d623741ad826f04a50d6e00488ed087a23f42888c5682f70024276823d18ba094a051c0a302f505960b281ff03e626c20b2c9d503d226e202ec40700ba0fb40b2800b00ca02841ad82030292263a1adc149133d05961f6805d07e2101c1ad86a902ca0136026820301b90f865138203137101be105806e82cb0d241a8835709da028411e804102ca07241f082a287db017420383b3014208f402082a307da002c0b243ed880e0ecc27681c906920d441ab83e185c216b41e243b3876627940f489c4876707dc10189b082f7289c0fb89d482cb08f415184ed03920284020815f02ba0cc409d8c0c80bb101c004815f02ba23d402e88dd03ea07ac47288d909da028411e86bb0016072415183310276303a02ec00902be056c0ae83b300160184032805d119a2354464817b019e1df40b2812311a10ece1f888ed06b61aa44668253887a23f20d8c8dd03d62362051c20b03e62792038c20104162362037c8f503fe2712004c3b300de06c4004807101461034129407187f201bc1d9800900e10d6e0b0815d04da02fa06ec95514b610f4542404d88ee11bc2348473009a11e2038cb4d00b606ec0ad815d08121c2406e80711802057c0b0835b004e00d40a8864512f50d6e0ad815d0dee1bd40c786fe81bb016c1f0835b01b90f860ad815d18010ece037800907662d3451783f9143e0f8421a8a2287c30fb41fc8a1f169a28bc07c83e105410fb61fc8071169a28bc50f83ed07c309b41f043ed80b62d34517816102ba02fc1f0c43d128901c602d8349190a01c41f981de8767002403781b101461034513431b928a287c21e8a2e848b13b412281ca80df0d44004834907820c6c0ae815b180201bc06e431b86a200241a483c1008600cc1ad807284a727140f389e48147028c10081f51361028e4dc81eb13a9017621280a28013002412983b300ae016c02e80591322264c49c899b03e20c6a1d9c2530012010c01983f3076610341f6867b131e) (ReplayFast.packedGroup 6 0x92a30ac48f0bc50b4634b82d11416238c0fb89d28a6b185429a478586ee309239fc07d06c10c6e0ae831a8c2b18541028209145105ce2608172849706f4125473988fe11f44494731890211f43b3472789da151238cc52700111aee1c0856905c20b7c0dc84c08127024c01343b3832a06b40d087ca85a30b441d9404f8b920aa402746998d761c9c38c81eb04061a62393c6bb041607d434c4719955a07dc59946bb8d761c640f381ff0d311c665bf81e915951aee5a78b3903e62ac22b1c1ad0ac606843c2465d8cba2b140fa8ac28cbb07dc0f98b928caf017c030865685570e040ad80df97a20aac1b04097812e037a311c7310e4e31d439c43e1985206540d6878c802b00541f04411850a10420c3c15d0542061a284c25718be31da114c6350451127e14d8bee88e7093c0208bda8823083c13141679886059a1ebc4690a120022186c1890ff5039e073812c8593310c57d816e8427084c61742a1843e0d8205fc0bf0d75084e1648213025a11ca116c3af02b617241c48bd107ad084e11680cb04260a8211fc5950281087e186849e842708b40b280ab0a1a0ebc25282c902b6032c1bd866317a6191431180e70822087c10940e782ca0dec33183af094a060c185864517a602ac0ad85c9093e0d8413a823f17ee05ba06cc0d901c2039c54f40d995de036456441a38e32068c3ab45db8fa6176a2bcc03700e502fe00e8017017d0a8631182a08acf0ac41b045398a7215e42ee449f821e159c15844118c460a7a164c19d0fe108b611688c0815f127c0578410845b06a411688a08483055c0ac87ce845b08b41be8c2f074206741e283c70fe20c7416b828304ae31dc1208c9517be21dc2b58527108a044c04088d106d60b22116c22d08e706a44504291978e304a116c22d16320de461783a1078a0a4419a8889054e217c444831d116e0ad62a58828845b30bc0ce87f106f6198c1168291866e21da116c19d0fe222fc0368c2f019604b414f837b00b20ad45f380810cc60c741d0815d108a0a442e282b30386310c55b8c7f11120e5411642b58196150c39f8c3708962b52116c2a703860acc1bd8373091a2f9c0b98c430226235c46d822d058617443238ab50cba028c239407582ae0ad403a816a91ab09040964577872a15da468c1c310890cfe1ce833e887f0df41ce843e858f0d9416348cd82322f2a464c20f06d61842096c37b025910462a58410838b0dbc0e2484f992a2f0409342bb8c6a184415d8228908322fc39fc73f108903761c380dc8da70e1c369483f870e0d8241cc4ed0a7915962b28837803a005c06142f586460bd2414c3950aee160c0998c2c85f70e5461582fa90470eac26384cd0aa617ca3fcc4c7099a154a313c56d090a046459a4577893615da21fc60d067f0cd41e141d1867e0a940e844118822111421f43419182152c42f433d82660cf2162c2c50681188e055827117a514262938c88856f14242694227868a0c5203ac2bd056e01d411342b586d60ad21fbc60b0bed09d613a83f6856b188c313865d0c720ad20e8c31303a2098a15ac33f056a089a19ec3950b0630b412242698a922fea132c269067a099208dc11b1919097e022825e8fa7003c00b8072886700f421947bb87062c9a3d6c03d00760b723cac38305ae0f123c5c383066e322a1abc54f06ad1e06170804105bd1dfe00a800b014901661d58033017a01640c047559202174447d473f8a5622aa171c56b05c51cf609c8c3a8be706f40dd827c8afb13b429f45778b0617ca0ecc2a90afa15dc0ec458b8b9a162a39dc139026e009a36ec6dd00ca09ea148c29110891b7613f827b0a22315216bc2d704ad0fde03e86dc87af123c0ad8c7707ae147c05543198af6181c12b43058702056c2468273060a0fdc18c473589361c262c18245089a04cc601406780ce0502321c399015e152c24f84450822190a18dc2a906351bd62bd82568d8f0b7c27684228d87127c5e141fb873218ec0fd46bb80be04ea349c20f044d1266305859488bb1264340869308b310fc22e84588d630e845de469d84022dea34ccabb1552080455e42d785ae325234bc697168a2d8c56246978d2e07dc1018b3087af171c0b280ab094a14341eb4697955607ac55c4691898a132c2a9467980260094091466387420f12330c5110aa9195e15483108c8b060c02f8bbc8c430dfc08f809b02dd00ce0398033006a05ba019c03300e5185629a88e7040e23da29ac8e313f6082c50542cb8a6a2b0210fc37f059608ec169821e8bf728ec546820b120d17c602b8c32859b0b341b0421398ae084a2f7cb85158207fc59e45ed83a60c9c55d45e58552164c18945db80b20502062c657018916ce03286a88b3f2f9464785f48b2b164c0b2458f8c262cda29acab703d62b6a23cc4a5075e11e2299c58f111512b629a84ad0a650f5e1eb81248b1f074c4304573893e2d022b4c1bf0555157e09583148a9b118c34845478b9a08541b041fb83f6098a21cc0bd087114962b083fe89d701940ef44e380fa0f9a26fc6970a61130608e811f004d11e634e806116d511ce106836088b70d541a382de887302ec01343ff87fe00c2211c2df05c201040e5440d8ede1db426943fb8b420d6a155c2ab004d0616246838104e605cc0c2830507ef0474013405197a201441b043f3807a10aa1f6c17502e6)) (q (ReplayFast.packedGroup 6 0x2a242e888c3117e22e4301858311460cd444741d593ce07cc51440a7880e17342e480a716da279a053c407014d03c62e685c700de13b43e7853d0afa24ac5058413043a00bc10c83dd0ce2075430f89e701e2035c4ab421989c22a242da84090a6907563e78a0b014f07bc20488f680ab00a402585010b9a171c02a8a4f09b6029c548806f09da14f43b48930814f136c28083530a321abc356866f0cea014c4d4840911fe00b4015820907ba24c45088413007a03dc11d82a3014a310c0538c7b06620052071c5cd0b920306137866080ab14042e685c9018e2f5c2a982550a22015435680c113b6136c28c40c18a0207c428c84db09ae247202ac40700aa136c26b871713b6292c2da81f108121f3c32e40558cea156428080c100aa07c40fa81f703aa140c2c1840908ea119c2e385c911d6238c47387cf046e16d447d842f11961d5421088b08183276c20488df0412274c3e7823713d6244c339802a8053012c20385cd0b922a3454c8a55005228642a98511018100a60718a950b922f5c0148237126a1084605866d0cea014c4d7826d043216cc4fb421983ee241c07c821884db17342e58013006e306c48381f713ed00a6014802f039608ec49a40e389b617342e3806f09da1f3c29e857d126a2864209821d005e0f74338861f01e2258c06b80c183e227da025c407009612dc06080e30a0215fc2e385c904da1c5c2df85190d5e19bc15f82db0bce230c45a88c10c0a229419b887f11ba04644c442db953a2954018898c857f010434d426d880e038c2da826d081217ea136c34b06a6171c2e485e71186230430283c51149038e06085c70b9216b430785bb01c6140438b85190d5a0f3c1a585c70b9210240a9851d057e082c51a826d14390afe28e85010e2e146435683cf0696171c2e4890111d609b62b0871d0c25054e516820b11f50306203804b096e14041e78a47018216ec514840902aa23da071c34b06a624b2060c5cd0b8e172454685e701c62a2427080c1150601bc3e7853d1256282c204844911ee036c3e340c18bce147406040e385b616d44c08a290812054c47b404b880e17342e585c90372012c26980e304da16b449c8a8c84db14041e785c904da135c2c7426d8b6a101c204853504da1602071c1b90b9617342698013039a00fc2808407079e172407187170b1e0afc26a84090b0323ec3e7853489ab17243bd84090bce16ec48342bf8b920f3c28087170b1e0afc2e4877b03ee179c2dd833318aa27da15fc40700d614d4136c7cf041628b2071c013039a0acc0e58a47151215841ff898105a6102447b802500260d2c233806b0a6a048c11d81748097101c27784ed097a1354280834b08ce06e40258a8314962a4c28c86af0d5a19bc33a803100a610f44c289a512b60104085805f004e01e40ba8c088097101c27784d50a020f3c28e804b148e294428c85610d5e1ab425a86750366014c21e89db081226644a5867b09d609b429a404b8a3a13bc27684bd09aa14042bf840708820f3c2e085c70372012c4638a890ac203042f485eb0bce2a342dd8a29057e01042c08677096a06d40db87710ed6174c2ea80e3095516062bf835306b2014c21e89a112ae017c0858c39028210e40ef8312818315842e385c90eee230c25a85d10d962a342c285bb064e28a2025c51d0a020f3c1a585c70b92146435686750d7e014c21e871d0c2615844d5896100be012c2c080c10812095448081df03ee27ca025c04b0e831024480471d8a021464357866f000a1dc43bb8c0b082614ac2a5876b08961d043a481a1052e2f3c04a871c8ed3104c017867307b9163e28e86f10ef61da42c0858e9273179c3bd49378eea1dec2ff840c9267146c26946ab8b9a171c29e442988ea119c3e786ab085d109e23a8467085201bc213492d8f9e0f02494c43512bd24961ae834b038e0734276824e92430adc0dc84f10a2a245648a89e691cb11d4233805d11ca10b248eca4b0f9e27fa48cc8df03e2238a15bc1b909ce0ada48ac1ef141524460f989e6857f2a245238a8b1302158415f40d5805a035228ac5cd0b960f4c28a490f8b92154a294c529000a12d2289c5cd0b922db2187c5cb0b92144c1878596921b16a44fa46cf80821b3a481c4db18b115762e685c90ab923f62d48a8a856f17342e583d3056d23e601e823b102303ac61847e584e2031a015c02b09ae13923e7c5cd0b8e1f3a038c5cd0b9201c23e7c23d0af90ece1d987cf032606243f247cf9022067c3e7455d8a1e157247ac5cd0b9606e41e884f109a523c627c84fb13bd1c5e26d84d914a1111e20c84dd0e2e111a476c37b02dd0afe15f83fe87ef0e8c1fb443385aa10ca2f7c5ef03e6079c55b48e983ce2df2472c23b048d1aae11d83f28a07140c60e4617884200bc30b86aa91c3180c43f48d191a221da46ec87f0ada22d246dc32d10ed236646c8ab3159a079c55f48d991b207fc0f98b3a91b32d440f48b808bbb0df42ee48d7854e0cf23fdc60d19110e0e2bd83828cc70eb42fa464b838601221cdc2ed0ada192a0bec39b02f9179619985e48a730e1c29c465f86f6198a2b9c3990ae506c61bc81b08be70e4432f41298be604a2083c05f020d1c1e0ca81a10e0d1cbe0ca872e8baf0dcc2eb45158a2a134a3e9c5d90db60e3c33583b687070e0c2f147cb803a003c052424b8372) (q (ReplayFast.packedGroup 6 0x17342e384270286010c521800314b20adc53784db000a28940258a7705f21abc33780a7124e08ec1038a068097000c52c82b714de00140438a24800b000c52c82b714de012c53d8043043a290c46285c100a6278c635806905d20c2453e800514ee1aa450383f9041223ca002c4f70ac2136c1e6851d05f2311435786ad0bd617a435b866f096a1b24633852f036a00140db8589082a107c2ea827718d9014e0018a590086290c15b8a6f09b6014c357866f014e249c11d81f1140d014e27d85188097000c52c82b714de06e427785150b6a278c0fa8a248087000c52c82b714de109c021892700a6012c53940cf83ee23ca025ca4309b6029c33786af0096289417c8a77010f081c10581f5140e23cc5a689e280a717342e387268097290c26d80a70cde1abc2d48a7d09ee1462021c00314b20adc5378a43007a310c0e582b309de29ec02182d3005225f2021c00314b20adc5378427019d00a626d803107fe19bc2588bf2800700a4213814d0006010c53784f909b603fc53d80530096021c4938c43019e0b4c1ef897c819f2894105820711e603c450340878052109c0a68003008629bc07f8a7b00a629cc27c84db0ce6029a029c06f09da08f45038209040e07c44798a2513c600dc63e82bf124a29f40a9897c809708740a680290006010c53784db14e6012c53b851d03aa000c0148a73008629bc0258a770a3a109c0a680ff14f6136c27c83cf037200f411d8a070412081c0f888f3144a278c02d8c7d14fa158417c86af0d5a19bc25a867500621bc4029843d12fa26744a9810700e5012e0018029029a010c53784db09f2021c493823b140e082410381f111e628944f18c7d0a2229f433d804b1339021e001802914e608740a6804314de136c2e6835d06961724040802f0842029c12786710182187c4f181f711e608644a98077019e021a07fc4db0b9a172427781ed140e08f411b8a73124e108405386710ca20a4c10e8c6714ee03044f181f703ea03fa149c4ef03960a4c01b8a25041623ca0f6c209040e03fe47983cb1449010e014842709ce1aac2738003029a00a42e685cb037229cc07f8a7709fa147402184d30a0e142c53e89e303da249c1f9823b140e07bc479826d087a254a0f6c1b309ba0f3c053866d0c2615842d88a7a8087000c0148a7301fe29dc28e814d09ba139c009842b043a010c11b81d5924e108426f80a68087004c2158003005203fc1ae834b049e010c53f81d50b7228920eaca0700360d741a9820503da23cc4f1826d04fe2fe2021c003005229cc503801308560d741a5824f06a617f40ea8a250786010a0eac003029a00a42e386a7086625f453d844f0ba21d9a07fc5cd0a0a243a001c5cd0b92075407f814d05b6106420d8003150601bc49542db83aa0534014842707ca171c015800315060bbc1ed8a0b01ae279c45681ed081e28a402b83cb151215e42e880e9151a0b6c49542ef8b921f94177400380520f94187840f006e19940ea830f0b922f5c11b84370006242a187c029084e00ac0ea83e506ba0d2c2e483db061e0204127840f006e2f5c0e543db8b9a0d741a985c90aa6031c288827a861f035c18783db13a6082413688de87b707dc0f8826d11c50c3e48b81f112250bbe21b89568007000c0a642db886e000c4ab80d713ce07b42dd8a288547255c4a181f1127d000e27c800284db015c13741d5886a00a40a684270b9a172c0dc802b152210640ea8a8709ce1d8c49941d5829a10d4014842700562a4420c83e50a2e10dc207895f006e015c0ea84b7039609b4077857884db015c1ae834b04de093a0eac51700520f94213840f0432284410381f1146227bc33d8c7d13522a5c22b88a882a70acc292414d8052109c2e685c704da291c27381d50052290c0a6815304da291c27380291486109c2e685cb0372141426982a3123e10743b142a384da291c27385cb0b9a141406b89db007e08dc4ff81ef11d609be074857882a700a40a98a42847b17342e384ed047a1512136c029148610d421b8a4f1296035c4ed81f703e223ac4ff8219806e19920eac53d1495054e21b894a829b10d45274143907229ca078c23b01ea050a053c02f09c900ae2e685c7107100a6014840901e2053426c84f9014e101c2fd85350f9e054c2e885190d5e1adc33786c50056239c47581f50062237c469804103aa14b425684b3043a15c415981c683ab104c21088cb047603dc177877f119e1aa421e88fe805703c40a684d9014e082c0fb8a1d13ae00b401583dd1236104c11d80f705de1dfc4a386a9087a28c2014c14d014e00a42d08a3904161024482414d814e00a42038a291516102447b814d061e24420a6c40911ee28a40a689a081e300a420380f11512167454540f1814e07540788a3483ab029c01481d50b3a28e20eac20b0812167448240f184161d02053c0290b6a029c2d48a9a814f16d401484070b522a2c52984f90e2e1464357866f0062262c3678409120a05244d6405589b6158428c86af0cde1b144818c6d07b615bc29488fa8097311c02940298052012c20384090b76015454388f71452144c4884055805216ec204804b00aa17342e48b6d11fe082c5184055805216ec204805511be082c4eb405583ea07dc47340298096101c2e385c9005201545238a8701e22a0c0538a0b01c6102447b81d50b6a) (ReplayFast.packedGroup 6 0x155a029cbff0955012e5d78bab086e2c42022c7630a561d12021c39f182d00fe38386bc806f132c26284bd099e24da018c42517bd00be1d58bbc805b0a6457f402b88861d8a014c30305f9001625b83d88007000c1fe80050802000a002c00500060f8c20188e50a6900160158005000600a41f1840311ca23cc1048a0680570ff40014029800623d4015850b005100ae00185bd00520ff4001800513c6100c0674029800613c415f800514de2604204814f11ed001600184030052000c002802b005a00bc15b892100ba2a0a017c00311ea298452e805d0a16280c0f789de805b00ac0018005005200b4530805d00a500b61f580028057000c002802909e206e447d88ef00ba0adc02b40058882000c01780310b9a000c1e885cb09e200ac60d88f50a160014104802c8063173400183d10b9613c4022802b800623d4018802b14161414002402b800623d4018803f006e1414015403783de00da01fc8f70a0a010a01bc43513dd00c628b800304be00c448c4029800613c40dc8029006e012c01f805700aa23ba02bc8e311ee145402b4055806e00a4025803f11ee238c02a805783e2237a02ac029007e000c27883d10b9a172c022cc1b008500fe00182470a4e0d741a58037049e011401f83da808b000c123852706ba0d2c01b824f00ae015401fc003008a00fa02bc05b00ae299202dc3ef0005015e01b85270006091c1ae834b049e000c1f780450876253c01fc057007d012e001802911ea0adc28284050095015621b8928809723bc021c43511fd00de0018441005d00a62208003005e000c47a80290a22100412f8031000623d4014851108022452018c06b06ba0d7c1a9853504120b42014c003088200a4017c8e507c500a600183eb080200a41048a5d005b10d4543402980060fac5018005886a2842001c003005e00a400182b7000a24540fb820913a500ae0f789e6800b00ac00182b7005200140dc8031148e279c01684dd083206cc1ee866d03e628a42da8a8900962a1c02184ff006d012e1e985cd0b9617242878bd709a5010e4ab843b150d00de52384dd079a00dc543851d0c26158447e403784e21572018c029006207dc4ed4031800a00ac01480d50cde1abc0fb820b13ae301c27b890c8057010c001802b13d600be0348bf08057010c00182b7150607dc0144003805200142208427000600ac52e802f14c208f4029402f800628fc0158a5d000a00a42e685c901aa19bc10481f70d5e280c4ef80c105f22992015c029000628fc01680050882109c0dc84e70086298426e841907ba19c4328802b043a00ba015c003147e00140218a61083200a401684dd07ba19b427383cd0b9a172c0dc8af70856004c269850b00de277c53381f305aa2882014c0050882109c001835d069606e401484e7056e28fc4778ae30062010c530824f083200ac532826d00c500ae2e685cb005500c60148003056e23bc571821d147e139c0028441084e06e411e823714c2248c26e8419014e19c4328802f8b9a172c6338a65005714143b184d280530014001802b147e23bc52e803700862984018804b12461b54338861f005e000c0218a6100b623c4014402f924600bc20c80e1088e01cc077894f00ee0684042404b80620014220842701e100a60028003005228fa018c00314ba280c0188003000a28fc52e804314c2280c025892300b60154532826f00c710ec4a7405581ae0f6a025c4db0c2e03440188a6501ae253a018c1f113bd00ae0028441084e00c41fc802b11f5010e0028441084e00aa018c3f900860f4c00285cd0b9606e447b88ff11d6143c26984ef1202012c4658055180e1abc337803111a6018c46f81f111c608ec62182d303ea239a031c50f07d1015647b84fb09ee237c48280690d521b5c29a404b8832135c36a86710cde19443578519095e13ec29888df044601a435488e2808700141fc88f711d613d402188e30096232c014c0290da9012e0028441084e23e421d88ce808700141fc88eb08320f3447b84f509ae152429383d30882109c1ae83530b8e0d642388283010e185c42c88cb115a010c13e803d0a6a018c41586d7025216d4088890512020b4c02a856d10e9010e141854906ba0d4c13f858710b2096c151403f81d201ca014c66f01fd00160018005009600a401f804314b900fe15b840b11dd00a602580050052000c2e685cb0b8e06e406d8a3f14ba0f3426e84e7007e1a9c2da897914ce00c4227866d00de134c3b385d10b7229aa037c4f30a0a141c2858a6514d2277c28e85610366184a01fc51b0006288401481b90b96173427384d3002610ac0128021007e000c51f820503e6280c4ef842903c208dc368894f12460a5c21080cd0df5012e037800501c6000c02583f500e223fa071c06f0006036c532820903ee280c07189de81b70fc4002406f800a01bc06d40ff89ae2fca06dc3f1081213d401484d7000628fc50188ef01b619cc0538923047610cc6218a6705a600c44bc40db84162882037c00507e201ba043c25504b2161c46f406f80060824025c40911dd00a600183f1147e298427687cf1406012c52e806f11de00dc0e682b3040e28841e582d314ce00a44bc406f809629743e780538412280a025c7cf140601bc49184ed0b9a172c0dc86ab081623bc06d81ef13be142c26984490e05010e1fa88f6800b))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec0dc80930116271a090c2710e85004612e874304ee09b40de81bf06c20cdc0dc815b002200640ae8023066a04ec090822112d205144c7412192de05144c940118022008c090427784ba0f02138c7730a561d82137c0b904f509b60048bd104bb0dec26684c7097e134420681a10e3d03fe0dd81b901fd096e0de81bf06f2092c38c836084b30e841be8bd0849f133426384bf09a21032023c24b008e0922126c71f033e1d6a09ec75b027a1dca0cbc4cd097e2ee41c2853d0495062e2c18246827b18043bc4123824606340cb86f282471c440c586f8822f048c12c870d022e067c3a6411782460964386824d00460044090813d037a06fc08b824f06c1045e4b981170e9d096638f824d004600440918121027a06f40df811512e60d840cf81a103121d6c1d08732849b008c00c8141004600440918121027a06ec0de81bf02a209341b083210e1a0c943a6824f87420624394424d92da0bac4b3413d8022008c0ae815b02460484126813d0e520624386413d804600640ae813d027606ec0dc824f13aa26e44ca897105e20b0451b859d1465093e0dd81b9049e0af44c782eb1361093e4b582eb12c909360ae813d02b61cac0c4870e827b0d440ae813c8247004401181bf0372048c16e413d8376006401181bf027a0c42123c2a705e9090e1d2821104fe056c1c28361055a0abc02d808d0136009a11ec4430f7d01164448045035a2202029c0530ae508de1d580b9030108d62c885510cc508661438c12808b011440481951111030606085f6808b0dec1d08889046a1e9c3278885088601142fe865f078e06c411b882f17822f7c16b80f710d2071c3254045846a1e9c32788851112221c1d0837b04321a8433e86db047a223c5ef860d0102011463b423d8ea60bb463a8869105e0b3c04a862108c605bc5de8183047702d40094237911e17fc448805d01cd08d60d588888433221c10c88850c9e06ac3d34219892a11f46274017803a005c0ea41c58576071202dc21104f62f3c02d82488413149c3fd4205846a090c1b041f18bbe118c23485f717a2034a0f7c0790076004a0f6cbbd068605d20ecc377190902a61c386d30a722fb429b80a8818314345f6851f018100e61be80388027004c4e14173802605ca0eac0130d750736009856881bf004c06f41cb80260aaa0dbc013098106d6009873a8367004c0ec418580260d5a092c0130609041e009818481e3004c21c405180260142069c01301a503b6009810681a3004c61340c180260492054c01309a5009e0098026807f00fc18687d68127000c0fe81f11365022e0fe81e513cd020e009808b012501ce00980910d99016e00984ed05c900fe0ca81a10f91004e009876e8057084414b827e80370eac3424013835a1d743b780c100261dbc24a802a8027006c00980d1180a02e4078803e805703b400d80130ede0f44078805b0bfa02a437486ef0db61a1c255844100561c840398431177e020a078c01300360a6c26584bd012a193c5dd88ed0a7a097415f824c81db006c009876f08f6120c167872081bb129401240a588c60f9a04cc60d01b9018e30688d4808b149c1444037873e0a545ec4031812a0922015c76f0886018a012c6090d65004e009872103421dba010c60d02c1004e26584bd0026123c04c8013091e1fec01580310027004c327801b81e21dba009c045005600dc22584cb097a14fc01580250036004c01080f9053203dc0e586d111da236419b8126806f0dec5ae876f006e1cc40158441004a006c0528495095605043508b3f0db6065431140a586f600ac012801b0026008405288ed024e0cdc3c280ed078105de16581e904062e2a0a9c2f706c104a6360812903f207f40f28b7e825304a40f3869c829b0e8c2fa402b8ede00ac078c1ab0e0500ae015876f0c9e068439040a983421c942b9870a81070684391402b897a004c015808303960122041c4cb097a15040158013004205340a98c77015203c457887630e8a020c39040f182a6053426584bd0a82004c0108c77015200ac3a2822501e1054e306814d829a132c25e8541005601140a98bad0b7608045d14153899612f42a081530edd05362db84cb097a1504015876f029a054e0228bb1006f030401b414d899612f42a085b10bb900ae015876e81db0e8406440a58026008407680a4828712142268119073504a65bc81eb17250446077800081ff2d245b881f1167900be05c802e808b01143ba40d181a21a42078c7650e4219e408b8ae881d32c942dd8c8480870a5402140e38c1a2d5a06ac37b078103463b780c1804a006c06884a5075e035430580c081c302e45e940d5835a1d72068c0d1035a1cba068c60b01a20e8c012801b027a03542e484cb004a133c010870702b60dec5f78b25078a0a6c19b80db8436159a06ac3a30b260cd418a83450c16132c262859317f60cd419f8c1f062d03460ca81ab0ded033e1fd80aa819b16dc2d28164818308fc0c140a78af6183412b4087812e2eec043405597a6015405540998a821fea043c54118ed02161c4817680df0ddc0374077891a3242039c3d507a214ec04c8be280e30dbc5e682ec80df0aa419882e080d31254221868e80c71d7c0d0871480b700fc03181b100b61c6a031c03f034206740cf86ff03621d6202ec3a10c6d016e0d6871280af0ea42f240558172) (ReplayFast.packedGroup 6 0x2bc3418572844b2c642dd8aae84430e8409685bb01a908160d087ec83f706ac3de41ef8bfe22ea0dfc3a30c1618da02dcbcf0492016c15781be83d717fc45c413b8c1604ea0edcc5b03b6019459f41e9992a041c5ef41e786f62d7a0f2c10f00ca05020ddc0d303010276047809d0031011e1d78046837331dc2d681e4836f31d41438290816f02dc05a8018836b0eac0138180832f02dc650418581d62d720bfc12d07420dec0ad8c7711aa08cc14f8361021a009a004c4a5001105ee06980a0827b0e840088b5882770174073412998962f7c64a810717a504962b585d6824301cc60c807e8237149c2fe8c7680130e8c1be848b0011045e1c28174804b0a9c63240059776325c0028c768013002401240478012011a083c00903dd02a600480a881ff00241214073801201ca041c0090105004e004801281e3002408b40ed801206da069c0090369025e004811a811700240c240558012049201bc009020d009e00480f080470024069401f801203b200cc027001300242dd801f037606e409485b7001100462318182801300440048121051e00da004c0550011004612c80098046007c00c801106f2092c293800904da0812011c01f0032004410e8037024100663ad8019051e088401b4019812e007c00c82210115006600c80ff189604f200cc023003208fc09d80ff803e16f407f4121803e03fc2de808a812f025c0bd40f58dc603260648b8903d22b62064c20303d62afa04bc1ad0e66064c0bd404d8702025a00fc0f5003e01340cb401f81ea079c06482990e9613342638557003e093412d854b029a1de207ac1e701920a6c25f84cd02fe14fc3a182990e96131c2ab801f037203e407780f5049e0944090826108762edc1128b768243079c07a80f901920a6c25f84cd02fe14fc1de83b9032e07ec23b8009085a0482130cb13044a2c320cbc1e701920a643a584cd098e155c0dd83bf077a0ee41368bd10ef2152c0cb425183ce03d407780c9003e0944573890b12120ef41dc8bd084a3133426381e701920a642ab874b05361d0c25f817f0a7e03e407780f5049e007c058843b0e6e2bd4498892f07420ef45e8424f837606e4024824f044a2b94579826115d9093e5d78b8704c22c3a0bfc2b70193133426384bf09a21034064875b03ce066c13b873702fe093a064c75b04ee1db43fc875b03ce05fc14e80c90545093e0f381bd81c20a720bfc29302fd03260dd81bd01720a0200fc01f00aa081200fc0550bfa079c26684c7003206e400f822105320a6c2ab86b301561d0c23780c904da0ddc1dd824f01f20ab4000424f897e133429f81bb0372094209dc4cd098e12fc268813b08190816102824e8443133426384bf09a20884206417f837a06e404a817e82f71cb40ca8756809b06ec0dc804d0b7205ea128c25111b109be2f78b8516aa07a4569425b837206ec0bbc5a502ed09463a1876d04e21cdc0cd818f0eb6193c38f424d837606e45c88b7703d22b8211dc37318ea14ac5ad417782ee0b2c59e81f716e1088613f875a840b1dcc2ff877883f7119c2348bd083cf1c040d5876c832f065c51881e713dd05fe1c2825081871f2c42740bf80be02fc061817f0e7d07961c4861483a3003c005814082370ccc08d41bf8006081202ec37700b906ce19188d6802f003c00b417d894605f20d1c0450fc1065e00189cc80eb0dc403a417386760742091c5c503f5046e1d281b2822f0e040b940c186ea046a043c3990d85009630480c10049011e624823b17a500de1418743010e06fc3a18283032e068c0238117006e1d2a08bc1e50246045c41141a38506065c1bc81e504420a0c0cb81a30dfa1be40d386f28443065c11085a683cb09dc3a341bf8e8606f40dc828304de06fc018824c810f0e1c13e8086837f09bc12d875a8247048c13b872c810f06f40df808703c909be1bc82830496149c004826d056e011c0cb87730e3e1ad436c86e5051615cc382426d837a06fc2e483a306c1096e146870083cb171c41f4037837600dc12d85c90ff1024e1d6836080630e140184047899a12fc0de81b9008d021e1a182b70126021c12640ff837603fc0f28b7d03d62e7a0f2c1e503fa2e2a049c34304da133425f809304de123c5dd80970a8216bc2f1426f856e0932049c2b704da171c0dd81b9025216ac13785a706a20d0c049426f891e2eec13742b78c1a0df42e381bd037e0adc1eb8360856f09b45a584cd098e0e8c2aa839d0e961de43a981d300aa06ec2a58b9080ab015412cc24f0eb609640ca8736855b070c3a84055899a131c25f84d1081a0ec42fe813b04da0154151c19b0e6d015626684c700a9021e13684cd097e021a136c7010546032c13642ab863e0a9c16342a385461d6a0d1c1a3019606bc64e42a384b2093c0cc873684b70e7c14a825a827704ec3ad425982ba171c12c4293899a12fc5dd8bb90a7909fe302877284fb1c641254277833e1c7a137c4cd097e0e242f180970a8109b60d481ad0df909761538626822f057408b4221837606f41d5826e828b16a40b2413b8c061de208bc5c9075e2f42042c48f0109024e0de81bf06c20e9c08b8752811706ec0dc8b4911d22e62008c01107421cdc26684c7097e13440ca840c802300441a583c7012600442dc808a812700441a583c0811706ec0dc808b141626dc0f589d28117)) (q (ReplayFast.packedGroup 6 0xac2fe847f00b60afc1198c7704ae15ac274826d032a0f8464a880f1776044c3fb85410a3e0c645fd8801101a201c1b588cd06460a9c30e426d805617f41d1826517aa030a132c3a30f2a0372119c05b057e047c1d1802b032a17f41bd83c5066a04fc19b881b103e09844028045093e04cc2a187fd059214ac0e18b2883df0dec59240f18466227a02dc2d300560afc02d802b03de03c423f85fd04ae15ac1c48195014e201440c88cd0d12194c5ab818b1011090e1bb8b5683df07bc015423f8fea17fc3f941ef832a09720f5c1eb03de22f2113c3a30b262d5c19a822683ab0a14349404187021e0400b81d500e602dc0ba8463008108a60998583179107c610782a706d6070c0f8828504521952112cbe91791079e15d868c83af0a9c15a4021854600820a9c56d119900ae0d6802a82430e1404a8224819f12941d784e317a5024e056826480d304cc11f402b835600ac04981a10242054c03481290fcd01a601580930242054c034849317a602b423f829109561a7c34081d70a92033a034c83100d2227a0a9c1530056124c625812b17a602b4252847f088612ac34f860b07ee02ac2bf854908b9054e01580bf034204ec17287ee8243024c08f802b037e00ac15f81210c120374147412181e206543fe844309260654347881e81e3065440d40dd86f60e8c0ad85c90c1231dc64a8bdf16960b9c0028c57016605341b08301138102fe25283af0c8a312c5e9815d0b920df406e82e704ea054a049c093017e1ebc015827d0c420dfc0ca809502de011c40940bf81260654015827d017e07ec3ce878d02521ec40a187aa817f00ac23f8bbb017e090c5e980ad0522164c1ad8549051902fe400880f101a050c40a4093805603c41bc83a30b92079c0ad812104c212945e98c4b0c8a05040878093017d079e0d087890536079a078c02b04da03c409d826084db00ac0ca81a101e212643be40f181e200aa112cc4b17a6074400f816e83e30e44112416186fe1724303857b02c214e429b81f0828b16ec0a24243812a0e1462581d10559079e1bc8b6082430e8c14d81e6823b034c62540f186f20a6c305833e805706b401540e9891e171c1c080e8805f02e40178197046e118c2358137024203c208bc095070a188408b816f032e119c08e80d181a20c6a074c57b07060c6c1998521178a116a015c02b01d208f60d587ae81d300ac0748208844b0c9c136420983561f1a074c02b01d206ac104819502fe1e42104c1ab0412125c23f823d09561a8436d82ae841306ac24b847f047a12ac112869f0dca15cc3cd40e386fa038a074c02b0499014e0d587888057090c01588a505a6014c16688bb092611fc425844300d212ac46186a1091e2f7c33e808104120a22029c2b106f6212c03480e3118500ae121849701d200ac022889d048a160c09986eb0c322f2444d402b81d2090c08f8291032e125c0298857017208dc0158137106a01cc3478bdf114503a612182eb01d10b361d08095059e23b4231864517ee060a074c49708fe0114166837b01d20bca175c19504860ac417582f106f60bbc5ab860d05ea01a443242f5892e014a177c49705dd0bae1bd82eb092e014c3ff42f3892e014c42e42f1853202e40b842b186f60ac2121c24303421fd2121c205057e09f40d08243092611fc0d182cd98a60912121c49302ba014c3ed8299005e08dc2368243059a10fc3f942ef80a62092175c29916b905c61d38bbd0302118c0b8405388fe110c02942e981721b7411b42e580d21f520b8c197026e01cc35280fb006a05c2170cbc1186a325216ec60d0f750b6e0d081ab0f0d0b660d5825085af06ac3c8428f891e2f7c5e0828f19290b563d786030f8d030e3c580c280b7065416a402b874a056c1c28211012a0a5c02d802a85ab204c301882085a7065441042d1834206543e642cd80d21f62165c391059509660d582588597074c20842c7832a205a160c1ab0f350afe0ca82bd83421f4215dc67f051100c61a7837b012a00c423988ec856f0de4158c29b16b90abe3e28c750f2d0ab661a816e85470d3436341d78886075a138c2d904e1008e303802283170e540c5429584f617820dfc377037d07c630381f0831704cc0c5403782b600da149c60511590a46221889684330d9c10c41b786d206da147c7bb0f96049a146c49503ae186c35184aa83db170c2b68323054e046422f411f832a204a042c381023e05ba03fc195101501065de834f00fe07b201ec1cf008200f404240c381862f7a0ebc49516d103fe14a804303ae03fa140c5ff1159057e0af862e84ff1ebc30287c484f709ec3018605118509f60d087e684f722942ff88a281271724108809284ef16642d182e084e3000c166407f88ca01fa125c08d0495063e0c7878884db074c1794261985e096a12ec8210bfe207a12dc1950f2109660ca878e84a31f1c2ff87c4849f0c8c12e424d835604360d08788803b007408686e682ff2f042478b590b8e1834053817f109e042c59f41e583ca09ea011c5390045092e04d80188493092444e40a98c0e14e4055824b02c9022e303853901521b4c04585910cc5092e2c6808a8493180c45d40c5818a1baa04ec09d17cd08e612482b0845f08bc11c83608493130c264855706b5090e1cf837904223184557423f8722091a119c605113907ee0fd88b6815f) (q (ReplayFast.packedGroup 6 0x3043f8400f801a0004422881d031a0ed2006c021052a087414e80e1030d0006007800105362112000c8770302003c00680010506008406d82971082211c41d884910660dbc06640db801a0004141818111420d94074866b0db6036c01088be81b70bb4459400f801a0004141800f10ee0a640108283038622fc455823b041e217a007c021043a21042a1860f03022ea419c800f16ea070c43c887310da21ec41380cd890e1f4a007cafb15ee05b45918bb515be051c0fb8b2f060e2e3a006c00100420a5414d82990a8621040638341001a23445b9400d95ee05b45758bb315ba07dc5c6400b801605440aa8aa280172b340a78b1e8003036c000800718960084005829b01c2150c4208bd3001a2bdc0f088d8801b003c00684eb096e0722005c001019a0004005829701b6312c07c8139037a078c354835a837b0004625800701b6002c07c813901920ebc0ae85c90d32097c117821f06b62fac20740f9852e001c62583af02ba172423c8699045e043c10f823881b7051400040c981e62f4a014cc4b075e05742e483bf07762f4c0b280ab04ea0a82005c1bd0001001e0778bd28003062c14d800702da03bc07c88d10001001e0c5829b00162bdc00380210a86210414c88d90a160774275860b044d002e0c5860b0015003e0e6800f03ea082c55f400f971207cc56c400d801a003c0ff820115b1003e5668203174d002e003802103160a6c42085430532234400681c9038e2bec25b84b90016155c0ef86b3039a118c5ac832d039500365a88b6f04162aca003c5bd0042062c14d8299077e23441dd88410a86001c0b680ef01f20002003c00707461724007802901ea07240e384b7097200342ab821b06020532014c5c918e200a40a685231841003e00385c90b3e032437181c9038e12ec25c800d001e036a0e6cba7159a07dc5c0418b9142061e0c9881c83030cb4197886c8167059c58b8576804300840598bbb0c1a06c40e687f0816722840598bbb0041059e24d82288233094c0b3411182da0442080c49b0316160c0998224817f0e9c0cb8181030e0402020c39904cd008605f80410042228205fc04111421834459884510ee0dac05f88c10232234446d80e311120a9c16186470c762d2c42f854b059502fe02088a101ba1fc405f81cd831220720a5cc4302da03ea010c33706fa1e2c2bd8020829305240aa814b154d052656781491659072e40181890fb906ee43181d3111906e61d381ba830f04dc041411b89160b72020c0411156325c05940e9876e304c1c7886280830104059c19f0fe101064228367091e064c40e8c9517be2f0408980810082222419280b30bfa095c3dd856b10ee30d415582370236217a059c0411112064c40e8129118222dc2c18133093609143758619179222ca020c193103a2f7c5e08c950712104c2e380e9074e0104093815f016606e201ec389091e199c01e411d8556046e10782870c9a192431c866b0456046c10c40f1818e2eda011c3ad0c0e008a045cc5717f5008e04584630bf217dc2a7802281bb1824132407f8526225a03ec5fd0b29018e0158063023a03c2031c07d00c600e4015811d01ba01fc0b0c3810b920ebc2528121189619145e9801503a207340e580ed04ea02ac13b835a81bb047401580dc823b01f405bc1bf007101f603e802b016e03c60d681ab0f5102de05b8039027601f40158258816f00ac16d807d807200ac05b807d0252181c0f880dd835a06843f1407d816e00e4015807d01ba01fa05bc0390056028c06181ad027602da061c02b01e101f601582d080c700e42e4802b00c6028c0d681ab17a605841c082a9063601cc03e87a9023a0cc406141618072028c0318129035a00ac24c80b7912a22644358143112501ce625819717a604dc0398085016d030e3d6808480ff06b403f4063807200ac0d681a105a212643f14039805622bc0158039035a225a020c2e1046d00e6020802b01460e840788c9517be2f0403180a70072030c61a80eb03010496306805c808300ac0d6889700560a0424b80411152221412281330b061bac30c8bc9114d010601580a301e206ac14088a9115a1ed424082b1032e0bc4453883d10b2050c2b988750dd20cc415480410db60492078c1a10fd102a60158816814700ac163405b8bfa017200cc271042e0062015c1ad005617f402d80a3015203c41168c7704ae0924293856b192a2f7c089808108fe226c0a9c44d03ce1152078c02b00b6028c05482910bfa0a540b2857f015615240788595094a0ebc2e4816308fe228c0d1813303562f4c625864504fe02b405a81d1024209d422e81cb11361a240a9886e815309f4051c05b02ba00ac2fe83a103d6171c1be80a9025a197c46a8c7704ae32545ef8bc109d220442a081810a420d8417f80a2815300ac0f581d700b602fc2fe81f10156059428684a506fa171c1d0815d0b2a058401180a918ae08542a385dd0aca061a0f8c1b1017d075e0f5837d00b60e8401585fd034206ac1e287ed063a0cdc19a8789164a1fd43ef81a303ae1f6a0f5c05b005608cc0d584a7027617f432f81eb04a2017419a81b103de011409981f1118621f44328583054e074c2a582fa83e317fc433887f03e2212a119c05b005606840d585fd047e1fcc3c48c4b01c206c402e859502561f6c3ec87df034607c629581f080b7) (ReplayFast.packedGroup 6 0x2600280370012126415f40098012010400280868013002400282be801300142fe816501562f4c625857f0a9202b40958075001206840d140098722124c2548008808b0a140e1820f0b860e4415383210c6617441624037800a025a004c2470cb2196c30d869508b1001e4648629000d001602880050c9e037401c400580a203040288c9700a2002402085fd1776001464a81130bfa31dc5ef80810a4e095c2b5822d011600dc022819b0ffe1ff4402831f00a500de39c8813112e01fc047803680ff054c42a405386ca2f7c64a808102260472028c0510c9e0a5400480410bfa01fc0ca805280ff312c2ca807780ee074461a40518072014400480410bfa039c0514051805601fa011c46302e900260628009192e17f463b825709d20e241d685c902b60c6411a80230aea0144284866317f6270464a40098bfa00240f780c90336014a064c5fd001207bc08f40c58bfa07bc13d80c1992e00e2004c0e1007203842fe81ef192e0a52001c0030342002406187f2801303040d08063001206b43f340c18006068406080c382861faa060c003034206b43fa87f30fce06cc07181a2816f325c03140198b060062012c4850049010615980408057104c015405586de07b201bc2890c56001a00bc017016e018c2b182b300820f8401b80550922129405e8ca103f606b40d587b30f461c243d540b780c6005c0268097835a09f200bc2b3008201bc00b4019818a091200bc1bf0566010405b824d092a07ec00b81ab0f8e1ee43848044802f0cdc0ae839f06ee0aa42c58097002e006205bc2b300820ddc1308337190901be19b81d880330ddc1d5815d05521cf403782df0f020062058c36106aa0792020c003032a0af402081bf0072065432782d6808306b40ca83e1008200ac4054093897612dc2cb408f826a0112029c8130c0a207a020c04d0765000e0d6800300a6213404780b70081023e026807583421f6a029c003058101060158852800701d402980030276030a001c0530006193c020808680eb014c020800300ea021e0d087de80a701040d6886e8007000c02081ad00a604ec43740038082000c0298bb9007101c60d287de809f21fc2ff887c800701040298041007206b4437837b17ce12341398003011e2d640418071066a076c14f812d0b72013c34b408382f600762f88b3e8007000c1bd83a102ba12341398b59039e12e400e812680e306b4020886f053e014c02dc3a101a9014e0d081ab0f05013e142828b0f25010602981ad009e06fc020827c809f013c0df8052809f014c25283af02ba2f4c6258645019e20dc0a0804f0702158a029c1ad0342014c038805b010e1fd401c8071010e12541cc83a106ee049419b83c10a9615cc37486ed0dde1b6c31f86870fe60a6c3ec84810506083c1b98c3d04c61764056852703a61ac459f84ab0346118c2358139026e1104041842c810f01c403ac64f007101c601c804d0fcd014e0d081ad00a617f402e81ad0342014c01c8075091601c203ac1ad034209ec029c23d00c60824029805503f601d42b981ab0dd618640d181670f7101d61d083310cae3282038c5fd0f7609ea020c07302c100a6620803b006a03ea007c5fd0b2a0a52006c2a7072223240b44007872e1282000c877001a000414c8086800321dc020800d0532000414d8021001e001c064802917a6182c05580d701820464137400f8042003445f80010c9e1fc4244815705320a6c020881d00e203cc07780eb10be0e5c141860b015a217c46888450746003c29381190a9a1acc2fb80d702ed01c640e80010892003414c885f072e02c4010800d117e000432787f10912170c14c885f0536211410788d100820a0c0388081188601d458683bf15f901c6006829b11a201c2020c877001a0a6402080878002193c14d828300420d040638845117e234442f87f106d6083c2e181570be6222419a88db16a6045457d8b20808321dc0008041001a0a6c14c85fd074200a41e283630c9e02ac2a482830042211445f885f0fe2083c2e181570be616544444041801a0a64000864f05360a0c0108093015a033443b82410682211445f881d10be23041b5820f0b860e5c04380410be626f42bf864111120a94316839d066a157c0be40cd90ee024c07580f300020034327829905360a0c01083a3015a09042fe8845117e234440e885f0fe20dac10785c309120e5c00785270a9a1acc2fb85490be6164c4444093801a0a64000864f05360a0c010809310ee09042fe8341018e211445f88d1103a217c460836b041e170c05880870be62c1c2bf888916162bdc19a85be812721dc00084490125030662b84b717b9024e000800d0c9e09042fe829905360a0c0108845117e234440e885f0fe20dac1cb80b10912003c29385d102322c240498c3d0c7a18d4038808103a9024e02482990536152421a814d1602166c0888587160a2a840fb8af8801f083c2e1836b001e18cc31e82a7187a09a4444400d801a2282038c11101f9003e1b785c30db60712006c877004222fc194800d001e0a5c1418070801f062c0068283053a0cac07088c1071e003a038c85f071a003e03888b2801b21dc01082950bfa00041418329001a003c62580ab02ca165409585490afe0304423888b052e18c443085330cb218fc0498bd28183211444482a70c62195445986491772)))) (q (q (ReplayFast.packedGroup 6 0x9c05b401180a617f400c80110016007c0fd854b0212025c059804080330e8400b801f0016004c00a83e7094a0022009c0170016007c0fd83a1167e060c62584630d7230cc00e80610026008c05781330031008e00b80110026008c09685fd001600cc05b8109012d008e1d08017003e060c23186b9003a312c01183bf018e000c0a440338066007c0fd813300260e840c184910022160c12286eb0c322f24020c109011d00ce00f81fb02660e840c184911896005c03880278b0609143758619179202a2011c05300250066066806d1549004e625800b003e0164061401180160e841bd801103a2026c01181828023007c0fd8bb9002e002c1d0837b00220f142fe81db009600542ed80270256030c06083270bda074c00c8075029e2f4c0098b1a804f0dec013810b0162020c0114027814a23b2008c01f1772005c019837b0742002c008808d003e005c013810703d2017c5ac80a5010e092c23d80c30182027c0568391041a015419b8098804f0dec1d0800b0022007c5dc80170d622f4c2318b590216009c118812d0bfa01040418059802e007c0fd80c100ea00ee2a5803a804f0dec1d0800b0022007c00b86b108c62d64085846d17a60c740fd815b06c20a940418003001220a4061401780160e841bd80590422004404d808d013e06d41258027002d0166005801f03f60e841bd81630442016402d83c50bfa01940338009034606cc2c1832700da010c568833d01261664152842280cf007c01c406580162f4c625805f017609ac0e8809f0281016e00f83bf019d00460ba801108c6191201dc0b30159002e1d0800b1896007c1bd805b177200ec03285fd001200dc02781090071019614f83c68077002c59f83a10306118c35c8079027a00ec1bd8027013e09ac5ae405b8016012e59f83a10306118c35c8079027a00ec00f837b07da00cc0138211013d00ce1d0818306f62cfc23183ed0d7220dc041803880170dec00586b108c611b435c8b590076034c03d831b1869002e09b8139013a07a401988ed049621c419a80c50a86002a019c33506f6041c019805b003e04e4634804b0072032406c405b82ea119c09c8137010a0342019c04b020e007c019806b02aa036401c4033803e04dc09c809d03d2012c2a180c50066036c01c403386f600cc56a404b8272007c09b809d0895007e1bd804b0112007c0ba84630d6203cc5ae404b809602d459f404b81220b343278021016a1ac45e9846316b2042c05080670282019402580f700b604b42dc8337029603142a180f4809700840818299018e000c0628543009502d604880eb044102461d0837b02de05d423186b1030602d40e88012803f0e841bd8197011205bc0ba84630d62060c05a801f01da00d4000810481130dec0488089030a06e2008c16f02ea2fdc00840418082030a058c3a10d62004c0c140a5819602341d080a516b1027e1d0837b02b6027c3588183021e004c1b0846716b1027e1d0837b08c611b40af8b588107027c0658053011a0e8404d837b02b6092c322846308da12945ac844b01b6037407183bf0106084405e80ff016206d2041c0cb018e000c0418b9b01ca2b5a071caaf018e000c5d240dd863a055455780c70006020c56b40db888a020206bc5fd019f014c01c400380060d02066c0030375000600180008043000c01040c98006236a062c0031081030e00187a48183000c3cc40b780062142057c003111902b600187b68153000c42d40a7800622da051c00310050266001879e812f000c416408f8006210a045c0030fb9021e00187c08103000c455407f8006222203ac0030f8501c6001886280c7114c17184508083000c020885080bb000c3f840538006084a027c0031089012600188be8087000c43b4041800622340578882807b000c40e403980061efa01bc00310bd00ae00188b28013000c46040059142000e0d681a10006002400280370fbd00163f680050185002600180090055005e03280428013002400281ab002e1e8400481fb035600140a187b880572274002801710de000c00281431135000e0d5802b0fe600ac01c878918f20afc00187ec80731f9c015c02b007200243e24039914600ae015803902fe00ac130403980561eba01bc005002d000e00280028057001405b4009800a193c03140058bfa00e4002803704f600ac37a8040800b17f401e8009000a046c02e80a8800b0664002803d0012029c0c74009807a17f4004804900ba0972024c00500120664128403d8092001401e804f02fe00e4043404f8072201201ec03d009200e40278805027601c2024c199007b00e400287a0807306ac01c8037000a0b5201cc037000a014c015803d007202640bf81950ff900f6159802b00a6087401e80050bfa070c2548bdf109e012464987ca80a700dc00282d8806f014c0cc81af006e002403a8129102501d602981a5035e00243f34053806e00142fe80530336069c3c8822d0f11014e00480050f5d00de0048005035609fa004c009027600ae0d5800502190026617825b000b0024015864f000a0812015c005005622a2004c1ad113a00162fe8009006e00140294051873e0a64028405385320e7c15f8051964a0f241a3833505d10106470886e801301040028087006e01441be85fd16ae002400281a10fea068c08087ea80a3001400481a1047d) (ReplayFast.packedGroup 5 0xc0914019809e020400c8009003a008606b802105290076002800f00fe0054143820f064606dc00b8643007100660408005001e01fc00a804f050e064c01e8323003206dc0cf80490252017200cc015056617f40298039004203142a18032802b003c03f8043005200e400b8019000a0c940cf819300ba00f40ad8381009a020400e85c901c212946258bd3075e048401b864503a2005402780df036e09d42fe80aa803b00640148039014e00ac010800f00fe002414a87348033003c03f8043005200e400c803d064e0cdc0df806f018e00dc0ed801c8047003c03f8133014d006e02e8011802e003c03f8095070a05bc008802a802700e40098052801f00a401c8021002e009c021801b000a064c01e80a70056003c0a1401b805200e400b802700860dbc00085c300460e741e482b70c16006c06a85fd009e002401b805d0732055c08a8489018e000c2b986e90c4a1b6c464816b0d6a156c11182b9172d00a60ce81a9185e01740058004804f00840138005033e064c02e803d00e601340178117052a00d2013c0170b86008c1ce801b04862bfc15b860b006e17f4141804f00120e641078373003200f4005800300ba15cc0ab86e90dda184431f85a102e500660c480190c9e0172011c027066a008c0108017052a0ccc021802b0286029a011c023066a0012011c023004f00e42dd80528047008c625807d002e00841d8830b060e059405380270086050c015401b80360cd414c8b6680370cd414c83a501aa017414c8029190a0d1c00d8189007900a614c83c905320e9406a802d190a0d141bc8313062a09e40a5803b005200fc22480be807f00fc02081c3065a2c5408a805c8083028c0c4808a80770a64642837d06f2150c062802d074a0d141898279029616dc01d8041168e081c5b74041840207e45ce403b972a2e9c0fe8b50806b03142a1860f000603c2019c001189600cc58e8047006a0744563807d02aa2e842dd8b94806700040a88145172900be05c802f000205c2013c0570c1d00960028023832600f200fc19f00b9006600c80a6803b074c0018b828033064401c819303120564040849d003217f4002837700ba008400b85c3090e00ac2268337037e321400480370e6a01fc57f82b105060314027837318ea083c36c86df0dc208ec230868b0c72070464c841700c500660c88039002e064c0028131032200e40c48179048604fc12181a30b9e020419b83c90536013c2a1852b064e2caa00bc0210091004e002860d0091004608980248017005c005801f03f6006400880c300760302008c0190742005c00f81fb0016004c00a83e7092204ac02985fd0022)) (q (ReplayFast.packedGroup 3 0x1600a8003001601741b68157001e01fc00285fd00a600e400b81b1009e01440228036800b003c03f8009000a0052001c015001e01fc0018009004200160d980a68007000c01b8029007203840124003800a000c0c9803d0032008400e800f00fe0054191801a8033000c00c80048037067c00d40198032007601480388033003c090801e8007003c00280150566013c0c9803d0032000c00e85fd00a600e40cf805d00ee312a00ec005001e01fc00a804f050e064c01e8003075e12941c58323043219a431d8653014e01a42bf835b0a920d2461e4003800a003c03f8015050e083c12a83650646002401082190cd2) (q (ReplayFast.packedGroup 2 0x1fc2fe824f0055000600e8005007a00040c4805c800300042fe800f00fe005419180108003001401e8003002a0acc02980390002062402e803117dd0016001800500a6002401c81b1009d0016002860b000500260028003001601740ab800f00fe0054191805302ca00e42bf8017004603842e1800d006d) (ReplayFast.packedGroup 1 0x30762000400b801280030004027800f00fe001401e812f072605640018015054e170c00480530072062402e81ef000e00da004c015001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19768 : (runProg 6 (evenMask 217) (s19768,get4 s19768 0) p19768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [12] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h39 h56 h76 h80 h100 h103 h108 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u100 Z2276 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2282 100) 108) 124)
  have u112 := (R u124 (R u108 (R u100 Z2285 100) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s19768 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5236,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z1004 20),Z6458,(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R u108 (R u100 Z1858 100) 108),Z3268⟩,⟨⟨Z247,(R (R Z5659 u56 56) u120 120),Z247,Z247⟩,⟨Z1200,Z6654,Z1200,Z1200⟩,(R u45 Z2332 45),Z3680⟩,⟨⟨(R Z403 u80 80),Z6020,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1390,Z7086,Z1390,Z1390⟩,(R u49 Z2589 49),(R (R Z4034 u56 56) u120 120)⟩,⟨⟨(R Z771 u80 80),Z6212,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1532 93),Z7583,(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z3011,Z4754⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5309 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,Z6500,Z1108,Z1108⟩,Z1943,Z3382⟩,⟨⟨Z294,(R (R (R Z5743 u56 56) u112 112) u120 120),Z294,Z294⟩,⟨(R (R Z1252 u84 84) u120 120),Z6734,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,(R u45 (R u39 Z2397 39) 45),Z3759⟩,⟨⟨(R Z506 u76 76),Z6066,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u20 Z1415 20),Z7244,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u113 Z2714 113),(R (R Z4176 u56 56) u120 120)⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z6272,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u93 Z1582 93),Z7681,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u124 (R u108 Z3084 108) 124),(R (R Z4834 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5480,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1137,Z6538,Z1137,Z1137⟩,Z2030,Z3542⟩,⟨⟨(R Z348 u103 103),(R (R (R Z5865 u56 56) u112 112) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1327,Z6817,Z1327,Z1327⟩,(R u113 Z2511 113),Z3823⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z6122,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u29 Z1483 29),Z7503,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R Z2783 u120 120),(R (R Z4353 u56 56) u120 120)⟩,⟨⟨Z883,Z6367,Z883,Z883⟩,(R Z1653 u80 80),Z3105,(R Z4896 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5579 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,Z6584,Z1167,Z1167⟩,(R u45 Z2312 45),Z3593⟩,⟨⟨(R u16 Z368 16),Z5982,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1356,Z6880,Z1356,Z1356⟩,(R u49 Z2530 49),Z3877⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6160,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),Z7535,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2895 49),(R (R Z4606 u56 56) u120 120)⟩,⟨⟨(R Z986 u84 84),Z6418,(R Z986 u84 84),(R Z986 u84 84)⟩,(R u100 Z1751 100),Z3208,(R (R Z5134 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5254 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1008 20),Z6470,(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R u108 (R u100 Z1862 100) 108),Z3294⟩,⟨⟨Z275,(R (R (R Z5698 u56 56) u112 112) u120 120),Z275,Z275⟩,⟨Z1204,Z6664,Z1204,Z1204⟩,(R u45 Z2339 45),Z3707⟩,⟨⟨(R u1 Z421 1),Z6030,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1395,Z7092,Z1395,Z1395⟩,(R u113 Z2604 113),Z4132⟩,⟨⟨(R u16 (R u12 Z778 12) 16),Z6224,(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u93 Z1536 93),Z7618,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R Z3023 u60 60),(R (R Z4764 u56 56) u120 120)⟩⟩,⟨⟨⟨Z35,(R Z5436 u106 106),Z35,Z35⟩,⟨Z1117,Z6512,Z1117,Z1117⟩,Z1972,Z3462⟩,⟨⟨Z298,(R (R (R Z5803 u56 56) u107 107) u120 120),Z298,Z298⟩,⟨(R u93 Z1281 93),Z6793,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u16 Z2455 16),Z3765⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z6078,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u20 Z1424 20),Z7315,(R u20 Z1424 20),(R u20 Z1424 20)⟩,Z2742,Z4202⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z6280,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u93 Z1592 93),Z7726,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u124 (R u108 Z3088 108) 124),Z4850⟩⟩,⟨⟨⟨Z88,(R Z5502 u112 112),Z88,Z88⟩,⟨Z1142,Z6550,Z1142,Z1142⟩,(R u100 Z2069 100),Z3564⟩,⟨⟨(R Z352 u103 103),Z5954,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1333,Z6831,Z1333,Z1333⟩,(R u113 Z2515 113),Z3850⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z6130,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u93 Z1487 93),Z7511,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2787,(R (R Z4405 u56 56) u120 120)⟩,⟨⟨(R Z931 u84 84),Z6382,(R Z931 u84 84),(R Z931 u84 84)⟩,(R Z1657 u80 80),(R u109 (R u93 Z3147 93) 109),Z5058⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5594 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1173,Z6596,Z1173,Z1173⟩,(R u109 Z2317 109),Z3614⟩,⟨⟨Z380,Z5990,Z380,Z380⟩,⟨Z1360,Z6909,Z1360,Z1360⟩,(R u113 Z2553 113),Z3882⟩,⟨⟨(R u16 Z686 16),Z6178,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u29 Z1504 29),Z7542,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2942,(R (R (R Z4680 u56 56) u107 107) u120 120)⟩,⟨⟨(R u20 Z992 20),Z6430,(R u20 Z992 20),(R u20 Z992 20)⟩,(R (R Z1817 u103 103) u107 107),Z3228,(R (R Z5161 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5263 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),Z6480,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u45 (R u39 Z1873 39) 45),Z3317⟩,⟨⟨Z284,(R (R Z5704 u56 56) u120 120),Z284,Z284⟩,⟨(R u20 Z1213 20),Z6676,(R u20 Z1213 20),(R u20 Z1213 20)⟩,Z2382,Z3715⟩,⟨⟨Z455,Z6050,Z455,Z455⟩,⟨Z1407,Z7163,Z1407,Z1407⟩,(R u113 Z2614 113),Z4146⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z6242,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u29 Z1564 29),Z7629,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u124 Z3030 124),(R (R Z4780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5458 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1124,Z6520,Z1124,Z1124⟩,Z1976,Z3498⟩,⟨⟨(R u39 Z320 39),Z5816,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1304,Z6800,Z1304,Z1304⟩,(R u49 Z2496 49),Z3795⟩,⟨⟨(R u12 Z519 12),Z6088,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1440,Z7489,Z1440,Z1440⟩,(R Z2757 u56 56),Z4220⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6350,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z7811,Z1606,Z1606⟩,(R u124 (R u108 Z3092 108) 124),Z4857⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5527 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1146,Z6560,Z1146,Z1146⟩,(R Z2157 u44 44),Z3570⟩,⟨⟨Z356,Z5962,Z356,Z356⟩,⟨Z1344,Z6837,Z1344,Z1344⟩,(R u113 Z2519 113),Z3856⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z6138,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u93 Z1491 93),Z7517,(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2831,(R (R Z4454 u56 56) u120 120)⟩,⟨⟨Z936,Z6402,Z936,Z936⟩,(R u113 (R u65 Z1695 65) 113),Z3169,(R (R Z5069 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z5606,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1184,Z6610,Z1184,Z1184⟩,(R u109 Z2323 109),Z3635⟩,⟨⟨Z386,Z5998,Z386,Z386⟩,⟨Z1380,Z7011,Z1380,Z1380⟩,(R u113 Z2558 113),(R (R Z3958 u56 56) u120 120)⟩,⟨⟨(R Z719 u80 80),Z6190,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1508 29),Z7556,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R Z2968 u60 60),(R (R Z4713 u56 56) u120 120)⟩,⟨⟨(R u20 Z996 20),Z6438,(R u20 Z996 20),(R u20 Z996 20)⟩,(R u108 (R u100 Z1849 100) 108),Z3235,(R (R (R Z5183 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5294 u56 56) u106 106) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),Z6492,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1936,Z3333⟩,⟨⟨Z289,Z5723,Z289,Z289⟩,⟨Z1235,Z6700,Z1235,Z1235⟩,(R u45 (R u39 Z2393 39) 45),Z3733⟩,⟨⟨(R u12 Z475 12),Z6058,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1411,Z7207,Z1411,Z1411⟩,(R (R (R Z2649 u36 36) u56 56) u60 60),(R Z4170 u112 112)⟩,⟨⟨(R u16 Z786 16),Z6256,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u29 Z1568 29),Z7642,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u124 Z3079 124),(R Z4821 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5475 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1132,Z6528,Z1132,Z1132⟩,(R u39 Z1986 39),Z3531⟩,⟨⟨Z334,(R (R (R Z5858 u56 56) u107 107) u120 120),Z334,Z334⟩,⟨Z1311,Z6806,Z1311,Z1311⟩,(R u113 Z2507 113),Z3813⟩,⟨⟨Z555,Z6106,Z555,Z555⟩,⟨(R (R Z1460 u76 76) u84 84),Z7495,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,Z2778,Z4248⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6358,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1641,(R u124 Z3096 124),(R (R (R Z4885 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5555 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1155,Z6572,Z1155,Z1155⟩,(R Z2212 u44 44),Z3577⟩,⟨⟨(R u16 Z364 16),Z5974,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1350,Z6869,Z1350,Z1350⟩,(R u49 Z2524 49),Z3873⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6150,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),Z7523,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R Z2837 u103 103) u120 120),(R Z4536 u112 112)⟩,⟨⟨Z980,Z6410,Z980,Z980⟩,Z1712,Z3182,(R (R Z5098 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5645 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,Z6618,Z1193,Z1193⟩,(R u109 Z2328 109),Z3647⟩,⟨⟨Z398,Z6010,Z398,Z398⟩,⟨Z1385,Z7082,Z1385,Z1385⟩,(R u49 Z2578 49),Z4006⟩,⟨⟨Z724,Z6200,Z724,Z724⟩,⟨(R u93 Z1528 93),Z7567,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u124 Z2983 124),(R (R Z4718 u56 56) u120 120)⟩,⟨⟨(R u20 Z1000 20),Z6450,(R u20 Z1000 20),(R u20 Z1000 20)⟩,(R u108 (R u100 Z1853 100) 108),Z3261,Z5213⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5242 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1005 20),Z6460,(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R u108 (R u100 Z1859 100) 108),Z3274⟩,⟨⟨Z267,(R Z5675 u112 112),Z267,Z267⟩,⟨Z1201,Z6656,Z1201,Z1201⟩,(R u45 Z2333 45),Z3684⟩,⟨⟨(R Z404 u80 80),Z6022,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1391,Z7087,Z1391,Z1391⟩,(R u49 Z2591 49),(R (R Z4036 u56 56) u120 120)⟩,⟨⟨(R Z773 u80 80),Z6214,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1533 93),Z7584,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z3018,Z4755⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5422,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1111,Z6502,Z1111,Z1111⟩,Z1948,Z3451⟩,⟨⟨Z295,(R (R Z5748 u56 56) u120 120),Z295,Z295⟩,⟨(R (R Z1253 u84 84) u120 120),Z6759,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,(R u45 Z2398 45),Z3761⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z6068,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u12 Z1416 12),Z7286,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u113 Z2720 113),Z4184⟩,⟨⟨(R u16 Z791 16),Z6274,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1583 93),Z7707,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u124 Z3085 124),Z4838⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5489 u106 106) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1139,Z6540,Z1139,Z1139⟩,(R u39 Z2032 39),Z3543⟩,⟨⟨(R Z349 u103 103),(R (R Z5871 u56 56) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1328,Z6818,Z1328,Z1328⟩,(R u113 Z2512 113),Z3830⟩,⟨⟨(R (R Z563 u76 76) u107 107),Z6124,(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,⟨(R u93 Z1484 93),Z7504,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2784 u120 120),(R (R Z4354 u56 56) u120 120)⟩,⟨⟨(R u20 Z894 20),Z6368,(R u20 Z894 20),(R u20 Z894 20)⟩,Z1654,(R u45 (R u29 Z3115 29) 45),(R Z4897 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5580 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1170,Z6586,Z1170,Z1170⟩,(R u109 Z2313 109),Z3594⟩,⟨⟨Z369,Z5984,Z369,Z369⟩,⟨Z1357,Z6887,Z1357,Z1357⟩,(R u113 Z2549 113),Z3878⟩,⟨⟨Z671,Z6168,Z671,Z671⟩,⟨Z1500,Z7537,Z1500,Z1500⟩,(R u113 Z2921 113),(R (R Z4608 u56 56) u120 120)⟩,⟨⟨Z988,Z6420,Z988,Z988⟩,(R Z1763 u106 106),Z3209,Z5139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5259,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1009 20),Z6472,(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R u100 Z1863 100),(R u124 Z3297 124)⟩,⟨⟨Z277,(R Z5700 u112 112),Z277,Z277⟩,⟨(R u20 Z1207 20),Z6668,(R u20 Z1207 20),(R u20 Z1207 20)⟩,(R u109 Z2363 109),Z3710⟩,⟨⟨(R u65 Z434 65),Z6032,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,Z7093,Z1396,Z1396⟩,(R u113 Z2605 113),Z4136⟩,⟨⟨(R u16 Z779 16),Z6228,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u29 Z1554 29),Z7622,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z3024 u60 60),Z4770⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5441,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1119,Z6514,Z1119,Z1119⟩,Z1973,Z3464⟩,⟨⟨Z299,(R (R (R Z5807 u56 56) u112 112) u120 120),Z299,Z299⟩,⟨(R u93 Z1286 93),Z6794,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2456 u44 44),Z3767⟩,⟨⟨Z512,Z6080,Z512,Z512⟩,⟨(R u12 Z1425 12),Z7348,(R u12 Z1425 12),(R u12 Z1425 12)⟩,Z2754,Z4206⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z6284,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u93 Z1593 93),Z7787,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u124 Z3089 124),(R Z4852 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5505 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1143,Z6552,Z1143,Z1143⟩,(R (R (R Z2080 u103 103) u112 112) u120 120),Z3566⟩,⟨⟨Z353,Z5956,Z353,Z353⟩,⟨Z1335,Z6833,Z1335,Z1335⟩,(R u113 Z2516 113),Z3852⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z6132,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u93 Z1488 93),Z7513,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u39 Z2807 39),(R (R Z4406 u56 56) u120 120)⟩,⟨⟨(R Z932 u84 84),Z6386,(R Z932 u84 84),(R Z932 u84 84)⟩,(R Z1658 u80 80),(R u109 (R u93 Z3150 93) 109),Z5062⟩⟩,⟨⟨⟨Z141,Z5599,Z141,Z141⟩,⟨Z1177,Z6600,Z1177,Z1177⟩,(R u109 Z2319 109),Z3615⟩,⟨⟨Z382,Z5992,Z382,Z382⟩,⟨Z1368,Z6950,Z1368,Z1368⟩,(R u113 Z2554 113),Z3883⟩,⟨⟨Z696,Z6182,Z696,Z696⟩,⟨(R u29 Z1505 29),Z7543,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2946,(R (R (R Z4693 u56 56) u112 112) u120 120)⟩,⟨⟨(R u20 Z993 20),Z6432,(R u20 Z993 20),(R u20 Z993 20)⟩,(R u108 (R u100 Z1846 100) 108),Z3229,(R (R (R Z5174 u56 56) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5264 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),Z6482,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1924,Z3318⟩,⟨⟨Z286,(R Z5718 u106 106),Z286,Z286⟩,⟨(R Z1225 u56 56),Z6680,(R Z1225 u56 56),(R Z1225 u56 56)⟩,(R u45 Z2383 45),Z3716⟩,⟨⟨Z459,Z6052,Z459,Z459⟩,⟨Z1408,Z7166,Z1408,Z1408⟩,(R u113 Z2616 113),Z4148⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z6246,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u29 Z1565 29),Z7637,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u124 Z3032 124),Z4800⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5459 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1125,Z6522,Z1125,Z1125⟩,(R u39 Z1981 39),Z3527⟩,⟨⟨Z321,(R (R (R (R Z5843 u56 56) u106 106) u112 112) u120 120),Z321,Z321⟩,⟨Z1307,Z6801,Z1307,Z1307⟩,(R u49 Z2499 49),Z3799⟩,⟨⟨(R u12 Z522 12),Z6090,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u124 Z1443 124),Z7490,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R Z2758 u56 56),(R Z4234 u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6352,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1623 16),Z7833,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u124 Z3093 124),Z4858⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5533,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1147,Z6564,Z1147,Z1147⟩,(R Z2158 u44 44),Z3572⟩,⟨⟨(R u16 Z361 16),Z5964,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1347,Z6838,Z1347,Z1347⟩,(R u113 Z2521 113),Z3861⟩,⟨⟨(R u12 Z579 12),Z6140,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1492 93),Z7518,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R Z2834 u103 103) u120 120),(R (R Z4498 u56 56) u120 120)⟩,⟨⟨(R u20 Z941 20),Z6404,(R u20 Z941 20),(R u20 Z941 20)⟩,(R u113 (R u65 Z1701 65) 113),Z3175,Z5093⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5620 u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1187,Z6612,Z1187,Z1187⟩,(R u109 Z2324 109),Z3639⟩,⟨⟨Z389,Z6000,Z389,Z389⟩,⟨Z1381,Z7012,Z1381,Z1381⟩,Z2575,Z3978⟩,⟨⟨(R Z720 u80 80),Z6192,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1509 29),Z7557,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R Z2970 u60 60),(R (R Z4714 u56 56) u120 120)⟩,⟨⟨(R u20 Z997 20),Z6440,(R u20 Z997 20),(R u20 Z997 20)⟩,(R u100 Z1850 100),Z3237,(R (R Z5188 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5299 u56 56) u107 107) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1091,Z6494,Z1091,Z1091⟩,Z1937,Z3335⟩,⟨⟨Z290,(R (R (R Z5734 u56 56) u106 106) u120 120),Z290,Z290⟩,⟨Z1241,Z6704,Z1241,Z1241⟩,(R u45 Z2394 45),Z3739⟩,⟨⟨Z478,Z6060,Z478,Z478⟩,⟨Z1412,Z7216,Z1412,Z1412⟩,(R u124 (R u100 Z2662 100) 124),(R Z4172 u112 112)⟩,⟨⟨(R u16 Z787 16),Z6258,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1569 29),Z7663,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u124 Z3080 124),(R (R Z4822 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5476 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1133,Z6532,Z1133,Z1133⟩,(R u39 Z1987 39),Z3536⟩,⟨⟨Z340,(R (R (R Z5859 u56 56) u107 107) u120 120),Z340,Z340⟩,⟨Z1316,Z6807,Z1316,Z1316⟩,(R u113 Z2508 113),Z3816⟩,⟨⟨(R Z559 u76 76),Z6114,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1473 29),Z7496,(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2780,Z4333⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6362,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1643,(R u124 (R u108 Z3097 108) 124),(R (R Z4889 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5567 u106 106) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1158,Z6578,Z1158,Z1158⟩,(R u45 Z2305 45),Z3578⟩,⟨⟨Z365,Z5976,Z365,Z365⟩,⟨Z1353,Z6873,Z1353,Z1353⟩,(R u49 Z2525 49),Z3874⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6152,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),Z7531,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R Z2838 u103 103) u120 120),(R (R Z4538 u56 56) u120 120)⟩,⟨⟨(R Z983 u84 84),Z6412,(R Z983 u84 84),(R Z983 u84 84)⟩,(R Z1733 u36 36),Z3183,(R (R Z5111 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5646 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1195,Z6620,Z1195,Z1195⟩,Z2329,Z3649⟩,⟨⟨(R Z400 u80 80),Z6012,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1386,Z7083,Z1386,Z1386⟩,(R u49 Z2579 49),Z4016⟩,⟨⟨(R u16 Z729 16),Z6202,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1529 93),Z7572,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u124 Z2985 124),(R (R Z4720 u56 56) u120 120)⟩,⟨⟨(R u20 Z1001 20),Z6452,(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R u100 Z1854 100),Z3263,(R Z5217 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5243 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z1006 20),Z6462,(R u20 Z1006 20),(R u20 Z1006 20)⟩,(R u100 Z1860 100),Z3280⟩,⟨⟨Z269,(R (R Z5676 u56 56) u120 120),Z269,Z269⟩,⟨(R u20 Z1202 20),Z6658,(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u45 Z2335 45),Z3688⟩,⟨⟨(R Z405 u80 80),Z6024,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1393,Z7089,Z1393,Z1393⟩,(R u113 Z2602 113),Z4046⟩,⟨⟨(R Z774 u80 80),Z6216,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1534 93),Z7587,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R Z3021 u60 60),Z4757⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5427 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z6504,Z1114,Z1114⟩,Z1966,Z3452⟩,⟨⟨Z296,(R (R Z5749 u56 56) u120 120),Z296,Z296⟩,⟨Z1254,Z6766,Z1254,Z1254⟩,(R u109 Z2424 109),Z3762⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z6070,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u12 Z1419 12),Z7311,(R u12 Z1419 12),(R u12 Z1419 12)⟩,Z2731,Z4188⟩,⟨⟨(R u16 Z792 16),Z6276,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1590 93),Z7708,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u124 (R u108 Z3086 108) 124),(R Z4844 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5499 u56 56) u112 112) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1140,Z6546,Z1140,Z1140⟩,(R u39 Z2034 39),Z3551⟩,⟨⟨(R Z350 u103 103),Z5922,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1329,Z6823,Z1329,Z1329⟩,(R u113 Z2513 113),Z3843⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z6126,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1485 93),Z7506,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2785,(R (R Z4356 u56 56) u120 120)⟩,⟨⟨Z908,Z6378,Z908,Z908⟩,(R Z1655 u80 80),(R u45 (R u29 Z3121 29) 45),(R (R Z4899 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5582 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1171,Z6588,Z1171,Z1171⟩,(R u109 Z2315 109),Z3595⟩,⟨⟨(R u16 Z370 16),Z5986,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1358,Z6893,Z1358,Z1358⟩,(R u113 Z2551 113),Z3880⟩,⟨⟨(R u16 Z682 16),Z6170,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1501 29),Z7538,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2928 113),(R (R (R Z4660 u56 56) u106 106) u120 120)⟩,⟨⟨(R u20 Z990 20),Z6426,(R u20 Z990 20),(R u20 Z990 20)⟩,Z1765,Z3211,(R Z5143 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5261 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,Z6474,Z1042,Z1042⟩,(R u108 (R u100 Z1864 100) 108),(R u124 Z3303 124)⟩,⟨⟨Z281,(R Z5701 u112 112),Z281,Z281⟩,⟨Z1209,Z6672,Z1209,Z1209⟩,(R u109 Z2364 109),Z3712⟩,⟨⟨(R u65 Z440 65),Z6034,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1402,Z7094,Z1402,Z1402⟩,(R u113 Z2612 113),Z4138⟩,⟨⟨(R u16 Z780 16),Z6232,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1555 29),Z7623,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u124 Z3026 124),Z4773⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5449 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1121,Z6516,Z1121,Z1121⟩,Z1974,Z3465⟩,⟨⟨Z300,(R (R Z5812 u56 56) u120 120),Z300,Z300⟩,⟨(R u93 Z1292 93),Z6795,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2491 49),Z3793⟩,⟨⟨(R u12 Z516 12),Z6082,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u20 (R u12 Z1427 12) 20),Z7349,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,(R Z2755 u56 56),Z4210⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z6288,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u93 Z1594 93),Z7803,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u124 (R u108 Z3090 108) 124),(R Z4854 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5517 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1144,Z6554,Z1144,Z1144⟩,(R u45 Z2084 45),Z3568⟩,⟨⟨Z354,Z5958,Z354,Z354⟩,⟨Z1341,Z6834,Z1341,Z1341⟩,(R u113 Z2517 113),Z3854⟩,⟨⟨(R u12 Z573 12),Z6134,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1489 93),Z7514,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2809 u56 56),Z4426⟩,⟨⟨(R Z933 u84 84),Z6388,(R Z933 u84 84),(R Z933 u84 84)⟩,(R u49 (R u1 Z1669 1) 49),(R u109 (R u93 Z3151 93) 109),Z5064⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z5603 u112 112),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1180,Z6606,Z1180,Z1180⟩,(R u109 Z2320 109),Z3632⟩,⟨⟨Z383,Z5994,Z383,Z383⟩,⟨Z1370,Z6963,Z1370,Z1370⟩,(R u113 Z2555 113),Z3884⟩,⟨⟨Z714,Z6184,Z714,Z714⟩,⟨(R u29 Z1506 29),Z7544,(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2965,(R (R (R Z4694 u56 56) u112 112) u120 120)⟩,⟨⟨(R u20 Z994 20),Z6434,(R u20 Z994 20),(R u20 Z994 20)⟩,(R u100 Z1847 100),Z3233,(R (R (R Z5179 u56 56) u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5266,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),Z6486,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1930,Z3326⟩,⟨⟨Z287,(R Z5719 u107 107),Z287,Z287⟩,⟨Z1229,Z6688,Z1229,Z1229⟩,(R u45 (R u39 Z2384 39) 45),Z3719⟩,⟨⟨(R u12 Z471 12),Z6054,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1409,Z7204,Z1409,Z1409⟩,(R u113 Z2617 113),Z4156⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z6250,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u29 Z1566 29),Z7638,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u124 Z3034 124),Z4804⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5460 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1128,Z6524,Z1128,Z1128⟩,(R u39 Z1983 39),Z3528⟩,⟨⟨Z328,(R (R (R Z5849 u56 56) u106 106) u120 120),Z328,Z328⟩,⟨Z1309,Z6803,Z1309,Z1309⟩,(R u49 Z2505 49),Z3810⟩,⟨⟨Z531,Z6100,Z531,Z531⟩,⟨(R u124 Z1446 124),Z7492,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R Z2760 u56 56),(R Z4236 u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6354,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1624,Z7836,Z1624,Z1624⟩,(R u124 (R u108 Z3094 108) 124),(R (R Z4872 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5535 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,Z6568,Z1148,Z1148⟩,(R Z2159 u44 44),Z3574⟩,⟨⟨(R u16 Z362 16),Z5966,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1348,Z6858,Z1348,Z1348⟩,Z2522,Z3866⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z6146,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u93 Z1493 93),Z7521,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2835 u120 120),Z4520⟩,⟨⟨Z962,Z6406,Z962,Z962⟩,(R u113 (R u65 Z1704 65) 113),Z3176,(R Z5096 u107 107)⟩⟩,⟨⟨⟨Z194,(R (R Z5621 u56 56) u120 120),Z194,Z194⟩,⟨Z1190,Z6614,Z1190,Z1190⟩,(R u109 Z2325 109),Z3642⟩,⟨⟨Z391,Z6006,Z391,Z391⟩,⟨Z1383,Z7033,Z1383,Z1383⟩,(R u49 Z2576 49),Z3980⟩,⟨⟨(R Z721 u80 80),Z6194,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1510 29),Z7560,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u124 Z2973 124),(R (R Z4716 u56 56) u120 120)⟩,⟨⟨(R u20 Z998 20),Z6444,(R u20 Z998 20),(R u20 Z998 20)⟩,(R u100 Z1851 100),Z3259,(R (R Z5189 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5303 u56 56) u112 112) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z6496,Z1095,Z1095⟩,Z1940,Z3339⟩,⟨⟨Z291,(R (R (R Z5739 u56 56) u107 107) u120 120),Z291,Z291⟩,⟨(R (R Z1249 u84 84) u120 120),Z6708,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,(R u45 Z2395 45),Z3756⟩,⟨⟨Z491,Z6062,Z491,Z491⟩,⟨Z1413,Z7233,Z1413,Z1413⟩,(R u49 Z2682 49),(R (R Z4173 u56 56) u120 120)⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z6264,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u93 Z1580 93),Z7673,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u124 (R u108 Z3081 108) 124),Z4827⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5477 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1134,Z6534,Z1134,Z1134⟩,(R u39 Z1996 39),Z3538⟩,⟨⟨Z343,(R Z5862 u107 107),Z343,Z343⟩,⟨Z1321,Z6812,Z1321,Z1321⟩,(R u113 Z2509 113),Z3817⟩,⟨⟨(R (R Z560 u76 76) u107 107),Z6118,(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,⟨(R u29 Z1474 29),Z7500,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R Z2781 u120 120),Z4334⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6365,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1647,(R u124 (R u108 Z3098 108) 124),(R (R (R Z4890 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5573 u56 56) u107 107) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1160,Z6580,Z1160,Z1160⟩,(R u45 Z2306 45),Z3589⟩,⟨⟨Z366,Z5978,Z366,Z366⟩,⟨Z1354,Z6874,Z1354,Z1354⟩,(R u49 Z2528 49),Z3875⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6154,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),Z7533,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R Z2839 u103 103),(R (R Z4540 u56 56) u120 120)⟩,⟨⟨(R Z984 u84 84),Z6414,(R Z984 u84 84),(R Z984 u84 84)⟩,(R Z1735 u36 36),Z3206,(R Z5122 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5648 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1196,Z6624,Z1196,Z1196⟩,(R u45 Z2330 45),Z3672⟩,⟨⟨(R Z401 u80 80),Z6014,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1388,Z7084,Z1388,Z1388⟩,(R u49 Z2587 49),(R Z4030 u112 112)⟩,⟨⟨Z750,Z6204,Z750,Z750⟩,⟨(R u93 Z1530 93),Z7577,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u124 Z2987 124),Z4751⟩,⟨⟨(R u20 Z1002 20),Z6454,(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R u108 (R u100 Z1855 100) 108),Z3264,(R (R Z5218 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5247,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1007 20),Z6464,(R u20 Z1007 20),(R u20 Z1007 20)⟩,(R u108 (R u100 Z1861 100) 108),(R u124 Z3291 124)⟩,⟨⟨Z270,(R (R (R Z5689 u56 56) u106 106) u120 120),Z270,Z270⟩,⟨Z1203,Z6660,Z1203,Z1203⟩,(R u45 Z2337 45),Z3691⟩,⟨⟨(R u1 Z420 1),Z6028,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1394,Z7091,Z1394,Z1394⟩,(R u113 Z2603 113),Z4124⟩,⟨⟨Z776,Z6218,Z776,Z776⟩,⟨(R u93 Z1535 93),Z7607,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R Z3022 u60 60),Z4759⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5432,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1116,Z6510,Z1116,Z1116⟩,Z1971,Z3455⟩,⟨⟨Z297,(R (R (R Z5798 u56 56) u106 106) u120 120),Z297,Z297⟩,⟨(R u29 Z1255 29),Z6775,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u16 Z2445 16),Z3763⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z6072,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z7312,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,Z2734,Z4196⟩,⟨⟨(R u16 Z793 16),Z6278,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1591 93),Z7718,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u124 Z3087 124),(R (R Z4845 u56 56) u120 120)⟩⟩,⟨⟨⟨Z87,(R Z5501 u112 112),Z87,Z87⟩,⟨Z1141,Z6548,Z1141,Z1141⟩,(R (R Z2056 u36 36) u56 56),Z3563⟩,⟨⟨(R Z351 u103 103),Z5930,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1330,Z6824,Z1330,Z1330⟩,(R u113 Z2514 113),Z3848⟩,⟨⟨(R u12 Z567 12),Z6128,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1486 93),Z7507,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R Z2786 u120 120),Z4378⟩,⟨⟨(R Z930 u84 84),Z6380,(R Z930 u84 84),(R Z930 u84 84)⟩,(R Z1656 u80 80),(R u109 (R u93 Z3141 93) 109),(R (R Z4900 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5583 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1172,Z6592,Z1172,Z1172⟩,(R u109 Z2316 109),Z3613⟩,⟨⟨(R u16 Z371 16),Z5988,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1359,Z6900,Z1359,Z1359⟩,(R u113 Z2552 113),Z3881⟩,⟨⟨(R u16 Z685 16),Z6172,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u29 Z1502 29),Z7540,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2934 113),(R Z4668 u106 106)⟩,⟨⟨(R u20 Z991 20),Z6428,(R u20 Z991 20),(R u20 Z991 20)⟩,(R Z1789 u36 36),Z3216,(R (R Z5144 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5262 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),Z6478,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u100 Z1867 100),(R (R Z3314 u112 112) u120 120)⟩,⟨⟨Z282,(R (R Z5703 u56 56) u120 120),Z282,Z282⟩,⟨(R u20 Z1212 20),Z6674,(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R u109 Z2365 109),Z3713⟩,⟨⟨(R u65 Z446 65),Z6046,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,Z7147,Z1406,Z1406⟩,(R u113 Z2613 113),Z4142⟩,⟨⟨(R u16 Z781 16),Z6238,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1557 29),Z7626,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u124 Z3029 124),Z4775⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5450 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1122,Z6518,Z1122,Z1122⟩,Z1975,Z3496⟩,⟨⟨(R u39 Z310 39),(R (R Z5813 u56 56) u120 120),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1293 93),Z6798,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2495 49),Z3794⟩,⟨⟨(R u12 Z518 12),Z6086,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z7391,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,(R Z2756 u56 56),Z4212⟩,⟨⟨(R u16 Z797 16),Z6292,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1595 93),Z7808,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u124 Z3091 124),(R (R Z4855 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5526 u107 107),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1145,Z6556,Z1145,Z1145⟩,Z2156,Z3569⟩,⟨⟨(R u16 Z355 16),Z5960,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1343,Z6835,Z1343,Z1343⟩,(R u113 Z2518 113),Z3855⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z6136,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u93 Z1490 93),Z7516,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2828,(R Z4442 u106 106)⟩,⟨⟨Z934,Z6394,Z934,Z934⟩,(R u49 (R u1 Z1675 1) 49),Z3158,(R Z5068 u112 112)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z5604 u56 56) u120 120),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1181,Z6608,Z1181,Z1181⟩,(R u109 Z2321 109),Z3633⟩,⟨⟨Z385,Z5996,Z385,Z385⟩,⟨Z1375,Z6984,Z1375,Z1375⟩,(R u113 Z2557 113),Z3885⟩,⟨⟨(R Z718 u80 80),Z6186,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1507 29),Z7552,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R Z2967 u60 60),(R (R (R Z4696 u56 56) u112 112) u120 120)⟩,⟨⟨(R u20 Z995 20),Z6436,(R u20 Z995 20),(R u20 Z995 20)⟩,(R u100 Z1848 100),Z3234,(R Z5181 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5281 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),Z6490,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1931,Z3328⟩,⟨⟨Z288,(R (R Z5721 u56 56) u120 120),Z288,Z288⟩,⟨Z1230,Z6696,Z1230,Z1230⟩,(R u45 Z2385 45),Z3722⟩,⟨⟨(R u12 Z472 12),Z6056,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1410,Z7206,Z1410,Z1410⟩,Z2628,(R Z4164 u106 106)⟩,⟨⟨(R u16 Z785 16),Z6254,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u29 Z1567 29),Z7639,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z3051 u107 107),(R (R Z4809 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5474 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1131,Z6526,Z1131,Z1131⟩,(R u39 Z1984 39),Z3530⟩,⟨⟨Z331,(R (R (R (R Z5853 u56 56) u107 107) u112 112) u120 120),Z331,Z331⟩,⟨Z1310,Z6805,Z1310,Z1310⟩,(R u113 Z2506 113),Z3811⟩,⟨⟨Z550,Z6102,Z550,Z550⟩,⟨(R u124 Z1452 124),Z7493,(R u124 Z1452 124),(R u124 Z1452 124)⟩,Z2769,(R (R Z4238 u56 56) u120 120)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6356,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1628,Z7845,Z1628,Z1628⟩,(R u124 (R u108 Z3095 108) 124),(R (R Z4884 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5538 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,Z6570,Z1154,Z1154⟩,Z2209,Z3575⟩,⟨⟨Z363,Z5973,Z363,Z363⟩,⟨Z1349,Z6859,Z1349,Z1349⟩,(R u49 Z2523 49),Z3868⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6148,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),Z7522,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R Z2836 u103 103) u120 120),(R Z4534 u112 112)⟩,⟨⟨Z979,Z6408,Z979,Z979⟩,(R u113 (R u65 Z1705 65) 113),Z3181,(R Z5097 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5643 u56 56) u112 112) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1192,Z6616,Z1192,Z1192⟩,(R u109 Z2326 109),Z3644⟩,⟨⟨Z395,Z6008,Z395,Z395⟩,⟨Z1384,Z7054,Z1384,Z1384⟩,(R u49 Z2577 49),Z3984⟩,⟨⟨Z722,Z6198,Z722,Z722⟩,⟨(R u93 Z1527 93),Z7563,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u124 Z2976 124),(R (R Z4717 u56 56) u120 120)⟩,⟨⟨(R u20 Z999 20),Z6448,(R u20 Z999 20),(R u20 Z999 20)⟩,(R u108 (R u100 Z1852 100) 108),Z3260,Z5211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5308 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1107,Z6498,Z1107,Z1107⟩,Z1941,Z3375⟩,⟨⟨Z293,(R Z5741 u107 107),Z293,Z293⟩,⟨(R (R Z1250 u84 84) u120 120),Z6720,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,(R u45 (R u39 Z2396 39) 45),Z3758⟩,⟨⟨Z502,Z6064,Z502,Z502⟩,⟨Z1414,Z7243,Z1414,Z1414⟩,(R u113 Z2708 113),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z6270,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u93 Z1581 93),Z7677,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u124 Z3083 124),(R Z4833 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5479,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1135,Z6536,Z1135,Z1135⟩,(R u39 Z2001 39),Z3540⟩,⟨⟨Z347,(R (R (R Z5864 u56 56) u112 112) u120 120),Z347,Z347⟩,⟨Z1323,Z6813,Z1323,Z1323⟩,(R u113 Z2510 113),Z3818⟩,⟨⟨(R (R Z561 u76 76) u107 107),Z6120,(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,⟨(R u29 Z1477 29),Z7501,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R Z2782 u120 120),Z4336⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6366,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1650,(R u124 Z3100 124),(R (R (R Z4894 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5577 u56 56) u112 112) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1165,Z6582,Z1165,Z1165⟩,(R u45 Z2308 45),Z3591⟩,⟨⟨(R u16 Z367 16),Z5980,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1355,Z6877,Z1355,Z1355⟩,(R u49 Z2529 49),Z3876⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6156,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),Z7534,(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2893,(R Z4604 u112 112)⟩,⟨⟨(R Z985 u84 84),Z6416,(R Z985 u84 84),(R Z985 u84 84)⟩,(R Z1736 u36 36),Z3207,(R (R Z5123 u56 56) u120 120)⟩⟩,⟨⟨⟨Z244,(R (R Z5649 u56 56) u120 120),Z244,Z244⟩,⟨Z1198,Z6628,Z1198,Z1198⟩,(R u45 Z2331 45),Z3675⟩,⟨⟨Z402,Z6016,Z402,Z402⟩,⟨Z1389,Z7085,Z1389,Z1389⟩,(R u49 Z2588 49),(R Z4032 u112 112)⟩,⟨⟨Z767,Z6210,Z767,Z767⟩,⟨(R u93 Z1531 93),Z7582,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2999,Z4753⟩,⟨⟨(R u20 Z1003 20),Z6456,(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R u100 Z1857 100),Z3267,(R (R Z5231 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19768 ok19768)
