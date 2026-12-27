import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s33057 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440961) (lf 107757508788238) (lf 90117)) (node (lf 64324987412517) (lf 116559775957036) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610181) (lf 9372062976718496792620) (lf 64327403610181) (lf 64327403610181)) (node (lf 68726792478765) (lf 1130511269750145062) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1204243) (lf 3457393) (lf 129752305074196) (lf 1204243)) (node (lf 499755) (lf 123159530176596) (lf 499755) (lf 499755)) (node (lf 66526963769429) (lf 7822284278442500816950) (lf 66526963769429) (lf 66526963769429)) (node (lf 1990771) (lf 1130533264412213352) (lf 1990771) (lf 1990771))) (node (node (lf 1351843) (lf 15033720928) (lf 8560181054193896308774) (lf 1351843)) (node (lf 21475369022) (lf 7896107270340352737310) (lf 21475369022) (lf 21475369022)) (node (lf 6510338135) (lf 8855392030659290234956) (lf 6510338135) (lf 6510338135)) (node (lf 136905775308983) (lf 972867685371379720) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3154468875) (lf 954873085252239432) (lf 1062958370958999622) (lf 3154468875)) (node (lf 128106595147973) (lf 8855337967672552390696) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 138004279394312) (lf 16443547813) (lf 16443547813)) (node (lf 1148555360443547838) (lf 972858889278226444) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1597587) (lf 3457353) (lf 1062977062656868366) (lf 1597587)) (node (lf 134702591025317) (lf 136351119769646) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307415701) (lf 9371810776238875213870) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104396091597) (lf 130854233006190) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 98966046916740) (lf 3375485) (lf 8781541974282720559126) (lf 98966046916740)) (node (lf 1564843) (lf 139654083887216) (lf 1564843) (lf 1564843)) (node (lf 136903762026697) (lf 7527172407557188288576) (lf 136903762026697) (lf 136903762026697)) (node (lf 68727329300565) (lf 16846323828) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 99517413499013) (lf 878307491057238046) (lf 135251071254566) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 9298113863140357341214) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 9298122900026426048596) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440393817) (lf 127555697704968) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 11611234469) (lf 1117009268907638868) (lf 14496235600) (lf 11611234469)) (node (lf 44535388872717) (lf 8855401018067335692328) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257863) (lf 12349300750) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 1044926379994693644) (lf 3211529) (lf 3211529)))) (node (node (node (lf 107763146588293) (lf 3359063) (lf 8560027921910960783380) (lf 107763146588293)) (node (lf 11437512780695877238806) (lf 116560447045686) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215151174) (lf 8265105211006091182126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826572574767) (lf 13154607172) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 819742003734659206) (lf 13087522846) (lf 828753601907441700) (lf 819742003734659206)) (node (lf 8389107757) (lf 7895981169550786134046) (lf 8389107757) (lf 8389107757)) (node (lf 1007699) (lf 8855446067257749012544) (lf 1007699) (lf 1007699)) (node (lf 139104933028021) (lf 107756703039496) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88859811120682653817520134) (lf 1134999476013858856) (lf 134152767570000) (lf 88859811120682653817520134)) (node (lf 127008023060679) (lf 7527046293573482151976) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925349) (lf 9372081014206750490710) (lf 1925349) (lf 1925349)) (node (lf 136904835801273) (lf 118753162035208) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11142328850567594819598) (lf 95668115193886) (lf 134155988795496) (lf 11142328850567594819598)) (node (lf 6376005647) (lf 7896017206044386557996) (lf 6376005647) (lf 6376005647)) (node (lf 66527500509225) (lf 747682760227078164) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490079) (lf 14496235532) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4899020805) (lf 3514795) (lf 8560172037099036901396) (lf 4899020805)) (node (lf 9076626847213796245654) (lf 112163608428616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 8855301945472603127860) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144045712696983726) (lf 118757658394704) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1269907) (lf 12886237248) (lf 8560262117887677497380) (lf 1269907)) (node (lf 8523341871) (lf 8855247890182446678046) (lf 8523341871) (lf 8523341871)) (node (lf 1663131) (lf 8855392028460266979400) (lf 1663131) (lf 1663131)) (node (lf 66528440377399) (lf 1071938082556772360) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1333122667058085924) (lf 954870335466537012) (lf 1108019661100728436) (lf 1333122667058085924)) (node (lf 57730333745223) (lf 7084369471799921393704) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852597349) (lf 91269867290632) (lf 7852597349) (lf 7852597349)) (node (lf 14020088513050138345532) (lf 1071986461069115400) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1974441) (lf 105564391079976) (lf 1974441) (lf 1974441)) (node (lf 62128917192781) (lf 8265042159511796252716) (lf 62128917192781) (lf 62128917192781)) (node (lf 136904835670185) (lf 972862741730230294) (lf 136904835670185) (lf 136904835670185)) (node (lf 3359023) (lf 747687700647411726) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1044943972181000206) (lf 1138821)) (node (lf 11363716799950764785684) (lf 136350985551916) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 102762974726248130400632900) (lf 7084369475098456277038) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722466349) (lf 1044926383417786406) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161191059) (lf 3228021) (lf 747680006884605974) (lf 14161191059)) (node (lf 516139) (lf 139652204838996) (lf 516139) (lf 516139)) (node (lf 66526963769417) (lf 9298059833138968330294) (lf 66526963769417) (lf 66526963769417)) (node (lf 16443662547) (lf 1130534364192292972) (lf 16443662547) (lf 16443662547))) (node (node (lf 1351717) (lf 16107044931) (lf 1062940778772955174) (lf 1351717)) (node (lf 1581241) (lf 9298059819944828796958) (lf 1581241) (lf 1581241)) (node (lf 778327) (lf 9298122895628379537484) (lf 778327) (lf 778327)) (node (lf 140204310323415) (lf 11006148616) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15772000427) (lf 1080973874818842696) (lf 118760544075846) (lf 15772000427)) (node (lf 118760746303684) (lf 7822338313941447966760) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449944167) (lf 134150821412872) (lf 7449944167) (lf 7449944167)) (node (lf 3187075) (lf 972859988789870604) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 1108016358136594446) (lf 1409359877)) (node (lf 134702322458773) (lf 109963242962996) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 8855337970971087274030) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104127590573) (lf 1507451) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 116560313360516) (lf 3473789) (lf 1062931982679932950) (lf 116560313360516)) (node (lf 1466523) (lf 6420223629252828135454) (lf 1466523) (lf 1466523)) (node (lf 1117012018962530504) (lf 7896125303430559924288) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 112434676557187077582389300) (lf 90162369495048) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 8412526040113757855906) (lf 963877533244899358) (lf 1062957276547874884) (lf 8412526040113757855906)) (node (lf 112713432342661) (lf 9298122870339612098590) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457315920) (lf 9298167936022699835476) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1693419988264583256) (lf 891820483057057800) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 15906218149) (lf 1135024762163740739) (lf 15570108496) (lf 15906218149)) (node (lf 100344827939109294114947084) (lf 9298167911833444024360) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911015) (lf 10402529294) (lf 16040911015) (lf 16040911015)) (node (lf 3178765) (lf 127555697704972) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3539287) (lf 8560036929110215540756) (lf 2617319431)) (node (lf 105015777091751) (lf 136351656640566) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215052822) (lf 9371909855430677545006) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140203907735787) (lf 138001997496390) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 963870386419851398) (lf 11543273516) (lf 8707610890496253411364) (lf 963870386419851398)) (node (lf 16980091061) (lf 6715398556030482104350) (lf 16980091061) (lf 16980091061)) (node (lf 1810643) (lf 9150666030031676768320) (lf 1810643) (lf 1810643)) (node (lf 139104664461525) (lf 127550328258568) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 127005875364007) (lf 918841537910636588) (lf 1071975470918910040) (lf 127005875364007)) (node (lf 963880284776317062) (lf 8855211866882985787432) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925351) (lf 9298276029010826690656) (lf 1925351) (lf 1925351)) (node (lf 9187586568371679461560) (lf 134148203872264) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 16040452263) (lf 109961766567966) (lf 135255768875116) (lf 16040452263)) (node (lf 12322920488879407054918) (lf 8264961094718503436332) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 108807751456828358694338600) (lf 85222083919892) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227941) (lf 675621309442588686) (lf 3227941) (lf 3227941)))) (node (node (node (lf 111062084173963) (lf 3309923) (lf 8707754996888236507156) (lf 111062084173963)) (node (lf 101717107974313) (lf 131954818023496) (lf 101717107974313) (lf 101717107974313)) (node (lf 1777753) (lf 7527172400960118521908) (lf 1777753) (lf 1777753)) (node (lf 62129856913489) (lf 130852286480464) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10551960982613777399830) (lf 13422362691) (lf 127554355527716) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 7379517371482252951582) (lf 12819292335) (lf 12819292335)) (node (lf 6510321741) (lf 9150548940839411433544) (lf 6510321741) (lf 6510321741)) (node (lf 66528440148023) (lf 101165136265224) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12416524455) (lf 878307492667850806) (lf 8560181070686570725444) (lf 12416524455)) (node (lf 57729796874309) (lf 9150404808059149271080) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 107756703145992) (lf 7315693605) (lf 7315693605)) (node (lf 1139548161054703804) (lf 90162369511436) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3691421747) (lf 117659019165736) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 8265096202707324796972) (lf 5839167571) (lf 5839167571)) (node (lf 9150634525732254580904) (lf 1107970730551590934) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391797) (lf 1044925280483049486) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 13288128526) (lf 1138823)) (node (lf 134702591025331) (lf 100067235512366) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400518164) (lf 9150404811357684154414) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 110016824868412175078228012) (lf 16845684774) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1220629) (lf 3252619) (lf 972878684648833046) (lf 1220629)) (node (lf 417819) (lf 138552827412566) (lf 417819) (lf 417819)) (node (lf 123709622509781) (lf 8265096208204882935862) (lf 123709622509781) (lf 123709622509781)) (node (lf 9224480056519836713138) (lf 1099009161364930670) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29140078338053) (lf 16644595832) (lf 118758396592166) (lf 29140078338053)) (node (lf 614467) (lf 8265060166213724373022) (lf 614467) (lf 614467)) (node (lf 778271) (lf 9371954907919625748556) (lf 778271) (lf 778271)) (node (lf 9372063017957968363734) (lf 1044926379994693640) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8633859947400709554314) (lf 1144024264971190339) (lf 127556637229126) (lf 8633859947400709554314)) (node (lf 127557845983428) (lf 9150503887250951602216) (lf 127557845983428) (lf 127557845983428)) (node (lf 7986864231) (lf 1269768) (lf 7986864231) (lf 7986864231)) (node (lf 3318163) (lf 891802890870751244) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 7231799298206673846292) (lf 2483134469)) (node (lf 9002839869819446395028) (lf 123157382692916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 8855355985369596788782) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298240007368016167084) (lf 1130522266879852612) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5838725143) (lf 3383707) (lf 8560262110191096102934) (lf 5838725143)) (node (lf 2056347) (lf 7527028273677414498334) (lf 2056347) (lf 2056347)) (node (lf 761939) (lf 7896161332227578953792) (lf 761939) (lf 761939)) (node (lf 139104933028083) (lf 5368807432) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1368103) (lf 1144001175226966046) (lf 1044943977549987910) (lf 1368103)) (node (lf 8412670172896167502018) (lf 9298167906335885885470) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709958095064) (lf 9372062998708729348180) (lf 123709958095064) (lf 123709958095064)) (node (lf 136905775554777) (lf 1062957271447273480) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1433647) (lf 1135039060579942512) (lf 127557845188696) (lf 1433647)) (node (lf 120960038027460) (lf 9372026945722454507560) (lf 120960038027460) (lf 120960038027460)) (node (lf 9076870068535266164902) (lf 130852286480398) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326221) (lf 13153894412) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764852231) (lf 3490139) (lf 972878684514615316) (lf 4764852231)) (node (lf 135802102669463) (lf 112163071557696) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881943) (lf 9371954891426951331886) (lf 122610110881943) (lf 122610110881943)) (node (lf 140203907735727) (lf 1130531063107223622) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5972877321) (lf 13087653934) (lf 1062950678135930916) (lf 5972877321)) (node (lf 4362592311) (lf 8264925058224903012382) (lf 4362592311) (lf 4362592311)) (node (lf 1827027) (lf 7896125307828606435400) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618513108) (lf 738671705165299720) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8486285992611741450374) (lf 1144008874291871788) (lf 1062977067757174888) (lf 8486285992611741450374)) (node (lf 1646665) (lf 7895990182247599030312) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 9372081028500401651824) (lf 1990891) (lf 1990891)) (node (lf 1040507) (lf 1062968266563715080) (lf 1040507) (lf 1040507))) (node (node (lf 1433769) (lf 123155906297886) (lf 1433769) (lf 1433769)) (node (lf 5436448841) (lf 7896071249239915102252) (lf 5436448841) (lf 5436448841)) (node (lf 132506789404873) (lf 9932333076) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162407) (lf 972858889278226446) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9887797121270128132100) (lf 3309929) (lf 1062930883168305172) (lf 9887797121270128132100)) (node (lf 136901614280873) (lf 116561923440716) (lf 136901614280873) (lf 136901614280873)) (node (lf 5973401685) (lf 8265060178308352278580) (lf 5973401685) (lf 5973401685)) (node (lf 1657386792662171728) (lf 655387) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1581215) (lf 13691805772) (lf 101166210482214) (lf 1581215)) (node (lf 17114325167) (lf 8264961087021922041886) (lf 17114325167) (lf 17114325167)) (node (lf 8389369933) (lf 9150593976835685220424) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672243) (lf 1044917583901540360) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 15637749925) (lf 918841539252813888) (lf 1062957271447371844) (lf 15637749925)) (node (lf 57729259970569) (lf 8265006128515753967656) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 108862053597192) (lf 15906709733) (lf 15906709733)) (node (lf 2089087) (lf 118753161494540) (lf 2089087) (lf 2089087))) (node (node (lf 12282405043) (lf 138549740404776) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 9150548925446248644652) (lf 16309215443) (lf 16309215443)) (node (lf 16040960235) (lf 101166076878884) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 91264834125838) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 655374) (lf 1204363)) (node (lf 103916265447589) (lf 116559910174766) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 7896071250339426730030) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104127639725) (lf 138003206307928) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5704425477) (lf 3473785) (lf 8707745990788493377558) (lf 5704425477)) (node (lf 1548459) (lf 138553498501216) (lf 1548459) (lf 1548459)) (node (lf 136904298930391) (lf 8855446061760190873654) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727329415221) (lf 15972810779) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88255274414891845003001860) (lf 17046986878) (lf 8781713119864653971494) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 9371864810638310735902) (lf 1663171) (lf 1663171)) (node (lf 17114587351) (lf 9372081008709192351820) (lf 17114587351) (lf 17114587351)) (node (lf 9372063017957162926262) (lf 107764488110088) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11068532865973856059428) (lf 1135019269370642508) (lf 1044953867785797712) (lf 11068532865973856059428)) (node (lf 13758980235) (lf 8855392010868080934952) (lf 13758980235) (lf 13758980235)) (node (lf 7986798631) (lf 138001863180300) (lf 7986798631) (lf 7986798631)) (node (lf 3482023) (lf 1071946878649925644) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 8707538824106122330132) (lf 4630814725)) (node (lf 65424633159703) (lf 139650057355316) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 7896161322331974303790) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298240007367613317292) (lf 1130534361507938372) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118208171532435) (lf 3506559) (lf 8707908120375079010326) (lf 118208171532435)) (node (lf 4362575917) (lf 9150341752166807830558) (lf 4362575917) (lf 4362575917)) (node (lf 778323) (lf 9371900858127027437632) (lf 778323) (lf 778323)) (node (lf 139104664576181) (lf 81365202747400) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30239724199943) (lf 900827139132686376) (lf 118759604551760) (lf 30239724199943)) (node (lf 8412670172895966150788) (lf 9298275992726942973982) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876611) (lf 9298167937122211463254) (lf 876611) (lf 876611)) (node (lf 136905775325369) (lf 1044943972181000200) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11142112669538808283150) (lf 1144050653250650179) (lf 135254426697816) (lf 11142112669538808283150)) (node (lf 129757137707204) (lf 7822203208151649861676) (lf 129757137707204) (lf 129757137707204)) (node (lf 57731139051561) (lf 1269774) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359007) (lf 118753162035212) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 1098979474081218580) (lf 11208417415)) (node (lf 135801968320663) (lf 131954281152576) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 9297978767246163886132) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372026984762366017710) (lf 1130537660177088582) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 153937533648904) (lf 12215148598) (lf 8560181053094384680996) (lf 153937533648904)) (node (lf 4228309039) (lf 7084360459103108497438) (lf 4228309039) (lf 4228309039)) (node (lf 1728715) (lf 9298077857433082495048) (lf 1728715) (lf 1728715)) (node (lf 9298262528114529304756) (lf 891794094777597960) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 22542605918217) (lf 1144009973803499566) (lf 15570763880) (lf 22542605918217)) (node (lf 40136939708425) (lf 9371729708147047514152) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 85222083428360) (lf 1990819) (lf 1990819)) (node (lf 2056427) (lf 1062977062656868360) (lf 2056427) (lf 2056427))) (node (node (lf 1417385) (lf 139648580960286) (lf 1417385) (lf 1417385)) (node (lf 7583965257) (lf 9371810775139363586092) (lf 7583965257) (lf 7583965257)) (node (lf 136904835899593) (lf 738675561106538518) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457321) (lf 82468740972558) (lf 3457321) (lf 3457321)))) (node (node (node (lf 25840603750407) (lf 3309933) (lf 118757188632596) (lf 25840603750407)) (node (lf 1116998273120780456) (lf 136353133035596) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 66526426882121) (lf 9298122882434240004148) (lf 66526426882121) (lf 66526426882121)) (node (lf 16175194349) (lf 1071975468972752984) (lf 16175194349) (lf 16175194349))) (node (node (lf 303139) (lf 14362632278) (lf 1107986674543935526) (lf 303139)) (node (lf 175926223028284) (lf 7896071241543333707806) (lf 175926223028284) (lf 175926223028284)) (node (lf 14832804045) (lf 9372062992111659581512) (lf 14832804045) (lf 14832804045)) (node (lf 140204444672215) (lf 747687700647411720) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1400875) (lf 918844280247222307) (lf 127556503011396) (lf 1400875)) (node (lf 57730333745161) (lf 7527172394363048755240) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443613413) (lf 118753161601032) (lf 16443613413) (lf 16443613413)) (node (lf 14093884496544365527102) (lf 675621309442588684) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 16308920467) (lf 100067101294636) (lf 16308920467) (lf 16308920467)) (node (lf 64327135158341) (lf 9371954890327439704108) (lf 64327135158341) (lf 64327135158341)) (node (lf 16040943787) (lf 1071946881670430756) (lf 16040943787) (lf 16040943787)) (node (lf 3473723) (lf 11140382734) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90119) (lf 3473729) (lf 1071964470836232206) (lf 90119)) (node (lf 64324987297813) (lf 117659287601196) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972254741) (lf 9372080991117006307372) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727060930661) (lf 1130512369261789222) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1543675923) (lf 3482023) (lf 134150351650836) (lf 1543675923)) (node (lf 499739) (lf 131955623329876) (lf 499739) (lf 499739)) (node (lf 6510288981) (lf 8265006136212335362102) (lf 6510288981) (lf 6510288981)) (node (lf 7986913395) (lf 1071984265065775208) (lf 7986913395) (lf 7986913395))) (node (node (lf 1368227) (lf 15033172035) (lf 8781541983078813581350) (lf 1368227)) (node (lf 21475369020) (lf 8265042151815214858270) (lf 21475369020) (lf 21475369020)) (node (lf 794719) (lf 9150539935839179931724) (lf 794719) (lf 794719)) (node (lf 140204310421719) (lf 1044925280483049480) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7181033515) (lf 963880277192015907) (lf 1107994367903793222) (lf 7181033515)) (node (lf 128107668906183) (lf 9150485872852442087464) (lf 128107668906183) (lf 128107668906183)) (node (lf 15369543845) (lf 138004547862536) (lf 15369543845) (lf 15369543845)) (node (lf 1148555359906676926) (lf 1044916484389896204) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 7158066364012550996100) (lf 3539273) (lf 1071984262045827086) (lf 7158066364012550996100)) (node (lf 134702591025301) (lf 138550143057966) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771093) (lf 7527172397661583638574) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104396091565) (lf 138005085356148) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 116558232961156) (lf 3391869) (lf 108861718052886) (lf 116558232961156)) (node (lf 1564827) (lf 138555109113976) (lf 1564827) (lf 1564827)) (node (lf 136904298930377) (lf 7822320312737077985344) (lf 136904298930377) (lf 136904298930377)) (node (lf 68727329300533) (lf 16846340214) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 125906229502117) (lf 900809546275553310) (lf 891820490707484740) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 8265105202209998159902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 9371909876321398472788) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440295513) (lf 129754720993288) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 15906218155) (lf 1135023667417153620) (lf 1062977062656868432) (lf 15906218155)) (node (lf 59928820162573) (lf 9150548923247225389096) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257831) (lf 138001863180302) (lf 15638257831) (lf 15638257831)) (node (lf 3227913) (lf 11140382732) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3408215) (lf 8707601874500905631764) (lf 1105927)) (node (lf 11437512784544503480342) (lf 117659958689846) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103366625961301253300994070) (lf 8855401021365870575662) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584210991) (lf 13154345028) (lf 7584210991) (lf 7584210991))) (node (node (lf 963857191810515078) (lf 11275624488) (lf 7231871364596804927524) (lf 963857191810515078)) (node (lf 12953559221) (lf 8264916051025648255006) (lf 12953559221) (lf 12953559221)) (node (lf 679963) (lf 9150593972437638709312) (lf 679963) (lf 679963)) (node (lf 136905641205973) (lf 108856348885000) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88859811120685952352403462) (lf 1135014319756378152) (lf 1507408) (lf 88859811120685952352403462)) (node (lf 118210990497927) (lf 7822194198753371848744) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990885) (lf 9150666047623862812768) (lf 1990885) (lf 1990885)) (node (lf 1121531563521933528) (lf 127550328799240) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11745452199) (lf 98966650126366) (lf 135255500439656) (lf 11745452199)) (node (lf 7449747471) (lf 8264952087519248678956) (lf 7449747471) (lf 7449747471)) (node (lf 108807751488355205487820872) (lf 101165002088468) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522847) (lf 1071984262045827084) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4899282953) (lf 3539297) (lf 8707745989688981749780) (lf 4899282953)) (node (lf 9076653869361651826838) (lf 116561655005256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 9150449850652492824628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1974385) (lf 138003205521488) (lf 1974385) (lf 1974385))) (node (node (lf 1269899) (lf 12885450816) (lf 118758262374436) (lf 1269899)) (node (lf 8523341855) (lf 9150395795362336374814) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956932425629850) (lf 9150539933640156676168) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69827109511271) (lf 9932275720) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1333122667058085896) (lf 963877534721294388) (lf 16376070260) (lf 1333122667058085896)) (node (lf 48933166964745) (lf 7379517376979811090472) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258181) (lf 137999849668616) (lf 7047258181) (lf 7047258181)) (node (lf 114852565098911132447113276) (lf 15838576648) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1974465) (lf 109962437656616) (lf 1974465) (lf 1974465)) (node (lf 62128917192777) (lf 8265060173910305767468) (lf 62128917192777) (lf 62128917192777)) (node (lf 9150666052579048063176) (lf 1044920335768289302) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457327) (lf 101166075904014) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1062958370958917646) (lf 1204357)) (node (lf 11363716799950764670996) (lf 138550008840236) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 102762089264516544363790356) (lf 7527091332868290822190) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68726792429613) (lf 1130533259983028262) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12013723795) (lf 3277173) (lf 8707610882799672016918) (lf 12013723795)) (node (lf 516123) (lf 123159664394326) (lf 516123) (lf 516123)) (node (lf 6510288969) (lf 9371846809433940754486) (lf 6510288969) (lf 6510288969)) (node (lf 16443662515) (lf 1130537662727225452) (lf 16443662515) (lf 16443662515))) (node (node (lf 29140078370853) (lf 16107724912) (lf 1071947978161913894) (lf 29140078370853)) (node (lf 1597507) (lf 9371846796239801221150) (lf 1597507) (lf 1597507)) (node (lf 8523604055) (lf 8855446073854818779212) (lf 8523604055) (lf 8523604055)) (node (lf 140204310323383) (lf 101166210138120) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11745452171) (lf 1117002671837872200) (lf 8707908146763358076998) (lf 11745452171)) (node (lf 127556839325892) (lf 7896125290236420390952) (lf 127556839325892) (lf 127556839325892)) (node (lf 7986815079) (lf 138005084798984) (lf 7986815079) (lf 7986815079)) (node (lf 3195139) (lf 1044917583901540364) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3408207) (lf 15972810766) (lf 2483101701)) (node (lf 6936804533563976614036) (lf 112162266251316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8117540287063797563540) (lf 9371846805035894243374) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 130307497500845) (lf 2056376) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237015) (lf 3506557) (lf 1071939182068891670) (lf 1237015)) (node (lf 2056371) (lf 6715371534432717832222) (lf 2056371) (lf 2056371)) (node (lf 1117015867454570696) (lf 8265060184905422045248) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 112434676557187077582258228) (lf 91262015340552) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 8412490009117514285188) (lf 1080950779504255006) (lf 13154844740) (lf 8412490009117514285188)) (node (lf 125908377247941) (lf 9371909846634584522782) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401323098192) (lf 9371954912317672259668) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1693419988264484952) (lf 107757508788232) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 15906349229) (lf 1144031961552699459) (lf 15838576720) (lf 15906349229)) (node (lf 130305886871749) (lf 9371954888128416448552) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781959) (lf 16844980238) (lf 16577781959) (lf 16577781959)) (node (lf 3195149) (lf 129754720993292) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 882806691967041556) (lf 4764803079)) (node (lf 105015777091735) (lf 138550679928886) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748167) (lf 8855446057362144362542) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192090799) (lf 972886381565771846) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7896026205551422750854) (lf 13087637548) (lf 8781397866791225835556) (lf 7896026205551422750854)) (node (lf 16980091053) (lf 7084333437505344225310) (lf 16980091053) (lf 16980091053)) (node (lf 1810635) (lf 9298239982621621616704) (lf 1810635) (lf 1810635)) (node (lf 139104664461493) (lf 130849265795080) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 127005875298439) (lf 1008900880973791267) (lf 1098997068683182168) (lf 127005875298439)) (node (lf 1035937878814244998) (lf 9150359772062875484200) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990887) (lf 9372063005305799114848) (lf 1990887) (lf 1990887)) (node (lf 1121531562716496056) (lf 135247849717768) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1071961176664260774) (lf 112160789856286) (lf 135256305746036) (lf 1071961176664260774)) (node (lf 12322848423588385046542) (lf 9371765739143089799212) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 108807751488355205487591464) (lf 972862741596012564) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260709) (lf 738671705165299726) (lf 3260709) (lf 3260709)))) (node (node (node (lf 42334217674763) (lf 3342691) (lf 108861583835156) (lf 42334217674763)) (node (lf 136901614297269) (lf 136352864600136) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287348821) (lf 7896107282434980642868) (lf 53332287348821) (lf 53332287348821)) (node (lf 62129722695761) (lf 138004682096720) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10551960982613777399822) (lf 13423370312) (lf 129753378816036) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 7527091324072197799966) (lf 12819292319) (lf 12819292319)) (node (lf 8389402717) (lf 9298122893429356281928) (lf 8389402717) (lf 8389402717)) (node (lf 69826975031351) (lf 891795194289242120) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15637749927) (lf 1144014371850010678) (lf 108864805060676) (lf 15637749927)) (node (lf 44535120437257) (lf 7379562412976084877352) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 107762541953032) (lf 7852564549) (lf 7852564549)) (node (lf 1139548161054572732) (lf 91262015356940) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3557187603) (lf 123156577386536) (lf 3557187603) (lf 3557187603)) (node (lf 14430150867) (lf 8855392013067104190508) (lf 14430150867) (lf 14430150867)) (node (lf 9150666052579047833768) (lf 10403102742) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424565) (lf 1071946878649925646) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 118753162035214) (lf 1204359)) (node (lf 99517816152213) (lf 105564793733166) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530437) (lf 7379562416274619760686) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104396091627) (lf 138001864130628) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3556941843) (lf 3309943) (lf 1062950677196406806) (lf 3556941843)) (node (lf 94905178124558540946620442) (lf 139652339056726) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 119311441764553) (lf 8265105215404137693238) (lf 119311441764553) (lf 119311441764553)) (node (lf 2007157) (lf 1130537662861443182) (lf 2007157) (lf 2007157))) (node (node (lf 88253503491431971867082756) (lf 16912769148) (lf 8707908129171172032550) (lf 88253503491431971867082756)) (node (lf 680003) (lf 8855355976573503766558) (lf 680003) (lf 680003)) (node (lf 8523603999) (lf 9150666036628746534988) (lf 8523603999) (lf 8523603999)) (node (lf 9372063017957968363702) (lf 1062940778772611080) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1417261) (lf 954875276826345539) (lf 129755660517446) (lf 1417261)) (node (lf 1663051) (lf 9371864816135868874792) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 2056200) (lf 7449927751) (lf 7449927751)) (node (lf 3350935) (lf 90165322481676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 675621313334919188) (lf 4630618117)) (node (lf 9002857884217955877012) (lf 131953475846196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834291348) (lf 9150503890549486485550) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8855504637150434525356) (lf 1130531062973005892) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5838921751) (lf 3408255) (lf 8707836062781040951318) (lf 5838921751)) (node (lf 9224227824150015983770) (lf 7895963155152276619294) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761931) (lf 8265096213702441074752) (lf 761931) (lf 761931)) (node (lf 136905641320661) (lf 118753161478152) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 30239724216359) (lf 878296496611885096) (lf 1062958376059502662) (lf 30239724216359)) (node (lf 7822338331541218279556) (lf 9371954882630858309662) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843877) (lf 9372081013107238862932) (lf 843877) (lf 843877)) (node (lf 136905775554745) (lf 13153894408) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 25841409253391) (lf 1144046257687216240) (lf 129756868477016) (lf 25841409253391)) (node (lf 129756131049668) (lf 9298275998224501112872) (lf 129756131049668) (lf 129756131049668)) (node (lf 1908841) (lf 138004682096654) (lf 1908841) (lf 1908841)) (node (lf 3211535) (lf 108857020432396) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617434119) (lf 3539291) (lf 1044936278552674324) (lf 2617434119)) (node (lf 100617327796375) (lf 116561118134336) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 9150666020136072118318) (lf 135804250415303) (lf 135804250415303)) (node (lf 140203773485231) (lf 1130533262130511942) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5972860937) (lf 12080930868) (lf 12349374500) (lf 5972860937)) (node (lf 4362592303) (lf 8855220868584682405918) (lf 4362592303) (lf 4362592303)) (node (lf 1827019) (lf 8265060189303468556360) (lf 1827019) (lf 1827019)) (node (lf 9298276040563618513076) (lf 747678904554258440) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8486322021408760414342) (lf 954858784151855150) (lf 1071984267011932264) (lf 8486322021408760414342)) (node (lf 44535120453701) (lf 8264925063722461151272) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925315) (lf 16844423176) (lf 1925315) (lf 1925315)) (node (lf 2072827) (lf 1071975465952673800) (lf 2072827) (lf 2072827))) (node (node (lf 1581231) (lf 131951999451166) (lf 1581231) (lf 1581231)) (node (lf 6510223437) (lf 8265006130714777223212) (lf 6510223437) (lf 6510223437)) (node (lf 136904835915977) (lf 10403086356) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211559) (lf 1044916484389896206) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1207006484530044938) (lf 3342697) (lf 1071938082557263892) (lf 1207006484530044938)) (node (lf 864792845495992488) (lf 117661435084876) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 53332287348809) (lf 9371864822732938641460) (lf 53332287348809) (lf 53332287348809)) (node (lf 1657386792662138960) (lf 1269840) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1843359) (lf 14228414548) (lf 972878685722574886) (lf 1843359)) (node (lf 17114325151) (lf 8855256897381701435422) (lf 17114325151) (lf 17114325151)) (node (lf 15101305045) (lf 9298167929425630068808) (lf 15101305045) (lf 15101305045)) (node (lf 136905775538391) (lf 1062931982679457800) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 128105521160357) (lf 963877535526600768) (lf 13153992772) (lf 128105521160357)) (node (lf 57730333810761) (lf 8855301938875533361192) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443580645) (lf 138001997414408) (lf 16443580645) (lf 16443580645)) (node (lf 14093884496544902529118) (lf 127550328258572) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12148170899) (lf 139649252048936) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 8855446056262632734764) (lf 16309182611) (lf 16309182611)) (node (lf 15906726091) (lf 891802896575283236) (lf 15906726091) (lf 15906726091)) (node (lf 3506487) (lf 972868784883023886) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 1044953867785797646) (lf 1335435)) (node (lf 103916265447573) (lf 117659421818926) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007239381) (lf 8265006131814288850990) (lf 134705007239381) (lf 134705007239381)) (node (lf 130307900154029) (lf 127555698122856) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5704687637) (lf 3539321) (lf 891795194960723990) (lf 5704687637)) (node (lf 1548443) (lf 139653010145376) (lf 1548443) (lf 1548443)) (node (lf 136903762043081) (lf 9298167919530025418806) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727597867093) (lf 15973179502) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88255274414894044026257412) (lf 17046683715) (lf 129753513033766) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 8265096195010743402526) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 8265105231896812109908) (lf 14967038111) (lf 14967038111)) (node (lf 9372058511608756486326) (lf 108863999754248) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 11068532857727317475340) (lf 1144026468625399884) (lf 1062968266563715152) (lf 11068532857727317475340)) (node (lf 1053954476615417994) (lf 9150539916047970631720) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 6912794663) (lf 138004547862540) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 882796790993436684) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 8781325800401094754324) (lf 11074183301)) (node (lf 11437260579116744491030) (lf 105565330604086) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 65426915254295) (lf 8265096203806836424750) (lf 65426915254295) (lf 65426915254295)) (node (lf 1957999) (lf 1130537660042870852) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488007) (lf 3539327) (lf 127553416003606) (lf 100615985488007)) (node (lf 8389140541) (lf 9371702681051725103134) (lf 8389140541) (lf 8389140541)) (node (lf 1007711) (lf 8265105220901695832128) (lf 1007711) (lf 1007711)) (node (lf 134706483601589) (lf 90162369511432) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 56628540203047) (lf 918826693899681832) (lf 127555697705040) (lf 56628540203047)) (node (lf 1630279) (lf 9372062969021915398174) (lf 1630279) (lf 1630279)) (node (lf 942147) (lf 9371954913417183887446) (lf 942147) (lf 942147)) (node (lf 136905641238745) (lf 1062958370958917640) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11142328850567594852390) (lf 1144052854756982908) (lf 8781713156148537688168) (lf 11142328850567594852390)) (node (lf 5436432455) (lf 8264925065921484406828) (lf 5436432455) (lf 5436432455)) (node (lf 66528037642313) (lf 2056206) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408159) (lf 127550328799244) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3440993) (lf 12349243412) (lf 13355901063)) (node (lf 7010591510958326464662) (lf 136352327729216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 7822284277342989189172) (lf 135804116066455) (lf 135804116066455)) (node (lf 1080995317913796782) (lf 13288824902) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 153937533632520) (lf 12214362166) (lf 8781541981979301953572) (lf 153937533632520)) (node (lf 4228309023) (lf 7822230222052832739358) (lf 4228309023) (lf 4228309023)) (node (lf 2056403) (lf 9371864833728054919240) (lf 2056403) (lf 2056403)) (node (lf 9298276040562678857908) (lf 81369229328392) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 57727112241189) (lf 1144009971319988270) (lf 1071986466035187820) (lf 57727112241189)) (node (lf 48933703852103) (lf 7084360464600666636328) (lf 48933703852103) (lf 48933703852103)) (node (lf 8929278100447367282850) (lf 85222217662472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2072701) (lf 1071984262045827080) (lf 2072701) (lf 2072701))) (node (node (lf 1581229) (lf 94569274638376) (lf 1581229) (lf 1581229)) (node (lf 7584096337) (lf 7527172396562072010796) (lf 7584096337) (lf 7584096337)) (node (lf 136904835899561) (lf 101165472858134) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375405) (lf 972859988789870606) (lf 3375405) (lf 3375405)))) (node (node (node (lf 3154239495) (lf 3285391) (lf 8707908119275567382548) (lf 3154239495)) (node (lf 1116998273120764072) (lf 138552156323916) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 5973401673) (lf 8855446060660679245876) (lf 5973401673) (lf 5973401673)) (node (lf 16175194345) (lf 14496784472) (lf 16175194345) (lf 16175194345))) (node (node (lf 319523) (lf 14362001475) (lf 12349390886) (lf 319523)) (node (lf 175926223028284) (lf 8265006123018195828766) (lf 175926223028284) (lf 175926223028284)) (node (lf 16980353237) (lf 9372081006510169096264) (lf 16980353237) (lf 16980353237)) (node (lf 140204444672183) (lf 101166075904008) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3154485291) (lf 918844280247222339) (lf 129755526299716) (lf 3154485291)) (node (lf 99135754527527676485877828) (lf 7822320299542938452008) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676933) (lf 118757658394632) (lf 15906676933) (lf 15906676933)) (node (lf 115457101795695841518534718) (lf 738671705165299724) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8929043885775664726162) (lf 105564659515436) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 46734814781461) (lf 9150666019036560490540) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224444023324234301610) (lf 11007123492) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3350935) (lf 127555697704974) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 108857020432398) (lf 77978150488493595035746308)) (node (lf 11363464594523139899412) (lf 123156845821996) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 51132995510293) (lf 7527082325669036064814) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727060930637) (lf 137999850012710) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5570224147) (lf 3539313) (lf 6125057705276382412822) (lf 5570224147)) (node (lf 1007677) (lf 136353669906516) (lf 1007677) (lf 1007677)) (node (lf 5973385289) (lf 8855301946572114755638) (lf 5973385289) (lf 5973385289)) (node (lf 7852679251) (lf 1130534363923857512) (lf 7852679251) (lf 7852679251))) (node (node (lf 1400995) (lf 15033983072) (lf 972868784883367974) (lf 1400995)) (node (lf 1581247) (lf 8855337962174994251806) (lf 1581247) (lf 1581247)) (node (lf 8523620447) (lf 8265105227498765598796) (lf 8523620447) (lf 8523620447)) (node (lf 140204310421687) (lf 1062939679260966920) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11745468587) (lf 963880282359513160) (lf 13288210502) (lf 11745468587)) (node (lf 128107668906181) (lf 9298059825442386935848) (lf 128107668906181) (lf 128107668906181)) (node (lf 9003074085041038983332) (lf 130852286480392) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9408965512754617893054) (lf 9932275724) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1089541) (lf 3391821) (lf 15570108430) (lf 1089541)) (node (lf 103915996881045) (lf 139649654702126) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007206597) (lf 7896107279136445759534) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057627309) (lf 1507355) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 116560313360530) (lf 3416479) (lf 972859988790345750) (lf 116560313360530)) (node (lf 2056383) (lf 139654620758136) (lf 2056383) (lf 2056383)) (node (lf 1008925627905638600) (lf 7896107289032050409536) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 68727329169461) (lf 939622408) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 125906229436549) (lf 918841536971112478) (lf 107764488208452) (lf 125906229436549)) (node (lf 117111747322053) (lf 8855401012569777553438) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348696) (lf 8855446078252865290324) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528306077785) (lf 130854232637448) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 130303739125925) (lf 1144030866671910996) (lf 1071984262045827152) (lf 130303739125925)) (node (lf 59928551661581) (lf 8855446054063609479208) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 108862053597198) (lf 16577847527) (lf 16577847527)) (node (lf 3293449) (lf 107764488110092) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 90169885884436) (lf 1006706695)) (node (lf 101717107957927) (lf 123157516910646) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 9150548926545760272430) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7449960495) (lf 16845930564) (lf 7449960495) (lf 7449960495))) (node (node (lf 963870386419851410) (lf 13087604776) (lf 7305658340891777351716) (lf 963870386419851410)) (node (lf 16980123837) (lf 9150359766565317345310) (lf 16980123837) (lf 16980123837)) (node (lf 104576584825608356753915930) (lf 9298167925027583557696) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641205941) (lf 5368823816) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 100617059377319) (lf 1144006675268616232) (lf 1044953873154637912) (lf 100617059377319)) (node (lf 127007083520135) (lf 7895981175048344272936) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876163) (lf 9298240000213807661152) (lf 1876163) (lf 1876163)) (node (lf 1121531563521933496) (lf 129749620490248) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 16040452267) (lf 100066161770526) (lf 130857722298476) (lf 16040452267)) (node (lf 5033746447) (lf 9297969755648862617644) (lf 5033746447) (lf 5033746447)) (node (lf 108807751488355205487820840) (lf 101165472841748) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178789) (lf 15838576652) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205152082650513412) (lf 3162467) (lf 107762072190996) (lf 9740205152082650513412)) (node (lf 9076653868811560468630) (lf 117661166649416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 9298023803242437673012) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 62129856946281) (lf 138004279394384) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1302559) (lf 13087801408) (lf 8707908128071660404772) (lf 1302559)) (node (lf 12953575607) (lf 9297969747952281223198) (lf 12953575607) (lf 12953575607)) (node (lf 1810525) (lf 9371900862525073948744) (lf 1810525) (lf 1810525)) (node (lf 69827109511255) (lf 738672804676943880) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1333122667058069512) (lf 1116999922052169780) (lf 16510287990) (lf 1333122667058069512)) (node (lf 57729259986953) (lf 7896026211044618059816) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 12349300744) (lf 7047258149) (lf 7047258149)) (node (lf 139104664527037) (lf 15972810760) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1080969475363537064) (lf 112161460944936) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 12396716473473078755400) (lf 9371864818334892130348) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9150666052579048063144) (lf 1130533258909286422) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3506479) (lf 891802890870751246) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1071965570347876366) (lf 1335429)) (node (lf 101716973740197) (lf 139649520484396) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 7896026214343152943150) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68726792233005) (lf 1071947981182058534) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 3309941) (lf 891813891356016662) (lf 14161207443)) (node (lf 1007679) (lf 131955757547606) (lf 1007679) (lf 1007679)) (node (lf 8120967257) (lf 7896125297933001785398) (lf 8120967257) (lf 8120967257)) (node (lf 16577880275) (lf 15838961772) (lf 16577880275) (lf 16577880275))) (node (node (lf 24741763391493) (lf 16644333688) (lf 11140726822) (lf 24741763391493)) (node (lf 565315) (lf 7822338308443889827870) (lf 565315) (lf 565315)) (node (lf 6376054815) (lf 9150593979034708475980) (lf 6376054815) (lf 6376054815)) (node (lf 140204310192311) (lf 91264834125832) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15772016811) (lf 1135017070347386952) (lf 8781695123058330501190) (lf 15772016811)) (node (lf 1044953874296258756) (lf 8265060171711282511912) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7047274567) (lf 135250333057032) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 747687700647411724) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3457359) (lf 6124994653782087483412) (lf 4630585349)) (node (lf 9002857885867424759972) (lf 116560312827956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406036) (lf 7822338317239982850094) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104127393965) (lf 1130512371275055172) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2080563207) (lf 3539325) (lf 1107967979624726550) (lf 2080563207)) (node (lf 1400987) (lf 7084306415907579953182) (lf 1400987) (lf 1400987)) (node (lf 1117015867454554312) (lf 8855355995265201438784) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 112434528969722038816768052) (lf 12348129288) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 8412526037914533249156) (lf 1134993975838007326) (lf 108863999836230) (lf 8412526037914533249156)) (node (lf 117111747289221) (lf 8855446048566051340318) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321433) (lf 9150666041026793046100) (lf 15101321433) (lf 15101321433)) (node (lf 1693419988130267224) (lf 972885277557686280) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 130304812884133) (lf 1144037461594194016) (lf 15972810832) (lf 130304812884133)) (node (lf 130306960629957) (lf 9150666016837537234984) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781927) (lf 127553751547918) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 1507340) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543626759) (lf 3391835) (lf 891813891221798932) (lf 1543626759)) (node (lf 101717107859607) (lf 139650191573046) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 9150593962542034059310) (lf 119311441748119) (lf 119311441748119)) (node (lf 140203907735783) (lf 1130522267014070342) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1543675913) (lf 11678277678) (lf 91270471270436) (lf 1543675913)) (node (lf 1135012671898681516) (lf 7527055295275178770462) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 2056413) (lf 9372026958916594040896) (lf 2056413) (lf 2056413)) (node (lf 139104664330421) (lf 114696) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6715398561535624495238) (lf 1080971124496269356) (lf 1108004267937939544) (lf 6715398561535624495238)) (node (lf 8486466154191170060422) (lf 7084333443002902364200) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892547) (lf 9372081019704308629600) (lf 1892547) (lf 1892547)) (node (lf 1121530463204868280) (lf 655368) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12953444525) (lf 116558836432926) (lf 12953444525) (lf 12953444525)) (node (lf 12322920488879407054862) (lf 7527136367765052981292) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 108807751488355205353373736) (lf 1044920335634071572) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309861) (lf 747678904554258446) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1206988890263601156) (lf 3178857) (lf 972858889278717972) (lf 1206988890263601156)) (node (lf 136901614297257) (lf 138551887888456) (lf 136901614297257) (lf 136901614297257)) (node (lf 48934106603593) (lf 9371846808334429126708) (lf 48934106603593) (lf 48934106603593)) (node (lf 13577312605488510992464) (lf 138005084799056) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 86441664369572064459407374) (lf 13691543628) (lf 130852890460196) (lf 86441664369572064459407374)) (node (lf 17114325175) (lf 7822239229252087496734) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 9371909869724328706120) (lf 6241820749) (lf 6241820749)) (node (lf 65427854778423) (lf 82468740972552) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 128105521160359) (lf 900825489529700416) (lf 972885277557784644) (lf 128105521160359)) (node (lf 57730333745221) (lf 7527136365566029725736) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564517) (lf 138001863180296) (lf 7852564517) (lf 7852564517)) (node (lf 1139548160517701820) (lf 108856348885004) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3691405331) (lf 131952670539816) (lf 3691405331) (lf 3691405331)) (node (lf 16309199059) (lf 9150539918246993887276) (lf 16309199059) (lf 16309199059)) (node (lf 9150666052578913616040) (lf 16845553686) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522869) (lf 11006148622) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 127550328799246) (lf 1335431)) (node (lf 134702322573477) (lf 109962840309806) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771155) (lf 7527136368864564609070) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507057873101) (lf 138001998348358) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5704425491) (lf 3424633) (lf 12349259798) (lf 5704425491)) (node (lf 1564861) (lf 131956428636256) (lf 1564861) (lf 1564861)) (node (lf 136903762043093) (lf 9150548930943806783542) (lf 136903762043093) (lf 136903762043093)) (node (lf 68727597867123) (lf 1108016360619688046) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88255274414894044227608610) (lf 16912449603) (lf 8781695105466144456742) (lf 88255274414894044227608610)) (node (lf 1614019) (lf 9150503881753393463326) (lf 1614019) (lf 1614019)) (node (lf 15101321431) (lf 9298239989218691383372) (lf 15101321431) (lf 15101321431)) (node (lf 9372063017957968232630) (lf 1071947978161569800) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 59926403915789) (lf 1080976073842098252) (lf 130855172161606) (lf 59926403915789)) (node (lf 630859) (lf 7896161319033439420456) (lf 630859) (lf 630859)) (node (lf 7449927719) (lf 90170355646476) (lf 7449927719) (lf 7449927719)) (node (lf 3416479) (lf 1044925280483049484) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483200005) (lf 3293521) (lf 7969669061156398088212) (lf 2483200005)) (node (lf 9002857885867424645268) (lf 136351522422836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 9298077843139431333934) (lf 1761367) (lf 1761367)) (node (lf 9298240007368015970476) (lf 1130533261996294212) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 47832447049751) (lf 3441023) (lf 8781623039076013375510) (lf 47832447049751)) (node (lf 1548349) (lf 8264898036627138740254) (lf 1548349) (lf 1548349)) (node (lf 1007709) (lf 8855392024062220468288) (lf 1007709) (lf 1007709)) (node (lf 136905641320629) (lf 127550328242184) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 25841275035655) (lf 783718705078321192) (lf 1071965575314260038) (lf 25841275035655)) (node (lf 8412634141899923931268) (lf 9150666011339979096094) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942181) (lf 8855446079352376918102) (lf 942181) (lf 942181)) (node (lf 136905775456473) (lf 108857020432392) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 61026049810471) (lf 1144046255204073539) (lf 130856380121176) (lf 61026049810471)) (node (lf 129757137707210) (lf 9372062974519473537064) (lf 129757137707210) (lf 129757137707210)) (node (lf 62129454227529) (lf 138005084798990) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375385) (lf 1044943972181000204) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 1062950677062189076) (lf 4764917767)) (node (lf 135801968418967) (lf 117660629778496) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441649815) (lf 9372026949020989390894) (lf 119311441649815) (lf 119311441649815)) (node (lf 140203773452463) (lf 1071965573368102982) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 153933104447496) (lf 12080144436) (lf 7305793448880598712356) (lf 153933104447496)) (node (lf 4362592287) (lf 9297942726354516951070) (lf 4362592287) (lf 4362592287)) (node (lf 2056415) (lf 8855355999663247949896) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618382004) (lf 101165002031112) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8486322024707295297670) (lf 1008901980485435427) (lf 1099005864776204392) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 8855220874082240544808) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925283) (lf 10401988616) (lf 1925283) (lf 1925283)) (node (lf 2089211) (lf 1098997064119549960) (lf 2089211) (lf 2089211))) (node (node (lf 16174817455) (lf 136350046027806) (lf 16174817455) (lf 16174817455)) (node (lf 7583965261) (lf 8855301941074556616748) (lf 7583965261) (lf 7583965261)) (node (lf 136904835915945) (lf 9933119508) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309863) (lf 1071938082556772366) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1207006484530044932) (lf 3195245) (lf 9932767252) (lf 1207006484530044932)) (node (lf 9150449853405433594024) (lf 123158993305676) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 66526963769431) (lf 9371900851529957670964) (lf 66526963769431) (lf 66526963769431)) (node (lf 1657386792527921232) (lf 2056272) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1843393) (lf 14227767363) (lf 1044936279760633894) (lf 1843393)) (node (lf 9371810785588483047582) (lf 9297978755151535980574) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101305037) (lf 9298239987019668127816) (lf 15101305037) (lf 15101305037)) (node (lf 136905775538359) (lf 1071939182068416520) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 15637881001) (lf 1008911876090232867) (lf 8560262135479863541828) (lf 15637881001)) (node (lf 48933703852041) (lf 9150449844055423057960) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241477) (lf 10402529288) (lf 15638241477) (lf 15638241477)) (node (lf 14093884496544902529086) (lf 130849265795084) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 16308936883) (lf 95669054717996) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 9150593961442522431532) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 15906726059) (lf 972867689868099620) (lf 15906726059) (lf 15906726059)) (node (lf 3359035) (lf 1044926379994693646) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597579) (lf 3342663) (lf 1071975465952673806) (lf 1597579)) (node (lf 134702859493557) (lf 123156980039726) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510599237781) (lf 8855301942174068244526) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104396091621) (lf 129754720993307) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136283283) (lf 3187075) (lf 7969885235038023893014) (lf 117110136283283)) (node (lf 2056381) (lf 136355548954736) (lf 2056381) (lf 2056381)) (node (lf 123709622493385) (lf 9371954895824997842998) (lf 123709622493385) (lf 123709622493385)) (node (lf 68727597867061) (lf 15972917358) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99517413531813) (lf 17047249022) (lf 130853024677926) (lf 99517413531813)) (node (lf 1613893) (lf 8855392005370522796062) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 8855401042256591503444) (lf 17114587295) (lf 17114587295)) (node (lf 2039929) (lf 12348686344) (lf 2039929) (lf 2039929))) (node (node (lf 11068532865973856059404) (lf 963886874261880899) (lf 1098997064119550032) (lf 11068532865973856059404)) (node (lf 1679437) (lf 9298113868637915480104) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 2056204) (lf 16040927463) (lf 16040927463)) (node (lf 3383707) (lf 891803990382395404) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 82473304375316) (lf 13221666949)) (node (lf 11437512784544503578662) (lf 109963377180726) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 65426781003847) (lf 8855392014166615818286) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826572574823) (lf 1130538759554515012) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 118208171532423) (lf 10940039198) (lf 9003074039953478221846) (lf 118208171532423)) (node (lf 4094074925) (lf 7084324430306089467934) (lf 4094074925) (lf 4094074925)) (node (lf 778267) (lf 8855401031261475225664) (lf 778267) (lf 778267)) (node (lf 139104933028069) (lf 91262015356936) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88858040197222780681601030) (lf 918841537642201128) (lf 129754720993360) (lf 88858040197222780681601030)) (node (lf 5839069255) (lf 7084324435803647606824) (lf 5839069255) (lf 5839069255)) (node (lf 106994141370981130044981282) (lf 9150666042126304673878) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905641238713) (lf 1071965570347876360) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11142328842320922066958) (lf 92369580261406) (lf 129757942218856) (lf 11142328842320922066958)) (node (lf 7449747527) (lf 9150368781461153497132) (lf 7449747527) (lf 7449747527)) (node (lf 66528037642281) (lf 698140415546802196) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440927) (lf 130849266335756) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 7305793440084505690132) (lf 13356032135)) (node (lf 9076653869361651925158) (lf 138551351017536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 7896071253637961613364) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144046262788374702) (lf 13288562758) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 253979) (lf 13087719478) (lf 108862657576996) (lf 253979)) (node (lf 8523341879) (lf 7896017198347805163550) (lf 8523341879) (lf 8523341879)) (node (lf 1728667) (lf 7896161336625625464904) (lf 1728667) (lf 1728667)) (node (lf 2023543) (lf 1044916484389896200) (lf 2023543) (lf 2023543))) (node (node (lf 57727112241161) (lf 900818892459933748) (lf 15839199340) (lf 57727112241161)) (node (lf 57729796874311) (lf 7527082322370501181480) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876069) (lf 90170355646472) (lf 1876069) (lf 1876069)) (node (lf 14020088513050675347516) (lf 1099005860212703240) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1974445) (lf 95668786282536) (lf 1974445) (lf 1974445)) (node (lf 53331750395977) (lf 7822320301741961707564) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905372803273) (lf 882790749182656534) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391789) (lf 1071939182068416526) (lf 3391789) (lf 3391789)))) (node (node (node (lf 3154370575) (lf 3375473) (lf 8781695095570539806740) (lf 3154370575)) (node (lf 516157) (lf 139651667968076) (lf 516157) (lf 516157)) (node (lf 8120901719) (lf 9298167918430513791028) (lf 8120901719) (lf 8120901719)) (node (lf 16175177961) (lf 14496522328) (lf 16175177961) (lf 16175177961))) (node (node (lf 352291) (lf 14362894422) (lf 8560172046994641551398) (lf 352291)) (node (lf 175926223028284) (lf 9150449838557864919070) (lf 175926223028284) (lf 175926223028284)) (node (lf 16980353229) (lf 7896161338824648720460) (lf 16980353229) (lf 16980353229)) (node (lf 136905775440087) (lf 882795691481792520) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 3020251147) (lf 918844288233209928) (lf 972886377069412422) (lf 3020251147)) (node (lf 99135164195684672269221896) (lf 7896107275837910876200) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 138003205521416) (lf 15906676901) (lf 15906676901)) (node (lf 1148555360443678942) (lf 882786895388639244) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1482805) (lf 109962706092076) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 9372026947921477763116) (lf 64327135158293) (lf 64327135158293)) (node (lf 1941613) (lf 16845668388) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 1507342) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 1106053) (lf 3522881) (lf 972886377069330446) (lf 1106053)) (node (lf 11363716799950764785700) (lf 131952938975276) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 64327135043605) (lf 8264952088618760306734) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727060930605) (lf 972868789379727398) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10134659219) (lf 3178869) (lf 8707601875600417259542) (lf 10134659219)) (node (lf 516147) (lf 138552693194836) (lf 516147) (lf 516147)) (node (lf 8120901717) (lf 7896107283534492270646) (lf 8120901717) (lf 8120901717)) (node (lf 16577896691) (lf 16846225512) (lf 16577896691) (lf 16577896691))) (node (node (lf 1466531) (lf 16107462768) (lf 1044926379995037734) (lf 1466531)) (node (lf 1581245) (lf 9150485867354883948574) (lf 1581245) (lf 1581245)) (node (lf 6510338079) (lf 8855401037858544992332) (lf 6510338079) (lf 6510338079)) (node (lf 135805995245751) (lf 1071946878649925640) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11611234443) (lf 963880277192015939) (lf 8560262136579375169606) (lf 11611234443)) (node (lf 1044953874296258756) (lf 9371846801737359360040) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1892455) (lf 138004682096648) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 82468740972556) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3490125) (lf 15838576654) (lf 872488965)) (node (lf 134702859460773) (lf 105565196386356) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470204565) (lf 8265042160611307880494) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104127590605) (lf 1507483) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954862087049461892) (lf 3441021) (lf 1044917583902015510) (lf 954862087049461892)) (node (lf 1466539) (lf 139654889193596) (lf 1466539) (lf 1466539)) (node (lf 1117015867454570708) (lf 8265042170506912530496) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 112434676557187077582389332) (lf 81365202731016) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 6641602578041397330052) (lf 954849988058832926) (lf 1044942878038360132) (lf 6641602578041397330052)) (node (lf 125907840344261) (lf 9150548917749667250206) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348688) (lf 9150593983432754987092) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988264583272) (lf 1507336) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12684992677) (lf 1117010368419266646) (lf 1099005860212703312) (lf 12684992677)) (node (lf 100344827939109294114947140) (lf 9150593959243499175976) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911047) (lf 138001997414414) (lf 16040911047) (lf 16040911047)) (node (lf 3326217) (lf 12348686348) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3490135) (lf 7969741118750436147220) (lf 1543577607)) (node (lf 101717107957911) (lf 131953610063926) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511405016791359471638) (lf 9298122879135705120814) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523735087) (lf 108862053679174) (lf 8523735087) (lf 8523735087))) (node (node (lf 963870385950048390) (lf 11544059948) (lf 7969741127546529169444) (lf 963870385950048390)) (node (lf 12685058221) (lf 9297933719155262193694) (lf 12685058221) (lf 12685058221)) (node (lf 1827037) (lf 9371954901322555981888) (lf 1827037) (lf 1827037)) (node (lf 136905641074869) (lf 118753161494536) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 100617059360903) (lf 900827139401121836) (lf 1062968271664152664) (lf 100617059360903)) (node (lf 1035945575462789314) (lf 8264916056523206393896) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876131) (lf 9372026976508780085344) (lf 1876131) (lf 1876131)) (node (lf 1121531563521802424) (lf 130849266335752) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12819226791) (lf 105563719991326) (lf 134156257230956) (lf 12819226791)) (node (lf 7449665551) (lf 7084369473998944649260) (lf 7449665551) (lf 7449665551)) (node (lf 108807456308923179341512744) (lf 101165002874900) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195173) (lf 15972810764) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006739467) (lf 3195235) (lf 891794095449096212) (lf 1006739467)) (node (lf 106115288719541) (lf 123158724870216) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 9371810779537410097204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129856946257) (lf 138004547862608) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10551816850382935736334) (lf 13423108168) (lf 8781695104366632828964) (lf 10551816850382935736334)) (node (lf 17114341567) (lf 9371756724247253647390) (lf 17114341567) (lf 17114341567)) (node (lf 6510321749) (lf 8855401035659521736776) (lf 6510321749) (lf 6510321749)) (node (lf 69827109511223) (lf 747680004065902600) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 11342766245) (lf 1144021519816441908) (lf 891820483728162884) (lf 11342766245)) (node (lf 48933703852101) (lf 8264961092519480180776) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693637) (lf 16845832200) (lf 7315693637) (lf 7315693637)) (node (lf 1139548161054703836) (lf 81365202747404) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1466419) (lf 116559507521576) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 7896161321232462676012) (lf 1728595) (lf 1728595)) (node (lf 8855486620552901755048) (lf 1098963531296833558) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522863) (lf 972867685371379726) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1107994367903711246) (lf 1597573)) (node (lf 101716973740181) (lf 98967723868206) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974708232082422267924) (lf 8264961095818015064110) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 110016382146554406048989228) (lf 11141341222) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7748434236364146507923) (lf 3162487) (lf 101165136740374) (lf 7748434236364146507923)) (node (lf 417835) (lf 136353804124246) (lf 417835) (lf 417835)) (node (lf 8120901705) (lf 8265060179407863906358) (lf 8120901705) (lf 8120901705)) (node (lf 16577880243) (lf 16846258284) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139809902597) (lf 16643981379) (lf 8560262118987189125158) (lf 29139809902597)) (node (lf 581699) (lf 7896125284738862252062) (lf 581699) (lf 581699)) (node (lf 1040479) (lf 9298167931624653324364) (lf 1040479) (lf 1040479)) (node (lf 135805189939383) (lf 972868784883023880) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15771984011) (lf 1144024267454660680) (lf 9003056051943247773766) (lf 15771984011)) (node (lf 127557845983430) (lf 8855355982071061905448) (lf 127557845983430) (lf 127557845983430)) (node (lf 7047274535) (lf 138005219033096) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 882795691481792524) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 828744804740546580) (lf 1409392645)) (node (lf 9002857885867424759956) (lf 117659824472116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9002984002601856041108) (lf 8265060175009817395246) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298240007368016167116) (lf 138001863278660) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3691241495) (lf 3359103) (lf 10066984982) (lf 3691241495)) (node (lf 2056363) (lf 7379454321087469649950) (lf 2056363) (lf 2056363)) (node (lf 778333) (lf 9298077853035035983936) (lf 778333) (lf 778333)) (node (lf 112434676557187076642734132) (lf 108856348868616) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 8412526040113556504708) (lf 1144003926154002462) (lf 972886383511928902) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 9150593953745941037086) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101305049) (lf 9298239993616737894484) (lf 15101305049) (lf 15101305049)) (node (lf 136905775554793) (lf 1044942872669356040) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1062952877763674276) (lf 1135039055815114819) (lf 9003056061838852423768) (lf 1062952877763674276)) (node (lf 1062970472097464516) (lf 9298239969427482083368) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15503777959) (lf 138004279394318) (lf 15503777959) (lf 15503777959)) (node (lf 3293453) (lf 1044942872669356044) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617368583) (lf 3440987) (lf 101165002522644) (lf 2617368583)) (node (lf 135802102669479) (lf 109964048269376) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881991) (lf 9298167915131978907694) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192058031) (lf 1044943975603830854) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5972877333) (lf 11677491246) (lf 1044936279626416164) (lf 5972877333)) (node (lf 1564735) (lf 7895990176750040891422) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 7822338331533634011208) (lf 1810587) (lf 1810587)) (node (lf 134705544077493) (lf 675621309442588680) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8486322024707362447522) (lf 1135014320024813612) (lf 14497022040) (lf 8486322024707362447522)) (node (lf 1035945575395639430) (lf 7379481348182792060968) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892515) (lf 9298276037806919712880) (lf 1892515) (lf 1892515)) (node (lf 1024123) (lf 1044953867785797640) (lf 1024123) (lf 1024123))) (node (node (lf 1433773) (lf 117658348077086) (lf 1433773) (lf 1433773)) (node (lf 12322920488879407022094) (lf 7822284272944942678060) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 136905372803303) (lf 1071941933398343700) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326245) (lf 81369229328398) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1207006482449645572) (lf 3211625) (lf 1044916484390387732) (lf 1207006482449645572)) (node (lf 136902151184565) (lf 139651399532616) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426882133) (lf 7822338320538517733428) (lf 66526426882133) (lf 66526426882133)) (node (lf 1657386792662171752) (lf 138005219033168) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 999903581552459926) (lf 13690830915) (lf 891813892429758502) (lf 999903581552459926)) (node (lf 12819226783) (lf 7896026205547059920926) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 8855446071655795523656) (lf 8389369941) (lf 8389369941)) (node (lf 113038991888536552793096246) (lf 972859988789870600) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12416524453) (lf 900827140743299136) (lf 1044942872669454404) (lf 12416524453)) (node (lf 48933166948361) (lf 7822284270745919422504) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 108856348991496) (lf 6778560549) (lf 6778560549)) (node (lf 9335178535360133824700) (lf 5368823820) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7717969971) (lf 136350717116456) (lf 7717969971) (lf 7717969971)) (node (lf 14295916691) (lf 8265105209906579554348) (lf 14295916691) (lf 14295916691)) (node (lf 7449976939) (lf 747687708499165220) (lf 7449976939) (lf 7449976939)) (node (lf 3359031) (lf 891803990382395406) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 135247849717774) (lf 1597575)) (node (lf 134702322573461) (lf 112161863598126) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530389) (lf 7822284274044454305838) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104127639757) (lf 118759605100632) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3556941829) (lf 3449251) (lf 8560172038198548529174) (lf 3556941829)) (node (lf 1548467) (lf 136354475212896) (lf 1548467) (lf 1548467)) (node (lf 123709622509769) (lf 9371909859828724056118) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329415253) (lf 1130538762373087342) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88255274378863047984037892) (lf 16913031292) (lf 127554489745446) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 9298077834343338311710) (lf 1630403) (lf 1630403)) (node (lf 17114603743) (lf 9372026965513663807564) (lf 17114603743) (lf 17114603743)) (node (lf 9150697582724241866934) (lf 11140382728) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11068316684945203691532) (lf 1117004870861127756) (lf 134153707094086) (lf 11068316684945203691532)) (node (lf 15772262603) (lf 8265096200508301541416) (lf 15772262603) (lf 15772262603)) (node (lf 7986798663) (lf 12349300748) (lf 7986798663) (lf 7986798663)) (node (lf 3449251) (lf 1062939679260966924) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 8559964871516177481748) (lf 4630683653)) (node (lf 1499191) (lf 138550545711156) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 9371864819434403758126) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298226494919463764140) (lf 1071964473856475204) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615985488019) (lf 3473791) (lf 118757322850326) (lf 100615985488019)) (node (lf 4362575925) (lf 8855193846986918133790) (lf 4362575925) (lf 4362575925)) (node (lf 761883) (lf 9150539929242110165056) (lf 761883) (lf 761883)) (node (lf 139104664576213) (lf 98312) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 56628003282983) (lf 900812295390167080) (lf 13289062470) (lf 56628003282983)) (node (lf 8412670170696942895236) (lf 9372026940224896368670) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942187) (lf 9150593984532266614870) (lf 942187) (lf 942187)) (node (lf 136905775456441) (lf 972886377069330440) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 61026049777679) (lf 1144050655733727352) (lf 134154915053656) (lf 61026049777679)) (node (lf 1062970472097464516) (lf 7084333445201925619756) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 66527500738633) (lf 138005219033102) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424537) (lf 1071965570347876364) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 1071957876316946452) (lf 4765048839)) (node (lf 105015642742935) (lf 123158187999296) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 9372062977818008420398) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144046262788374758) (lf 1130534361642156102) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 153937533648916) (lf 13087703092) (lf 8560172045895129923620) (lf 153937533648916)) (node (lf 8523358271) (lf 9371729702649489375262) (lf 8523358271) (lf 8523358271)) (node (lf 1826971) (lf 9150503904843137646664) (lf 1826971) (lf 1826971)) (node (lf 9150688575524852891828) (lf 882786895388639240) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1384489) (lf 1080959579020197934) (lf 1108013064030961768) (lf 1384489)) (node (lf 57729259987013) (lf 9150368779262130241576) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 16844439560) (lf 1990851) (lf 1990851)) (node (lf 2056435) (lf 14496235528) (lf 2056435) (lf 2056435))) (node (node (lf 1974447) (lf 138549069316126) (lf 1974447) (lf 1974447)) (node (lf 6510223433) (lf 9150449846254446313516) (lf 6510223433) (lf 6510223433)) (node (lf 136905372803301) (lf 16845537300) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326247) (lf 891795194289242126) (lf 3326247) (lf 3326247)))) (node (node (node (lf 3154239499) (lf 3244397) (lf 8560262109091584475156) (lf 3154239499)) (node (lf 1116998273120780468) (lf 131955086458956) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510288983) (lf 8855401024664405458996) (lf 6510288983) (lf 6510288983)) (node (lf 132507192107241) (lf 1044953871208480856) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15033958558) (lf 14228676692) (lf 1062950678270148646) (lf 15033958558)) (node (lf 1581121) (lf 7379562407478526738462) (lf 1581121) (lf 1581121)) (node (lf 16980386013) (lf 9372026963314640552008) (lf 16980386013) (lf 16980386013)) (node (lf 140204444672231) (lf 10066509832) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1044936279962468516) (lf 1144019869408149568) (lf 118760409858116) (lf 1044936279962468516)) (node (lf 57729796874249) (lf 9371810772940340330536) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 16844980232) (lf 15638241445) (lf 15638241445)) (node (lf 14093884496544902398014) (lf 114700) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 16308953267) (lf 98967589650476) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 9298167914032467279916) (lf 1744981) (lf 1744981)) (node (lf 16040943819) (lf 1044925283906158628) (lf 16040943819) (lf 16040943819)) (node (lf 3391803) (lf 1071947978161569806) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335443) (lf 3375433) (lf 14496235534) (lf 1335443)) (node (lf 101716973625493) (lf 131953073193006) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771141) (lf 9150449847353957941294) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057823949) (lf 138004548485228) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117110136283269) (lf 3219847) (lf 8560181045397803286550) (lf 117110136283269)) (node (lf 1564851) (lf 138554572243056) (lf 1564851) (lf 1564851)) (node (lf 136904298930389) (lf 9372080996614564446262) (lf 136904298930389) (lf 136904298930389)) (node (lf 66528305913909) (lf 16846274670) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 125906229469349) (lf 783713201077731358) (lf 134151559610406) (lf 125906229469349)) (node (lf 46734412161093) (lf 9150539910550412492830) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 9150548947436481200212) (lf 1843297) (lf 1843297)) (node (lf 66528440393833) (lf 118759604551688) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11068532865973856010252) (lf 963886881576763476) (lf 1108004263508508752) (lf 11068532865973856010252)) (node (lf 59928820162629) (lf 8265105207707556298792) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577798375) (lf 90170355646478) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 972868784883023884) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 6125057704176870785044) (lf 13221798021)) (node (lf 11437512784544503578646) (lf 112162400469046) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65426780905495) (lf 9298113871936450363438) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523751535) (lf 13153894427) (lf 8523751535) (lf 8523751535))) (node (node (lf 118209782210711) (lf 10603749406) (lf 129752439291926) (lf 118209782210711)) (node (lf 8389107765) (lf 7527046288075924013086) (lf 8389107765) (lf 8389107765)) (node (lf 680011) (lf 9150548936441364922432) (lf 680011) (lf 680011)) (node (lf 139104933028053) (lf 12348145672) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88859811084653856798556166) (lf 1080956280485314600) (lf 130854232637520) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 7379472340983537303592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 9372026971011221946454) (lf 1892581) (lf 1892581)) (node (lf 136905641107641) (lf 13288128520) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11142328850567594852366) (lf 94568603549726) (lf 130857453863016) (lf 11142328850567594852366)) (node (lf 5436399631) (lf 7084360466799689891884) (lf 5436399631) (lf 5436399631)) (node (lf 62129453998121) (lf 738675560972320788) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473695) (lf 655372) (lf 3473695) (lf 3473695)))) (node (node (node (lf 108862792450183) (lf 3490145) (lf 882786896194338836) (lf 108862792450183)) (node (lf 9076653869361651925142) (lf 139650862661696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 8265006135112823734324) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144046262788341934) (lf 16845946950) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1302683) (lf 12885426211) (lf 11006509092) (lf 1302683)) (node (lf 4228243487) (lf 8264952079822667284510) (lf 4228243487) (lf 4228243487)) (node (lf 2056395) (lf 8265096218100487585864) (lf 2056395) (lf 2056395)) (node (lf 66528440377431) (lf 1062930883167813640) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 57727112224777) (lf 900827139937992756) (lf 15973417070) (lf 57727112224777)) (node (lf 44535120453641) (lf 8264952085320225423400) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315726437) (lf 137999715434504) (lf 7315726437) (lf 7315726437)) (node (lf 14020088513050675216444) (lf 15570108424) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1581225) (lf 98967321215016) (lf 1581225) (lf 1581225)) (node (lf 62127843418185) (lf 7896107278036934131756) (lf 62127843418185) (lf 62127843418185)) (node (lf 136905372803241) (lf 85222218137622) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457325) (lf 10066509838) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9961448981879698046982) (lf 3408241) (lf 127553281785876) (lf 9961448981879698046982)) (node (lf 499763) (lf 117661971955796) (lf 499763) (lf 499763)) (node (lf 53332287332425) (lf 9371954894725486215220) (lf 53332287332425) (lf 53332287332425)) (node (lf 132507124990184) (lf 16846094424) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 417827) (lf 15033172003) (lf 891803991053746214) (lf 417827)) (node (lf 175926223028284) (lf 7527172388865490616350) (lf 175926223028284) (lf 175926223028284)) (node (lf 1826911) (lf 8265096220299510841420) (lf 1826911) (lf 1826911)) (node (lf 136905775440055) (lf 891802890870751240) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 7181017131) (lf 954873077803057219) (lf 1044943972181082182) (lf 7181017131)) (node (lf 119310502125765) (lf 8265042157312772997160) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547845) (lf 127553751547912) (lf 16443547845) (lf 16443547845)) (node (lf 1148555360443678910) (lf 81369229328396) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 29140480991253) (lf 112161729380396) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133264076869) (lf 9298276000423524368428) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727060930667) (lf 101166211096614) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408193) (lf 891820483057057806) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p33057 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe042ba85e8a65f0e042f1532d849e054a995c5f10cb54ca633b859d0cb54c8618a9320a64f063415952d3a5a62032992c02d08c94c8601e9320a64703ec2cd8140a4f3168c93c5321870a0cda98fc30f0b2e10dc19f531d8d061bba98dc007002e15fc20f83368fab21543ea531989a60eba228c451089a138a98bc5c9262b4afc43653138aa21b42232c30d0ad61004191446388c61344232525980ba4962988c3eb08c14c3e343857f0ab54c362018322a3d70c548f540538472014a7c9c02b004e3e4a985c597087e0cfa131c8550f490986130829f04c54c262b9873d0bd118e636881f50c71014e07d8052a60f1e04330530588aa0d32981c00b000e03021a3c0070185014e2c78053028108d618b8346846308d414b8230a45f0174917530188a60d1a97fd2fd18ca0b045df52fd85760adc15c8bc48193133426382ed0f010316064801301891b6e37d84248dab021c05046398db6150c36a46358c72150431a52fb853a0a543c152f989ea0ee297bc8a90fbf220c3ef52f58b1a1722979c17b037d04be2c1812ea5e315fc36952ef85d2096a976c0870185196629f85410cb14bae89d913f0cca44f2439c7fb10e51f7697587dc8e3315ec90d411781f200c40ca81168e2b1c542a58718a5d7229445941558b5a0552974c23f116a1fc644b87f0a5cf1c4c388825908bd4b96128845e87db0fb434852e3820a061c01152e1802a156a8b0d1610e4a453296fc30f00ae0cfa445c7cb10f721ec44552dd83e20aca8a2c72122894b6e01e80a2a5b3040c2d4855aa5af1f443cf52d580ca1f1e3e392d3913e1e82968c7d110d920d642a8834902f019440b889d0f3d4b3e1bb835d1ae54b3620492cb914e20ee44b883a90ff1d3c43f468d8ab61d5c34684e2a59303e4018856502354b1e2ce85e4914703e4912811a8f2b228c3ca88590a49225616982fc8f2f1e5c44a52c585761d72961c30d06414b063e292bf913a205a95ec4cf09c20ec295dc0f9022d1d763a7875ca5731d3c15f875c8d131d5c34452b7861a158c1b48320a56b1eb43e452b383460aca344c68909c54ac62b1836d0b914abe366876aa55b021c05152ab8a3a0bcc3c152a9a5321492953c4f9064a0ec2952c7550a321c343c052a381ba0b6c05780e8a543037416f807d01d549ae169926aa53f1b2435b855aa53b0b043068760a537149c94cc2ff252f217c43088048edb1d5417385170f02169416284f70eda17c405452958a2e4a3a949c75309f61afc3b7529189e2181443f528f8eaa0b9c3c1528d888a4a2e91387bca51313f43b6528787b618fc8d640a98ea61dac3b686870af2156a052c0a5001602a23c6c03d06651e2e002878d0f150d3e02d834ea50b1d54378878109a21a42941c5270ef24a068eb8856a4ff216c3dbc8970f6d0d3e18b845b0b560d3a93ec2f10f0949ee2ba8330a4f3040c126816d02a549de2b28116884b0bb43bf44198832109427152758b46054a939c5730bc949c627c83b4a4df1b1c3a4526d83e20972935c2bb05fd1e163aa8784a4d30c54080803f0045499e1f584e2911b15ec1d683388f231e444464db19b6636c42715265a45221ba931c583007e0cd2930c855102548a644f87c68f9f16841a547938f261f3a034c0e300d1071e0e381c305651ee691487b886930c5c1a4434b862e0d2a92cc31724b11a2e10a85810d161b62928d2510f710f2e1e5925f8f321efa8f3c57d0c6520b68f3882ca4bb17c432b525b8eaa05542d485ad0f0949662d7834aa4af16b40a9525582060552929c087018120a641492519162215a927c5510da5493627c842aa4970c5c1a75249a456149a923c3170b5e0d3a922c1030b5e0552921c63b0ce149062fe8670a47f0fac21847ad91221eb291ec8b1105121de4488876a47713dc53d52398d0e1b423f6c4f507611e6e3cd87eca46f13dc91ac2c924671d4c3b65231913e2032917c5af02a5210645888408f331e64416522d914a1f72915d1e110b148a645888a0908f218442352278f2e21123f9c84710c21fca912c81310aa1f32911c4fd076d48862f083908eff1d543bf521f901a227c437521d8d3a0afc3af521b8be218c290cc87d0ce117b63f58897114d17ae2f5853f0bd9485e2a585510cad485629f85410cad22be2d2871290fb22bc458887ca4270b8c5745211813e0cb421948818f322202907d1d7114148363a8850f0c7e1dca905c265054e072a904c105020e0aca8eac7510c7e4752903c753059618b43b752058b7a19ca901c2d123d948068f782faa3ff08248fec7ff0fd322943f451fb86320c6c27151f987d21112090c121035d47de18b85a700b60d2a8fac1f1030947ce15d8a6c830b061416382b2a3e31d3c34e82fb0eba47be8f087fe8f3b1e744208444a3db07a411f51eb8afe0cda8f4c7c50fa322743e8465fa3a20c0232ec65d0a92197a432c2fb100f1e6c40347e78f361f9a3c4c78910ca14f28f3c883116d479645b87e391061f8a3f0c8b10fc1478e1f5842c90ff19c43b0887f23c3229445151db8ea2476a8efc7fd23bb22c43dc51db8a22037431f82e30ef203ac8ecc8b90f8321843e051d7916222ba8eac2d70a1e1de48e9c2ff23a322bc45887fc86070f6c281852686030c0c13e8300a39f190c3394d13872e0eba295c3db07a6344a294c52b095e14a28e6c2d10601) (ReplayFast.packedGroup 6 0x4fa645387970e594f9e2148335807a0cd29f2c03b024d4f8e05586dd04bd4f862bb8128a7bf04a4093853f000e05429eec07d16a94f6e02d8348a66715d499953d98b3604fa149c1bf0fc60a4a9ebc5170f012c062038b00a7ab154436b53d38f5601ba9a3c54b268d4f46014836f27314f3e3fe82fea777160c9dd53b580764ed29e6c059049a054a114c03b0b0208a4096537186fe4dc29e5c583007e0ce29e4c7ff05f94f1e2c683650056159422753c58aa2150436b53c384c64ee29e0c04500c94efe043821f014d4ef60b7822102594eee01f8336a773009c0324873804e1624334844f90e60192225c44f0896138a9dbc4210f194b9e01e92e6a76b05cc2bb93b3843e04b23e7c05b0f9d4ec62b792c2a5af165401392d6a53b15bc94e53af8c8604fa9d6c3970bf54eae2d085e6a75307c412f53a7902a1e9c03253a58b2a012496bc1b700ca4b5c09f53a38b5e05429d0c1a105654e7e2638460a73b14fc1a5539b8aee04aa9ccc40326b54e5e2b792bb244a4d6a9cac58302590ee62c1812a87670ecc26583b8883b0bac12f4417883a105a9c9c6b10ab54e4607280f6a71f14943fb8858a71b07c4115538b8b5a0542213c42704594e260fb83eca70f109c19c4d3d891a11dc69e538581ca4e0e28f80f6a70315c42f2537f873e4ada9bec67b258d4dee17682b2a42f485c38d537989ee1d9a9bbc5a724954dd61118428a6e702740475277806649da580c56b26b52ba65748b01015e321a574c0b301622ba29b8c421066d4dbe14a8264a6db167c39b85e8a693167c3979348a6af13e4987c42b261713641d845cd9066203a2e5c5cd0a66172a973c42723d54abe28e80ee80d30e64034520b85d2482a94ec3a12585435e39d8430a1ab435c86c836921a94a568ee80e88fab1f5499152918ae2178a93bc3a1256d496e3a686870e95435e1ae835321ad0cd62bd8334a43b0efc908c3bd1fd545160e488b18b520542452c5af0699227e2d0834c913b16b497348978e9e4a42448c10324b5220e1b09356902715c4409486b862a4c3a211c73f084521a6187930a90c31c7c8a2485f81f249da42ac74f2539214e3a992ae8edb1db494a485189f24842073c0dd01cd03ae06e80ea8ec71d3c3b1411581f2045208dc0f90235044e07c8112823303e408c40ed81ba03b2074c0dd01d1050e07d8142827b03ec09e433f861e0cfa09fc0fb027d1dd63a887748ef71d443bd47778ea21dda3b9c7510ee520263a7921c8ebf1d3c3af47618e9e1d823bcc7510ef11f0e40487c28ff321843fc483d90c2217a413c86110791fee43088268f631fec3d847a78ff61e9a3c7c8550f1d206e42a881a8f5f21543d74821910620823ecc8830fb11fae44b87ea8fef22943fb4787914a1e1a412c8a51049212e458884a8fdf22c43f74833912220ca3d5c89f0f55001644e80048a7b21ac29e484f90d214f2262c8530989213642784c49097212c26247f990a213123fbc84d09890a4e3fc82928f0f1fdc14940058f0e00123c7c78f00094dae2a88630a6d3169c11a532380ae4c8a99ac363266904be080812e87db1d5c1f641178ad2045a97dc51725f54a263a99288a5431444950478d862a1e32446c315111949ee18a927aa47713d491d408f81c2023a348c7570d21064608281908efb1d543be47818eaa1e023c1c7550f0505460818150829f040c0a7439b86320e6a096c101025904a6080812882570404095414d82060532199c31506650ce618a83388bf71d642fd476b8ea61daa3b4c7530ed11d9e3a98766869b0c5c1a641fb820e07ea1fac31b07e9049e080812681df037c077476f8ea61dba19ac31506690cc618a833084b3016412c53538b564d4a93cc05924f14a9617692a4a5571d54955524580ba4912931c31524c5481e27e9206a6cf0a9c150825ca6cb008c2a68150a4af0fac22e432386da0c8a0a0c58f01f6495c0a0531d8cca170a986c71f26394b462d3834aa3eb17c4317484585d247d23ebc7fb0fad20361cc83b4880b091415943fb8a3249f2191c0372562487c9864321806e0c3c3e987d7113e1fec406881d06420c8c19f840507f614241ca84c5108a111292bd2d10b910966081825924ad4d8e081824f0b5a053a996c10326594c062d59300a6c3216441cc8a510714c36186856326194d7e0b4922ea6bb03ec0db813ea6b70c34191534b8e7e4d2a9acc0fb0281055602c810304b205529abc5610e4a4bd2917c103245d21164228897109d48be126922ea65b16b499647a590e221543d28064a48f017492348738f4e21cc2e3535590e61e9a1c1c05b0705105e20b84e2a6a70c5c02d845b06994d4627c842ca5071414941534f8cf6179a43ac89f10e94d362b584070d594d2e20f84a8a64315d421093208feb22c43fa8292a65f168499753498d0e1c429a3c5510cb549d6081922e8867040c93a442f885e132421953458f221ab29a1c70108c50cde18a8336a683150432d533f8b3e1792449c4d909a61172377c81b11261bba99ec45704a20312211c22308461b5a982c21b041e0aca1c1c5a1062e0e0c982533b8a9a153c0115339848e0aca3eac7d510354cbe2ba932ea66f1bc42ad533580964c7a409c16b10254cce1c085e690cf227c433853c9127215444948138cfa17920a9c10302a51e463c88812911f227444753318b42)) (q (ReplayFast.packedGroup 6 0x100c34193449ae303440668dca9aab35ec6ac80cf1ab5038e0ab8d5d01c635546b891451b0a0f0c6ba4d719aba038c02e8d711aaa0efc6ba4d9f8cf23822071c157008235946ae80cb1bfe038c0688e768197038426b84dd01be016412c824d245e117406540e38082057c6fa8d5d1aca36a4a6883151bea040c07080e3007a008c02c8d9e9b53057c6fa8d5d01a636fc6fa80df26ea531c6cfc0d11bb135966cf8def1ac9367e020815729f200ec6b28dc501a6385a020c0411c4d35866fb8d64808336c40ab8041000e53e46b085710e8217942d184231b2135860ab8041000e53e46ae805d1c12367a317ce0d02b237e2211cdfb02b2383a020c15701c20a6c26780e31ac201040d4926929824af46d8876b0c6901066b081570536133c211867d0e8217ac2f283850a96152499d92bd008218ba211c1571aba45142118d5d02ae4e8c6cf44239aba055c8a284231d06367e6c88da91be60f1c6cf442383ae073c6b084e1099e108ca7e83b10c65108e0eb81cf1ac20a6c26792bd0c6618d42a880418ed6108c0204d6182ae14fc2a0857b0ae215f495e8d5d02a2075c0e794fe9abb35846ae8d7eaa071c341324dad8f224d326cfcdad02be367a704c5a903924caa6ffcde302be37626f9ce4f02be37ca6fbcdff02b237c26f7ce1b02be37c26b0cd611c1205646fb4d6182ba057c6f74d5d9ac2056c6ae55018cfa168c994533f8e6e4cfa9d5c67d0ae24eaaa7fc29b099e18d431985790ed553f607080e30aa6155401154fb8b4a196aa7cc1a928e14ef62c093bca9ef1eb43d154f5a3d24aeaa79c0e101c6040c02e8022a5ab4b5495d54f182b20192a77c059049a0532096d3bd025a087c21654ed8a2603aa2e6c5cd258553ae2af815d0b8d53a62e1921f24ed539e0ad90dea9cb4a84a71d1df05f939566d283c3077e39526d8cdb90cf236c29d1c05d27455386a6f819890e70ddc2b2815f10e5537e3ef88029b6336c47394e8389ae137402e85af26be492c1a5837f265a11826d8c3c31d3536a66fc815f1d05369627084d7099e13746d48db1077a3692a20c5132882476495154dd8b4e4caa994c5710bcd439604d90e49bbf17c49944dc99b9203346ef54db8f8e044a9dace371b9e388458094c11d21373e6fc8e21276a373aa6cc6b10d21493e9278630a56b4ad403853358096205c99a53c780964f1aa6bc7810cad535601e86d4a9a7094406054d181a636faa67c04b067d53362f892d8871b0c5418b838ca6eb038426784dd01464dd405054cb8b161c8c2e4533b81c2038c99d48a391464b0a730c5730e76178a725ce611c8e0dd47254e6186be0d8c73054c9a74e4b0a6b5cd6b007e3572a63c24d2605531628394a0a9870b5417e485389f60b2442954c1844204a2a5fc6150c3e156aa5ec4eb287d52ee168823b29730bf43f88800a96f1d64a5ac5f709c552ce05c80bd0045528e31084fd07d6124c19294a30852344c94f54b1862a0c641d754af8c3a184c2ad54ad8d721b2c2ad54ab8a0a4fd49408524a953152c29f86d6a94f0e441c485a124954fd616e93f4a94b494429454a38ba20d041c354a181d6067e92885248337067c140819aa59745bc7a1835922fd439627786a50ec64b2c206c3e908e21032864c2b903393c1678290e502ba4322a4fc5510db15276178949b8df2526628c8780a92f18841d7548d8ca25232a4ac7772806507aa49c3d52431524640384c4a91f145ca46c2f10f0506fe03e8647037d522e17d9489a3a21ddaa43c4f72465053e2d6814ea90b13ac4045483858a48caa40c4c908c151fe2de91bea8fb05ec09981baa8f705ec03e81be907720ec45354798c8251de17185130ef151d62de872c9137226c3965473857a042c10554718afa04aaa37c07d27df06fc9f783cca7ab15e49ea8632a8db13c43b05253849a0164929546b8e52500c3bb47db8fea1f6c0cc5469a8c606faa33c57d0251519637d8780a8c71f043f25461826606e2103c10b03320a3c103545f82f6228445487e10fbe22040dd819902b619ba9fac50527e95176240840c833b05ec0ce485589e22152a2dc28704110ea61ca83a8a8b30fa42378444a8af1b043b5521985ae18fc287921891371e6c44d483b907610320a3c14725dd50962859424a8ab0b5c3bb54278a1e509aa29c2bf0d4a1d7aa28c8470889513e3208896a8370b2ca0d544d8a220b8ca13544b8c821de2a24c1f1045d50ee35f943aa88f134c1da54458af60cdaa21d2010ebd510628993f6a7db13bc39493ed0ebd50fe17d943da3de1d82a1dc2cb287313dc3b55437872a0e9a2f6c2bf0bda1d7aa1ac7f10f79506e27b941aa86716a40a7543187aa473aa17d1d70ef150b61278460a85720fc3cd820aa853201c44d54278c7e1de2a12c6e50eed508e288807d01d9508608e822ca83f1a7c394541d872a0f32a0dc6232465506602d9252a43348643bc5417a4be0f3290bc5a5242d4bde97b8198a82b11d429454138b5608d2416c82d0791504632387788bdb17b4104540fa3c22022a06c4b90811502e1f58428a81313bc34d875ea80f143c9fb54058c1a2a7aa01c7971169500641d8408a7ff105427153fd867a11229fdc6eb0eed4fe6059823ea7ef0b749fac6e70eed485690a93f38b3a179a9f8c5a3029d4fbe3f3882ea7db1e5c4534847908e22e29f5c5810251) (ReplayFast.packedGroup 6 0xfa46f4557584b24ed2a95c2e30a2654aca3b557386ae3cd2ab8c1f104b555be96385e52a9b167c3c24f17aa9a3c5aab6c13321f554de31d9536aad716ec339556987ea138aab3c50d05c637e405a952aaacb0b84a12421384260acaab1c839081955860f886fb04b9557e3028caaaabb1fc412047b58fde1ed2a6bc2f129ad556e37d8dd8aab3142c94651f988e247e2aabc701017e097aaaac0af047d349e24784851a4d554e28992a2aaa313c41d18760aa9f053c922814d00b2118aaa6cf0902b63d7aa9fc1f1024621143ab953e9117222c35648918a3a0bcc448554b85761d7aaa4c70d0f091dde05580e8897b12f43bb55478ffa0c02aa2c50f0eed550e15c8a04aa83188c6e641b5836a1dd2a9fc1f1108a0ba43ac92ee8dff0b1c37f822aa9af195432994d6aa7b1bec064876aaa771b1408f82309b534aac3248da8a193432415c922d279154e62dd872caa6f1b743c25535a3f602a2a99c2a1035d54c63109288aa5f1b749da54118a1e5042a96c5e10e9954ae8ec80e8a7c737fc9f180e8a65b132499655298ca24aaaa93c3a5224954962639446aa471d640c482b282470b1c09186c504595486303951f82f6066211ed1df01d106d614781b504794fb634d848727d9547650e813313d5546e02c8150aa3311c4693551785da07c42ee94eb0db61beca6e92a50c9219346ec825d04be1f1c96c8021018554568ef80e6aa270b54a718de6aa230c941d9550f85a60b54568550d8bc24e6aa85c7fd2a13477495053418a7e4d02448c8912a0f016407755058166035a649c2a7053208b2578cc9301622bc26d6c1f50d2100de6d68036aa0308b411794ff807604aaa7ec2d105fd53ce3038be2a9d707d435a9284a9cf13c453a43fb8df20feaa6ec6c50e89535e1638185241207d42ad54d389f20c94a68d32d085151a695082df28d153363db80d8a72f1c2c9cb54c7800e492c1c754c1872e0e640c854bd85aa0b44578548785a60b44607546d83ea0acaa2ec5430a7e1c5aa29c6ff04651f2643b87c8a8970acc90481890ab55086a7192a2a213539c88453a1858e08349d053fb8032031a8f4d1e902314f6614781baa7a302ac11f53c79bb253ec95553b58a3a0bcc3c253b18caa156a9ccc20d035d4e5e382855aa70f06249d6530189424c029bac2d124014dc631d927ca69b194c9d6534585d60aca6e7c7c31b9d4cee17781caa66f02d499ac50d01d14cce4038300a65b13641d753258c0a51b298ec3270b094c06192842ea5df156c327814904b91bfe15381ae8c9f1bd437f855a883b07c420e464b8c96193c2ad52838ea24a0a970c58f29d54b5e15d94bca5730d8c99a52af89ce517294ec04f25ad4a36170944a9bb714046ed4d858b1236126b8c5611ae135ae2b68d6aa1cb0afc8725249858e5082912c15f278d484e018929ca3e300e49cb4dff8a2637fa6fcc2dd1bf137361648dcca2c300e49d8416b82d654028a5c05727b13a5627794529d2316849994b0186de4c9201bc03716013a0e01e93709cf30c5c98048138b46204a434c05510d139de15d91f09c8f480495c4e37a2c21c7c391914a9b1315fc6c443b9807e0ee2710c2c5290d229602e88a4825f00fc0974e0d85c647748eb8e0c9c2f5134707d281060538362898dff01d21b7405584609c1313a41f085269c0f22b4403926a9bff0b8c3bb4dfb828a4bba6fcc50b27f537de28b82ed0f0137d627a85309be714142924def87b6378a6f4d28d01d1379e28680b101d1378e23b85289bc30b749094ddd8a4a4a043bb4ddb88d647e26ecc51d05e61e026e7c39509da13126e6c6c10ed1372e15d94089b8b18b49444dc185e219443bf4dbf887a1fda6dec6f7266d36a6179851d25561e0432693369b1b0bcc95743ad87560eb427142438af25332120c243050e09026c4c03d270d36162af931c9af719e4a6e4d758be2169c32b4d718b161c7c2e44d6b840604626b2c49b0e95358619283909ab71afc3b5462f8ade00e43174d59878e391a3e3c01725c118be96192252575108e3e3885e855b499442f40e3a4921d82065c26b0189010674680cb1b22356421182a30c5e010431d8d590cfa15c40ab82ad29f206a401d8d550252356c0718d610bca09bc0e581e49ac319f42b88d609ab715c40d48d550cfa356c6b0c549257a18ca6adc571035204a46aa867d0bca1b0495e86348c5f356433e857102ae167c99f85e51ac21cbca7c803b01c5010633e84d7054601042f8859d29ad01066ac8d910ae201040ab8e0d0c5e39e474a815929f206a46aa8e211b9e00940948e37298207f41b78e91276a1a0c3908dac9ab315c40ab867d1b22356c12c933f008235626adc4d70b46010426e80df1ab60c5c02e924b29e61184a638e269ab7010407084d709ba037c22e8d5b00b2030a6adc0411b22135c26780df1ab20c2429880f69ab3376c0688e169aab00fca7c40e382ae0a6c1548d61045e06a49f040cb9d1a01040ab80e101be359407181090afa53e40d4803b2982001c012812903fa032c6aa8d6b1afe35ec6ac8d890ac60db49cc8725102221ec067934d1ab61a0ca698d8c9aab35546b880d31b9935c60ae80d31b81355673b815d1c0d032e74680e30afa055c0d4812903fa3594a60804129f200fc01d800701964cb46aa8d711bc637746de8de11bd2379c391856327a2))) (q (q (ReplayFast.packedGroup 6 0x5a362418a88ad17120c23b8cb0ad130b5ca214d21890611dc6904827904e2012b43c4e909ce29c2a29c03f28a55a1616494ad0edd37762828ddcad07028cad256818c3a188419c537383e64dcab3fc2df169959d69b1967504f159f627584e914f54ffe2468477091633a220dc41b27fd59ee0248872a8970b1ca25567989d6139c5435527aa4e44f2b3bd17d23320d947a0567585da1e129bdc57b066143d614f8295046543861d28bdaa19f0ae415d8a0a833f141c0cf80e8a1834e5c3c24f0f8eaa07c49bd4f0b9e1e43040ad815f1e15430677d815d21813c3e86790f502b23c82780d0e11e02056c0af8f0e9e033c040ae90c6a1c343847a78159221d514e163803d28a559ce8ee954699c71234241848b19c54db62bb936cace313ac2748b16995f13ac2748caeacdf4774951566d983e2d342e08c12acd720f42935669a3de0c02b33c54b0a7e1b4258fc48d163d510e15d9442963f120c58f56659b960aec9005663a3c22152b30c50705aa597e293925101d532de2468483196d597616f94c4a943141c16a94a0acb720f42944d1f88ee12342418d1eabd7123439553fb8a02110265fc477091a32fa008c01127f5039e16f80dd01cd1ace35995eaacb30b5cb2bd1d3284907ee17981faac0313ecb00565585ae0b54599565385be379ab23c0df2c8e03bab28c063160558261dc94670765010626796090081593e27d929f0ed5483e3dc8de683674a34907932481cf47743f787f501ce06cc11d564da41e1d82b14c6932c51592e0628af121292c8e2b885790e892bc65918af0ac9315c490d46d38b021b4ab23c08b0565557e660955f198954ee138953aac8b0bccaad949b018d095612882768117095404554b985a252e27fdcfe31ff6057c75f55b18c521af43b453eba7d6519c3b341fb81be1d5490495b08117022c34781faa86b0b6ca1a56438af21b62b20d1d31bf158fe8f78894aab311f4aac86e50b7a500ea01872aabf302d4afc563d82b63d0ab1dc51b262158e65d2810b17e5349e9f59467025e4f946935637a7d6519c3b440d585ba144c05780d501d158d61628d5aac57181cb155633856e0822b18c6071ced12f62c785950cdd06d68eb8751097a06d2b17c2bb0ec11a362d5868c881b026c206562d82f60af43c3562b8d3a1d72aaac1e92aa958a60488208ab330b8cacc9424ac4f379c276809b2ac61eeab12d1e126490806916878704020662ae7d4f31a1e2fdc3048d44a9e7573c30294f2ab9f573c5f94dc585963712b11c2cb056554d6179875501be4824a9a9232ac1f1be4b0755358c3254d2b10c0910861541623e9504aaa70b8caa955c185ae57021f9c3f30d2152ee0f494baac3f1d5c0fc82b2ac3b153c2aa86569ac317842508d60ac370adcacb56198d7e481ab0bc09b1501585615f9324ac271c043a54d5b89f6356aafdc28f03ce57ea6a3d6131a8e3142b09c6470c7e312ab08c0b32bf1583e24a9310838307043fe560d85a20b5c64e560b9b7a581e27e9606ac1317f4a4156078c4e581635e8766aa930bb4aa4539389fa4a243b586170c4e4e4ab01c5a10ab5351e3218d46ac031afc3b3558d85d65632affd337151557f60f48c82abf7097409881baabf30b7437592e91bf1493e2bc924ea6cf07dc35983ec8387070c9b341c1a3ba53b20dec1c1051206f2afbc32b1a4d57d63498746a97352e490146c38d861acc9d855f38cf64aaa99bc2db266d57c637b85e6abdf0b74a1355ed82be45629cac03f272950d605a850d047e50d407455eb8d86156a357c4d307611aae3558d4b0dd234ea355c6e70dd634da29ac6af0a6a1aaaaf4c2d7284d579e15c8198a763194c9d855e581763632af1c00701455786164959f0edd577e95695a4abbb0b2400794ad2bb708bc01d822cabb3144c17180e8abaf0b2436684fb0edd53b617194ecabab0cb404f924c9a4f13e41db84d90861337e6938cdf090e33c29f4c5bd27d25022ae9c5730da2152c2f2555385fa477caa955d189a203ba9f4c4870d364fa2ae7c60d1a1557360c5806882f305e40e553f78a1e0bf48e893f6ab970aec8ea4b23816602bc59155c98aa2152438b55c789260facae2c3252499051e05d8146ab8715e431855c1a3a61de2adfc5190f09569611595a502554c9e3ac9326ab7b0fac24995bb89f20c9421455b98ae21794adbc5490c6156d605d80b7004551b63ab946cab670b24a2b526789f2499a68dc4871a3556c627e92890c2e54d2ad7c0ab1b191a5634a8788a7f31ba49fc55ad908e1102ad5c2b905fd56a63de87b701ad569e34980910819555e1759556a7c7144c17191dd23ae4f8aa32c2ed28c956961158581045d4d160f89344ab4705ecac555a1845a0acc0848179033155de28684712aed1d8e27886050ec5567e116857d2a015676160940881ab1ef43db80d4ab375304159559991721f046f3559785ae0bfaa08c2e1282106d616c91d70fde06d43fa559582f6065a8f1c49523c5564e28d80eeab231bec12f558f8bba1d32ac6c51b017e03baac5c64328d1562637483e908de02d422255878c9a1dfa215c4db099a10aaac2c51d23f555362ce954cab071ba41f48de98a1a37a201bc683006d54d63a98dd9255614742d29534ab0315342a98656aaff0b1c36586290ed155f62d185e4aaf753343de557987e21bcc35a8dacaaef) (ReplayFast.packedGroup 6 0x181407145c98b1e1722670c6670bde06543074ca389f231b6985843097bb0b5415b81e905f2039c3fe4b819be64a5ca7e4b7b85ae13acb7c4b458c824a0a5a0c07d2b452cfe160860701c52c063aa94d69307141c275965e90230ba48604791859213dca2b46a7815e56a49514185858e0614a91865a8bb71a9c3c885db23111e461b1837523091a9e7ab8f4d06b63cfa23fc47f230a45ac1b391888bb70d7c8d0447f88fe45dc1a991a088ff0cec1ad847e8a6b1cdc79387350e6e453c2ed85350e6e1a9c89b838126a51a9e39b9143077e3ff2308c02b29e114d639b8735229e3c9c29a85db81a2425229ac737228644ac39a914f0e5e458c7938b01102a1e9c29a80d50bb60d3c1c445db8b3e4d4c89b85db0bce19ec1de915e8bb7012c016815700c914de2cd92de8a6b1cdc5a0447fa2e60d548c240d5968a0352087c0390235035606a847f0bb615d42b885d90e5e1cd40878b852c02539cb038b7b167e260c5bc410f8e6a1cbc39b857519c21cdc2bb90d30e6a1cbc39b85770aea035429a810f021603542ba85710aba1cdc397871d22c644ac8ae935b101e204443b887b0d4e14dc30883a51f5914d62ae871d229e458c89590d3170200e429a879126b5260e3048bdc81ab1cdc2bb85710aea11fc06a912b22ba434c30286070c5d035606a87370aee176c86989830c7a43ea4c1d275029e228e7fe913703921dd61e3915e8c7b056479340d588fe1cd439787370bb215c42ba86fb01aa453c8ae8b810c0a3394a688cda81ab1b7439787370aba17642bb85710aea11fc39a80d51146328c38086fb18da0aec16b8d011306261c17d912b22c6457486987fd0d3218142ff91d722c21dd4405863d0f11340639a872f0e6e17642b8857501aa11fc65186dd1a0131b66368d0118d5328e8a7915d1702181465194d11941228e0fe855d2256457486986050c0e00e44514f2da87a2f7a680c2d70a165224b4e4b458e6e15d45a0c735168111fe39a85750e6e17642eb914f225611fc5344b41a29e44ac23fc36f1e4d0f76b1c8c7a81ab15d42b885d70bb21cdc397873516822d14b7e8a6d2dfa0f7406a80f5076644e41f183df1a1d0356b7e80f501e2018c245847b090a34e46948b310e021be42178c9b1a9a024406a43ddadfa03d46a2848b2dfa03d46a2847f1a5e534468a83dd00c63d0223fd6fd01ea351423f80631e5a0c7c1d98d14968b15d439b872f0e6a2d14670d14f170344ac2009162968b2e045a285750ae2175c2ec87370e5e1cd48a781db2dfe3404670931909163492b7fc1db2dfa5344b7f80f52b9d5bfe8a7848b14d1578e26c84cb085134065f5860d1a01502e279842917c313442984bddae06471a5d0cf2321a2056487b4b458ae21cdc8ae873517421cbc2ec85710aea2d1430381db2632502c5f0847709062f7cb7f8bdca9e713e4214540b8916121423d8be92dfe2fba5d0cb450bae17645c080f50c0e18145d081db09162f6a5d0c1db29e52e062b8873722b92d1639b8735229d2d062ed85750ae2175c2ec87370e6a5c045a0931916892d2600995e2968b1cd439787370bb2175c2b885750bb65c045a08b49229e45743038b81090645743038b8103b62cfc5a1847309f2502c5a24b8183b62d1a5a4c7350e5e1cdc2ec85d70ae215d42ed970116822e045d2914f08fe11cc5cc96ff17412d0607a970517022e942459705168246cc30681db16915c165a0860522b92d065bc8b8d09162e3c8d9860703b62d02b81d1b3080245eab80c5db0e5e15c4b8054d189f25342b80d6fd13e14c6627a93190a615bfe27c940aadfb0b143b44e47856e181c72356fb815e0b6c0cf5399858e0a9c9cc561183d258420e0c1c106015be615d92991be550f615d8607287a56aab7bc6c12d615bd6338888110b95bce3109600ac1758046ec86172c155bc62468528addf18843b356ebadd60bf2b76c2c52a615baeb2d8804add30bc43bf56e78216437ab72c5a104695b8e29496e1a52e565ab6fd2810a515b7625085d3070d4eb630b93acadb75a9ca0a56d985c65092b6bc2b705f9505e03e9416ab63140423a8524ab1701f4ac5483b9d2a1a9441d556184d65582ac4c50d2b11545e1359516a9cf0b2cad8534d831a4d326b5c4eb29cd0fce01a8d6a83f307e41f94207857a081a071c4eb01c5525616b9494ac3f0384b0f56d585a24b5aa17c505285e1492b5ec4552d79559e5bb8b612ace2ab2b69cf2d06d23d3ab68c48d08ee2fc2b67c22d25ce08aab66c2c10ebd5b2e2758916ad9321544fd56c78b561c6a9b2c10326c95b1647b89170d36244219cc57f06715b0e16a8de6ad83016497656bf85ea0acab5ec05b06995aee2d7855a99f312342458cf8a20f057c0ac9106ad733c641ab8f1aad6f449c1ac9130a8a7514c19953c98ec2478416b93c8ad6b14fc1a656b389b2132c21656b185921dbab57c5051be60b5ca17d42f10ad5ab62829454ad570a7c14a822cad5314a4b53d2970601022604480a2ad4b0e2c18a83270ab55a8e16b9282ad4313ac53641f3801607cc04e95a4a6e70fbc9b9516d86e245b29a2c0df26895a7e31195d6985b13a42738c2c934713ac27389a2ad3b0aecacb569ba7760ecab4cca1509122882b4bd26306621e342bf8230a62715e49898636ad2b15cc2bb822cad2715d419b569185722822b47c2d72551)) (q (ReplayFast.packedGroup 6 0x1712202c2490809173629f85490c65171e04d89e68b8b01141bb80648b87012c2d5c02b25a916062b285c68a770b0430384eb0ec114e629c8ab70b762ae229cc5bf0b822cd2215c42b174e350c2df8cf0885710ac5d285bb16fd10ae2de85c119dd05be91984f701ed04b601c935a81f71bf422e403f807e39d202ec26b24dd00fe0b7805d007e03ec0968d551ca504b6715805d0a7614e41bf812d279500fe07d805d02de35546c18e1f01f601740b78d550a724f2c29d85cd077200fc9de812d1d160e142508e81077a3a242d485a51c1607748e4815d0e3e1a341ed8bac81f7364c02e84cd09be03ec2fe83b5279638ac096c05d0b0600fc0b784cd09b604b207dc05d0b9a05bc07d8385085616a42c085390b8616ac2e28e868b8719ac74345ab971e0e8c6ce458180ba05bc2afc1dd077110ae02e80fb06fe0d5674f83bd1cbd03ee2fe805d09be1334a78405d81f605bc0808e750abe17bca44842b06aa16bc93a805d2d7608dc2c0914524b2492c1c8843508a616ac2e18e390786368a2e1d37f101648c4447886f0b863a4c1e18db48b87170c1e18e970b164c322e1cdb31b6e1c7c6c245b7891a2dea1aac5ef29120d5474345ab9b5e0f0c74243558856157c73a80fb0cd6170c700858f02ba0124970886d0fa24d6435682370bde52241aa80fb02de1d545bc8b93072211a42d585b71c7a2e44375849b1715170e73a842b0cd6157c07d937f246221bc9708e10885739d421587131c6a0e846cd442b86aa10ac3328e34885717bca44835508561994740442b8abe00b42f794891cea1a541c8835502de1d542b192b7101648c43e8886f08562e4c3898563085617bc2af80fb0b86382c2c780490b924d6411b86e70b5647222e1c563085617bc07d81012d7616047458d7123925bfc70f442b8bde157c73a835501f605bc0ae86651c3e382c21596ff00ba451474591c91d12162c38f86690b851a562f794890abe0d5407d816f16f21994740815d24b2382a2f7c355110e17bc3328e528bdf221c71688891ca2158c73a855f07160c341aa80fb02de1d643a98755073e4dfc66c897916f2202c918815d10de3854701842b10ee396472b85ef0b121a546c2455f910e157ca448d729113221ca448e5e8abf221c2af8d728da70f0c6d3455f86aa157c3328d828abf1b4c18b8e7501f605bc3ac8757020236046c38d6d0b4e156c2c08d8b1112354c335855f24ee48c443785c30b1e358c02e914491131c7c3928d8f1afa5bfc6b346d39cea0f0c6ab442b82de1d5c3a98581045210aa232c465243e58e2215c6d30855221e73a83bf1b7521de0e485a90cc121d62c6856329d11c4e1aa86658eb21d4c2be86648d5b0e8c6cc468d894212745d34665835218da1c6c5dd071910ae110842b0db1183e3ab87550b5a093c38945c582ba384201dc03b276516e6743871f1d410ac6321864719ed03ee1a882b124c64b7c1a882b124c603ec6b98e2d06d63922158c35105624eec1aac4df099a0ec2158c0fb26160d5415880fb264217146b98e4906ea39321aac2b106a205bc1aa85b90bd517162e28d7706b635f22e2c35f06c6398a2dcc16f09be13342dc83b907610d5615880fb02de133426d85c5272a435c1aa45c5853a133415584db0d8e10b43a0822e8b73137c266862507690ac615880fb1b0239441af8e64856303ec9678d7706ca392207dc0fb263252241a882b11c6614ee931853982de137c2668d5507690ac698c835106ee0de429c82b10a7605742dc92591c0116e608085832d763812158c71d0b6e1734158871f1a02568c73642b189aa0c5c08084cd0eb2137c15885830d1a39ba2dbc71d0eae1d5471885b72df238f22dbc71d0e3e384cad18e3a8a7738bc2e685a71cd617342c3816f0b6e171429d45b7a4c60e740b783b9032621bc43a85b70bde199430745b782de14ee6aa8e668a734c641a88e2f02de4e549dd96030442107c70c40fba63252241a8816f1b0235b41dc939524c64eec07d85b90abe15842da85b71b06362c31286c7175903ee98c8d6d0b9a169c6c384d5062e0404266875909be0ac42c1868d1b1e0d449dd83f724c60e740b7939503fa0ee40c994891b0203ec29c853b1aee0dcc3348d7d083e362c38f86ad111221dc307970281f7040498c8d6d0b065aec6b185cd0b4e361c26a8317099a1d6426f82b10d1a363ca448d811aee03ec1a893bb07ee17342c3816f272a07f41b98d7d083e362c38f86830d5a221c3c485ef2e0735546c15319a6320da41b88d76a633522498c8d80a91304042bb9488a6330dac73245ab8eae1d542d59318a6ff00b49bf56bb8eb21d5c18b96baae031d5c3aa85ad0e2105be0b78e2aa77f00ec9df56ff8eae1d5439c96f8ab471d5c3a995a2adf316ac2298710ac731c9495856038ac239b2369c7570ea6088439f86d2ab47088436954f1876a498aa6bc7570eaa1c443898435046e1f52a68c6e51d451f563ea8536a9131d643ab83172c05388e18b868c9b57388c73583c71b55388e1df83bd1b6534063a9871d0e3e3404711841f2ccd515e615863f18514c66229871a8b8b157c33285c4a617397c96fce4506b2364a1aac3551afa39341ac8e3086ab0d546b683631c590d561aa836f1ae5430622a93da9a031c8c70c45cd8eb21d5c08083150b06156a2b3c39f0ace17341f24ce587c2) (q (ReplayFast.packedGroup 6 0xebc33b86250bfa360c18d8317062a247448b88cb0a0a13ac16083d70ec223ac4558387107a03fa1d7c94f120a361c1d7494f875e260448583d511e10ebe7198e3f2b0235b44a783af133313dc71e829b2465253e6d38e331c8238fc6b684690c762414465852910c6201c42c91e11aa6253c18c8315244626624a7c8e51182253c726c2d52b55390e8b191590e3e45924a6c94d2355369e71f95811ada11a431d80f3120a14a442c91e11b4e390c27e89171aa7354c4854e439196266648589991c7538ce71f89b10aa6151433286329363154c2a28e330c652666485860911e10ebe3aa85170a5e154c2a2863106320c548fd8e8d075e25364a689b1129e18244cc4e418aa615340e9865a9c7f154c2a681cf0cb538f627b868c9c775bd429448d78aa6151431995d711ad38e646291aa9c6b0f6cb784e3389fa18c2718c2bb264938be15d92a89c5b0adca7e4e1fad4e37ba70cc4772551385627596fa9c0758943ff4deb89ce23da40ac317062a205496583571b6f0d9479548dd8e6a376240ac317062a459c5c7917e863737ac6ab88dd1bd60c6c28f8317062a20542524db585ee03da46ecdeb11ba355e18b831519e2355c47548dd9b6a37ac281831b094223ac1eb8e0311fa23746db955b1181237600b8021018e0c5c47588fd11ba0cf405990a29b6f11dc6db96c2833f11dc058819e9c2722ac4cbc83d132d382ea2d82fc9c0b0b5494c4e0389d636bc6c189169c030f4c2934da781be369a6f5cdb505ee147c07b80df1b4e139428189111bab12346e9d6a70a493746179949a9b9f503c42c4dbb81361a9a6dbd2510a4536d60f188e49b670f4c4b84daf89d223c26d3c7552b09368e16586230ed1360e27e8d829b37018c06d431ba9360bcc18d4d8f81b61edc40082fc92c32584b5b8f2086370c5c010801706364a9428c86f90182119a6c5d6c3016256a24d3c5ed115a0a1c43249a582f601f4a3449a18dba4ea21d4c3d50751267e28880dd07d2373cb61498da8521cb2405c2d71015262e15d951292cf04ac11844078586101a4b2c4fd2b6508be36082c9045d258e0f882ed2b212586b5c836506e2448a4afc69b2885202e15b9656882f07a4374943487770afc9008e94861711a418584e5099e133418c83bb09e613ec27c8417120a245c47884011016269c42c91e1264a077448548c5a2e60e947df480b856a0aec15f88e511ae101c46e96fb01e22302203c1f104ce08ba200c8f1122e154c2a283150c6e232c42a860d115645ec7e2883d074214a21fcc2bb29f9096e0f8826705ca096a1ddc30b077613f427b8021001e028c272831511ee241447883f9080e0f4c8b943f991e211a418a8dd51ba241941fc84011f0a0e8429488570a06212a200c39511e10ff6282968e87770c2c18a8401122e23dcb6283bb0d4a23ac46b83fd04e244aa1fec315118a018c79943bb862a14bc71f8021001e028c8328e4308d2139447b96c5120a0ff424d88fd0a02149442b884b062a0c5c8b583bb22e51006010800f01460c5c18a88f72d8a101c2978401120a202c40ac5dd0715202e6c390748c8b0b84a174401862e41ac47583591dc50c2e010800f062a0c2c8fd8e410802202c05186451ba5202e40583151c820c5c72d849311d60d4c739480b81be008400b80c31bd61e4e47e80b1118119865c9849d11d5100618a8e41063610a473d840111ed191620388f686170c547228021001e0c2c1fb84070146375a2abc2d71bb90c2e6b683151c8a15ac01f829d0556366c1858d8b12c208b42ab8d8f086a0c54722803f1bfa00e418b8e5f0a9a0c6c096880b102a4afc3c9811902ae14dc708860f279a119a2abc9a10eaa26942a68557133e1c44a68430b9b360c54722803f1bfa00e42b583171cbe0a743aa82ab0a9a008400b8557061607f4116864506a2124c09687111016205475192bf0f2621a408c8ded018e093470881591b2519166c788ea86170c2c32284931b1e257a322c75512ce25942a685570e2253444b1430b807e37f407c83151c8a15ac18b8e5f0eaa154c2a6830b0042005c2ab8e2b13160d44249812d0e22202c9308ea30fa24afc2cb868310d2213c6f680c7049a08dc7088057028606c432286611d3d262e3a98d8f131a1a744c54d9b862a39142b5803f1bfa0c5c72f871d1b1e04b4918886f1c561d0474392f51b33057c6c94d8f862e397c18a92de9b1700fc6fe8021001e07f410180a71bad361e1ed890a911f223c2924d8585da55824bcd2810a4125be678897912dd35b64bc8d6c9b070c6418a94969afb35f41e383bd1fe135f688583bf1fed35de27b8d738a2e14c26b6ccf111d5265636c874c929b35b44ca860d129935b630286071291359e27b8d638a2a14c26abc5dd070d354e29d88ca9a8749fc06b4d0189ea52c25c9cb93062e0c6418d8cf116fe14b429783531cb6397c2714cf1862e0c5423f4b93862e0c5423f83150a5a14bc7228e4123f52e3e1b895728f0f0ddc79440ff88d2149207ec0fd01fe1e1a5bfc52d0a5e39cc73a91fa934f11a44cbc5030a49260627a866492f30c5418b8388911f11dc241899e9113123423b89a6910f120c24689a08e271234389487787a60f6c4ca471387a6265a356c48313011a56297868d8eaa145c8fd466586320c541d845ef8b4a19e4995456386ee158c01692c325a6) (ReplayFast.packedGroup 6 0x15fcb5d43f3807e37f401a87570ea604641f981fd1d421cfc9784323855639fc14e88cb1d4638ac01f8dfd2d7a115429f934b1d063a846eb8d7124ca0fca14ec3231b3a39d4722803f1bfa1d6426f84cd0ea60e8414e83b10c5e2de40c981e10cca18da191ce451b260dac73a42ab91963a8c26a82a50556136c23488af1c8a0c8c6f684610876229470882650472321c1b78d92864722bc4658ea306461f3c7434323807e37f4722856f007238ac3ab87530b161c8c1b6846506464ac47508dd710de088c918812d07ee590c14e48af91ae168474388e51196235c2d785a111e23a8c74387231c2211a426a82a50556136c6f6846104ca10ec11c8c95019e22bc3a148d788d2232c751803f1bfa135426d88d71d0e159447594cb10da1f4447e8ded08c2014c4528e1091fb232c46b88eb11e3364c01f8dfd1d463a1c2b294cb10de48a4015811903fa034ca6a8dd691d7235c74388e586f2364a46bc7590eae15d43e3834a9197364c9a98ded1c565bfc0688e7e915f4b9c6eb43b78b4a1d5c3aa88af0e3610d419f83610a6a3a1a157c00f007e37f43ac87571b26057c0ac8e871c22040c2d1816b0ab615d47228e7506d60a767228e8f007e37f415784df053a13346ce81af076e0654870488985ce56fa43bc2a7053208aa346c5eb0b3e03542f346658c6a15ec1d8419b8216066a330c5c713bd106e20d8b9708ee2e5220dc48308e22e7a1c6d68b07190d1e005834688030f5c1ed8cd4871b32cc2388cba8633057494e430ba822476495041d5856e5b8a07fc3d72dc5005e36e8dda801f07541c680f3120a03fc1858d6d08d2128400b81cf001e239448e88eb11960b5c1eb852910c60c5e40395aa802f0c2c0ea8d6d094211a41c680f3120a03fc00b88eb11720f5cb2d430b86160e34079890501fe140c06f83170ea647ec28d88890802215c18c91d7002d100629485251b5e360c6c34319871a0c2c18b81cf03aa03fc431880703ae199400788e5123a586c46b4317871a03cc482830b01fe140cb658911091a149442b91d7002e073c332840086170e34079890503aa03fc28184e509f613e41858911091a1494200885723ae073c00b430b871a075407980ff120a003c48e84f909ca0c2c4b78d5710ed0c2e0ea838d099a131c06f83170632106c2508495061623ac8cb833d11f903fe07f92aa871b075400780f70cc235b218dc4eb1c5d07561c6890511e21a3418d81d50a06268c292885723ae242a478c68d1b060e34482891707a623c248bd01901fe0c5c8c28887878e46b20eac1d5110d242e0eb801691ef46848c483bd2369205617083af8c8e50ba1c6cd6d0a5e14b41c691fb01fe0eba346c0ff102a23dc6b6852f0a5a1a34151878291ef205400780ff11834aac07b488fad4e0c0a40ac81501e635b407f8317123a242c460863f16fe476c1df9194902b003c472800f01ee242c4828deb01be20543a9891d0a0a0b5c43b84fd23f6146c447885723ae509a40ac815001e239240ac905134623dc48e848305ae2054a1748d189064aa2462c5170ef921de43b96a3102b18fc485479385da1e0a007c1db001d1e1e28e928e8ee70b8c6f384772949151617285448da7099c93646ad8a0a4a322a9c2e1168915364bc93f48a8b099c9d4435785c6379a18ac4eb2d99008678b815902be445a00ec2e70efd005e48e941111a1003e00781e306320c541d889b10765003e07a89050da625c4369854d0a8a003c0ef81e30bcd003e2a98545001e078c319400f8d5a1b4c8d1831723020c548b883570a8a008400b800f003a074c0ef93650256442449c46ad8d5a1b4c07f85fd0cfe20543b946ad8bfa1b4c2a6854503c6179c0b886ad21bd1dce4a3897d0c122622369c317062a0e2c18b83150da60e22356c315235623143568fbe8da7154c2a281e30c661b4c4a685530a8a18cc2a696fd0e76077c2f247139e9a056488646d381ea24140f188768d5b06544a4469586ba1e1a1d7cdab01fe0c5c72b86d31c910e3607f83171caa36946ac8e68821b13bc1f4809b107503fe1d7810d01fe241433c8d00821b1dcc472810d01fe24140798d6d0c762e4c4758497123a0b5c1c688b90f820b5c46085130f2603a21c6d4770ef2142c494410d871a0ebc07f89050a8a005c00783150cf219ec0f081dd228a266409586950d5a04341d1839f1f5e3e6c0ad8f8e821b003c1d781dd0a8a07840958017228a19ec18b83151292043486a838b12f9043607f83af0cc60c5c18a810d032a245c0ad8f9b0e263e7248bc0ff075e198c18b83151f5e3ed4389c3530acd1a5607f89051ada3a3434a46ad927a250c3068932871b03fc4828b7f1ad907562348cf1071a1ab207fc713122e03fc31d8daf0ee65a8c0ea477383c60eba0eac0ff1b5e1c4c48b85050c764a0c29382e30ee60754ac689208e270ebc07f892512e21c4c48b863b01e236cc6d796ae924b03fc492897187a60f5c4be4925922e03fc1d7863b0e2624941718daf285d24961e989248e2711a41c6871292d33de41d09030922f0ebc18d80ff13360f4c1d7831b01fe266c18a86791c711dce16b82dd12d107563a8863b10ae21648eb923d0ef21dcc14582d712e225cc1ca8dbf079103fe1d78d83075e0c6c48e80ff0c76245c275928305ae0b8447281d511a103fe18a80ff0765253eb26947681ff))))) (q (q (q (ReplayFast.packedGroup 6 0x248e2aa854f0f02248c3be49819226181c463496f87be0c7c8b7496d85aa0b5c497495d8206041c17580bf0e020992491c2f10cb50286050895d01e603d449140a181ea03cc050892391a623cc47088bd093e0adc472951311f123962798d628db313cc2acc49f0a61029e27786a52d1102862a38559014e0fdc36c801f001a028446989130d4a420a053c8e5093e1264251896f08d2248c00a854f069a151c0068337003e029c4c0895d8136234a491c95d130a026c07a80f312da362c491498193022624833836b20b926261ac835f20bd260676c8ed706a63b6a4b7c8e5093e23ca472c01f001a02844b7898111a62394479496f89ee25ba472c0f511c213dc04d89890a6213fc28a88e5016223e24c4c4711ac623e24c0c0f3117925be35f896e92fb1b7437c8dff123125ce27b8df50c42511a4b8c6bf23c525be5f0842c929b1464b0740a3801a007c0838101045a08ac36380a292931ff42579294928f145ca4646f785d2072a2fdc6f70de2136cb0044cb8c26132c3c184c709a648cc14c85fa89970a541509233099617ea212c5b90849250e38488ea927b0f54a0e4145828a49b249cd08f209e033478e446f88de560a49bd4e301d124ce3a784ef0fed0f3e19e83ce925306349d645d58baa05da492c3e70861248630688fc923b1bdc32a96e8922f11dc292491181521e02485c5010fad2416384870306a923f615d943e91e310b4a6a842891d714643be48e585aa235ead480e891970b243b548af8a2e13dc3c080a90f052296a0b92a0913b02c4abb42af86d60aba0d6c02b02b20124a7a9358834b06940d682b2910713cca05853109a2535421648718b3e1a3c1aa48698a2e1972433c3d5112d20ee3b584c7099e1e0490485928e6f4cfc39b945c8b1b00b41b580492991152e2a4826b03e2152c29f858c8153169491985f101511a2637d8df688331a2420c86d890370ecc40cc12f21bd205e6ad9601052e0a54942877f0c9a136a408c2bb29851f5e27385248fab0aeca0491ef07f11f4e28a92568ddf21a421f86ee8e231c5c78787108f9f15fc3b7400f801e582a3d2c00f10211db6007944a8dc3003cb4246df801e593a359c00f0d651b0e00795b48ccb003c9c9464f801e4ec2325c00f0d8518460078b008c1f003c6d445ed801e54fa2dcc00f272d164e0078dbc8487003c121458d801e4bba2c5c00f0c951606007864e8ab7003ca5944db801e52ba232c00f2945117e00794be8807003ca5643ff801e4b8a1f9c00f25b10ede007929e8707003c3b640a9801e02a21aac00f0ab5008e007802282e705cc9b6433f8a321be43be432389de20ea158d38b04be0532157d21325a64ee2155c0490c210a768eb941082db58b43ff412dacc61ffa02bc58d0b01015602a8c430c7e312202ac6470c8634fa029c2b128ad00e6157803900a6397c6c9835f1ce900e614e8e8700a6397c715875500aa10d402b80391c2205b4b808b8729a22e0a01cce2b053a3a1c0ba803880af1cdc3a08ea3086e39fa01cc00f053a3a1c02b8e9f0b3a015421a80531cbe38ac01f8dfd0eb21d5c3a98755126e2e145c393090ab63a842ae85751c8a00e43e99323046e1bac38d8ea280af014c31d83551ce9015614e8e8700a6397c71582ab025a3a7c2c98055103a1f5c1918e1100ae04fc0ba87550c8e2e1a191c4d509b649e4233845f0e72183a02ac537067e384402a92791bd904b600782ab053a3a1c0298e5f1c5600fc6fe87590eae13543a984db0b3a05d449b8b852612156c750855d0aea391401c88190a6e384493c846701aa183a01cc039246248a409686a502310aae14e8e871c5605d45be429d80a6397c6d580531cbe0a7473f83610b1a38ac01f8dfd0eae13543aa84db055638442d48323113a093c399871b1b263a8421a815f299e4c544414323801e1d5c3ac80531cbe0a7473f82ab1c224b642d4810306c216cc71584d50ea6136c751845d086e1c8c6758ce90e861b1434986b30afe31ac66e8e4507fe100c2f681e9055e321c1368b7c85570d8401f8dfd0aca056c02b82ab1d46532c98a931e8557015c01f8dfd02b60d842c685650b4a535c38e85c9028221b411b92bf076d0a766c98e2b05561ce43078e11053a014c72f836529ae16946d542ab853a014c72f803f1bfa3a8c6c9802b00960d941558ded102e21a2155c0531cbe364c1b2803f1bfa00ac751829d0b1a15942d9830f01f21d4c3aa82ab1c220c8c97a85810e3a16e41f98663046e0e0c99187d51d1e1f4c3eb86e50dbe48a429e8cfb0c02217a1f9c0531cbe0d9401f8dfd005616342b2875507e6162c3748465299e4b0495d458b8faa1b946454465832616cc2dc871d06ca00fc6fe802b0b1a159418780f90ea61ba437094cf1032206c914886710e20464300858103fa3a3c331924e87e71d4c3aa8cfb0dce32221c1c03f1bfa1d643ab87530af2570c368819307ee107c8f88e44855700fc6fe856500a6397c7158755049a05a4155432386ca00fc6fe804b00561e92155c3650b1a2e1c5b186eb0dce4c5ca67429d807e36646fe4053855e0aac73f829d00a63a1c1c193211bda375c0668d9280a7014c73a83771b25014e01f8dfd0aca0a741558e7f11963a8c71584df099a0c8c6f6805307e6375c74184210af60ed43c640538f8a48a43e8886f00a635c47088ea10206) (ReplayFast.packedGroup 6 0xae48ea431791c20c5c8ea810502020ad45bc88e7035d0c5eb0e89770dee24ec4ac8643062e23e44428941014226b41ed91ac925f1afcade488583b226ea37bc96d125e1bdc4ac92a12b16477414093ce8def24bc288896d039e254415c8937015e1bda18bc97711f25874081831712b2073c49d895112da24bc15c85110a6a24dc05580af241625aa18bc643062e58747298944862f25dc16985b311f207642f08951131e0f648e78317110923e647088f90a9e151c4db895903a217944ddce63128926de4db961d05a6190c4dd81d912a205ec71c91bf02ea457a71cc1d912a20ae40ab8e99020243b4081911d1d3a15942c785bb1eca00ac02482ab05f61e843cf87fd24521f443fa811903d24d624ddc9b70a9e151c2f2947f128925064dd85550a8e38e44a848f98c7e23e249dc103020a4cea47cc8f911c22de48ea88e091f32384af4961d0a9e151c0e781d90bca250447c81d90206040488e90ed237e056c49d83d5235925062a785470bca22ec40381030202447487691bf02b6250493589349c7318c471c4e69856e2602183c2a309ae1e0a182c305060e4822157d0271ec63f148bd804f055d399e0338c42802b00544704e6585a250f231ed0fb0c7a434a731c1030202008272fc54f02ae151c0808103004214d42f24e598206040488d90eb02b23d8a72bd11121c605647ab4e5589e223f2729c1030202447487681591ec9392616088550c1a4bda722ceb7032a3d8a010c0211e2e43340ae90e88def1bdc4b54e41a39a02bca8a4e3f89e612742984e3d858e3c3a71cc607238901063a980408edf13f43b74e33a866053c3be42578dca509423e940284a7095c12982b28107020c02680048077160c01d4e2fa9ee01c202bc36500ad0fb627d86bf2c021874309876b0e860a5c2e783ed06a9384627883950989381e3a385350e9915ce2b985710ecd031e0058007018d1f262ce857702e24d3a08bc3a30ad2045c3e48ce09bfb0b04b34876092930b54ad589492879205e27c932d2c4117ee2fd86bf102d37b682880cd1e3d37ae17b9384834b00fc0d2446f85b611ba6edc2b72a2510061e98400971f0da45c748f9859623e2438c10710e1375e33b964892e313ec4b847d389221f4a369c2e50da5258e1358962821f15bc0874dbf8c364e1a6afc03f1abd080615e82009b7b0a1cafd4db385a643226d7d37b28a536ae0d4969a9b530af4b154da7856e52e26d2c2b72975003600695dc9b3b00fc9d04d99858254822f6c26b0bd9364e16d95549b0f0b2ca9a4d8387b614a26b8c51924fa24a44824d6d8a3224143c04d598a32355e16282e71221354e0fb8690922324449474d3f85ce526a680c27f29f933c627589f0879b0b4c25784b3079a4fbc417828110c933ae16a967e99d3542442b4c958ea6588a0dac6e70369310e01892b525752de615c88c6932f07a4afc458d8ade16324c0c2d529c64cda4bec65f28f125760f4963291f3041408088f8923319ec3c14041860a0104904491385d20992050c79101411bde08181050ded23e631681ae91db3fdc0ac8fea91cf17f447089071232005490c862d07aa23b229ec6a30d3214f246cc2d1091a277a45ed4810a610e6e3fe91d70a1e51521a6c2d3287905162798530803f1ce43988230803709a40a2401592260aec00a890d0036246416b801f2cae23e200fc01b12320b5c00f8913057614541a6849107d60bf43fe91d71c1a22f41cd80bf2c761b74aa2439b802a006c48c8913121a0aec16b82fd0ffa475ca0388d8869b006c48c82d7002a2de4486401b869a23e44738c4311b20b4406f801f0a2e1d5400a890d0aaa006c5bc849109e60fac271839b11e7145c6fa48e7869a23e400f85171226005448682bb117a0b545bc849107d61444a6187fd23ba0b5449b92a3015623643868460919b13cc2488d72869b244c15d834d2a2622f21a6c0f3003f244c00a890d120213ac00f88f901475a9cad8401f922600544868901091a2dec48c82bb0206041c00f88d918860bb438688bd04ca0b540558c94803f244c00a890d1202123427583f9132e201200ac9130146241c1a68901002a246400f88d916f611dc47c895d12f9007e28282d707f21ff48eb877903ae191c46640159202005400f88e7117a0bcc6ec96452ab6526c46c88f9016611dc84a8739216d239e17b9390869b153c0818015003e028447984f501e622f44c089191b0a145c4a388d9018214c446680af0932128c47c88e7069a01f419e8fd6930303cc4bec8bd03ae0c2c46648f391da075c4668e0710aa077446340a3922633a405082bb06021ff43ff91d723c2028c4c0962f095e13bc479849f01e622f416a9513126e23e4055851512fa4c42051c3010ffe47843fe91d723ba041408082c7014606bc13581cf0bfa2364466962f095e4a349518919134622f2674c913120213ac4474cdd900a335641e830299670aec9ba875e992b141c49b4c8ba45656c2644c4eb2a95321e24694aa98d711f437487289347037c4d1446f815e11ba624cf57216e033483c4c4385d6040c08380bf2a052e5627e96ee890312043eb48e5892223925c9c507091a2dfe275852496f323ccb328912968b14143bc4b018e7237624efc503255126c624187d693471d54179920893370bf44ccd4290e5526263bc86670a4d2616a0891d11129)) (q (ReplayFast.packedGroup 6 0xe742628409106e24ac079833511ca24c44dc8e0f13550cd6279853109a21afcb00940b066a10b2495c7d5106e03cc72988be906f03cc3fc8837136a24ac4d787510a1e35c241bc0f3098a20dc4c8893105aa0f441e581d712b520de41b87fd2d3a245241bc751106e0c4c1888e7f117d20de2788914881303cc20488f5098a1214474440991ea246c4d484ed06260c343a88311117e0374289884b106e1024349840b0fee1eec16b87d51c4602bc72f809b11b623543808e8184d61d1a4d4c90f19aa246c3ea88bf1ca6245248fc2d305aa247a3eac7d508d223ec4118e6e925b193446248479352208c49647d58ff224242488499108e23d448d8515254a523446d88cf121e0b443ea8915283603cc46488bf0572539273fc0dd0a26212a73dc3330662001cb5a49b386624dec2bf8766908f39bc4238e7b0932144c06e82d70ea21fe41898311121223d427689b3109624543fe941b05fa0ae44644e7b88d239d641188fa908f127c24888469ae30374189831109e220b6a4888108ff31fe473782d51059208e28689ad25165b0a3fcc91b1cde131447483df01ca0e743fc82d51046244448a48238a2e13144748469061a0c3c27b882306f616ec48795b328ca126446a88db1cd223ea411c2d5103e208c8ee88071bce23ec95291cd11b520b6187831107aa143c4169426879701f41e547f98ff223bc48a8d711aee246a6b8c6631ae1355e151829b115d1fe645f8d570e9e0aec16a80dd06260c4428887f9100a0bfa44bc2bb07aa225a737c0f3117d225e3218896898b03cc2624e6d894625ca262c4c5117d39ae0598da69cb30b5c72c4e0b900e1e6c7054e5986260c3c28586e52b5a50924b6c1f12aad210e4b68843088526ee34987610bfa534a262c4c5137635dc72c43cb861e0c4428883cb01d5396672c891a9cc7197ca264e5f9bce23ea72cc9bb098a394e27b85310a2a03d442395b311f6238c6ed88d49c7320b4af44d718a260c3c188890907aa5134416c63f1059211e47d8751108e243a262c4c51c7226ec48a893309e614c428b891a926723ec47a850d01ba0c4c1888471126635c271cc4c51c7202c447d4e398a260b8c4dd89150e9e388c27284f10a62134c71c92a711dd38e648a874f0a260b8c71184ef11e913164dd85150a62139426488e5122a131428880dd11ea26ce48784871365131628a89150e9e26ec06e8313062238e428884c50f864a8c46d870108c202acaec891a9c73145448a874f1376526c37c82cf08c202ac2888e2381ba0c4c18884c50f8603a2707c50d2d8611f43de92271359211e187847d108e037418983110a1a11f43fb8d71908626b26b6c60511f9356647795bb11e9355e27888ee99ab0c34189869b09de4b346e54b798dd20b6c05a8de8908f110442396d89377125c23488fb0a1a26b442487c32d8626ec5bc891b0706238a5bcc50d135a21243e183569377125c24e89bb11f6143447a80dd06260c4449989149377125c288884308d226b447d49b785da22ba4d9c30d06260c443a7869b280221324d6c313061e02c4221441185864b72207c40f0962104211cc2c90d8254f20d6c2390359268e34991e11911263e24696a89313281454c885514e925de24c8d6292db0c4418987f6888312c425786e5088125ae30b83548647120c74a8323115612e441e89b092b319cc43e947692af13dc39f87390ed60a549eb49518c8e4a0a482c2e7058a13f44824945a72a1b1c9dd4941900a20f43fe91d705ae1414275898925ad24fe8f991d49277383c356493584e6434a491c65f2bd124463028e54921b28a404d8a62920f080c445c88b02310fb62bc85f306a9005600a83ec8bf700542fd4905802a2442480c0151aad23e600a8d5891cf00546b648e1802a35c2212c0150849234e00a89048153005405448af802a22ba2a5c0150a95003e00a800e8f4b00543d246e1802a1b82463c0152d491b7e00a86de8d67005435948c3802a388a361c0150d85199600a86648c9f0054327464b802a192a307c0150c1d17b600a85ec8b7300542dc4593802a164a2c5c0150b15160600a85808ab700542ad44db802a136a232c01508c9117e00a845e88070054201486b802a21aa1dbc015076d0e0e00a838286ab00541aa4023802a008a43fc1a50255155632389a48a9f159473345478df24ed2020c48d2551005600a81e10082230a1e6cf1502be4452081cf050206444c0ac8f588207057c0ad8f128203078c07b4041802a0104729867b1cc50106080804102060c161e18fec8207040c02083c31d9a05647fc40418206040443f40158aaa153c2a38103020200540e981db0cb60f3418280411ca618c472c866710ff1c4c86f4305879a15542a7801503a6196c0ef89350c863a6c74f8304879b00540ef893f03a6255c2aa854f0cb6394c72f8647003a26ca020c015058a010200ac015120d0c5ea85926a802b005447040a18c0e21fa00ac0a10029041e1ed864300fa0f34b304105a546477c8e640a1820a0c5c07b85550a9e151c05081070cb607442f28e631185041e05092fb060220043cb84f70ed61a4c28b89230dba35dc23487291219041618b8015020a03cc480410593460b241798105020e037c64a85550a9e231c32d92aa918f0f6c08081d121be230c469810b118d221666a88aa90ff0f6c275887e8def) (ReplayFast.packedGroup 6 0x1e2e07f878a99ab4744a084c8b830e1b0a567c2d505a62b3a577c5bb0e5526ee251958e937313d44dac4a31ae517462e8814b0b6118963129510840347843a7962f04024b124d7c2bb05a60be43ff874f287a181c0bd8e47040312dc10049ad85b247b2050c2c1014126ae91596f08e2351b438849a985a22bba4d3c9bb0ebd26762758dcf1725264e24684eb0f2926462de8674913716f444d9472930f573401149838a8a5b04369497f8a22190c03e92a124be24f24bdc00b07e925761f1956a92b70b5c8e9928c92a7191cae0494385ae0ae4404d1d328211e563ca880892835024915848092670b4c94d49318b4a1d4c99594fb030a37340f895c8925b0f4c32396a292570f6c31f96a2924f0f6c59f491f85be0f6c03e898292372504b4e49158652529a487c4f9065a4c3a484c0bf1b190a6e28c83eb09f61d4c3b392330d920a5414d88e7296a1e0a47dc6c72b791b7e16286de91eb13ec1db8766880f1b1c20348ef869e3632474c6b30e8a175c9b3835491c71beca3284d111aa032436d864d0c92136cb02835491ab07dca6c477d8ea656cc6e682c90d821324263861d0c2620ec2c9829f0d221df432684da917f005430e86130de71bf4379835490971734995482d858a1daa3f5c2ed0e0a1e122afd50b1129132e1f88dac881708540d743138c92132a188c64305be51ea146c51b051903fe07f840a852347f44ae42098abe3c2a07fc0ff08d2120c246847711ea243c47d83eb0412246c69f86f9129a238c1488915105a376445f429189f61afcad988f08413242407f847711f612344878483091623a418983110ea2141410483d31c02215c738884a84131d4447a83eb01fe11a4189831111de3564ae286930d7e1b1c048891511aa0afc3af88a1114e212c3f582910411242607f848311ea11dc47d83eb091a243c24588e908d213a427589150d7e3562481c8d311ce23ac17885a70cb5240619288dbabc60ec2416c4eb0e9e0c4c18880dd0a0e20b2467c6071bf9232615d84eb134e3222262c3db085b5b7ca264409856e1a7c21682fc879719344a1430f9c0a14a2186c51905e60a362ad80ee850b0f6c4c74283ac7e21520a2c64d067d03fe0a28903050613ac48a84e711ea13a447783cb051a23ec14288bf01fe1312142c14512060a0c275891509ce23d427488ef07960a3447d82e3061a238c07fc2850812242423280ff11d10c360a28903050613ac48a84e911de0f2cb768909028a240c282830f062218fc3bc88b70f320f6c1e44283828a240c1e585050ea20c4c1888283061a131607888e28507051448183cb0a0a0a0a186c30d117d0f2e14688fb028a240c189830f0622246c28c88db117e037428383cb11c60b9c2628781271e39742298e7c898b051448184e509d6240448a43cb9236236c45f828d11f614644648909291a233c0a28903098a245414688fb00fa0f2ca5083d307ae139c47788e908ca23d2262c5070989232648d88db117e051448183db079614a44678863100e39340e788c891b70a3447d830f0faa36323fcc63b0f051f566ec845708b64622353c3db0a41131606e831106261d3c27587f710b22dfa186c0dd271d0a3635380b10ff21a9c05888bf0166236c18688f50156102c28084350faa243c6c684c4850b0adc15c88d50b162322141c313062214941468857050a0a0c42547d58faa556c48d47d5881224243ea891509d60aec146440987b610223ead6f311de214c27487d511a922662758c8b10111f5615b828d86260c44954828b051a4e3a353c30d08161a9c280830f0626110c3ea88e326662122426c4fb1201208e28e89048d4f0c3c18985010886489c42d88490f86037441180e9051a1a9c27484eb11ea238c47789152dda58d44848e35121d210e39f876a861b0c34205c14512050c36421850b061a139c4268899081635a244cc843109a139c28583f7086a051444c84a5081635e244cc843109a139c285830f1132102e292830d06260c3c42b8859108220e422180cd081522666b7837f1af12136273850b0ea20c4c188938e9087210c0a28313061e240c48d88bf0a021f5c42b88412b5e110a423c13304810dee04d837a90870514189831101ba143405889ad1092489c3e180e9051a2134273890287970b7c1e54145828a03d44714827a8ee0f0ca76481f872e0d523fcc8e30fab03c445f46a786260c3c42144c59236396447d442d904e103a1bdc69f081d051642380f3117e0514262830f0622144424786a7121210b42dd83d906f6246c40f8821247a22641e4872b0c761f52353ce7509ea0c3447288f50ff254c431082c90ece2354349809b081e1a9c41f88db100e4a94b0d891a8ff3131447a8cd512290dee186830f0b760f641bd47d58dba23120a2c14511dd1316262890e8b171b3490344c5828a23bc26284f51cde25dc73a44c5828a162c26284f309ea25ec24289928b1725dc26288fb08f623a2230c6b10b1510b61ec84098a1e0c3c1888e38828b1fe448480f30812145ca46891f028a1f542628d770a6223942648847122a10b42428cd5121e0cfc37c864d08c2117402d834a885b254c2168926908f13144744145898a05140798847125625fc2388986908f1f542048d77117e24cc423492b890a11ec4ce4837846a504c496442d87a20f2a0a2c4090a2e1f540a244098faa))) (q (q (ReplayFast.packedGroup 6 0x465c8b58c0518de59f478b8503008229e2637c2bb14f530161d7919722d6301416982d11fed3016b3e850314f629e437ec2bb00810ebe8cb916b00da340c6e88f1709360f6c53b88bf0bba1bf4b438503075e0adc954848314e10ebe6378c0518e6120c1d74d03a32e239e8b5806d07b629dc4738d031e2f0b4c16b8c369a07140c50b8a7914fa191c4a191d113fe5704b43969f1e2d239e179831322ce239c241848d0a7e187447a8d02a3e3120c8edc2b72551409e813833ea3b306ec1e181b8a3a71d0c3808272a3a31234a1751c98592100c3b5519787a601b237ec6c12af237343a186fd09b545c61ed8a58a2d701b41e98a50a2cf374495282f30626239c30e8cb70ef709dc6ec877b229d409e0a28649204d448e15b95c0853b0a7442b406d80da4e0a88bc1e104e5148e241848d150901b6291806d0a0659f4b5385269fef24246054d87857253f24b8c48d2dd518a651183f91421148e291806d0a3618a450b897113fe250c53e497185a629f432394112d4622e445d9687107a201c29496d7091a28ac4b88a78925b140c49946298a4601b431484e9125a140c7008863100e27d45128caf8572565a496c2d309d2140c4968e0110c6201cad58a0c8c53148c03681dd09d2140c700885723ae18a43f284e90a063804431880705a624b4b6b8a3912da473452647e5943e57a4512462989d2263c7fb45238a463744036898f14f1102e6ec87030e124aac1798dd101be0b2c0ee8d870c521da487484fb0bf24f1420595228ef7115c6c6452380da374428184e91c02218c403958d131e473452444638c86459a036ca1308c601b45288caf0a46120c3bd85030fc91dee23483950a06146c37c85470c76380442b923d07920cec22e83eb14a5148e6578dd10a061dec291446394a2118c509495190b24784b648a5c88c7140c0368caf08c61f96700877b90ae475ca088a5e88c7448c1f3c48d14b501b65288a1300da3744274851b12a222fc5298a5f0906140c1ca875105c2191c291885710b2216c8eb923d0f6e1dec1e486dd0676563451d87e5144e029404d80d70156564c2338463052a0f9c26488431b861fda4a8c06d1ba213a452c855314bd01b60368a12823f445c52f406d80da13a44a88a5e80db047c0364cb785921b2c3b4411f85e60c4c473861d1bb21c2447a8cb70dba13a4281852310ae216c3f787b71b1a02ac9528a3b05b209048f680d7047e04cc513809103ce278416486cb023e08ca891cdd922463632036ca5914b613a42818e0110ba2204321916710ae48f449e807b00ee01b44fd51678c1219c28afd2412bad01b62468d8d0156216c3db885d1102035c46f80d9005201b4049809522be294a036c1932b1a00143d4806d03b209e47d3515f83b238ec33985fd0b7a575c5ad495185c2254245fc495117e5802891c45723411fee15c889485070aec14147e59b9a5504abc86c10bfa187430984db13f61bcc2e7817b0e8a1d0c138849b13c2293c099831f037650dc3fd87e492f325e4a0851179476296c246854d8a0a15325fecbfd0c0a300a889d5790d8a0d52888d0cf1e564bfa886c519254a38ca884d3a326c6093423146458c8219122ccc5650b8506b62cc81ac9cff39fc84a50f1891a120c68150e98cba53eca4c4de19bc2509a870c48d09062e6a86bc5192a9143561c783890aea4b1a864c483150503ee26484c701f541ae86f8f1d02b243c2833d1591e4e057487d4995a4b62652832d06d1e820334852505d89923a84a0c845c986b13ac2748c349e570afc52e436d86f20db4795479b8906026c29182050f36218a813c6b3204d33a66748302845f1b0482e822e82430b1c090505dabb64ab26d7c3310afe36ba367c6cf1d1540c61f5845d00b64c42813c4950df21d0c2ee8f8492e31254abc83eb2bae25c4314834101f53fde54e892b15491b8627e86e08ddf02ac4a645978b2e1bba7f5c64f11c13ebe28c946492e312541f584fb05961afc4b89293240e4f9a7cdc4eb14b93e1624a83eb0a321be44a688eb91d647dc22e4f2989ce294a78fc4952c763a3e24a86fd1d1d3c5e15b8a2a9e27498c2ba8f0a9db3141cb2f4ed7856e3a8e31f95c092db09ac4b64ea189924e7a74ec1f104c93a6e315861b06a90ffe1ff80228f8f3f0480f91111eae438c8da815925391c1e38787070f8d3a6611987330455085610a8c94842700fc1094db7a5962e3c6db91669d2f174c2ec83548647026c1914e93a96e36fa747c3eb0d661bcc745c32b29e50ffe1ff80688d230fc43484d31891a120c6984b0d89ce13a45864889826608ea328d433029e22221fdc65107f53a2637392e927e93a1e2dc8dc09d0b4f8c42b4e7f819a416a73ec4831a4534de2418d1c9a37347c68d8d36922705244894e75893a35da738c69f0e5939be1658d5a8813121c04d84089cbf539c2c94e5d8b265ba272cd2ab1bb2581c378c6f10c9d394e04d80d69c831a7c04d92ae9c73190c9794e3589d229ca314c6290c320d52711c6431279383eaae88b49c0b150c9b54dfd8e220a9c0c24dcf8f1e213a6bcc1a1034e0aca6b8c2d51c8135be2ef87449ad313bcb17450f8a1e570264bc2d705a2325a6acc2d705aa2caa4d4c2d5135125ee2dc8dd881ff25ec19b408381fe020a29ec0ff0a79001607f8004909f03fc427478981fe1e223c7c0ff0f1d) (ReplayFast.packedGroup 6 0x7c427484770aae1b7428f8eb30592465c13586c12bb608b442987470e8a5434252519789d211dc2ab86e514113ace16b84e908ee37cc4318807219e0bfa704cc8b051601b47048805107a141466d4e0985ae56ac5014c8b851601b42748eb303ba14141808805107a3824546441d99161072759c4772d4e37ca6a8c28b00da3acc8cb8d5109d224ac5194d5183ba13a423b8df310c6201c16b8d5105f9465e5178eb38a0a586c402883d19b5384615b810b2bce0a3c1024d9b87463aca2a9c6eb28a10a2e6cd828b0aa6297a62ac26b0d82048caed85810d864ea22a9c06d01e2074c2748a930aa60f8451288d1232d154e59b88d118a90a2e6cd806d0aa62954274850508ee149442b923d23ae216452c83e10515154e078855303a613a46c389d307c238422a9c4e9151a0f842a9843d83a6286a145c751072a18fc9069427079210f414587f69c033e149924d9b83ae13a40368d9b01e2297c52a8a1308ee20526cdc4e903c6297c52a89c71b0f0b8c0cf4d15ac02332e00a861d0c261602618c74b04be09742ef85cf2a3530165108a8f11a22752601c0f114bd234616f819e8853140c468411f85aa5082036cc03023e366c0368dd114f901b608f806d1c02366c60282ef2b26073c1808805107a29dc6018505123629ec4d8842914e1301608f8c3114a1300e08f8c311c022e4e5288301100a20f46028b9297970ae44ff4b938a52123453c4b81972648ac29d4b0d94e2120c586411f87a6047a2a6c6091995047e08f8d9b1ba215346cd958d23f62e044c7850319b6218c4038d8714912e064c78a088a9b366c03680f11c022e042a681930a06336c42e888103a234525c0cd9b1ba2047a2a6cd9b01e247ec4fd411f9b3601b4177958d2b26380408f854d039e2f2c1f083af180610a455084e9140e0ae452390c91701300e1f08a07162a4b5c54f4bcb80da366c700854d039e047c17795932b1a493c5e5922308531d4c28d80df07d6125427d86bf09c623c421496f70af617cc3194bcb89d22f2c5268aa11cca2a9a5e5cbfd17965b54601524fab1a13a428282d70a4e218c40391cd190f56ac4fc454d87a6366c0788a5f1b363804078958d09d21414293885723ae28ecaf78a58823f38046cd80f12b1a047c8fd854d07c22a842748a070572490454e411f89d2047c1f08c851992321c6665223941a0ae452682d105fa2014b46965a8a9b13a42a682b9249e488c552524f857213a428296e10a4d15365068a09091a1532920c50505ae0102911c97105a229328fec0050f3d47ee0e7806c9c03075c0364d9b98624e0a6a8c2b913ed345652d89fb14b20f4c4f08c378c12264261ac0911b3530ce04d810b208930c60e9806c8143190c0504c2d85b251f2605c17b05be0e54321946e8a43122c53744898912148258cc85723ba47f258ac60928092c4e3068d50961b28ac6dd8a3e8a57493cb3e42178a060b044a0406da3f638040368b0d042e30c461b850307b634fc61996f110ae47749528c0b01e24a8c5664217961a47ec700806d042e1394275852b01e212bc27284b307b6190c4528b1911f259c2295cd1511f2345a10bcb0d23f6380403682171a7e345c181885723ba4a84911421780da38048fd852b162603c458691fb1c0201b458a8b1724c22c642468216962703c4589892703b62afa295c2df00fa3b64a62848d0a552c368fd8e0100da497c5868c31248230b4b1a8c34a483385c9204b0da4be01b492b830b01e22c34b1a9670a4af38048fd864705c201b41859257250549861ed8b12a4bf47ec700806d24be30c461983db2de2215c8eb944d2481497ea08830b117220f492b8529091a03c458a525787b603c458952518c824742927d6352d0d49060788acca44703c458c521f8c8e0f5c94152198c8e474207dc34101f52fb6246848317d9484e2468a088a9b28242a689f8a41314a424689d4a3fb4a8c50851fb83c601b28fbc48d09162c1a8edc56506ca170a8cbce1113b145ae95089bca21316a4a8d4f85857e270a563c6050c122b1a795d44d13813a2695089d89c2313a44e98553138138061e9806d0612450a56bca1f0c8e2a8236bc63f15ad085e28c82e70f02468422b81e30a320b9c3c0870311f2133c94785a5109a34fc162875321d24cac2a085f92dfa1b5c1598217042224e2231c3d508c5174616e8e88868b0d142e8490189f22402670c74f1c2116360ac858c90ff15f443f4cdb89d23802485d1092a9d089622a8d8c84270894109446b88d6242a493c503124d0dee243837a88230b94208410d88e2043202bc15f00ad335e1d18cd699b30adc79548d58dea235200dc2e90035152e174854a836b0b640da44198afe106249bc2d5126d21d61ae887499af15a46704c2385a60b545664bdb85a60b5c16a8ad691cf0b4c16a8ad288030ae495443af85a2291a036d19700da0ebc200916b07ae140c61188e717b62bfc950830b23ba336c42b8f851362333a5edcc231ba2336c4a181dd17b5239e8b59197075e01b41eb8c2305a6140c28f8cd70dfa336447380f68dfb13ac37e5167a54247743fe8c6f29853fde24184e723b50ebe1d793829e2f01f4a624c73862631ca681c4832df531ce16491c9080613243b4861d09b6234c6d643afa32e45ac03683af1ba20f6c53b8a1714fa250c0ee89fe980b0f6c53b43af875e)) (q (ReplayFast.packedGroup 6 0x69411c800d00da147c133885321e2129c8a744bf8aa60694006806d14e6272c51584771bb6294425f8a7709d21394295882d14f21a4c1ed852910b61e5c0ef872d0b7a2792274ca2b1bb613a452844bf897e0c4c50b88d109ca5a1c41686df0d921ab632684248aa70034036855314e62944b3e8c8a8aaf1bec9da8d850b5207c406f82ed0eaa06122a9c0f12cfa01b40068a73139613a646881d3142d06960d2800d14f9069627486ad034a00340368ca9147e08be23b850505ba1bac2a984b11bb906966568ccb08ee1ab461b875309d2003468180df05d6341c16481f1268a09ac0d28a512d0e08bc4d085569a0f14140068a5114ee3b5c5154d03939637ac5284ccb8d5a30dc274800d14ee332c42996870982215c8eb8a790dca4832665ca5114f2202c5154cad8d5a13a4006806d1953341c6548e3512550696aeb86cd0bea08b40d291e698df13ec36695e08d5b03c4274800d19b629dc356852b19951ab66c384c110ae475c35681d3159930deb3e806d001a13a461b8d0308ee342453d8c6f12362942637ccad18de0ff2684c0f1186d340e6838d0901e2246c6544cfd8c82517a61bd67d001a30dc66dc00d00da29ca58cc2db0dd237a22a9cdf90166154a530c8072c351e56246879489d300340368b1919b638d4b3e968714fa214c515961b2c22202c4028a3f14f220f46f184e907ae298266dcb19001a01b466d8a7314fa11dc26082d70aae218c37286eb100e29e451f96d714563396aa0853499b729cc53e8a7b08ee2dea58ccb19001a03c45284b199632003466d8c370a56294266dcb19001a29f4665ca792b32272a61bca7d1b0e272a58cc06d001a078c65449ad9a0633f24a8c0b323f1245e8ef87fa8d1f190c61646878db63614884896285174aac32495291bb20bcc06f87550d0e1a3c6d182b305160642474c1e91111166e0f882ed0df61b6ca8b826b1b82192432688e9094a30c225fc2c5291a131c25f456181661bac8fc453585921b046e6826b03e21874309959f0b0235ba274d6010942332a261c10b2a3d1076352840c82470b1c06f82eb04d607c4a2495db045a548c09182130b021072260c501122d12fe1898e870c3a48ca21ec1d113dd0c860eb8a8c801b0c8400643e1858e4d121e9c863100e292c7168a36874f0b4cb6b43218a065a9c66d428b802236320cfd4fb0cb616a4369418b816626b200bc2672719003629a828b00da0f4c0cf843d14aa13a428084770a4a217444088571082254416489fb186e29641f0800d147602cc0c58a5b1ab6376400b8a52831702cc30483e109d2140423b852510b2216c3cb87b710ba2204412885710821fbc4c88c6b2a0a1ba423182412bd6036422284490092166c8a585610b7612fc26084c306420e9a006c60905920bcc06f875503e2556c9a28a5b132227841348b1908c6284c0c5932700361b0c385800c963337ec2318a1292a313a44a8443da706067e078828b07a614d4036843d033e214c23b851f03c62c644e983e12342129cad98dcd098e17f471d863b251d2c6628f847709d2140429280b111a2214c13e90b7094e08e40e98b1884fb0b0c062834703e2099c0ef95de833f078c27484770a02149442c91e11ba6074c274819f04fa23442808ce4887b01b421e4e0190aa2a42602c35127810f4e29a828b00da0f4c0788c0514aa27ec274850108ee149442b8841186e296430483e110ba220492192aa986f14041898dd925561b742d28d8d015647e4529867911e90f4e28f83d301ed30162748a5512a3140423b89510a490f4e29a828b00da078c700843d09d211dc280852510ba220442c8839186e0f4c60281d316322702602d635058a54f40e98693141e103450c43d3887a13a423b85010a4a21744408c3703a6217444084e9180a077c1e94c3789d223444df846313a50f4e50f89f513ba0f4c61b4e0180da078c21e850109d23804468819f04fa074c6724b5b945e026c53f443d8a06336c5ad843c9ba726fc42a89d696b7215c8ee91fa91130b6444445359ba62d6c0ed828b270639bc0e781d9112227849028dd90a6a419a43bc1a110ed481617980df1b3a37648fec5350041186616387550d823734a738619107539be145938300da076413c82f301be0b1c6ec92ab2b9251742d283550e221a1c0d08c929be75724a7d4b5b9ba60a2c03681db039e13a452a850108ee37cc292885710b21fbc42091e1147602cc0ee91fd16b639bc6ec86dd23f2481462d4b5b83ba13a428084770a4a28ec42b87ef1be61474179922318c2318c1f08d5103b22d6a911c0b3240a1ba452d5205a3da0b645094e0189d211dc280852510b247844e98e0113ad47ee95089ce99cb288c6728a1e9ba7073c6e94e0980fa59726e9c28b00da374c7048dd30a3a51948fd51fd944e2964b0a8a5ca3f7374c07881dd09d2140423b85250a3a0bb452d8a5907c235440ec89e0a32f47f40324eb38d3e1032704c0f114a9374e2748dd303b637ce4e388d11425374e0ed8a549aa3216c3cb885d110216f490295372bd5321e5ed96d6823b07c4134811d0456569c924428b80da0a2c6438d50992b1bf45524c5583e20bac06f8c95030e0b1ca918c549aa32a4c2748c8b8a0211dc6e94c87851638246458d5100da13a423b8df310c6201c2ab86eb05ae321c27484771be6218c40382d72b56) (q (ReplayFast.packedGroup 6 0x2a2c14d81b515350a6e1898dd9053618744694cad814a585c6e18dc7148a05b448cc1d714392066b0d8a9a881f031484a4197812e078c0cb41bd94ea0f445334197812e075c52b8a0501ee06f467e8a31012e238c0cb96d70ff632b20cbd543012e1ffc3f48839032e13f431096f30ece585c349820b0766042cac6831d172e106c20741978ffe48b44f5810b032e58042fe95e702f628720cbc10b0ffe1fa49169543014a585c50e8a751c2205ec0cb83a3074a206482f452b8aaa2ad20decd0301ee33f413d809715360bac6ec851d11de246495283130a5606f42538ffd071e337c89c83bf225d340e6818a969a0f1b0c0774d0385ae550c17e87fd23ae340ca088bba9a070b5c17e87fd23ae509407b89432b1a310267ec1e1012d06fe17081be812f025c54a476f8d261dba637cb5f03d22d9a636c26703e25a542f2957d0b3e1b4a4c8c4871ce12386a53805b071120be23c93fc8407314464e81331755025e10180f1012d1e961f588f08dc30f6486f46b783be31ba009c013000e5a0a101c2031409025e04b8a568407274404b87e703a6295a04bca95140a550c48b82031b6a1adc04b46cba4ce0e642dc828c81331b34ade4095890e035c06c8099012a465a35bc2c903f516e627e86cd013e0cb46364239864a0e2a04bc0971b6a29145188d8d0156369c36e8dd8840708e453a40979b6a08e453a80972a86245c17580df0a3a080c16481f11e1e4c9c2dc8627038a1e922dcc4fd2d621b8436586550f49080e18088010f2e1edc72c8d8d01561474ac68a8b152e28c423e80d70122026c5408c730d6e4d34afb87a50b7220ba04bcdb5012e550cac688e0812f36d428e823914ea550c04b87eb06020b243a984fd0a3a037c78794c109c6363405f80b707ea575c17585fd0d9a07c417b87ff245a568413481e4812f556c47f8a1d14622a5c169817b0ff61ff43ff88010fc248b43db87971322190c03b807b037656346c68a8b015611f406b80d9012e024c3c580050f421ea40378197040654e41554ccb82162ad21e7c3d9079d32de17d8895195b0b5c6284aef88f22bba470ca9b11c2142c5454c738f8637624c8ce3914391fae9a387ea927b0ecc1da832d0732008a48bd1d51535238654d895b143920ee41d86170c4e3fac46984cb8d72132a41dc4fd2d624d3437086cb0caa2382364c6c91d1520be9c4864e904b144407547e796822872332c2f12c0e1f9c3328297104a193c415c92906a9209635892848fef57fc52247e78a92195472e47c38c2e189c2dc47878f5201ba3b1d1d518a11ab631386e0847308e454a45f182f61feca6f95e684732814304823929262a6a231c7fd097659ba11fd1ff2dad08e623182391b6a37441798dd925561b7415c87530752373416488530d8217c441d857d0dba2a2c5228a8101660b4423882f90ffa20043f787b7047e035c0f380911d310ea65188a8b1cd6291211cd55b04723ebc4e883a91461118e54a8a05152e1824180880311020f542318991143a07444f540a981521e02342c51125462f222b5cbbb17924a8c0578cca8797144449b43a99bb62a2a1cad50b196d0a0654d952913a106f618988f5076e187465684da8307245c9504181879631ca064c3130d5a03243858786826b0aec4ad40ed85ae5902042c64307aa0e5430284f10e9e037428882df127a4fbc415882f050206040c1882523c21fdc3e187e7075250dc3b180ed037a00cc2b58685010a04d409b8dce8fe71ba405a95890fe6211a670cbc31726301a66dc07d1c45332e25d8bdc996f530c17e82d315a132b62dc93888e4f1cb421d872699530c7c1e89172929f19044a74c37a9be1fea605c2c9115d2e4e1ea8511181524c63e18ce08c232534578416d85a607a40b687fa88170bcc9558dd901be55fc308840b12612c660f88232961b0cec1e441afa79606ba2e4d16f23320dbc7a142ad8aca172401882ac95d7437c7a3815f234929f62de898c92a30e442d083888eef0b8467e47178a221dda25fc6f911890a2e6ec828b0e2d105e4a883d30aa60b2425f81a5001a336c2808a7d2b66356c6ec84e50dba130442b8841082d29f653e8cdb135a003453c8a51147f1ba405984770a0247346ea87fd09621e724d6c0f112a30f4c2a988532d0e12fc006806d147e26b423b8950935b26b45874a7d801a12fc51f4951adf6272a20bca3f12a229c21e9c4bf034a003403683d301e2376436e8a73145628fc7358a5087a7105c1e949a1963212c4b7d47298ffa07a43f793f8882f12fc036800d0a3e105c539850101ee58d458689ca882f29cc4e58a2b147e105c53c43d3acfa1ca425f800d19b61304431880701e229441e983f9147d241e2b68906909b02cc0588aea8e5312fc006806d2cfa29cc23b89cb2df628fa35bc6930d921adc394864f2a5d1b7e275962e8d5b0c4c8e4852b8a7e1ab20e1c2670df61b6c0e185f9033d12fe0d2800d0aa612fcaad852b0dbe2e4c18992ab1bb219343c3c7050b72136c65b46df8eaa0b249a2878704ce37642fc870b0b72100c65b857d192514ae2a981a5097e556c28e800d00da14ac5398a2b14f2294428082b70dbe0a1453b46dfaab629e41899529255637642dc8a170c9a187416988f52d0e0102295c1a5001a01b428f884d21e2129c052907909d328ac04d8a70897f154c28f84bf01ee) (ReplayFast.packedGroup 6 0x55c9f293e1210246f47b180cd02ba42fc126911a8af3055c9f093df23763d840ae91188ac307740f181e103ae158404b8ba9168e2dc45c6828316a515860eb81e303ba049c04b856117ee2f0c5e982bf0af115860eb81e303ba025c42481d703c6077409380970ac20af42bcccb70ffe47844c4456b8ad62b0a2b0cbd302162f4c43b8caa88170db46654215a1be0dd410a4307977650445fc421586e63c0a0cec29726dd05560ce819b180d049e04b8127042a05540ec85792b9e45720aac30701e2025c183812702aa363437f81cf0a3a0bccaa6951b0816376418382151b1a0bcc06f8755011635e431e4155812e0c1c09386ff039e102c10a8d8d10f602ec2b08155228a4ed22b0c3071b1a049c10a86ff012e073c205887b017602fc17980df0eaa3c2c9ca8d7901164ed49bb89610716158243dc1cf1b1a0bcc06f875511223c2c6bc808b1bb11bfe1838127042a363404b86352b9e079412a86ff27c22e845d48b47194e2dc212ac1c92ae90856183821503b6076413d955b04e5085610a8307024e36340788adf03a205d46ec80972b9e095439c834f10f52b7e18381271b1a0bcc06f8755012e4aac0f281c504e60b3499c4215860e049c6c682f301be1d5404b85790c6a06ac0d181db0566091c1394127860e57cc6708dd903ae07840f181dd1b1a32b412c8097042a2b7c045825905e6037c3aa80971e1604a4093854100120a4e0c882cd0565085666f8ba9168e2dc45a982150e9e0b040bd82d32ab64aac637863b11de387489e9133077e0a4a670c679255532b61838d8d1bb207840f1825104e52b7e5d48b470c1a2e32183c0f703b6077c6568adf03c6074c9f080972b9e18d418390d0995b2b7c04b80f703c6076cae7863503be074c656830721a204a4093853f000e054466f4adf861203da183ccad01f20f7456f810b18aa2fdc5f18bbb060e021256fcc7119c22b7a656cb47171a2ad45a98b931749102e656840a86db33cc1b685c899e70d9c1b983751e5d33be0ba827a99bf4544791815d21ed334e63e860518f50d867a1967706c23cd2665d6d31e8132b65d48b8d0c0a2e9243dc38f10f6158237fd5cf1e4644f47d591510dfe43dc097815d22520e845c646ff9e161bfc5d48b47194f2e346138ba498ab332c56146ff97a632ac62f8b7102161bfa613c4f1119d29f6a63833892f7016c061487b90f60f441ec8d0a90f73d148d18379233521de60d8cc502f6392210acb47042a2e32424cc7d178631c4603828318bd1f2e75d83bf1dfd1bfe37f90de842b2ea430682148dff3c141d18f8d1f2a057475446ab965a376c69a46a998fa301c62f831715bd0e566258395165915e60ec81e10c690f5665583d5198115866798c2719de334c44b8ca688172ea45b88b8d16a60b4c72a4307958601f45dd428b8af2527c31b421597522dc45af8b53174e0b4c73b41b5a292415c0698f24829b1bfc43b8214810f021c96d4097812e371404b81cf060e03c40a68097060e06d41458c551092291450e89eb026656cc2638dcd0d8231540fe82cb035208cc2b0829f081505364248097036a0c1c1458c5510a62d240a68a451b9a1b040fe8a1d13d604cc2b0c1a90e3a064c3ad911f1f4643342b6803102361f2c43d86a90d0647f4890440baa0e0532145c09703ba06d44298849060e158413c840b148a29f414590fb0a3649140a7814d00b2119c0038f27011239fa205c1b5012e102c1834561909206d404b957f060e037c16581f105d6548c4bd958d0ac10a2e38a86ab094e0a2c8a64a7daa3a2912432c511020921260ec8096860f025c0ed80f68153133c26b80a9060d06d604b81db03691b5606386d48ac32a5c54a8a1d153627acaac8a8a836b025c0e781b4835f4dec0d741b594ae28c404b81dd036a025c9c889d10ac2208654d850b15291586165875305e614746ec8e5f0312591a0dac1b503ba025a145c28b1a3506d654a8a1d056e22544018881012e2a5c0da8a748a6b28c4285c2b723a906d6a1885bd03b227aa0cbca7d0601025e04b81b5032e0df61649530836b281404b81e3036a29d20dec50b0ac106d60da853514ae0ae404b81b5032e0b246ad8a81195a0b74ad984c70992373430e86130d82212454595790de6136c2e787450e8609c4234849b13d6299c031831f05f2200c40088210f6e03640558467067606f41be484985720b7428586eb016647e443288488a6b025c0cb8535148932b604b81b5032e1df454d428b88fa54620dac09703c606d452b4181819206020daca97195a0a2c16b82b905fa06d45224cad851603dc54b958d19590a2e0cb80f7012e337c54d818185924aac0c0864d0515337e0cb809701922a6a656c2d705720bf43fe91d7284a2a2a616c2e30dca227240cd1e518591dfe27e86210ece1ac4a9882952c0e0c4c2c9958706a917ee31083132a6223d414a864d0efe167c33f43a9825e0eca14dc29b16a50e6ea54829505010a6e1e196e6850354941d9886b0f01065e04b81e3140a065c51841b58dce0e6a0cbca5701ee065c04b81b5050222fc2fd8a4515162a6c37583a88503025c0cb8a4503d2585c48c82bd0ff61ffc3f4820503c2042c4f541b584ee32b452281b505de54a40f482d101ca2a5c140881910161b9c3fe8a8b0fde4f44ac941b583d20af41688a97143a1fec3fe87ef27f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x130a0b0c2df2845049e45087e1062101be03780f100de076c0b0806f01e2049a0b0c1d302c105f6995853f2435058650287e713a1049e03781e303a62cb4625807d024d05560ae8fe0824f01bc0ed81df03c60f7409383092c123f8a037c06f14ad03f619280fd254d01be518809700de2a6207ec3970766570c480406f824e055407e806f152a0c043fe87ff0fde478474a82b7122e3634055851d05e61d540ec81cf01be28744f58a8109f223a452280bb016e1fac49e8e9b0356068c0d4954d0566094c1238f0a80df055409381b303a22a5450283010ffe478474a880311021f643f4922d056e0e743038da90eba2a5c4f588ff15021a4c34c86a3021638440cd8199012200bc0bf817d260201bc53387a90b7e1e2425e816083672a5450289af143903f60aa80fd03b2074415b950f05fe1ff48ee81bb038226bc0d9876283772eec9508ac283670adca8782ff0ffe478474a87fd23ba50f4b1889af095e2b4461d8c4d01d202ac4a6853481fb03f40aa882081fb03f40e7950f01fa073c15b82ff0ffa477450e92a113a103f6093815503660e7410281bb254a1aac07e8ac32c622cba07ec2b705fe20043cb87fd23ba1ffc3a780dd0a22209407e80e903d62d1c5fa8bef0d3a16f439341eb8fd248b4303963104022e9c0be81ea840b0adc14482d515862cb462a83010c0e53820ddc155056e0bfc3ff91e11d2a06ec15b82ff0ffe478474a87e9245a049c1028ac3156a315458d86071c8e38443498091260258243708b02840b0adc17f87ff23c23a543fe91dd040a2fa428880e90156376c4a68bee840b0adc3a782ff0ffe037407e91e11d2a1fa491687fd23ba0e7446789490c0e12bc055820101d605f40f58b97129a0f520f5ce11033600bc041878683770adc17f87fd23ba2cb4692851101d202ac4a686aa8367049c0d981cf032652f415b82fb0ffe1fa43a7839d049e09d47d68e2501fa3c9c7fe802700ce011403887a9000a07ac04981bb047e081488686a3021218f4621424f839e52f415b82fb0ffa0eec8ee874f143a27443fb8a4515021bbc5ee41c1856e0e520d9d4bd056e0bec3fe91dd03661a1456141b3a97a055409381b304ea582486983dd021658c45d341b3824e0554a5e82b705f61ffc3f4922d077606cc55a8b2d18aa2c6c3038e471c221a4c048930104e65824b288efa836752f415b82fb0ffa47741dd81b3129202ac0578611192106cea5e8d2503661c5c4a641bb84e6592a0d9cb2d1a6a39a464c4155812e07740eb81b302aa317c63f92ff0376301a0aaca570366075c0ee809725fa05545dd81bb17f1055604b81dd25fa06cc0eb81551a9a313c0ddccd5196d05560aa81b303c227ac04b81dd25fa075c093810b196e1ff43ff91d70fc248b48f08e9512320b4c0bd81990bfa206ca0883b32a4a075c0f08d2b24e20cb41cc91d904060bac683415582aa2bec0d98cc703ba2f4c0eb8555183505560d981d703c207740aa8b4716a614ac5d54155812e077497e81b303ae32dc3fe91d702aa3534a088c4e82ab06cc0eb809703ba4bf465b87fd23ae0c1c0d981d7012e077497e8cb70ffa475c0aa831728222cca09bc137037616240b04155836659540eb809703ba4bf465b87ff0ffa475c093839d12aa31445688dff28ee16440aa85fd0752475ca3b81d703c20a6c0e04155a3c21fa491682011c2205543ae817f02fa00bc29e87b100dd06ce09381e103662d7c12781b303ae025c35441b383c206cc4f543d59bb62e7a0d9c1d7024e077404b824f03662f4c60d8cc515f6042c0bd874f01ba0b7c1ea812703ba0ea41278afb03ae306c03e8fec87ab0af42fe86790c3e18543ed84252bf9093e0f081dd1b1a376467095f304b20ea401041b3824e06cc04b824f03ba2fdc085952503c20ea486983d528ca09ea261c3b324e20cac40f424f8366075c0ee84c3049e2eec18b8ac2849f0bb409381dd0752042c86995250f021e0c127867b004114d66ed8c40898706cc04b81dd25fa075c0f083d5021631542af8bba87ab049c0f081dd075224d20d9c09703ba4bf40eb81270bfa19e430f8615084a521c17d87ff245a06cc5fb84c3189d06ce04b81dd25fa075c093861f0cf21854212948705f61ff48ee85fd1cee06cc1ea856a8367075c62681b315a10f5615f810b02f630dc0cc41b383ae19e436d8c0f03ae19e419f8e691881049e04b81270ac214d41ea81db03a6077c5a38ba916be2e345a98ba517560af40d9851301e22ad21eac561024e025c32c8127012e158429a83d5039e0744ae78b4717522dc45c68bab057a21222bcc2010ffd14d62b08127012e15e429a81db03a62fdc5e18be317762fcc5fc82bf0366144c0788ac28a6b158409380970a6a196663e8c7118be31fc15d84f119a64f2229ac5610af2049c04b83d5039e573c5fb8be317f22f4c15f884887ab158409386590dfe0f5429a8caa8dff025c37f8cc487ab0afc2788761115a201c65b8c1b1982331c1ea944e8cb3025caaf86ff0cb214d668585351a211bfe04b8d4d0a6a351232cc605152915e62b08127012e064c31a95cf0dfe074c2bc865918fa31c46038c7b18fe0b043bb88548cb3025c0c995cf0c6a042c875457982ae04a432c8d470af11bfe04b81932b9e18d40ab915d04e61bfc875810b18fa31c462f8c7f25fe212627893c88dff) (ReplayFast.packedGroup 6 0x504445988b923c220f418a81fb0d2656f452743958a0a250214dc4eb0536295423b881514bd0a6e0d28a5f072a23ec527848b05350e5652f8a5309060a6e275881483f7140c1eb84888337137cacd4123a3c20eea051c0a3141e066c09180a3050a28ca0cdc1fb02460b4c05183d30a0605340cd4281865a0c320fdc1230146069416981fb0c4228e424694110c8e22e48e8883d09ce14a451683d72a2228a20fdc50305a6066e37e8a368247028c09183d2829b4aac6ec85a505e60c4c5ca86210501048e091814d05a6028c14d819b146a28cc517800f0a0228b40fd83db09ce0ad494d429b8efe28d20a6c12301460e5414d82f70a3e28d417992ab0c1e556c0a6864d0c92150c2eb861f1bb236340f0834f04e6231c14084a50e990e561ca8122853728dc27582bb053628ca1cac0a30337374451a414d8c1e187c19583b28247069405181231472250c6e289f6824728e42828a370576254a051c1230336105c2468395090214d450c84e7029a028c50d414d85ee56340a68a1113ea0b4428184008a6b0e5424081eb143e156c50d83db2db512061ca8a2510a62864273924105720f744fa439594460e5427582bb0902286c28095b10366250442c8a111432478429584f90dbe17f4af2893c8903288c15d84eb2b1a236450843f5816e55a21d4c17f1bb1066e20b812314420ea450d850108ee0fd40cd8a1f0a6a288c0d98b7f142221642ab91e10a7627d21fac3a9143611dc512896516f6288a1d4cdd112da28942828a1105a22594511862909d60aec18d87ff08d2120c24591e114320c764d38a14840b30f461f89271771060623b81808337147c0ee83a88303122c612409d88ee120c61c408da6e6027404693508247048c20b8205090212340c0819b0c5a481caeb8693131e0c042c887ff0766139c41c831d281a37520cdc2c9033613f40c0851d05e61d5406f830110021edc2db81f11e1e1fac6c694c1015602dc27180d707ea02441da85b90d9a08cca24826910fd16de4c783db148e28fc546448183360604102898f0602201441e855b0b22140c240459187b62a0a2adc51d05e61d5406f86ca840b06040cd82050e3a4aac6ec85a505e61d5406f855b058e37f22adc48d1bb21b7416990cf0b22263c96b899b0dfa19ac2808a8c840b066c0c0871d1bb21b74955851d05e61d5416980df0242126c867855b2cf24fb447e8a010c0e2a0a090cdd92556169428e82f30eaa037c24d87031d3643a40ec854103123634090845b08ae435419b83b283030b4c0cd871d0302081428186fd1522077428182d30dfa12348678a0b12e2010417e84b10ffa1f844208dd90dba4fec1df83bd25e5081638e818105a60774867806d0a0625c402083d72cf25a8424984bc833706940cd88531b8a140c1698205141a2a2415c84e70081081610284e70ad7250c500420585a648620cdc19b05a6140c37e8285153d066e0ee90cf0e3a140c16982ff0ffa475ca0882048247066c091453585920bcc36086190a69066e20b819b0ad6070417b92070d9a093c0a68c8b151d053690386cd03b216dc0e082f32b1a09e40a645b78c5a363404383b2829b18b490380df029915ae0cd85532d2207ac1698a09153a1fec281864307b6200c94d888122be093a2a9c1eb05921b0429ac769255607ec42541eb8efa06020cdc55303360b1c29a82f30eaa037c0f592ab1bb216946fe82f72b1a22440ec8279149255b44f741eb83d616dc27585570ad6291c0d98a8c8b6f037c3aa851d0a8e1be42b084eb05a615ac8648503063516269ec88888ad7337493541eb8aae2a7c52591cd100a20f40f58def152107ae28e875501be1be42a385612cf20c0a0cdc5530a6a07ac0cd449ba4ce0e5c87441eb8aa61624169859109d6433c93587ff100a478441e849b0ad607ac2808a03287a2a3224dc4eb0a062dfc1dd849a8b23433c54f8a9105fe4a5c6f745898a3a1d5416980df0df2151c86785612cf2156c06f87550a3a151c37c856113be15ae8648483287a28022add679219e0b4c2148a86893711dc2458f2d19cd063e24184771a6e50f45f340fb8a8e126c6c683b30652156c1cc8069031e0ed407d865a8ac3499c47d849520624b44449453d87ae59da29ac1dd0aa6147c1d4819b8a6a140c16990cf1546066c547453585a6433c55184eb0a064aa42348483097a2a12295c0b726e512f628e875501be499c1cc830d013e243a1d4d55b0c1e374444885430a7e15042eb861f1bb2078447788c70766130c25283b90bb600844f141238752048a1eec4fd0c5a48d21d4c3a91b8a105a1eac2b92b290ea61d4841712ca2a921d4c3a9128628221d4c965082d048e1d483d5154e2a9427583dd152613040d98859024629321eecaa709d625b452683f9100a20f40ee83031541061e0c3806887ab197ca0843bb8942269a0ddc48b08ee120c67d81bb1a810ea616990cf082e0ea45058a09141a13ac323942f091611dc24189fd140623ec50043a985a6250c55384eb288623f428192a90d2617f4234848b2d1a534c5374395944616dc512430789d628da14dc50305130f6c49942758dca3772127c4e7150908fe28186fc840b325455342018dea4d9a0f5d0cf2cf24aa20e0c2f30c31048e4d18122837723ec69941b38a020b4415d819b89d638620cccb23243505fe385870508be)) (q (ReplayFast.packedGroup 6 0x2a749fa8a4684fb3ca466494ab1909070e1ed8aa0833f4614443901882cf0facaea413b92620582050c5430a7e1c6a00fc4a50e6a007c1dc838b0766492c00394708133026423b813b013a01ec28f8417014225940b388d109d6139c0e1833f033e101c1fa41c3816210d4062807d1fbd067e1618755042e070a0b3c13b00f6027404c81e30142105c4b283ed098221648f0811d83b60a3a050c477058610d405082df016223442588de90dba047417281f104ce0cfc2a286d3068e016406180e1045600fc6bc81672b4904760508435018a2344275811d10a6292c0e08aa2823b02c423b84350a3e129c85b40a183c6076c050885307da130442c91e1051d02a618490948143078c05483d3014102a623b82c30a0202a427584c110b2216c41c91e10f2e067c13e89bf13a627344ea811d0d3651d44de427d89d6130442b8841086a147c2538477018a09f457680b3216d09f623b850107d227541ca89c4833f14ec16084808153105c13e89d705ce1d5416184fd0152520c0cf87c3003909f621a851f094e105c23b8501018a0f8c13e8b3916422bd426083e906290f8e23b84fd290642dc2fe80b3044a2bca19fc09105be140405888d6813304ec0f1813b03b60262006c39d0019026603d809d013203ae07589ce837726c453f40eb951a2d0450140a193b2274c58f8644813304ec05081e3013a12f404c830b123e2a8204cc1db00fa01b416f850701d61f0445c833f0132120c246848b07ea0f8c47d81bb28f233d21f1c49b17fd0266036896507c602641858cf887c70c2c698433f8a0e0b7c07587c11172477442b84df298a14a419f9411013229bc1f18aa0897b076c25e44df8a0e03ac8ee88570a520f6c54f44bd9a7e0b7c25e84df00fa13ac90994c489bf12f469f807d09d60b7c28380eb298a1eec8f0853b091a2a7225ec06d0a32241454f8b411415126e5a08d4e8913191c3218b36851f0a3c4e940a18276027403d80a103c634fc036896507da276449d89d2814304ec04e807b03c602840ed89be814312244e980a113ad122603684fd11f2274c03684890132575c8fb85fd0449122658f850313b227341ed84e712f1120659a8941163911162418a7e882305eca30440184d6584a1fac30b1a650cfe273830b15110516abc86f9028a0cfc324911306aa175c3a143ed89d6275a1e9c4e713990ea62758a90861b120c78b428f937e14ec4eb427d89d6139c590425b8c0e0b044a7408580fa0212129c4e7150509063fe88572b562fb43eb8bea840b542442b8d828387258ca328d850386135c12941fb944658d450c41eb89ce28620c0d6ed082d0276507807b03d604ec0f189ad12ca02744e0818108ee286c0ed89ad12ca120c24582050d8e56f450a4181944613ac283852503f6215c13782e503e24f8c512409d935a259469f81db03be1a1c0fd8469013a03f40c04217a54a166a0f5c13b03c607aa0fdc9c11446385450841eb80f604ec51089c103d6085c0ed81fb1445085e0ed8241042e07c413386b68483123410b82e503e2099c2838a19144a3a143eb42179422510451241eb938207ac0ed81fa83d712344d689c10a3e07ac51141fb943e2e044fa41eb858613f46e288f910a64a2413e84a7216e02c40578c0d0f8615120e0c0b1091a26820c4c2b104b504ee03d938281470f6c50f407b81e201ec0518a1280f703c403d80a3144d04864779377276903fe07f83ac812b025452c407b83f6028c03d409594ba27ec5298a550a7648ac235407b882e01ec16381dd012a04840c4409580f6077420b81c10aae076404a80f103d62974275813a83d714743aa80df0a8e1be42b0409581e23ca403d81dd03b2155c04a813b94b228ec52a89e10c860c0c16c80b30266215c3f087ef0b1103ee1478888812b03c404a848314a5025620b807b03ba140c0788f290a4a21744408a5907b6151c31d80950bfa38ea04ac5470c7603c40ec80fb13c2293c2df867280f7105c07883d300f6563465f8095027614ac0f595d70bfa09020f5d5e509f24aac0be893c827714743f580f12b1a07c4179875501be100416484fd03360fd46c64095882e0ea40f580f1042d01ee1e984170276025403d424194b208961ed86431c75025628e82f30eaa037c9558dd9093637ca03dc3d3027603c4794851d05e629644fd88df14b6294c51d83db0c860c0c16c8d5110ae217442d87e111021edc71c867300ee01ec2dd8d8d0156025209dc89107a6105c0f5866301e2085c1128cbf14ba27ec52a8a5b1476140c27582c12b621ba4059885710b2216c3f7884123c21edc3cb8847048220bc3b0950501b21cac024813b0c1600a4227422589f21474179875501be499c25e8399072e0894186800b000e027c196893d1946187c35d83ed11a6553432685b0842f29744fd8a5b042e294a1e9d55b01e2154c1e9840194ba296405089fa87a7224420b80f10a3e374430785d70c3e07841d9832b064e4eec1c684a51e0227821ddca9d148e0e5605986e908890c5605986e90f3a215a0cfc19f0bf210420c4c2f301be4aac6ec94fb0b4a0624388429b87ae293a13ac47504e907ee05180f1034a297c0fd896510a6296c52984e705c248620fdc1a514be0b8452e84eb0536296c0fd925114b107ee52d848d09d6297c17081dd13f607ec13a8a5483f70b04275839514a6) (ReplayFast.packedGroup 6 0x14ac0a38986831b0f740c64167892a059c0c7418da42e1d1200fc41703fa02640eb801e81ab0d7c8c3407f90c6201c1808b61045e2dda01bcb63045e2e1a00fc04303fa0264177851f12ca00dcaad8dd129d64aac6ec86550c9e23bc36280d5039e363406392ad2a76096400f874d024a008420d828e806f07f404c81d103fa026428f80df008601fc0f8826b028e152c4b685ed12ca492c0e1818d042207f404c80df008601fc2f681f112da09ac2a58147249625940e18037114618f201bc0430a3e07f404c80df00fe17b40f8896d04d6152c0a3924b12ca070c0c685d906a21c741dc94ff294e007c39d803722c90636715821920ce06340e384a5044e381a108c4a50bce1b14703418d87720e2a04ac73b046101fe021809504e209bc4b280e503fa02640d88211065e1d04092818d054e46dc80f90e31f823d5c2b6803100ce011403f87b3039248a472b8118839349d40e49189078e46d2153c51f071a348423b8e7d123634da0c6c271024a073c1779593017a063c1d882a705320634119803d062a0eca197c1fd0132010c04a81cf04e2259409281c30443008493a8218824b073c1dc812529f20eca10cc021039208647668f3f043b0f1c7b242198432464481283c7237d08660af8fed21ba0f1c8764125839e0bbc06f820d04320ee409293270c620eca108c1fd0132010c04a81cf04e2259417780df0d8a1ad439f821d0442084439e93272b860d54a9280ef07ea0d441c7935f0b4e0d0419787c687eb00e40e38021038502560fe809903a202520c7c2ef2b9a0a320a9ce7f1e4d02560fe8099039e010c4b281fd01320bbc04a818f01de564c263815307ba11140cfc2a705320f8a0a9c1fd01320bbc0218095031e03bc26389650e8a11342d686af02a60ee45a48230831f063c0cf80c7255a100a0cfc96505de02f4ae6828d033e0ec619f81530396375c1fa9214833f0a9c14c95da831f1d343a284570142031c1d8409583fa026402180f112ca59e4177851f012a1cec8a7819f2b260e346908477192e063a0cfc0950866010c04a873b229e07f404c804312ca067c17780df0c7a089c1dc868b07664c9cae1443380b210ca04ac0430d6a07f404c82ef0a3e11acac9809508d2106c3a5871b0b5a419a04ac1fd01320bbc23580ef09fe564c021869301e22594b3c852510b2218c8f08807012a433ca7e8c892b2e327a235c46b00b249d40a985a91ffa1dd489b446b80862594226d067038511160e5833f02a6001c5a48403a73608c21f1d6952a010f762ce8dd7242a485c32b8747070a344a1d8d2ad12cd067e241819e87133c2c0e1433f8ba648542d181ca865f11dc22240bb8c7e32e2021c1fd0132075c0214051a14a10fc8be4043882e014421a81fd01320bbc06f851f00864aac6ec8d8d038a1954477871105920b1c05d832f27fe12ac14740bb8a3e129c68f828e806f416c8b180372255010e0fe809903a20e74028843503fa026417780e501be06c428f80bb01de131c26984d5067e2114ae683b5076235541c4885326e64a9c196871927fe12ac2f58023236a3f047ab91a121c646c40218872871310d428f84a71a3e42dc80f8fc11eae0134013806700fe4f4c3d9433f886a07f404c871503a6073c13c83b5076215ec1c48853254e18c419f854904690e2621a851f094e347c8a740bb80a210d40fe80990a3e02ec4298389039e5734361809f065a0cbc2559356871302ec028843503fa02640e98279039e214c28f832f27fe12ac8a7432f87ba0cba05dc051086a07f404c851f094e347c80f8389017657341f186c287eb0ca41d943e3a34224541a483bf23110e2602884351a3e147c25380f104f2453a19fc4350a3e4ffc25590b7231210fc8dc424188d6164429441c393e227b449389da80a303c4028419f973a2e644938b4280a307f404c81d7082e067c028824103fa02640e7833f0712407c8d0828f07c6016c0e1924a87c7468480f82ef01de54941e18d7523690e2628f8d1b01fa4ffa19fc1fd0132073c0cf82410a3e129c255832509f207f404c833f07120f7602d8325254e0ecc92583970a7e18c21c4c2ef0d5e03ba19fc19f0482147c25384ab065f0c9495383b3072e3814318853f0ae2231a18ac5710c6109060fe809905de037c28d806d2b26563405e80b92b9a0a340e7831502ce074413c824124ea453c67190e106820ca48339381076509061208ce3051d0c560fe809900da073c28f845503a2090401c84ad24ce13e449e809f065a0e5cae1923e84830ca41d995b90715014620b819f03fa026402881cf1b1a37641a78241051e34f4b68892715210a3e80f9189077e4682120c1fd0132147c0cf8051094e12ac19281cf1b1a37641a792ab0766194c32a8e051bae231a028cd8d1bb20d3c955865305de06c4036845708b2234c1ce855d0d9e57341468025065e01441c48ce280a337646c6845701ca1f5480f8fc122ee0144033807f0f6648c423f92c2833f105c0cf82c90a3e13f442992350ed6346c2538617203e0904201427d80b604820cfc2c90ea607f404c82ef00da20ec27e8853246a0f743b5861708065734146819f08d2338c1948950833f067c80f8241a342070e1e183bf236a169c8c4419f85de01b4ac9851f2b1a146c06f844d08aa12b41d6838b0b3a067c0e192870a0a09f41d7824123ae))) (q (q (ReplayFast.packedGroup 6 0xbb436d86871b0a53ac32485df29ba0fca21fd0171fb210fc80240eb81d6286a239c63b1b7911ae5a08bbe888302645098a5b14be289c23b84171b8a27ec5a089c72ab637640078a3b0dba294c05982d91ca61ed48f641c98392594c20dc9bf021626f21e7c09b14a50eee4778dd8867f27ec513810b13c10b36953832509420e5c35995e28527010432e8253016e03c49438a5e84a75a9c6f780b788ee01042808a1f016e2a7c16681ff85a60c6a05bc293008201ec50f84770a02105c4118a59056e0b4cb6b92a90ffa1ffc4008805096a12c425b825310821edc41e800f1bc60eec1eb95e514d20c9419f8a072c5a363405580b701ae14d40ff85fd0be10cfe31683b2852701ec0208293059b03c452c42938a020adc5508953143d09d623983cf10520cfa12bcd8d18e60866af280b70a690106020821904ae13ac00f827503ae0274468829284eb010410c84770a02095c275852510ae477400f96c31385095e12b840d0082007c51b42578082086412b801f04ea0b340f18c66859b010410c84eb003e361c149c1e315b109d623b850109d6149442b91dd003e5b0c5bd8ae684af010410c801f082e095c4e18a39146e361c310960109ce28b212bc01f138628e4acc8a34843301040f3c1d700f501060f180412705063612b89d4808303c402082bf09d611dc280852510b247843af86930ec217f40c681fd082e10d428f81e70c1e556c0f085d7097a09cc98e85850e9a0cac25241e7808213ac23b85010a4a218c403889914b65b5c16981d71441063602084eb031a078c14984770a02149443188071b0e586c4e3418d81e2010427584770a021494431880710ae475c0eb818d14be0864b6b418dac365044509416d94b60ff45524041808210340b689d71bb6078c52e416d81e211dc020840d0a02297466c81d7144606341698aa32552556c25a84b703ba292c0b68a0a831b01042068275150e336452e841705e607f451182d308d625c4b6b84b5096e0f5c3ff96a10a820b34505962d03ce0634953440d882e5bb40a693828083010420b840d03c6100a206c04108ee140415b840d154e570432381d71445103620b8dc52de6075c10c92a909ce07ac2b58a88880707f452e8dc52de607844fd80a514a612f461989e08083075c020429394be376c4ec42758a0226c4273869f26c21032020c04103022a8c553959901e2275a020c04114ba2a8c4058aa684af376c52d4041882e1884280825714be2a9415b82192dae010440284e7107a2a24a88853c84af10d4045825703ba0a4a12bc2e104ea095c4a18a5a84af139c1708477082e202cab2825714a622d445c85b3244e20f42209415067608e414d427588ee1404292827510c6298452d4293880627ea045c41b14250046008808b052511fe244847f15a511ae169846a8a875b5c8f794848a8359e4312967c8a7b505440583d714dd075604e8a252d320752259ca5922e233a432184b309a9066e375819a80ff00ac03f439588fa0e5229ac4f9127913fe284882e879f14241e744df858631b226ac51111490cd6b798334842f1a2410b441185b210421b6c46906d912f60ee9608883b13bc20e444585aa111204cc1fd0131129e273879a8937131c82e420982ae082219ac49f066901d62b6888a80e700d4483400180ea000403944818b7a2c1a23fc4890dad11d6306854c889f0dc40af844e85230a44a7e446b8a0211d4954444d8c0e3462222c2e305be308221cc2e1243d10ce8ee91d7104d106e20d809c87bb28945378aa709d60f72218ccf7061630a2217d44d1525106e50d880b1441100e504880b14190fd61ed89d287bb0b7c03e83d71db10ec6674809c862b27ec18a8a2687131bdc500433f8a061a9a197c6732a6e1caa18ad6092dce2782153ca59289a271a147c64b255509563748aee844f42b48cf8439230507ee0fd8a12844307a42e8421985a60b5c51241c993ea042c4ee41c5a8221f920e1c72d0bfa1dba0cfc5cd2521066e7078df8831b13840cd416797fa2f920a3c5a10bd104f679395ed21a502ee05d8cb48257052474e41258f72269a063c3971d2d010e16889de803f007c28f804301ed01fe024815923d204f2021c1fd03a6026201bc53f0a821ab200fc1fd0132073c00f81fd03ae026200fc41703fa0264021801f0d8e0bbc06f812b006e1d544b292ab16020714982842f2d661c64938403783fa0264177801f00861b1c0b3812b04d6031c0e880f10a06051c48081252736259401b81d1033e407c0e48e56806f00dc03f847313d10496095821903fa0264021801f02ce1b1c135814712021d0ca0981d1024a06320cfc48b08ee070c676418d806e27a4239853c828f07f404c8043003e059c281826b03a203c4234874112ca01fc092c1d1024a088203fccf10a4a01fc4f4412b83fa0264021801f03a2059c36382ef028e031c0958d8d04aa381c4b286c711ba06341dc8421046106361d994f9071104ae00f80430d8e381c0fe809905de007c02186c702ce051c06381d1094204ac0cf939b067e08c499484210765051e0a3832d013e328a095c1fd01320bbc00f80430d8e059c06381d109f208640c68745014204ac1188c930842072c2d6871b1c0a0eca10cc853003d08461928386818f13e4196809f018e574421841c3994a339c37b8bde806f00dc5be414783e2) (ReplayFast.packedGroup 6 0x24c03b80110082003400e8507016e077497f831718f2047c7d78c58816f141c04982d3001a02dc37e8a34816f024c03b8011001a060c0ee8bc4812701dc0088041001a007456c8c6518ba13ac704848d0906318c8138c5a80ef1034008c01f001a28cc03b8011001a0c1c4474011801a28cc008807707b6105c332800d131e28d203bc00d003a289a008c00d013201ec4e180110132003404e810714650046006809d00f6007420b809918c22b640088c6509d60ec2008cdc508d5003e2468204801b003c0eb800d082e003c3bf81fd003a1d5410380df05e64aac6e8955b1bb2363432481dd002101864e78a1b0306280a007c417001a0184103800f2b9a3634055807709d60c8c0498a83051e04745468477098206cc42c885b148e47843db86c30dbe035c19685fd102d024e03b84eb082e003cae6820700c20adc04980b7023a140c1ed830301c6218c2fe88071c5a044208ec417001a12541f584888223063452140b780c20cbc03b4093801e003420b866500c2073c0884077840e003c6c680ab001a105c332806103fa2a7c1ed807709f20a3c1808805107a37bc2948a9108d21e9203bd679150e0c0c241809b1a85003e1038061056e105c006800f09d60c8c03b8047012602dc5464093801a105c1038061056e003c275832300ee011c28180930512286a023c2f30a3a037c3aa80468127018400784eb056e0c8c03b8207082e140423b81b303fe284405180e30bfa063203bca190b2224b2007c00f040e0bcc28e80df00c2105c00687552d4e2a7c12983031522011cb3c400f840e018420b800d1ba2003cb5382530a0606ea030c417001a007452c80610cca2974493812080c3007408e89c705e6147406f8a59082e00343aa8a13029a33647cd8a5d0646294c8b885030606038c42c85fd0c0617fc8f0875f0d261a640308a55008f1be4023854680c311dc21a801d082e0c0c42d87b710ae1fbc32188df001a07f46c680ab031a1b5451d930103d2062c16c86ed0476293c06c80d7109e04e413a8061012601dc3c7418d843236320a6c00d0e3a00743b88dd10882295208ec01d14b2105c0068507023a284c3328a5d22e22cfc090c1cf13f5047600e84b2822359e408883231506233c5004111911e2a7a023d267092a0e5c44985a7260d003608e800d082e04842fd8a9d023a0484023800d029a0f6c20b8301100a20f46f18529151e11a4088414d8242011c15b800d003a06342818301100a20f44ea8a8f023e24dc28c83db149202ac294870d08d24c42090c417001a04740908207029a2a72090c00d049e223c023c243001b0474103800d082e05340238121050a0704546811109260f5c53441c1856e25c45468909075d048608e8207001a011c20b814d050a095c1d78a470e520c02088c51d01be1d541f592670d920e5c1cc88d305024ed444995e30b4e0eda023c417040e04740a6801d22e20474103800d0242123420b814d05e6147400e852914b2295442b885d10b648f444087970382278406f84170a3a1d549338393003a053452c81110a062c340234121891a105c0a684fb05e6147400e84350a0229648b8941510ae217442d884111021edc3cb81c113c2048451d825503920c945274121803a105c0a6917114b2579409080470223190c0e88a12808f105c4ae8673149e16cc11c400d840e04740fe8417084a105c0a6800d131e164415b848d01361a7c11284b91c82382c41f400d882e053400e8a5907b60f3c246800d0a52294c4fd885910b61a7c15e889b0fd220e43db879704160dec06b80db132204441b89161008e4e9a212c14d0c5a481c0e793c52952196c9da886b0765089627382b713624aa442c82870fd258ca08ec417023a0c8c1128243084a081c2528dd92b9a363422b8459150a122606f85190eaa499c14095e309124932252c323150a037c28c824309d6105c3aa890924ce0e641408a211492140c65981ff0d2611a4af1448981221a4c4644425823a08941218a8f065f13ac6454243803a296a112c11d09d612347099484823b2a8c00e811d1522081c24681fd12121dea08ec225008204744c74225803a2972103d383003b074c00e411d87b604720e4cc6b2a0a0e543498091124907062de832e823b2a7c44c8a9c803b078c08e82c5003a01ec04e8417013224146e292890a3217f40e08add18ee2d045e041c188ee07042128a3283830894570401d823a00744118416803b26b408e82c52512189c30b84fd105a241428c8dc503fa078c0758477038258d4358859303be0294120801d2c6e215c6ef824323ba072482290e30b8e210c78541c1823a26b427e882d0d260b1494486270c2e17f46e281e308ee070410382251381081e23b8425014627d4294885903be48b43f4820713b9109623b82048383078c50f89d3153a281c16f81c1254201f452387bf084a1f8c31d92f2823b078c04c811d00f6027451989c3123e28da08ec11d094a122469f8a1b01e2078c69f8a8d123e273a244c0f1094a078c25a84eb07b612245108ce913a912d64e9899d1539129608e8a91144603c469f8aa3091a078c2528a9e823b03c425a84eb0982078c25a84eb097a21648f0853b023a076c4fa411d90b247840f188d1023912f650f88d113a512d60f18a9f144603c423b84a5840a275a244c9ab290904ee06e813a87e7)) (q (ReplayFast.packedGroup 6 0x75c54f40438132007405b80410086141416e80e3001e0bbc117808b2b2602ac1108cd9082e003429283fd02da216404e8a5d23c213e41f5849500ee1d7a071c9d70636271a045ca9106362952021c505149628ec16b831a8083105c02082c52dda010c11780e301e20f4cb1a808a81c7010c16e84172dda50bc078863f13a5010e07889c4808314143a88417001e010c25b804105ba07a411780df01c60bbc0c795930156174408382b72c3657046d287fd0c7604c40bc87f4820f3ca452d83eb065a1afc24a94f281c7003c0e789bf138e1bdc0eb89d281bf003c0e78a5514061bdc19040418086139c20b8a3b14820b5cb0d87fd100a475c41e94270a52291c1eb8041147a11945214043801e14142928863100e586c51d82dd285e18fc0eb8a58803b02dc00689d9180600740068aa7057e13ac04c80431499007605b8099001a29344ec85031806003c20b81cf001a283415e8e2d05a24aa4402801d107a14a408383db1526010455040b7801e074c9c24099801e074c06f8099016e4e14ac683ed022102de07180df01320ea405b8a548117003c20b81cf0a0a273c4df89d513a60af41fa863f0a52215c42c885d10b6475c3f488810f2e1de4143808b139216ec0e1866c81bf003c0e9800f039e026428280e303ae037cac68a0314aa2a3415e8ea281bf003c09081d701be026408e82b72c361ff4402883d0a520fd4091c6bf23ae5ab436e9389001e105c28295c10c7624a449b80ab24160524b0383548243038c06f8417001e073c04c8505270656345018a55151e0af416b95c112e218fc1eb8a8d14ca1884a88411d94b2271c8b8842c81c7037c20b800f039e0264282804103a2349c07182b72c365704402883d0a5237bc50389ed02160c12071c41722e20c5206fc00f03a6037c04c85052706563452a82d701c5044605b89c681c729fc7fb8a5481bf003c0e98041001e073c04c85050482215c43191d7100e586c529917113f6296415e9427050e074419f84a68133105c007800d0132024c55384f909d60afc06f8a930a06264c2928aa510b2216c8f087b703a21d7c4f986932b7a478c61a8a6e81bf13ac006800f00821304550885910c64784403853b141a07341808a5e81330034007809901be00340078417039e283415e80e3152656344ec830f020f00341ed83d71542119453740e3801a010470f8aa081330034007809901bf074c52f4099803a003400781d7111e2a82049c00d15120c8c553408bab8e58a4ade407b9086098203bc69311e1003e04c800d034a024c007807b00ee141406f82b705ae586c3ff880523c220f44d88a190116288c275831b08d2122c18e408b8126003c03d807701be586c2828805107a26c450c800d0ffa475c0e282d7056e0694b79808b144211944b883d71429037e0498a1280ef024c03b40b7856e0ff2051c63f1839027643188072c36294c1918a5c8127003c07880b701261414007807b0146027414e800d034a010428280df08d2123424594111166478452d8a4f08060afc27589a681bf14942948f9b0536119452a40b7801e03c400681a501261414007807b016e504404e88b9117620f4403961b22e2295429385292de23e6c2458a5b01af24bc527409d8a0a504445c88bb107a201c04e40b7801e0034149409d9362586c529409381260266078800e8127003c03d8099057e0c8c275800d034a02dc049809d05a6150c1d38aa50ffe140c549849523c207fc4d38520816f00345444099801e03c400681a5001e01ec06f80990126027416982b7074e1ff4402923d107a2a4c553851b0ea6499c2818393072e02dc55088bf08ca2a9453783d712e102de1f582d3001a06941ed864312e214a41e48aa508d20cec747845c813b003452f4093801a024a04cc01d001a003c03d8a8914be0b4c28191f08127094c52f400f801e270400780991386003c04c80b71f0a035c04e8505082e024c07180b709d6078c08340b7801e02644e1809d0a0a003c05b80a3138d02de06b809d05c2003c00680b708fe041c5a283ed11720fd4b1a883d2411041e04e82e1001e003423f83f52505038e4a984eb15fa504421c88b302462bda06bc00f0132035c4e183231399035e04e800f01320f4c17085051386273424191f10c8a271c05b89d28147191c891409d801e00344ec400f801e035c05184eb013a141c0068e17143e078c5098c870ffa2014219966a8147035c0078417001a038c51181111436028cb7696f308ca284c50a83d703a9028e00780d701c60fdc04e800d143e028c79588b9117620f440396f1190e041a088c04101461dca083c1fb1441038e0f582e3013a141c5118a1923e2385c5098181143d035e03b800f8616035c0208417001e13ac3ad8099001a038c51c8a9307ba3a2415f84930249038e04c800f09d6003407183231511038e16f800d061a31d206bc00f09d600346748aa0801f0c2c20b800d154e003cb768a5f03ba060c506400f801a2a9c06b84171542003c552961916822832007c00d001e2a8206bc00d05be0074b468f16816f06044eb409389d614143ca4077801a289200ec00d09ce2a22006c01f0019004637d83f2801b004400681e70022075c03b80110082003404e809305a600745728add09d60aec05b8ae3204e10a456d40b7801a027400e807715ca024c169823e803b) (q (ReplayFast.packedGroup 6 0x1fc422d8791002a34544fb86dd240627e222dd0cf2a250fee0de8a0108b227ec16a822507f6433ca8982fd14061ff428a83eb1c1a233450643fb837a280422c89fb044a214c4fb8d7711ca28344058a02837b11644fd82d5044a06f428a83fb141259940888a0a87f706f422c89fb044a25dc26484e509ee282c867874f08b628341fd8faf028a27d44fc89f7015e2f7222dc2250a2a144c0538e0d023e27dc45089f904d6552c38095f4837b11644fd82d5044a280c28680b12d860fa444e84710f761ef436e883923c2489c22d845f141a06f44fc84650f2227dc235c09b1b15119650590cf09de10743af89f70d263a0222fc225128e23cc6bb89f513fe04ec505445b88b227ec50196c30f7647841128a09185a372c5068d7714150b6e112851728ca27e416d96c323ba1ff44088a0b0f225b5c4fb40b7a51602da22cc0f50449115e0e981ba889b14fcadb44419dd24244069902e88730114025901082cf059c21c8609089910e65898d16886727fc3038a7a885b2b1c55f8607162d10ae5038b1514ed10a6142869b04a502e6048815280d303c46ec806904f202e422d828d9ffa02f689b83bf228502e6179959280d30bccac98097017203c46ec843508b6115c0e8889100d20f9431a81e722ba464c8d98f632236123c13b80d30a6e420440e821f0f4e0aac875406983a202e46ec845708b64aac2d282f30bb653ec99585f9076601a41468329040d02e66ec81dd01e23744179851b01de02f405c84290e121c0c36e80970732079c11081ff05764fb422f853503d510a6078809703ae10961cc822503760a0c1104417873207fc0c68d6b1ad910360d281330681102e00688fc88074a840d943ed86d60fb2095c2e90e1e04aa006c00d2a1d0ff6006961687eb00346a34203801a080a037c00d00dd025e006809687e7003421543ed801a159a1f3c00d15e10f9600695ce87bb0034b0643db801a52f21ebc00d290d0f4e006894a879300345dd43b7801a2b421d8c00d189d0ebe0068d44875300346a443a7801a343a1ccc00d15310e4e0068d0c871b00341f24389801a303a1bdc00d14890db60068c8e86830034641433f801a326a197c00d19390c8e0068cfe8643003458d431d801a34a218dc00d1a550c560068bee861f0034545430d801a3412183c00d19750c160068d388607003469d42f1801a274216ec00d16210afe0068afa857b0034596429d801a25d214dc00d19890a4e0068caa851f00346604289801a330a143c00d17910a160068bf684eb00345614261801a2f8a12bc00d17a509560068be884a700345fa424f801a2e7a121c00d16a509060068b46847f003455a423b801a2d9a11cc00d16e108be0068ba8844b00345024221801a295a10cc00d1535081e0068a66840b003447f41ff801a29d20fdc00d146107ae0068a8083cf003454b41d5801a2eaa0e6c00d13d507260068b8c838b00345d241c3801a2e9a0e0c00d185d06ee0068a1c8367003462541a5801a306a0c7c00d189906360068a94831700345984181801a331a0bcc00d1a2105b60068d4c829b00346a54149801a314209cc00d17f1049624e93ca8247426cb7290a6824345f49ed90a4823b41b481980d11db5044627b8530820f1d5c3ac835481c757d4aa540d781e6038c34485d901ae26e42ee84a301ea35cc272810702222b2456a8ad3159a2b2c1688d6c8223288c50982d5143e35b450b41079372177407184a31ae603d40838111254225fc8ee87fd153e204452c4111a4764a848ee87fd10222942083c9d71396274c44b89c681c7128c6bb40d781ae037e17893d681af1bc4a4740b78a120fa4236833d0885028ea9b866e813b05d42f54099acca298a049d5250f01022e310952480ef01dc71b915480ef1a4c4308e3722ad01b603680771eba0dcc7a4407786f20dd48d3406d9eaa46bc1bb919c8087102c1b680430b920dac8ba404386ee45b2020c4ef2879007e37a8d52803b181c3028bcc801f191c051400d803e003c0eb801d14660104513800d01e2270a006c01d00860c1c0068e171471010e00e800f0086075c5194043803a010451380f1003a0104513806d0086270a036c483091a28b4b1a8a348087003400e84c51471010600e800f039e27dc00686f714710076020801d001e075c245848300860afc2758469001e01b403b808b14d2249c49589fd039a293a045c505057e13ac20b800f134e22ac456883d100e149cb0d81d322e101de2758417001a29bc5508885134d01b602184eb001e024c5418927125628040e68a528087105c23b848d0906122c5488aa3150e29b419282cd06825b72020c00f03a60074020806d0086022c23b800f082e075c15b84fd0a0a11a403b95972b821afc3fe863b0916475c49480df07d656f44788a691e3e3782045c041003a11dc0454043803a0f9c23b804280db010400e800f082e01b403b808b03ae1afc02182b70916586c3fe812301325634ade89c88133003c0e78a030dee2a32021c04314a9022e03b841707ce0b5c246848b2c362a3c53587fd08ca475ca138a9c80ef003c0e781d7219201dc241838880ef148c28f8043071901b623b801c808701b4241848b01ae294a020c01d001a5a340d28477091a122c5498aa5125e29ba00ec00f03a6026405b801d008214140078cd9008613ac7cd95c10c7e) (ReplayFast.packedGroup 6 0x3b2478880670062013c03887a90f5e1f4400287cd0102046c1ff85330ad215b402d8143020601b477881b71af64b9c041907c81c304d406a837306b63ce203bc1dd03b2024c0e284f501e6073c0ed80772a4a0ecc07082cb02dd038628f80e104f609e4298841f0842140a06ac37706ea0352070c5eb048501de0ee81d9012607142f5839d01e6073c0ed8193035618b428f807705524af46c880e11c96107c210823304f606ca03bc1db03ba18b40ec8093038a073c079851f0bd601dc147827904850a3e0f8827b0487450c8ac83771e4d01de0ed81dd0c5a076404981c5007206ac0d180f3039e0acc03b82ed0a0a239427e40778356076c0ee862d03b2024c0e2803903460acc0e780f30a3e17ac03b82f50966145c19683ab075a499c1f780c500be0ffa0e2c49d064a11dc48040778c5a06ac0d1809301e607740ec81cf03b6147c2f5803905660bd403b83ab0086124425340778126073c0ed80f30356068c0ee862d00720acc17a851703b217ac13c861b0c5613d43f696cf11861064271841300ee27ba070c61b0c560e740ee81d903b6064c15482a301c2138495e92a71d220cb41ff81c504f206ca0e2c05b04ca1c1ca0941b39b42365c70d854f1be1061615d84c081f704cc16c87e10fde03ec8ec413586c259dc1bc836322fd024e09a806f058e07740e781b3030a39cc0e2824303e20bb471e9523034653ec04942439e9a3efc013901900ce064c1ce80710f5e1f34739806f03fa07640e794332286090c86f8713022507160c28e73039e07749a0813500de0b1c04b81d903b60a3c8fa82f3278e548c9cc9142830b06147668f771b72073c0ee9341026a01bc0ec81db0326071414e8fed04863ff214ed01106be10e401381fd053a536c9dc429d82b2057c7fc902528661a1c9be424380de076c6ce82f301ed06161df81db026a071407b8e5b026a1d5403781dd039e376417985ef0b4a06149cc9136838b0eec07b41b3826a076c460413583b603dc0ed81dd039e19741fa902b08da06cc0d283bf026a46520d9c1cf03ba025c236865d07ea40ac1df9195026a0ec40d995cb029104d60ed81cf03b2077404b846d0cba0fd481581351eca3a7c7e3806f27464474099815902ba43b425281a903423a448e283e107660e8c1b641358472090c11781c503aa0f0409a428f812e0a3c14e8097031611bc204429d801a0aec17c87fd0ffe47748f082bd053a0eda15ec4031c620c5c0e0428f851e08e214ec2bd112e0b72147c28f053a0a6c0d28489057d14de23484a30932014c02a8063016255ec6f3452996aa191c5d8452781ae57c44624525a682148e9be80d727e514860de851f96d62d3c5c28317155d12f647384bc8a0f52dc481448382b63c1a007c483001e3332262cb55098a2eba282caad169a0c2c5bb4503858e2c62280c2791c7a09ea27fc2952a6512ce2598db7171e1a5227ec9e913e213ee4c589bc874344a489e83a11f550496092926289d721340578b0e89cf271c50989e111be021452844c5862e49ac66a8b368983380c40844bd975e2eb4b328b98896b3ad41af8fb4896736dc259836b06a63ce2259cf2f06be45a2253ce7926d22312252c3f50cba46fa246c3db034a0b7c15f448ba38a46fc33591ac891302141494483801e190c610447792a249cc1c8446f874e25fc1d8446d87ea19748d6446b94b22a742278a8c88cb2a0c34d8a9e88c713cc6b94459846a504c2d388c4889f1c742278459012e0af44c583ae88b3113c22c8a47153a274c37496c323ba50d43fe8d0088b3113c22c445b8ea2267a22cca9d13a60b54b6191dd0f821ff445c94251542116422d445f9466026c541445b90222a7a22cc2ed115e0ad4a89444f81e60632204c097075d082e16b948a815b121c04d869f05aa0adc289961b292a235c3ff88010812363c37180ad0fd21e5c016820b132215bc22743fb8ffa0fac2488e0c85b713dc465427f84e21d2a112c3d92bd221f48e741bd81e6081a08fcb9b090a2e0a074c097050902de238846a802b00544df80f304490056112801501ea27ea00dc51305c655ec0744015803602dc50680151246281a05bca0908b20b5411296c32a261ef413f82b5219e1fc49fc89b713f1006e08f8a03003602dc500411f85b6376c506811f13ed02de4728224802b006c5008225002a02dc2488a09037a280a00dc01b141202dc50383fb141a144c08f8ed713ed047e05b8a070a2608943c890cf12b6047c4fa89f905d209ac0f893e32a8d0fee00d8a09044a145ca3282db13f2280ca4e89f507f627dc3c8831714150fee0578e2d08c62f7200dc2d5003628341fd845988b2280a00dc48707ee0b541128c2d1406006c4fb80a5056e026c20490791b1e125c83a836b13f9006e22d86e713f230b450186dd044a0b54b328a0b09ee121c164876b0d26117c503897d13ea006c0cb89da88bf089427b82c924660fdc00a837d092e27fc4fe937b1951116e11282d52cca282c27b8487113a280c22c8a0d0a265254a358693119627da22cd2a510ca27e20dec2d5044a02c4b6187bd0f82489c45c9425141a0fec500849d13fa13fc36e86e903790fee112889d08de1b740decdf713f102de00a845913f6089424c84a3093e280c4fe8a01016202dcb61401588b227ec11281bd140213cc1fd8a0912ee280c05896c30f7a))))) (q (q (q (ReplayFast.packedGroup 6 0x7640ee80f300ee012c002811506a20e740c9808100ce01c4087811b004200cc1df8fb482374df41df813f0056046c0198f9d274a3eda09fc3c321b5046e0ac83c32205043e02290df1f26043c2f2937d0236056487f83c72215046e03287a124524aec089856d03fa33bca54914080e3019c02281db039e07640ee809301e601dc025800501020d441ce8193011201c4087c083055101c627a803503260d441ce807107864452038c3c300db3f0c87381590065019e0ed81cf03b2077404980f300ee012c0028081073a064c087806700da02247a18eb51cce0f0c2b48f5b1af63d62036c11500da046c0d9406d80da3d0a033c09303b6073c0ec81dd01e601dc0258005022a019c041808900db4df479a83c71e8d019e0ed81cf03b2077404980f300ee012c0028081021e04541ce8193027e06cc6c08eb51e2235fc78580670062013c13d827900e208dc03687a91eb61f442ca81b6827f076c0e781d903ba024c07980770096001408a808902374df414e41158c560fba044c1dd03b20222087c1d903ba437c78187cb0113168474885e50c560eca040c4f5073a064c2d98029005e3c2c6ae808304f609e40fe810f1abe1f2c1e18f07268201b60f8865d268e169c176876c805f0e7401790df0f960f0c7838035a6824d1c6bd85a7103e0ed2017c5651cce3aac01792bb022a00d40fe80a51d4d00be2c7804f0f8a1f4409f807d137900a61a8839d0326011401780290aca16aa014c351073a064c86f856300663e3c7c68327065200a41df8f908053064c1ce80331b2a13d4036802907863dec7cc808910d24d1c2d38e9306a901b62e293a50f463e644198d7b071a19ac7cb4033808a019c0138e2f277100be2d9808302be05747c68067004e01c43d58831077e0e3411983c30cd602048654005873a064c2f581c505e60fd403689e31e163c0413d827903fa08dc0aa8005005e057c0ae8f8d00ce009c03887ad101e4adc06980d1218640fc0439084805f043c77c8ea900ce046c0388025006600bc77e8ed1066e2d249ce411b8b1e013c3d487ab0fa220c40a1838d00fa1202087c15b1d56019c01892b5259100160028eb51e06019c01880710f5e1f3408d83c30ad23d6c040cd7b0205001600280d3078641048738b4925a1001602280f902b200ac7d0806700e21ea43d780050f9a020408780d321fa4b6c824415582aa3b247fa81591fd105560aa8ebd02b63aea0aac15f02a901b61fa85eb00da085610a8ec706ee406a10ac37506e63b22036c3f50bd60e740c982491e163c0413d827906ea0dcc10a81fd046e3ad4788806d00ce00c4027800700e20d2c96887a90b0e3d6c3e881b7836e050a1fac5eb073a064c86f808313c6010c1f083f50aca399c75883791f710af629c82bd27b90fd61ce81931f76399c2ae85690ada0cdc8d191a7000e18b4b33834a87c33b1480a837920250bce0e285eb032639e48608dc50042278c14783d921be0bcc0d68ec485e70f648d482bd8a7216ec03e8b56835b3fc480a8fd9202e15940d6428f897a2dca124c3d904874f7455b41c58bd60e740c9802113c607141e0828f07c108ce119910102b24362119c15f02ba4312025c077012613d40ee81d9039e076c1b0804b0466145c204423389ea0d849d1823307ea43748c89185232a090c3348528846713d41b093a3073a064c2f5823304920f041f089e3051f0ddc8c842338bd64e8c1ce819304660f041f080d513c508ce2f593a3080608cc14780d502be014c8c6428f851e3b0a121cf3f02be4642025c1cf03ba024c27a836103b2076c0258243057a145c2f582f32cea3fec1df90df02be44ea179c41305e62baa209c3bf077a3b2a15ec1db039e07640ee809300ee012c12182490bd64e8c32e8403057a104c20cc0e106ba3d3a209c65d00a60efc76544038cba2bac09a8052857b17ac9d18233077e0af2124c5eb274613d429684a9007204f413d936304f20914a778249058e119c26c84dd25660ed2121c3f50806090c1df90df02be46a2121d02502be3fb2025c19304860fd4025840288131e4c71944039e9a0efc76643f5aafa204c1f7c32725f1012e1a884f5073a012c1b08599243a437a1b0cd9f0b52196c2fb83b48097012c15483bf077a3fa481185c31b3e15a481042a99f263eec80a806500ce38ba121c39d032617ac4f181c5838a0d7c1b291a8838b0ffc1f783bf1e8501de1ce809303ba07640e781db032607142f580772746090c15489e309660d841f083f507ff3b141ae8ec887eb0fbc7a18eb51e060d6c7338f4f0ada107c7ae43ef86ba437c2a78eb087c33ce47578ec30a9e3bfa1b0c4b306c20f0406a8377096a107c86c90091cce15b48c743c1a1be45fc802854f1f650d861b0835f06ca40521b0c3bf21be476c1e391a48553090c9d185eb05522bac86f836102be45fc1e3901486c34e8c79a82f3878e3b12154c243274617ac11982a9057a0b6676583bd1d850af60af9023077a4022154c243274617ac1ce8193053a00ac0af83bf1f6a39448988e4f231a019c13d8279048a092403882c705661ebc0d1887919ae462a14ec3bf051f0f0c79e4243a68e367c2d484c284674e8c7f683bf21b901de0ee81d9012607142f5802100ed06ce76483bf1e71020e86f91072c7a3c32036cf0101c2085407c8043073a064c1ba83731d6a) (ReplayFast.packedGroup 6 0xe2518002805f59cc6f3401f812613d400081a92a4a0ecc0ee81d9003e17ac1c285308057423c78e80d12271007e00f8559277500a62188b04803f128c2984005800206a41d9858303b24e5404980f303ba073c0ed83512776162c002801f0b6617ac7488067093e1414262807707b23b1480983632009007e1a884f503520ed41cb81a1000613d400f8243057a3d7c8de91a906be199c8c88035237d008e5d98ab916ea0c5c5ab401fa04a40641bb8ecc800b076400081a907660d449dd809309ea0ed41cb9525034203cc0ee81cf03b6007c00180050046124481285bf08d5008e10a83e0803f0d449dd84d90b0603cc2f587c91d22019c3468945093e1174b59809100c6007c23f800f00aa11ec6c5401f9ea63d1c1ad8f3c800b0d442708003000a14040318f26800b19740318f4d07863d92001d3bb09c2160c9ca8945093e5acc6b9821f04261d242c082f48003024c27a80f303ba07640e781db032600046e28003000a007c1a8802300521d5428b86891ae638cc24c849f094e12cc1218f0b1aba1ce446293d726824d1c07f84fe805300a42628b728053197401483c300560efc1bb8f3d1e0e4e8c0ad83cc805319740418aeb274611fc09a84450a6d008e1ce8023005216fc0318f5e8057439c7ad815906be0f349d1918c80531974038850500ee16d412490df1cce3ef2011c35109ea0e7428b86891ae638cc24c84a7004209241e083c7067a0f145a884d51565007e0028003012600046e280f303ba07640e781db003e148401180290a2e1a247198020805300a403e8b0915ee572c5854029982624fc6154023985201f4582401f9b8a13d41ce8193136a128c32e838f07224e8c192801f00562b5c0178029004500ae041865d073a064c01583c3005f3d6c0369114805700a4334802389063c5200fc65d09ea0e740c98505098a01c400f8029005d007e7ad80331f8500160018093000237140ee81d9039e076c0028351003d001602485b301e61a34002802b118a008c0258505098a01de03b8aa9044a2aea03bc071049201f44ac8b5880e311fc03e863f16b1012e038804a804f179c994802680e30f0c83587410bb5012e02590df1e0e0d7c86d404b80963cf47a3835b1ea61d04792404b82b2440c1af910a8047008c29040498a4a1972011c8c500a6008a015c5a302d6179c013c5750765008e011802702b2440c1df910a804f009c79e40238096436a00fc0010ba60b3404981cf03ba035c32e8dbf1d2e076c0ec84f50946045400f802b014a000c011853109a61fb4748904d077e413a015c2c703ea1ad4116402383b607640ee809309ea00042518115039e035c32e8dbf1d2e007c2e982cd00063714079819300461cbc29884d30a2a1fb474886b50172546c0248f3f21ba00ac87740498092012c01590f316b610dc87c404b877e437a024c65d0439009e1df8f468047076c0ec81dd012613d400084a3022a073c06b865d1b7e3a5c00f85d3020e03cc27a85310e8e135ca9288710b02068c0d596be803f1cf499f853109a236b400f82728007024c00084f503ba07640e7800300463a4400287ed0946134c298402383b6073c0ec81dd012600040018dc50326008c1d987ed0c56019c1d98ddf01e6012424f84a302d6009c7628ec31d963b041a980528093134c6fa4027804e0122011c1cf03b207740498001000615d4033865d00460b647624023839e07740ec80930002076c07980030aea019c32e8dbf1b8a061c27a8193009601c425183250ba60ca474b868100ee1bd437993f105ea0314298805f2a4a008c0d181ab2c3d01de32e871d00924fc4a8d8237268601dc807900d200e3f5c21d805480ef197403b90290b2e3f7203bc055077a10fa024c65d023600ac08b90de805700ac0ac82ab00921e843cf850524521f4495d81130a6615b466c85c705224d62038c65d0a42179c02985a311d9019e2918526809740441af9018804f0d441ce83b302d6009c1af83592001009e7f28fef200a16347ff40059d224eac1d94003873a064c00290df1d8a3dbc80a802b02be159462192bb00061f34131806506a20f841b2849907824f6ca0993a30359001627a839d032600149d18361004e0b640258067077a408a033c06702be4872033c5991fd9012e8048fe51eda057c0874027804e0ddc1af9008804f0ffc7614005800a3b341bb9024800b05541ce81931fda001475e8ff5021e3daa002c1550e3a064c002839d032600ac15587a12452217c04040059d763a941568ec880030e7404980f303ba07640e781db032601dc0258005022a019c0008ebd1d763a94018802702aa3b242b2885f0b1e310c3e280030fa24d6411b82791d7d009e76281d901124df416c400180ce076c0e781d903ba024c0798077009600141a8839d0326000486f8ff100e23dba000c0670126076c0e781d903ba03cc03b804b000a04541a8839d0326000404485e526fa161c2cf8027022e056408dcd7d1fdd009e08d8027022f48447f24027804e0d441ce81930c5e045c801900d20520e1495c901c822f0ef408b8fef20160124155862d0f3e0a3c3e893ae82373db41de8f748003055404080011ed63da4155802b084500060878fe1009200049dc410f804e159442f8c430f9a000c9e140819fea3dcc7f48071855600063d087ab0001019e04981db039e)) (q (ReplayFast.packedGroup 6 0x2b60798096813301c40eb809701124de4919867f0e7a0262038c071012d026639d872f052e0a54618408b87fa07ea038c67901164de433d960101320014736839100e229f2045c4f726f21af433d9601013214c400287910e3a4da4045833103c2029404f890d0159026604c86770e764de204cc0990cf24de204cc1e10f22001425186bd0132019c27b86792466506c07984a326d218ec2598129052a0a5c39f849f094647ac98d834705623c2c4ee8015134a26f2056ce212836198c09480f3015a02dc0788f7f073e3df2078c3a50746417a05bcca1199e31a457f80b719a102b6834907b208641c4831922510ea3a9a04cc6bd08c1019e1038099037a27240338a6d040e02b4535879114520adca89800514c9038624f8d14815b081c07880ad14ca03fcacc8a6e815b081c07a80ff14de06f44e480ad14d2398c52740ad837a272407f8a6f0a26019c53682070cc6506c00a8107147a038452782b9126e23940558a63015a28a416482db0d7205bc26d812b03062852083c0ff288229ba07fc20701e2019c53682070706293c38e82d501fe28a415b96d71bb61ff453287ef254a28f413b81e9015e364c71486dd01ce037c50a40ff80ce29b41038383149e0b244db88651479038e9dd96ce81c303d41034067840e019c04cc0f5149d019e07f8207013229ac24c80e1147a1c0407989c90a2a041c53782f70eb61b644bb8067099213945148e0d04d622840714099840e03cc4e48515020e29bc16b875b23e6530c1fd8098820f081c0708a3d0d1229ac28b80ff0e1a435c07989c905aa026424887d320624b4207fc20714ca262c07840e181c2081c168875b23e606f44e480ff14d6262c04c88e514c903fe4e482070a2e2604532897709321be426488eb1d4103861038a6f01c203c607989c881c31d6c8f99552808f0b5c02340d583e20b940c440178586005a047ca33011e353c3528d2c817b000401980a704420dec10c81e707ba4fda05cc37b026606ea053c2bb0582095a04fc13501c2035420c8f36812713ac4268c8c811f1a7434f8d2e811313dc04b40818d2207e4061407785360ebc03b818b0a220c0408287fd067e47748eb96c3289a0c14952816c80ef00ec1d740758bba0e1c3a5925b2d8d01c62ee85a7071d01b62ca935c80d30f3c513406794da293c53180a714dd017e198937b0f9d0156897908d01a23c6a029c053034a0b840c0405385ae0b4c0a44047857204b417e403f8c4e25aa01dc03f00aa0b4c02380330576014c0fe80010e9e00ec00a860702f649ac47e85f11b660c3c1bd87fd0ffe12bc25884b709de00c43f0884123c20e543fa92c503de1a3c03a403b8002005402f803300aa0b4ca1e80970cc64aacaf280530076000401984ef1ad607ac295817d0a69017e02a80330576017c257895b0431017e019834d00ab00ec0dd4047807606ec019804b05a6181c01d8001012e198c93588fd082e1ff425784ef23ae4a340f582192b1a011c03440538066012c078803b0442181c0dd81fb05a605ec2bc87fa8077012c01f803b0dee086201dc03b0097000400a403b807e00cc303819300960aec28e8d8d05de025c1bd803b29fa39943fe87ff100612bc25884ef1082478444081eb258a1a4c3fc866f0ce216cc1ec81bd2b7a09f41878211072a12840f3404b806600fc15d8d8d255618ec0e780150c0e219c0ff95cd0d8601bc18088cf0ffe13bc8f081eb258a0cb404f8693194500fe07882208077198c1f28d6b2c5e22b440383f906f500ce04b8398805304f4010827926c637da002c51509320442000c0330052000404980f303b2073c0ed8005007e00ec0c2897f144500fe4e59167142d00ee4e0889713ad00d64e596c314e500ce0498029000203cc0ec81cf006627944ee897f137900ce165809309ee1dac34980f303b605bc0d18029000207740ec80350a2a239429884690932125c2f581af0076065c53c8a8514d6018c2df80328077294452d8a53149e16f44b740358596024c27b876b0d2600a400080f3039e076c01a803f0076284c4bf8a508077076c04980f3000200a416584f70ed61a4c01a803f039e00ec017c2d5005d00fe4e389d5139e16f4180847d131900d6165809309ee1dac34980f303b600a400081cf0f2250ec01a89c7139627044e789c3139a0b4cb6b809b09da558c3ff4035806a284c5288a2714aa294c16f9626806b00d401dca7312fe286a01ac2d51bce1434a8987bf056e1e645078cdb145500a6000809301e607740ec81db005213dc16589d314b205bc0d1803508d62a343c89513056e28ca01ac9ed14ee145447285311506126424b8a9d14d217ac0d780630b8200ce18f8f2e8053077404980f313a6076c0e781dd143e2a7c18b8a588047454489d83a31f51007e32e81b4800b139c52e4003a1763d7c066907e8003007c002809309ea00040d483b5072e138426c81d907664e54a9281a7034200fc0c380f303ba073c0ed85310066000c011803b1b3a083428082790cba092c202808f24d2017c1bf8053091600a2011cdc503520ed41cb84e1272a068401a865d06c253ec71e9067018a054c01182291c8500d66e280350096419c7fe93a30179012e28f8325051d00d6975803522b619ac8a94035a5d600d43349150809303145748440806b199c975403389ea14c447284971b55) (q (ReplayFast.packedGroup 6 0x99c17281f300a60174094957112f601d2094c06f02260004161826700a6137c9d1807480bb044c03784df00ea010c22993a30da5014e0f883b9084e4e32008c06f000200440048053058609bc22b81e3031a04a4363849501ee07c438083e300b903de22b81e303a60004aa780f7040643ea0dec2c1002903de0c6803b282222dc3f1801506220bc2029c011001201bc00080f7013225b40298033014e06f411c8257034a06041a094110c8e20620dec099001206f20cdd411043100460cd81c50022063401d80a987ce031405441c58022063401d806f012e00040cd81d308ae1a1c0e281298076025c18e825506420c6c094825a838b0b0c0f8826b0d8e101c116898302121bec00a839905e208646cc87dd28f1066e056801180de00040f181d70336088404b90cf04d6004402981bd8376202410c419b83c603dc0cd81bd0002075c1c4823b050e06dc4a1832e837b073400081e30066029c0db830f01da08620cdc1d703c608e41a08307081a02cc0cd81b7030102d6246825707920a1c18a82750a1a02d20dbc1d72be6376444883bb012601d439c8208816b02d411e889483671f8403e8410835f19e438c41ada14a25ec8be41ab9682307a050c0a10e664de42e686330aa21c6a032c35100c906a61a8838c834f0d442e5406786de019a0d1c5bf00cd06861b88066832f0f64033419387a2019a0c8c48f00cd06261b58066830f0da4033418586ea019a0b8c47b00cd05be23c806682d70d94033415b86be019a0aac35d00cd053e1bc806682970ddc033414986e6019a0a2c5c100cd050e2dd806681ab099c06a413b8a2204ea036c00908b100b601683ec809f013c03641418112472209fc2db012d04f66058096826b1e4404b412f800e245208ec2952871045618780f3139d035e5f38d231a3a1bdc658405b951a002608e84990a3214c406b811d097e126428c86f9099213d4750845d00b6002496840d7823a526c151949d097e146437c902709e61f4c1f593410a0d002608e86f90932035c3a18d651ba21a2408a8d3f00124c0c1398339244104b61b380668257029c1ed9201023504a627781ea823b0454037411b831a38c41f28d69064502b6056818c822f06ec18b82f0822b374408a8d3f01ed045628c86f90d1212646e88115093614c208ac6f91a7e1264a4e814529360a7c14a811304e209fc0b8822a822700040f241118306287a087c48500cd041e2ce84f70ae614b424e85e30cee1d9c47a8415296d033e2208ded019e034476a40ffa0ca047406780d31dd903c67a98ee1019e3bd2021c0430722019a070c0670bd6010a061c3df00cd02de1d19526815b00ec07b409f867a019a04cc0f30076075c0c6406380c6019a049c38f013e019a039c68300e50206867839903fe086400a8d6b05ae1834a1f407b87423e941cf8fa680eb0e2c0614071863e019a02fc4490972111a02cc17f1bed013624f8462809300fc261401b8092470400d91ca8093012438f8725237101268e187212361006e39191b6803313245f040098a2a22f2002c75b001200cca0d879101e60014062801901ea07841398973009204bc02c8441009a006a02cc04900321d6c004803312e61e4407a81e104e602946c489bb066901363ad8009006600140388939088206d404983d107862ba42ee8ffa809300643ad8009006625cc3c880f503c209cc6bb800501e6031403a8335014a24e4220804907a2024a00cc75b001200cc3c884f70032210c162911680331d6c0048033093e128c00280f3018a506c3c884f700b248cca98876b00be1cec0f181d703c2519c03d804d1e16491425980b7121a2ba400c407b8eb600cc3c880a4809b1d6c01981e101e60314330804d012640ba02cc75b001200cc24f84a3000a03cc062941b0f2201c415a82c5014a016433f862126f61d940eb81e10e8a053ca338f0b009a03fa02cc75b00661cec33e9378809b198400c801b80362aac0598ab2803702c40578b64803325a48194009813218743098581012e13dc05680090032173c39d874109b61dac0fb829504ba097c02c80808033026404b80e10c420024251937b08d2339431181e128ce00140f180ad09ee238c0eb80190156013425980f110860ad407f8107138e01ec031801b14bd041e5ed82f900f6200403194cc81ff29444e5951314e503c69d18f0b00f62ac45b68bcb2a262e2a03dc9bd13c227cc4f4845b13cd013604b80090946019a00cc099012e07840eb861d0c26160427b800900324e8c070862109464dec0614019833a01ea004c09919ca188c04b81e128ce001407084f70c3a184c2c0823700e21c7429884d1014a235426d85cf0012001c1a2814b2d0216c402193db0099002604c861d0c26160404b84f70a62134446a84db0b9e1d0c3b2807103ae1d2c67280e1014a135c31181e128ce001405682370ea61c7400c80f1048a002420240f18b620d241a8804d809a03c483b8edd01a240da078c6611e02034c0678ef0809b01343308f0101a6033c772815b1dcd0136078804d1fa2034475c404d809a03fc7688ed302b615940a040ff81a246d47808f81253a411a078cecf205a3de481d83191f91002604b809909ee14c426888d509b6173c0eb861d0c26160407086230542064413280090b5e5a041c780c38966019a00cc24b048e030c15980190321) (ReplayFast.packedGroup 6 0x5af48c24085a3364604b5e90a881034dec93d84e9002e018c33081e108be01e606191a880e701e40c8810f002e05247a480ff1e3a437c128824d1e96020c0394017802e3d6203ccf411b363d42033c0d300ce053c0c2905f24f641ba023d27b008e01e48b981851e6501e609680671e99011e8d0917703123d5a00dc00d0a5e006c135826900f213cc02180e10b42020433185e90ae2496402380851eae46848bb802d2365011e0238e57021e2a12023c1911cad006e00692a50a5e03d427a84f30112131c264927b0662160c6d7878d2d2e15fc049826b04d2006c010922f2859006e04280470036094462440858322047a023cb9117662ed45a5804716e901e626384c900f1020626384c902e615dc0a3845c80f34b9422e4077828605bc395406f8ae201d2035c1a31ebd00feb0381352c02356c24f86bf1106080430b8297007e16044894065800a127c35f87470e9a502c2cf8325004d017e03480a52089017627c88da80a3089c028843b086e426a029c09300ea127c19b401991ca006428a83ad26f500ee279966514e100de2f5814500c63c82019c0f5001900c6160810b01361a94a15841c802f3d0c1d18eb4802705ec0b09463037d00460f882e9013200dc09a813d08d6274c5508513126e082cae080ab0dba18ec48984cb10550036019800d031a00ec6da8012801b017400884ef0096004c0eb801700620034205895f0c1a0e4a018c1d703c2012c009805d00be0a0c0dd401780ba004c018806f012e000410b8080802701740008065031a00ec00983d304ae03a4130827503be021422b401380ba025c032818d0076004c1d3818b14ba2e4c22b401380a6000402e809700ca0f9400884ef05821d8445487df031a00ec037803103e20fdc0d88d99021208840ef82c304ce0bc400b81cd00260b7ca2f80d501de18ec86b92ec80cb078c11040318172088400080b9006200cc053801109de017404b8065031a07840eb83d705f6510c47e87fd23ae01ac03b860d04820f2421481b701ed01de000805d006200cc00884ef00ca06340eb806b0172029c1eb82fb0ffa475c4af81e1039207041c981b7015101ae16e827505060eda032c033012e00ec21683db11f900c605c805d00220fdc04b8001016a02f416f817b01ca06341f2863500ee055c11082b92b5636cc3fe87ff100247748eb922d23c21edca3c95e7023605b407c8031074e0cfc0358105015e35c4b6184bb00f20c14073800903da0ea43c584870f4246cc06c80650959039605a80bd017201740f0803301ca0a4c1a0823910aa06cc45040e580660b040bd82df050622540e4836d0ffa04cc3f0807d037102f605a80e50172017400880bd03ae00cc0d2800d038213bc49040bd816a039405c8011012e063403b81d107620694006804080ef025c00880b9000201741f2863500ee297405e84ef016a0b043b088a123ae0d040c680e5015e040400495ef0301040606290be817b08e40c683f705121a6c2de91c72ba646f203bc0b90002017404b801100ee03941fb8097025502d607280b900ba00441fb80970002095c07480b50792075c09540b5800202e412b82d501d2017413080110362599412980bd016a002407bd411027102d607482570576039405a40b983c6063401d82f10002025c02e81df03c6063401d80b908ae03dc1e98261010b021412040f78022000404b805d03c606341f2803b0172115c0c684ef0582049c3b040b988ae0a141d38b9303150176019805d031a078c110801100ba06340eb81bb05a613bc1ce88fd0bfa03dc1d9818d03c200041dc801109de0b4cb3288fd03c6029c17f88030fb21ff43f091d728861a5c350869303ae005410281cd03ce05ec30080b9032a437c09b884f106a06a40318f088173073400083b900220fdc0378101010e08c413594ef01723e8a080cd8d033503de02e8101031902fe169966480bb000402e8607002902b68f5823080bb000400a80ad0076017416f82f080bb02b400884ef000206f43b088a10fc2017405f81df039a517c32180ac81df22848eb80ef28be190410c40ef847e51e40ea40bf80760c4415f405d815a0044277800105a60172056c03b05e2000400884ef00a60b5402ed43d0029014e22b82208023025c1cc801103be088400881e1031a00ec0e88116802307ac008800100a6078c0eb805d015a017c04b8424817b029c45988bb23c2201c42a82fb04ad02b602981e3012e000405e822f0472070c05380bf015a0754b2c824e817f13e4af98ce11b1a3764a8883b3101a0d3c14084ab012502f602981e3017a57cc6708d8d1bb20ecc0bf825904f2082205ec05303ae078c00080ad017a063c12982891286053205ec1bb044202f404b90cf2cb2086205ec315060e250c18140ad8a3602f405f82eb01dd017e0eb81e300020e4c1498bcb038222543fe91d70fde210402f80a9a82205e202fc1c903ae0704af98d8d1bb202ac36e8259108e0db405f8251061a082423e805f067601d202ec0110202014e02984570159014e0d88113061206c40298113031a00ec054805d0002063401d81b10226014c054812901ee419a094c03b04822d0411f40f7aa9e194424983f3094901761f5800100de044c029809727e217ac24980f705ce1464ab785770d9e15c40e683e51741014e03781130586063401d800109be)))) (q (q (ReplayFast.packedGroup 6 0xcc0138097138d009e00e847d012e000400680812a2659644ec8027139a0fa418087fd100200ac4208797095e0e544e282ed1bee04f436e941f138500ae3ff880110721e5c75989c3059204fc4db869318d62712013c00d012e007400080812a2659644ec871d006610d42358d77093a027c0cb84a72309007e0cb8674803b007405e800d004e128c24f8001003e04d4015863500ca02c421a8097007e0d1c06583330131009e018802b004e02f400f8065012e00cc000801d026a18d40fe80b10a1a10d474680511de637940699093207209c4135821f0446086c1078113210e42f40e381b10ada422c03f8159020a559a028c0cb026a18d48ae4031886a02f404b801f00ca02c409a8027005600c406580010c6a451c00ec02b004e02f400f813500ca000400e81672d8600548ee87fd195d00c600086351f12429485983a302ce29dc333952a805702f400f8065016210d404b8001001a00ac24f86c7011a0174192817100620cec4bd96e5035a3bbc0a590b080630c940b8832b093e1b1c4288135086a014c01880c5040223dc0d7859d098500c684e90a502b63bba015c00d003e02f403280b1012e000401884a300da01bc04985e1012602c421a802b04d61cdc0288073214500ae015805500e70efc7ef406f801a00040198097017a0194058801f004e00c409a806f07020c9c03684a3086a04bc0578435248e04d422681af0c62492c2fa8b49019e09c4135811329f2072c1678de723ba1ff401083012acd01be25183b30fda010c70280c680db02f40068001012e0194058801f0062128c21a88e1003e003421a8097068e4ab405e80cb000200cc03280b1004e00c4251806d07720744222865d1bce06d48ee800f0ffa02da036c01f001a10d404b8347255a02f406580c503e2000401980650162009c01884a3026a4e3411882b500da024c9a480af033206d447b84712a2602ea036c295018a0d3c923825c806304d421a806d277600c41a380cb255a02b2036c3b30fda11347028397046a01bc1aa403182e210d49dd80312d26001c01e889f00da01cc84e83bf1fb501ce3a0809480db42943a08938806342bc85d814b1ded009e05e801f00ca02c421a8097001a1a24062806d09ea26e40188d7303a224742538027013e426c84f814b1dd501b621a8097001a02f434480c500ca02c4000801f026a18d4070801d217d00fe77990a9007e052c0ad8e7b24f6427a02fc0812a2500fe84c90a903123bca018c0310066044c138804d001a13d44dc80af07660ed49dd8397007e0d842ea865a807f145c46287830e625aaa018c033022609c4026800d0a2e04d4000863509ea26e46b9806d02fa23143c18735053e0a540718074803f019405880bd0066000400f8073131600c401f863500be00cc050403f806201940008033017a007c039898b016200fc02f80a1801e54ac52f405f8a1a00cc0068689009a26e40728a3b02e236ec529403f806201940068001006602f400f8073131602c421a8097003a00fc344804d018a02940349038807f14342228de70f8222e452c8a5f251a284a018c1d1000200cc032801f00e606f401f9513002a289c4f0803114a500fe000803300ca007c03981bd2a2602f4026803300ca297c1ab87c11172025c01982a6803f019405880bd086a00cc000800d01c2039c3b8801f093e356c35f9601052a0a6402f803f0b9a497444181cb248e296431f8fdd21560efc850403f83a200cc01f800c80bf003405e801f093e1afc073877101c210d403280b10066044c007865d014205c444190b4803f039c0708065003e11a4019806905c602c428688d6803f02f4070803300d20294073877100ca025c074805f03a209b482884710176007a02fc06501ce0b8c07080b10a1a00cc076847100be316a076c06911ad017e00684f700024fac070803316de2f3c085805e81d302c421a80c5206a11c462d89971901039e0708435017a003403280b1012e00cc0738689009a03140528069205e255c6bb40e781c200cc52f40e58066289a070c02f00c901ce52e92fd2a25019605e80e101ca10d404b800d13a6275c07389d90d12013406289c5139a029403980b308e2019481a40e78066025c4e3850b1385039607080bd012e00cc000875b13a600544e391111386181c87289cd009a039a070c0970066271c05e8135012e0034070868901ca0aec4e980e7a3aa2762072c09713ad038604b80e10576039402689c501da2762072c0970002273427789d3002a39944e240e1812e04d44eb406592ae40ba01fc065007e09ca050c6bf001a013424f80010bc23584a96874304da0282026c04d001902f604b80bd13a90356000800d093a03f205ec02f017300cc52d40b79c9a005205ac37d0bf654c45ca862106260e6a057c00d09ea549429840a997a22f5c5e78bc7157a2cf43f98bb6814f00543068a50813344f479181892251025e079800c805b3adc7df8fc5005a3ec2045c145133256aa03dc3a1016e01ea044cf25227e056c89a4083885600543048432803b00cc0008a5d003a2f54303847514ed020615c801480e7273404d89c280cf0294274937b066214fc040806708be078c93d867f0afe0ccc0038583011607840eb86611162018c7898103010609cc13d83a302aa01cc24c8e7b1d5d019e0618f4d00ce03340b590af2342) (ReplayFast.packedGroup 6 0x124404b815703c20744014805711ce2a0c02ed665153d015e0198a5880a700340188a770066078424b81d7012e000402985b314a2308c00a808105f2279440180630fb239140b24053801a00c453b81e10932125c017c9e514f2018c017401780620034248849724f64eec1998331000e14fc00b8a7703c2075c0a8802113c9005e006849709220cc49bd802300a64eec9db81fd0a7e15741998025000e49ec018800100ba005c86f8f4d00c6033408c922910de019402b8fbb00be468a032c469010a017c7c384551f65017e0ca8014802f003424b8017029605541a58eaf07463cea00bc00d092e005c0ad80cd00be11548c8405f9f160e8c85c405d801a125c83a805d02963e0c1d1907a80bb3a9c1d18ede80a7003424b849100621264019827b03c2019c24b8491066215fc9db84990a5e26cc0479082804700c400684990922125c02f927b2d2e4edc199833126f6001c29f857f00ba008c0328f1d127205ac029406582963ab41d18f2280bb29dc0f081d702a208240148b8916ba026c34f905880b3017402c8189030e3c8202fc00d092e015202ed1251e3a068489d40599e32052c893405388aa44b2018c00d093200cc33180310226014c0ba8059265e0a3202cc6630062003424b80330226014c0ba80559e4e44ac0c4914280a7003424c80330cc600c408981570052125c0a190251ebe46a40c4815b22f2464422a83c3000646fc9a08e8280a301d422a8051019a41840c4906e80a3429c0c490968063003424c8663001a125c0e885eb006200a40a18197235100c6006849700c601aa015c5eb005627b40318a9d005f05147af402b873a0004061802f005600a2017c06303463d0a015c66300a249ec0cf809d00f500a604b8033000200a45ba8afd17ae07840e881ab199100a601481e113dd00a6014802b005e00045fd818318a500be04b8ab903c22cd2015c1d703a22eb2014c097000200a45628b4b03a22ef4040855e805300a4015809713a900ae15c94c30a22060c3fe91dd25462da40e88c108053001404b800100522e8c5938bf103a2060c6224029887a4a9404b800100522b1437b8b3a805300040148bbd12fa3002014c3010ffa477437b92a118ad009e00684f505da1c3486b836124d9007657c8bd1197a2d0460c401396ee07840198001167a075c5a680970aaa2ab2002c01d03c2025c002801309f600aa002c01300560aec002801d03ae07840068435012e00cca8980270a2e01244e684f31c7e14c40318837006200bc3c9867b00ea0494014404993aa02fc4e040318a2e10d471f8063106e0164017c279013e3c6a013c01300560aeca898026805700ac0178013004f000404b8005004d00be0158005012e2754015809713ae007400680010026020400281d703c2025c27b80b5002a27044e5889502f61ff43ff8841245a00bc4e193eb0836579c1ea83a321bd00be04b8509003a214c06489cd138a0fa41ca402b805e004a002c00d003a004c0eb81e1086a025c00080050576544c00a89bd138200ac3fd89d90ffa145ca3280c51c662714059813301f64222015c2bb1309001600e80050026025c00080812a26275a013c9d500562762009c031016200740eb80330002004c0138049006200740eb800d0066297c4798d7714ba294c05883e9142604ec5284027809200c400e81d703c2025c0198001001a009c02a8bd9179e014c5db405594be145c02a8c1716de594c03e89a50f7e18ec3f187930822320202aca1300a701f4b2987bd244e1efc3f182df08d202c4286843507d2227422186dd013e23146fb84a30c764bcc0544027806202c4013801c809300c4024959900921c7400680310a1a00740eb81e10066014c24e80550a2e01746f3965325460b3c6758c092cda4f5c3c180630bde05fc33d80171829017600e800d093a012423e80310162078401987bd0f6e00fc4f0405588fa02c42228b77266a018cabd4053801a13cc01985310a2e297a024c0310162007401980270172013452f402783ae00cc0008013802a004c509401d803a0004013802b2b3200c2015c0812cb1009e04b80330056271c01580270092014c04b8001002a275c61389ca80a700ac04b89d9001a145c04b802713ae012400080150c0e007418088cf0ffa200c40084af096213bc42088810f2e0e544e689c505da03540a180a300ed0126227801c8057000402f802a807f018c06c402b807e0004013803314ba06f4058801d08fa1c7421a800d14be005423585170c0e012416782df1426074401589e114a216f499288a711521e5c44080a30e550126013803314ba000400e871d086a11ac0de80b10056294490793248057007438e8033086a11ac013847d01aa00aa01fc001004e00cc52e81bd0e9e02c428680dd003a1c7421a800d14be00542358a530a2e0434ace93e9144e22844f087e110820744ac49459142628ec36e82df02f60bb4134878508e61fd2018c0970066271a015c4350286027c0cb91850242430409140278066025c00e80270056297cacc89c68057009c006801d0e3a10d404b80330a2e00ac058846b007e214c0188df70f261c14385800d1aae1c740198d77009212740838a5100a3050c03c403f805602c40068027003a11f404b803314a60fa45bc8d7714760bb46fb813d014a01a481e933d20b500c613b840e8057)) (q (ReplayFast.packedGroup 6 0xc002803314aa001c04b800500060024006800b0a2e1a246fa89a900b629cc4888d771521002e00280030066000406b8003012e00146ac800101020024008813516b6029400582ff20f23b8c3fe80d123ba57645494011802a2a340208a9080172b0459286f71655001e0eb80068013000c0028a8f0006001453f8009000a000c4f4800d0016075c000800f01022a3408a830127d21ff454891d71aee10ba007c003000a00cc52a400b8006001404b80330002018452a400982ae07840e880290006001404b8033000200740068003000a025c567800b1436002408a400b800600cc235400992fa2a4c53f8d772cca2a42003c003000a025c00080608007003428a80031bea003428a80071c7e001c001801103ae078404b8001001600242ee804301260ee49d18021002a26f44ee855513e5002e0058003001a00446b381d700660004007801300462a8c30680148027000c0068d67000200cc005800f14f629e404b801103ae308c001800d0a2a00ec298400f814e2972003c003001e011c008800b0bfa19fc007800300860ccc00392d10125002e001800d0a2a14c4001800d0022075c0f08663099a133c27980130cf219f4021809300324f2c44693a30016009401e8027005a00bc069802b002e057c0ae903e802f00c400b8c04805f004433e8679005e3d0c1e18f5a805f00440f081d7000619f404993a300864f2c010800d0022000c33e80430af619e46b381e1006600040188029006e00bc05580ff078603c201bc9950516474a018c48713cd00be00881e103ae000c04993a30686198c04b8029034e100443680c10fa23b9c0278ef4805b00440f081d70006024c9d18ecd01a63f3c0158fcd1ece3f54b3d8fca804f00440f081d70006024c9d191b5004e404c7b88ec720363fccb3d8fe6804f3c040138045180a1e7c3e8804f1f3e443c8828873218d009e1e18f408027000c00991b2802f4d540d34013801a13cc001801103ae078404b80330002004c529810f090e296c00485dd0086024c9e593a302062ab45bb8b3d0aaa2d32009c01103ae025c009800917b60004001800d010213cc0f082f90ffa4774013890b005a043c4e680171e8a04b40a48f3124f63d62016c5dd00864f2c081916b13b9009e89e8f2301a603440c290552126177404380428027003427980030022075c0f080331ec6457406980d104f6242c84090bf043e004a00dc4ef119d005e3fe91dd01a2576454440118006003428a800f1bea004427b8097000218d40418f6323660344069915d217e42049df92530027021c875911b1ec6056415791aa8023000c6b1800c801f239400640038026000c018800d0932025c0198001002e003c00d811314b209e44f6808103e20ba454e802713a60b54008805c804f003424b814500c600c42488469012e00044e68beb29860b5440188010fb21edc0b1803f026202ac13286dd0115006e0e88097002600cc018800114b2005408889d2801f004c018800d0006005c24b8499007213d400d802703a2003c91b815300aa389c1d58450804f27b401b8a9c801f00c40068003002e124424b84990026025c01984f50a2a044c0ab802908ca458cb338e6100b24eec2bf931b02ee1b4491c8639069649541b083f101c6119c0448027056a02ac23f83cb001d006e0068499092e12440188013002e006c0ab8029005a04fc9738054805b11948b1966725ce398402c401b800217ac02c89ed277600f4a228063006e3bec7228bfa802f004c018800d0932124424b8033014a117c00b81d1003609dc67792a50cba00ac0168ad720e500b60a58eb907863b82015d06f1fa60f0c83e401ba09e3b540c4815b0296412c826932f20a5005e01985eb04f6414c827814b1da9004e0068499092e004c0f0803304f6005a009c00d0932125c009801a8047025c00080150056008c4e68183143100ae4eb81831445008eb3282d50091006e0f0803304f2005e02a8f272286056c0a5913726624562009c1d703c2003424c849708d2025c0198001254a004c282808117b60bec3fe91d713e650444ee401380c6004c0a280170066297c04b803314260c2c4e34017812e00040408bdb1b1e0bfc4cd80911006200436e87d90f6e1e5c0b2816301b21cb4084813101561a4c87a8e9c802700cc0008a5b01022a94009850f0c8e2ef2009caa512862882001c00d000200ac001863509ee173424b8499033e00cc01c80170046124403a845308aa004c13d827727aa05a40ce9438802701d422a813f0282088c2f9844b1b2237240a58050800700ac00b8023001a1264248849708d200cc0f081d70cfa09e413d92a5003607c403a8db108a611549d1819d04ca0a9422585f300261dac111802f0006064c8b981a11e99004e0f881e103ae19f403a93a304ca0b3c00093130c6e15f487a8091002645cc7a681a12351004e0008021002602046c7814b031245e2009c1e10066004a015c017004600ac0068499005a05d403a845508a605a40198053246e09da029c4f7033a48ca016c033001a48dc13d402b80a6005c0118031001a126424884970066015c13c92a50056294c038802d22f60e8c8b9402b812e0004040802b03ae2f6c17c87ff23c2017c038801510aa27c40318f3280bf000404082f90ffe478454384f111fa00b4aa883a522e5015e00680310932) (q (ReplayFast.packedGroup 3 0x3c0048097000a000c005830110021e5c40188810022003428b804b0322050c39586dd00262ca40c18197188e4dc4339401382860c0440188810c0e007a008c00b001e0004004804d000a000c0068011151e064428b8143060220043cb872b0e5a1b74349811d0f0100460008e750019002e0028003151900260028003151a00140018a931246003a000c0010006001404b8007001207440754009801e001404b8003139e0b540038a8d14fe000400a808100660024234800d022627a400d82f915221ff440091d70f6e1e5c00584a3151e16f439586dd01be10ba005c4690952018c09a8b5b01b5001e003800e8013) (ReplayFast.packedGroup 1 0x1c0008003000a00240268a8f0022003c000804b012e001400183010ffa1ffc8ee91e10016035470080348017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33057 : (runProg 6 (evenMask 217) (s33057,get4 s33057 0) p33057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h39 h64 h72 h76 h78 h80 h88 h103 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33057 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R (R Z7129 u71 71) u104 104),(R u1 Z4 1)⟩,⟨Z1316,(R (R Z5095 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2150,Z5507,Z2150,Z2150⟩,⟨Z2743,Z6412,Z2743,Z2743⟩⟩,⟨⟨Z406,Z3829,(R (R Z7286 u64 64) u128 128),Z406⟩,⟨(R u29 Z1470 29),(R (R Z5173 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2254,Z5656,Z2254,Z2254⟩,⟨Z2893,Z6656,Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4170 u14 14) u78 78),Z7599,(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5271,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2383 45),Z5798,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3035,(R Z6799 u68 68),Z3035,Z3035⟩⟩,⟨⟨(R u29 Z1056 29),Z4564,(R Z7771 u104 104),(R u29 Z1056 29)⟩,⟨Z1847,Z5378,Z1847,Z1847⟩,⟨(R u113 Z2557 113),(R Z6008 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3260 u128 128),(R Z6910 u70 70),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R Z7158 u71 71),(R u65 Z32 65)⟩,⟨Z1348,(R (R Z5112 u14 14) u78 78),Z1348,Z1348⟩,⟨Z2177,Z5541,Z2177,Z2177⟩,⟨Z2774,(R Z6518 u28 28),Z2774,Z2774⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3873,Z7366,(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1490 93),(R (R Z5189 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2282,Z5708,Z2282,Z2282⟩,⟨Z2963,(R (R Z6708 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨Z926,Z4212,(R (R Z7632 u64 64) u128 128),Z926⟩,⟨Z1735,Z5296,Z1735,Z1735⟩,⟨(R Z2456 u64 64),Z5841,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3055,(R (R Z6833 u28 28) u68 68),Z3055,Z3055⟩⟩,⟨⟨(R u88 Z1122 88),Z4664,(R (R (R Z7802 u64 64) u104 104) u128 128),(R u88 Z1122 88)⟩,⟨Z1937,Z5404,Z1937,Z1937⟩,⟨(R u113 Z2604 113),(R (R Z6126 u28 28) u71 71),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3352,(R Z6965 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3716,Z7209,(R (R Z87 u68 68) u70 70)⟩,⟨(R Z1384 u28 28),(R (R Z5131 u14 14) u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2210,Z5572,Z2210,Z2210⟩,⟨Z2796,(R (R Z6566 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4124 u14 14) u78 78),(R Z7490 u28 28),(R Z559 u76 76)⟩,⟨(R u29 Z1509 29),Z5216,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2307 45),Z5743,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2985,(R (R Z6738 u68 68) u71 71),Z2985,Z2985⟩⟩,⟨⟨Z960,Z4306,(R (R Z7709 u28 28) u104 104),Z960⟩,⟨Z1799,Z5318,Z1799,Z1799⟩,⟨(R u113 Z2507 113),Z5862,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3098,(R (R Z6856 u68 68) u104 104),Z3098,Z3098⟩⟩,⟨⟨(R Z1173 u24 24),(R (R Z5059 u14 14) u78 78),(R (R Z7841 u64 64) u128 128),(R Z1173 u24 24)⟩,⟨(R u39 Z1986 39),Z5437,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2648,Z6182,Z2648,Z2648⟩,⟨Z3465,(R (R (R Z7021 u64 64) u70 70) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3763,Z7251,(R u12 Z156 12)⟩,⟨Z1410,(R (R Z5148 u14 14) u78 78),Z1410,Z1410⟩,⟨Z2238,Z5604,Z2238,Z2238⟩,⟨(R Z2839 u103 103),(R Z6602 u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4146 u14 14) u78 78),Z7546,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1568 29),Z5243,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2326 109),Z5770,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3003,(R Z6760 u68 68),Z3003,Z3003⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z4444,(R Z7730 u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1826,Z5352,Z1826,Z1826⟩,⟨(R u49 Z2524 49),(R Z5978 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3182 u64 64),(R Z6874 u68 68),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),(R (R Z5077 u14 14) u78 78),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2044,Z5468,Z2044,Z2044⟩,⟨Z2674,Z6266,Z2674,Z2674⟩,⟨Z3536,(R Z7082 u71 71),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R Z7139 u71 71),(R u65 Z20 65)⟩,⟨(R Z1330 u28 28),(R (R Z5099 u14 14) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2157,Z5521,Z2157,Z2157⟩,⟨Z2750,Z6426,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z441 65),Z3845,(R Z7324 u104 104),(R u65 Z441 65)⟩,⟨(R u29 Z1474 29),(R (R Z5177 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2259,Z5670,Z2259,Z2259⟩,⟨(R u113 Z2927 113),Z6676,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z883,(R (R Z4175 u14 14) u78 78),(R Z7607 u104 104),Z883⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5275,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5805,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3042,(R (R (R Z6805 u64 64) u68 68) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u93 Z1077 93),Z4576,(R (R Z7781 u64 64) u128 128),(R u93 Z1077 93)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5383,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2576 49),(R Z6018 u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3318,(R Z6925 u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R Z7168 u71 71),(R u1 Z37 1)⟩,⟨Z1353,(R (R Z5117 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2183,Z5547,Z2183,Z2183⟩,⟨Z2778,(R (R (R Z6531 u28 28) u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3877,(R Z7372 u104 104),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1494 93),Z5194,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2292 u76 76),Z5719,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2968,(R (R Z6717 u68 68) u70 70),Z2968,Z2968⟩⟩,⟨⟨Z931,Z4232,(R Z7692 u28 28),Z931⟩,⟨Z1751,Z5301,Z1751,Z1751⟩,⟨(R (R Z2460 u16 16) u64 64),Z5845,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6839 u68 68),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u88 Z1134 88),Z4687,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u88 Z1134 88)⟩,⟨Z1948,Z5410,Z1948,Z1948⟩,⟨(R u113 Z2614 113),(R (R Z6138 u71 71) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3372,(R (R Z6986 u28 28) u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3724,Z7221,(R u1 Z91 1)⟩,⟨Z1391,(R (R Z5135 u14 14) u78 78),Z1391,Z1391⟩,⟨Z2214,Z5576,Z2214,Z2214⟩,⟨Z2815,(R Z6572 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4131 u14 14) u78 78),Z7496,(R Z563 u76 76)⟩,⟨(R u93 Z1533 93),Z5223,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2314 109),Z5747,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2989,(R (R Z6742 u68 68) u71 71),Z2989,Z2989⟩⟩,⟨⟨Z980,Z4336,(R Z7714 u28 28),Z980⟩,⟨(R Z1813 u103 103),Z5323,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2511 113),Z5866,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3102,(R (R Z6860 u68 68) u104 104),Z3102,Z3102⟩⟩,⟨⟨(R u88 Z1181 88),(R (R Z5063 u14 14) u78 78),(R (R Z7848 u64 64) u128 128),(R u88 Z1181 88)⟩,⟨(R u39 Z1998 39),Z5449,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2652,(R Z6202 u104 104),Z2652,Z2652⟩,⟨Z3491,(R Z7037 u71 71),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3773,Z7260,(R (R Z244 u70 70) u71 71)⟩,⟨Z1441,(R (R Z5153 u14 14) u78 78),Z1441,Z1441⟩,⟨Z2242,Z5608,Z2242,Z2242⟩,⟨Z2846,(R Z6614 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4151 u14 14) u78 78),(R (R Z7556 u64 64) u128 128),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),Z5248,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2331 45),Z5776,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3009,(R (R Z6768 u28 28) u68 68),Z3009,Z3009⟩⟩,⟨⟨(R u88 Z1020 88),Z4472,Z7735,(R u88 Z1020 88)⟩,⟨Z1830,Z5360,Z1830,Z1830⟩,⟨(R u49 Z2529 49),(R Z5989 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3206 u128 128),(R (R Z6887 u70 70) u71 71),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u29 Z1255 29),(R (R Z5082 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z5489,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2678,Z6286,Z2678,Z2678⟩,⟨Z3564,(R Z7089 u71 71),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R (R (R Z7144 u64 64) u71 71) u128 128),(R u65 Z24 65)⟩,⟨Z1337,(R (R Z5103 u14 14) u78 78),Z1337,Z1337⟩,⟨Z2162,Z5529,Z2162,Z2162⟩,⟨Z2759,(R (R Z6448 u64 64) u128 128),Z2759,Z2759⟩⟩,⟨⟨Z459,Z3854,(R Z7346 u28 28),Z459⟩,⟨(R u29 Z1478 29),(R (R Z5181 u14 14) u78 78),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2269,Z5688,Z2269,Z2269⟩,⟨Z2942,Z6690,Z2942,Z2942⟩⟩,⟨⟨Z900,(R (R Z4180 u14 14) u78 78),(R (R Z7617 u64 64) u128 128),Z900⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5280,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5810,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3046,(R Z6812 u68 68),Z3046,Z3046⟩⟩,⟨⟨Z1091,Z4587,(R (R Z7786 u64 64) u128 128),Z1091⟩,⟨(R (R Z1870 u68 68) u104 104),Z5387,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u49 Z2586 49),(R (R (R Z6026 u64 64) u68 68) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3326,(R Z6950 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,Z7178,(R u1 Z41 1)⟩,⟨Z1357,(R (R Z5122 u14 14) u78 78),Z1357,Z1357⟩,⟨Z2187,Z5555,Z2187,Z2187⟩,⟨Z2782,Z6544,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z519 12),Z3881,Z7377,(R u12 Z519 12)⟩,⟨(R u93 Z1498 93),Z5199,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2298 45),Z5732,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2973,(R (R (R Z6723 u68 68) u70 70) u104 104),Z2973,Z2973⟩⟩,⟨⟨Z936,Z4251,(R Z7699 u28 28),Z936⟩,⟨Z1759,Z5305,Z1759,Z1759⟩,⟨(R (R Z2482 u104 104) u128 128),Z5851,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3081,(R Z6843 u68 68),Z3081,Z3081⟩⟩,⟨⟨Z1148,Z4716,(R (R Z7822 u64 64) u128 128),Z1148⟩,⟨(R (R Z1972 u70 70) u104 104),Z5414,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2626,(R Z6154 u71 71),Z2626,Z2626⟩,⟨Z3380,(R (R (R Z7000 u64 64) u70 70) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,(R Z7241 u28 28),(R u1 Z101 1)⟩,⟨Z1396,(R (R Z5139 u14 14) u78 78),Z1396,Z1396⟩,⟨Z2222,Z5580,Z2222,Z2222⟩,⟨Z2822,Z6580,Z2822,Z2822⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4136 u14 14) u78 78),(R Z7517 u28 28),(R u12 Z574 12)⟩,⟨(R u29 Z1554 29),Z5230,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2318 109),Z5755,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2993,(R Z6750 u68 68),Z2993,Z2993⟩⟩,⟨⟨Z985,Z4366,(R Z7718 u28 28),Z985⟩,⟨Z1818,Z5334,Z1818,Z1818⟩,⟨(R u113 Z2515 113),Z5871,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6864 u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R (R Z5068 u14 14) u78 78),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u39 Z2031 39),Z5458,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2660,(R (R Z6229 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3498,(R Z7046 u71 71),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3799,(R Z7267 u104 104),(R Z270 u8 8)⟩,⟨Z1454,(R (R Z5158 u14 14) u78 78),Z1454,Z1454⟩,⟨(R u12 Z2246 12),Z5620,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (R Z6625 u64 64) u104 104) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4156 u14 14) u78 78),(R (R Z7580 u28 28) u104 104),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1594 93),Z5253,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2337 45),Z5780,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3026,(R Z6773 u68 68),Z3026,Z3026⟩⟩,⟨⟨(R u88 Z1028 88),Z4520,(R Z7743 u104 104),(R u88 Z1028 88)⟩,⟨Z1834,Z5368,Z1834,Z1834⟩,⟨(R u113 Z2549 113),(R Z5994 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3211,(R (R Z6894 u70 70) u71 71),Z3211,Z3211⟩⟩,⟨⟨(R u93 Z1281 93),(R (R Z5086 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z5496,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2708 113),(R Z6358 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3575,(R (R Z7099 u71 71) u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,(R (R (R (R Z7151 u64 64) u71 71) u104 104) u128 128),(R u65 Z28 65)⟩,⟨Z1344,(R (R Z5108 u14 14) u78 78),Z1344,Z1344⟩,⟨Z2170,Z5536,Z2170,Z2170⟩,⟨Z2769,(R Z6508 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u12 Z474 12),Z3862,Z7357,(R u12 Z474 12)⟩,⟨(R u93 Z1486 93),(R (R Z5185 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2274,Z5698,Z2274,Z2274⟩,⟨Z2953,(R (R Z6697 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨Z907,(R (R Z4186 u14 14) u78 78),Z7623,Z907⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5284,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2420 109),Z5816,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3050,(R (R Z6829 u28 28) u68 68),Z3050,Z3050⟩⟩,⟨⟨(R Z1117 u24 24),Z4616,(R Z7797 u104 104),(R Z1117 u24 24)⟩,⟨(R u109 Z1906 109),Z5399,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2590 49),(R Z6064 u70 70),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3335,(R Z6955 u70 70),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,Z7183,(R u1 Z45 1)⟩,⟨Z1380,(R (R Z5126 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2198,Z5566,Z2198,Z2198⟩,⟨Z2786,Z6556,Z2786,Z2786⟩⟩,⟨⟨Z551,Z3885,Z7383,Z551⟩,⟨(R u29 Z1502 29),Z5205,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2302 45),Z5737,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2979,(R (R Z6731 u68 68) u71 71),Z2979,Z2979⟩⟩,⟨⟨Z953,Z4276,(R (R Z7705 u28 28) u104 104),Z953⟩,⟨Z1763,Z5310,Z1763,Z1763⟩,⟨(R u49 Z2500 49),Z5855,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3088,(R Z6850 u68 68),Z3088,Z3088⟩⟩,⟨⟨(R Z1169 u24 24),Z4727,(R (R Z7832 u64 64) u128 128),(R Z1169 u24 24)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5424,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2644,(R (R (R Z6166 u64 64) u71 71) u128 128),Z2644,Z2644⟩,⟨Z3460,(R (R Z7009 u70 70) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R Z7245 u28 28),(R u65 Z128 65)⟩,⟨Z1406,(R (R Z5144 u14 14) u78 78),Z1406,Z1406⟩,⟨Z2231,Z5596,Z2231,Z2231⟩,⟨Z2835,Z6592,Z2835,Z2835⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z4142 u14 14) u78 78),Z7533,(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1564 29),Z5236,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2322 109),Z5759,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2997,(R Z6755 u68 68),Z2997,Z2997⟩⟩,⟨⟨Z992,Z4418,(R (R (R Z7722 u28 28) u64 64) u128 128),Z992⟩,⟨Z1822,Z5339,Z1822,Z1822⟩,⟨(R u113 Z2519 113),(R Z5962 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6869 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R (R Z5072 u14 14) u78 78),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u39 Z2036 39),Z5463,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2668,Z6238,Z2668,Z2668⟩,⟨Z3512,(R (R Z7060 u71 71) u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z317,Z3816,(R (R Z7277 u64 64) u128 128),Z317⟩,⟨(R Z1464 u76 76),(R (R Z5162 u14 14) u78 78),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2250,Z5641,Z2250,Z2250⟩,⟨(R u88 Z2870 88),Z6638,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4166 u14 14) u78 78),(R Z7586 u28 28),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5262,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u109 Z2360 109),Z5787,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3031,(R Z6793 u68 68),Z3031,Z3031⟩⟩,⟨⟨Z1042,Z4553,(R (R Z7758 u64 64) u128 128),Z1042⟩,⟨Z1838,Z5373,Z1838,Z1838⟩,⟨(R u113 Z2553 113),(R Z6001 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3235 u64 64),(R Z6901 u70 70),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u93 Z1299 93),(R (R Z5090 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2144,Z5502,Z2144,Z2144⟩,⟨(R u113 Z2720 113),Z6386,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3594,(R (R (R Z7106 u64 64) u71 71) u128 128),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3617,(R Z7133 u71 71),(R u1 Z8 1)⟩,⟨Z1327,(R (R Z5096 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2151,Z5508,Z2151,Z2151⟩,⟨Z2745,Z6416,Z2745,Z2745⟩⟩,⟨⟨(R u1 Z408 1),Z3830,(R (R Z7291 u64 64) u128 128),(R u1 Z408 1)⟩,⟨(R u29 Z1471 29),(R (R Z5174 u14 14) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u12 Z2255 12),Z5658,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u49 Z2895 49),Z6658,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4171 u14 14) u78 78),Z7601,(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5272,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5799,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3037,(R Z6800 u68 68),Z3037,Z3037⟩⟩,⟨⟨(R u29 Z1057 29),Z4565,(R Z7774 u104 104),(R u29 Z1057 29)⟩,⟨Z1852,Z5379,Z1852,Z1852⟩,⟨(R u113 Z2558 113),(R Z6012 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3261 u128 128),(R Z6911 u70 70),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3660,(R Z7159 u71 71),(R u65 Z34 65)⟩,⟨Z1349,(R (R Z5113 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2178,Z5542,Z2178,Z2178⟩,⟨Z2775,(R Z6524 u28 28),Z2775,Z2775⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3874,(R (R Z7369 u64 64) u128 128),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1491 93),(R (R Z5190 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2285,Z5710,Z2285,Z2285⟩,⟨Z2964,(R (R Z6712 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨Z927,Z4214,(R Z7688 u28 28),Z927⟩,⟨Z1736,Z5298,Z1736,Z1736⟩,⟨(R Z2457 u16 16),Z5842,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3060,(R (R Z6834 u28 28) u68 68),Z3060,Z3060⟩⟩,⟨⟨(R u88 Z1125 88),Z4668,(R Z7803 u104 104),(R u88 Z1125 88)⟩,⟨Z1940,Z5405,Z1940,Z1940⟩,⟨(R u113 Z2605 113),(R Z6132 u71 71),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3353,(R (R (R Z6970 u64 64) u70 70) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3718,Z7210,Z88⟩,⟨(R Z1385 u28 28),(R (R Z5132 u14 14) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2211,Z5573,Z2211,Z2211⟩,⟨(R u39 Z2797 39),(R (R Z6567 u64 64) u128 128),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4126 u14 14) u78 78),Z7491,(R Z560 u76 76)⟩,⟨(R u93 Z1527 93),Z5217,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2308 45),Z5744,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2986,(R (R Z6739 u68 68) u71 71),Z2986,Z2986⟩⟩,⟨⟨Z962,Z4308,(R (R (R (R Z7711 u28 28) u64 64) u104 104) u128 128),Z962⟩,⟨Z1800,Z5320,Z1800,Z1800⟩,⟨(R u113 Z2508 113),Z5863,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3099 u128 128),(R (R Z6857 u68 68) u104 104),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u88 Z1175 88),(R (R Z5060 u14 14) u78 78),(R (R Z7842 u64 64) u128 128),(R u88 Z1175 88)⟩,⟨(R u39 Z1987 39),Z5438,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2649,(R Z6189 u28 28),Z2649,Z2649⟩,⟨Z3467,(R Z7023 u70 70),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3764,Z7252,(R u12 Z161 12)⟩,⟨Z1411,(R (R Z5150 u14 14) u78 78),Z1411,Z1411⟩,⟨Z2239,Z5605,Z2239,Z2239⟩,⟨Z2840,(R Z6604 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4147 u14 14) u78 78),(R (R Z7551 u64 64) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1569 29),Z5244,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2328 109),Z5771,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3004,(R (R (R Z6763 u64 64) u68 68) u128 128),Z3004,Z3004⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4448,(R (R (R Z7731 u28 28) u64 64) u128 128),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1827,Z5353,Z1827,Z1827⟩,⟨(R u49 Z2525 49),(R Z5980 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3183,(R (R (R Z6877 u64 64) u68 68) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),(R (R Z5078 u14 14) u78 78),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z2047,Z5476,Z2047,Z2047⟩,⟨Z2675,Z6270,Z2675,Z2675⟩,⟨Z3540,(R (R Z7084 u28 28) u71 71),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R Z7140 u71 71),(R u65 Z21 65)⟩,⟨(R Z1333 u28 28),(R (R Z5100 u14 14) u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2158,Z5523,Z2158,Z2158⟩,⟨Z2752,Z6432,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z446 65),Z3847,Z7327,(R u65 Z446 65)⟩,⟨(R u29 Z1475 29),(R (R Z5178 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u12 Z2260 12),Z5671,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u113 Z2928 113),Z6680,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z894,(R (R Z4176 u14 14) u78 78),(R Z7608 u104 104),Z894⟩,⟨Z1659,Z5276,Z1659,Z1659⟩,⟨(R u45 Z2394 45),Z5807,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3043,(R (R Z6807 u28 28) u68 68),Z3043,Z3043⟩⟩,⟨⟨(R u93 Z1082 93),Z4580,Z7782,(R u93 Z1082 93)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5384,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u49 Z2577 49),(R Z6020 u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3319,(R Z6926 u70 70),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3682,(R (R (R Z7169 u64 64) u71 71) u128 128),(R u1 Z38 1)⟩,⟨Z1354,(R (R Z5118 u14 14) u78 78),Z1354,Z1354⟩,⟨Z2184,Z5550,Z2184,Z2184⟩,⟨Z2779,(R (R (R Z6532 u28 28) u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z512,Z3878,(R Z7373 u104 104),Z512⟩,⟨(R u93 Z1495 93),Z5196,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2293 u76 76),Z5720,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2969,(R (R Z6718 u68 68) u70 70),Z2969,Z2969⟩⟩,⟨⟨Z932,Z4239,(R (R (R Z7696 u28 28) u64 64) u128 128),Z932⟩,⟨Z1755,Z5302,Z1755,Z1755⟩,⟨(R (R Z2461 u16 16) u64 64),Z5846,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z6840 u68 68) u104 104),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u88 Z1136 88),Z4691,(R (R (R Z7811 u64 64) u104 104) u128 128),(R u88 Z1136 88)⟩,⟨Z1956,Z5411,Z1956,Z1956⟩,⟨(R u113 Z2615 113),(R (R Z6140 u71 71) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3373,(R (R Z6987 u28 28) u70 70),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R Z7238 u28 28),(R u1 Z92 1)⟩,⟨Z1392,(R (R Z5136 u14 14) u78 78),Z1392,Z1392⟩,⟨Z2217,Z5577,Z2217,Z2217⟩,⟨Z2817,Z6574,Z2817,Z2817⟩⟩,⟨⟨Z564,(R (R Z4132 u14 14) u78 78),Z7497,Z564⟩,⟨(R u93 Z1535 93),Z5224,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2315 109),Z5748,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2990,(R (R Z6744 u68 68) u71 71),Z2990,Z2990⟩⟩,⟨⟨Z982,Z4349,(R Z7715 u28 28),Z982⟩,⟨(R Z1814 u103 103),Z5324,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2512 113),Z5867,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3103 u128 128),(R (R Z6861 u68 68) u104 104),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z1200 u71 71),(R (R Z5064 u14 14) u78 78),(R (R Z7852 u64 64) u128 128),(R Z1200 u71 71)⟩,⟨(R u39 Z1999 39),Z5453,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2653,Z6206,Z2653,Z2653⟩,⟨Z3493,(R Z7039 u71 71),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z257,Z3774,(R (R Z7264 u64 64) u128 128),Z257⟩,⟨Z1443,(R (R Z5154 u14 14) u78 78),Z1443,Z1443⟩,⟨Z2243,Z5611,Z2243,Z2243⟩,⟨Z2852,(R Z6616 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4152 u14 14) u78 78),(R (R Z7560 u64 64) u128 128),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),Z5249,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2332 45),Z5777,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3018,(R Z6770 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u88 Z1022 88),Z4510,(R (R Z7740 u64 64) u128 128),(R u88 Z1022 88)⟩,⟨Z1831,Z5363,Z1831,Z1831⟩,⟨(R u49 Z2530 49),(R Z5990 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3207 u128 128),(R (R Z6888 u70 70) u71 71),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u29 Z1260 29),(R (R Z5083 u14 14) u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2110 109),Z5490,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2679,(R (R Z6290 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3566,(R Z7091 u71 71),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R (R Z7145 u71 71) u104 104),(R u65 Z25 65)⟩,⟨Z1341,(R (R Z5104 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2164,Z5532,Z2164,Z2164⟩,⟨Z2762,(R Z6496 u28 28),Z2762,Z2762⟩⟩,⟨⟨(R u12 Z462 12),Z3856,(R Z7348 u28 28),(R u12 Z462 12)⟩,⟨(R u29 Z1483 29),(R (R Z5182 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2270,Z5693,Z2270,Z2270⟩,⟨Z2946,Z6692,Z2946,Z2946⟩⟩,⟨⟨Z904,(R (R Z4182 u14 14) u78 78),Z7618,Z904⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5281,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2398 45),Z5811,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3047,(R Z6813 u68 68),Z3047,Z3047⟩⟩,⟨⟨Z1095,Z4595,(R (R Z7790 u64 64) u128 128),Z1095⟩,⟨Z1871,Z5389,Z1871,Z1871⟩,⟨(R u49 Z2587 49),(R (R (R Z6028 u64 64) u68 68) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3328,(R (R Z6951 u70 70) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R Z7180 u104 104),(R u1 Z42 1)⟩,⟨Z1358,(R (R Z5123 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2188,Z5556,Z2188,Z2188⟩,⟨Z2783,Z6548,Z2783,Z2783⟩⟩,⟨⟨(R u12 Z522 12),Z3882,Z7378,(R u12 Z522 12)⟩,⟨(R u93 Z1499 93),Z5202,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2299 45),Z5733,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2975,(R (R Z6724 u68 68) u70 70),Z2975,Z2975⟩⟩,⟨⟨Z941,Z4256,(R Z7700 u28 28),Z941⟩,⟨Z1760,Z5306,Z1760,Z1760⟩,⟨(R u49 Z2490 49),Z5852,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3082,(R (R (R Z6847 u64 64) u68 68) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z1160,Z4718,(R (R Z7826 u64 64) u128 128),Z1160⟩,⟨(R (R Z1973 u70 70) u104 104),Z5415,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2628,(R Z6156 u71 71),Z2628,Z2628⟩,⟨Z3384,(R (R Z7001 u70 70) u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3741,(R Z7242 u28 28),(R u1 Z102 1)⟩,⟨Z1400,(R (R Z5141 u14 14) u78 78),Z1400,Z1400⟩,⟨Z2223,Z5581,Z2223,Z2223⟩,⟨Z2828,Z6584,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4138 u14 14) u78 78),(R (R (R Z7521 u28 28) u64 64) u128 128),(R u12 Z580 12)⟩,⟨(R u29 Z1555 29),Z5231,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2319 109),Z5756,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2994,(R Z6751 u68 68),Z2994,Z2994⟩⟩,⟨⟨Z986,Z4395,(R Z7719 u28 28),Z986⟩,⟨Z1819,Z5335,Z1819,Z1819⟩,⟨(R u113 Z2516 113),(R (R Z5956 u68 68) u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6865 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R (R Z5069 u14 14) u78 78),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u39 Z2032 39),Z5459,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2662,(R (R Z6230 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3500,(R Z7047 u71 71),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u14 14),Z3800,(R Z7268 u104 104),(R (R Z271 u8 8) u14 14)⟩,⟨(R Z1460 u76 76),(R (R Z5159 u14 14) u78 78),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2247,Z5624,Z2247,Z2247⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z6626 u64 64) u104 104) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4162 u14 14) u78 78),(R Z7581 u28 28),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1595 93),Z5254,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2356 109),Z5781,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3028,(R Z6774 u68 68),Z3028,Z3028⟩⟩,⟨⟨Z1030,Z4532,(R (R (R Z7747 u64 64) u104 104) u128 128),Z1030⟩,⟨Z1835,Z5369,Z1835,Z1835⟩,⟨(R u113 Z2550 113),(R Z5996 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3232 u64 64),(R (R Z6895 u70 70) u71 71),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u93 Z1286 93),(R (R Z5087 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z5499,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2713 113),Z6366,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3578,(R Z7100 u71 71),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,(R Z7152 u71 71),(R u65 Z29 65)⟩,⟨Z1345,(R (R Z5109 u14 14) u78 78),Z1345,Z1345⟩,⟨Z2174,Z5537,Z2174,Z2174⟩,⟨Z2770,(R Z6510 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R u12 Z475 12),Z3864,(R Z7362 u104 104),(R u12 Z475 12)⟩,⟨(R u93 Z1487 93),(R (R Z5186 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2276,Z5700,Z2276,Z2276⟩,⟨Z2958,(R (R Z6698 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z908,(R (R Z4187 u14 14) u78 78),(R (R Z7626 u64 64) u128 128),Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5293,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2421 109),Z5838,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3051,(R (R Z6830 u28 28) u68 68),Z3051,Z3051⟩⟩,⟨⟨(R Z1118 u24 24),Z4620,(R Z7798 u104 104),(R Z1118 u24 24)⟩,⟨(R Z1920 u103 103),Z5400,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2591 49),(R Z6084 u70 70),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3339,(R Z6961 u70 70),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,Z7184,(R u65 Z69 65)⟩,⟨(R Z1381 u28 28),(R (R Z5127 u14 14) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2199,Z5567,Z2199,Z2199⟩,⟨Z2787,Z6560,Z2787,Z2787⟩⟩,⟨⟨Z555,Z3886,(R (R Z7387 u64 64) u128 128),Z555⟩,⟨(R u29 Z1504 29),Z5207,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2304 45),Z5738,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2982,(R (R Z6734 u68 68) u71 71),Z2982,Z2982⟩⟩,⟨⟨Z954,Z4278,(R (R Z7706 u28 28) u104 104),Z954⟩,⟨Z1765,Z5311,Z1765,Z1765⟩,⟨(R u49 Z2502 49),Z5856,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3092,(R Z6851 u68 68),Z3092,Z3092⟩⟩,⟨⟨(R Z1170 u24 24),Z4730,Z7833,(R Z1170 u24 24)⟩,⟨(R u39 Z1978 39),Z5426,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2645,(R (R (R Z6168 u64 64) u71 71) u128 128),Z2645,Z2645⟩,⟨Z3462,(R (R Z7010 u70 70) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,(R (R (R Z7247 u28 28) u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1407,(R (R Z5145 u14 14) u78 78),Z1407,Z1407⟩,⟨Z2235,Z5601,Z2235,Z2235⟩,⟨(R Z2836 u103 103),(R (R Z6598 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z4143 u14 14) u78 78),Z7535,(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1565 29),Z5240,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2323 109),Z5760,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2998,(R (R Z6756 u68 68) u104 104),Z2998,Z2998⟩⟩,⟨⟨Z993,Z4419,(R Z7723 u28 28),Z993⟩,⟨Z1823,Z5341,Z1823,Z1823⟩,⟨(R u113 Z2521 113),(R Z5966 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3158,(R Z6870 u68 68),Z3158,Z3158⟩⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),(R (R Z5073 u14 14) u78 78),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u39 Z2038 39),Z5464,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2669,(R Z6250 u28 28),Z2669,Z2669⟩,⟨Z3527,(R Z7061 u71 71),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u39 Z319 39),Z3823,Z7278,(R u39 Z319 39)⟩,⟨(R Z1465 u76 76),(R (R Z5163 u14 14) u78 78),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u12 Z2251 12),Z5643,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u88 Z2873 88),(R (R Z6650 u64 64) u128 128),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4167 u14 14) u78 78),(R (R (R Z7587 u28 28) u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5263,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2361 109),Z5788,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3032,(R (R Z6795 u28 28) u68 68),Z3032,Z3032⟩⟩,⟨⟨(R u29 Z1044 29),Z4555,(R (R Z7762 u64 64) u128 128),(R u29 Z1044 29)⟩,⟨Z1839,Z5375,Z1839,Z1839⟩,⟨(R u113 Z2554 113),(R Z6002 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3237,(R Z6903 u70 70),Z3237,Z3237⟩⟩,⟨⟨Z1304,(R (R Z5091 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2145,Z5503,Z2145,Z2145⟩,⟨Z2731,(R (R Z6398 u64 64) u128 128),Z2731,Z2731⟩,⟨Z3613,(R (R Z7122 u28 28) u71 71),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R (R Z7137 u71 71) u104 104),(R u1 Z18 1)⟩,⟨(R Z1328 u28 28),(R (R Z5097 u14 14) u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2154,Z5512,Z2154,Z2154⟩,⟨Z2748,(R Z6420 u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z421 1),Z3832,Z7307,(R u1 Z421 1)⟩,⟨(R u29 Z1472 29),(R (R Z5175 u14 14) u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u12 Z2257 12),Z5659,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u49 Z2901 49),Z6660,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4172 u14 14) u78 78),(R Z7605 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5273,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u45 Z2385 45),Z5802,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3038,(R Z6801 u68 68),Z3038,Z3038⟩⟩,⟨⟨(R u93 Z1070 93),Z4566,(R (R (R Z7775 u64 64) u104 104) u128 128),(R u93 Z1070 93)⟩,⟨Z1858,Z5380,Z1858,Z1858⟩,⟨Z2574,(R Z6014 u68 68),Z2574,Z2574⟩,⟨Z3263,(R (R (R Z6916 u64 64) u70 70) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z35,Z3672,(R (R (R Z7162 u64 64) u71 71) u128 128),Z35⟩,⟨Z1350,(R (R Z5114 u14 14) u78 78),Z1350,Z1350⟩,⟨Z2179,Z5545,Z2179,Z2179⟩,⟨Z2776,(R (R (R Z6529 u28 28) u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3875,(R Z7370 u104 104),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1492 93),(R (R Z5191 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2290 u76 76),Z5711,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2965,(R (R (R Z6713 u68 68) u70 70) u71 71),Z2965,Z2965⟩⟩,⟨⟨Z929,Z4220,(R (R Z7689 u28 28) u104 104),Z929⟩,⟨Z1749,Z5299,Z1749,Z1749⟩,⟨(R (R Z2458 u16 16) u64 64),Z5843,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3066,(R (R Z6835 u28 28) u68 68),Z3066,Z3066⟩⟩,⟨⟨Z1128,Z4672,(R Z7804 u104 104),Z1128⟩,⟨Z1943,Z5408,Z1943,Z1943⟩,⟨(R u113 Z2612 113),(R Z6134 u71 71),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3357,(R (R Z6982 u28 28) u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R (R Z7214 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1388,(R (R Z5133 u14 14) u78 78),Z1388,Z1388⟩,⟨Z2212,Z5574,Z2212,Z2212⟩,⟨(R u39 Z2803 39),(R (R Z6568 u64 64) u128 128),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4128 u14 14) u78 78),Z7492,(R Z561 u76 76)⟩,⟨(R u93 Z1530 93),Z5219,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2312 45),Z5745,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2987,(R (R (R Z6740 u68 68) u71 71) u104 104),Z2987,Z2987⟩⟩,⟨⟨Z967,Z4310,(R Z7712 u28 28),Z967⟩,⟨Z1801,Z5321,Z1801,Z1801⟩,⟨(R u113 Z2509 113),Z5864,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3100 u128 128),(R (R Z6858 u68 68) u104 104),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u88 Z1178 88),(R (R Z5061 u14 14) u78 78),(R (R Z7845 u64 64) u128 128),(R u88 Z1178 88)⟩,⟨(R u39 Z1990 39),Z5441,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2650,(R Z6190 u28 28),Z2650,Z2650⟩,⟨Z3488,(R (R (R Z7030 u64 64) u70 70) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3765,(R (R Z7256 u64 64) u128 128),(R Z164 u8 8)⟩,⟨Z1412,(R (R Z5151 u14 14) u78 78),Z1412,Z1412⟩,⟨Z2240,Z5606,Z2240,Z2240⟩,⟨Z2841,(R Z6608 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z724,(R (R Z4148 u14 14) u78 78),Z7552,Z724⟩,⟨(R u93 Z1580 93),Z5245,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2329,Z5773,Z2329,Z2329⟩,⟨Z3005,(R Z6765 u68 68),Z3005,Z3005⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4460,(R (R (R Z7732 u28 28) u64 64) u128 128),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1828,Z5357,Z1828,Z1828⟩,⟨(R u49 Z2526 49),(R (R Z5986 u28 28) u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3202,(R (R (R Z6880 u64 64) u68 68) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u88 Z1249 88),(R (R Z5079 u14 14) u78 78),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R Z2056 u8 8),Z5480,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2676,Z6276,Z2676,Z2676⟩,⟨Z3542,(R Z7086 u71 71),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R Z7141 u71 71),(R u65 Z22 65)⟩,⟨Z1335,(R (R Z5101 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2159,Z5526,Z2159,Z2159⟩,⟨Z2754,Z6434,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z447 65),Z3848,(R Z7344 u28 28),(R u65 Z447 65)⟩,⟨(R u29 Z1476 29),(R (R Z5179 u14 14) u78 78),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u12 Z2261 12),Z5674,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u113 Z2933 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z895,(R (R Z4178 u14 14) u78 78),(R (R (R Z7611 u64 64) u104 104) u128 128),Z895⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5278,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2395 45),Z5808,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3044,(R (R Z6810 u68 68) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u93 Z1083 93),Z4584,Z7783,(R u93 Z1083 93)⟩,⟨(R Z1868 u68 68),Z5385,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u49 Z2578 49),(R Z6022 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3320,(R Z6946 u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,Z7175,(R u1 Z39 1)⟩,⟨Z1355,(R (R Z5120 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2185,Z5552,Z2185,Z2185⟩,⟨Z2780,Z6536,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z517 12),Z3879,(R Z7375 u104 104),(R u12 Z517 12)⟩,⟨(R u93 Z1496 93),Z5197,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2294 u76 76),Z5721,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2970,(R (R (R Z6720 u28 28) u68 68) u70 70),Z2970,Z2970⟩⟩,⟨⟨Z933,Z4247,(R (R Z7697 u28 28) u104 104),Z933⟩,⟨Z1756,Z5303,Z1756,Z1756⟩,⟨(R u80 Z2468 80),Z5847,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6841 u68 68),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z1139,Z4706,(R (R (R Z7814 u64 64) u104 104) u128 128),Z1139⟩,⟨Z1967,Z5412,Z1967,Z1967⟩,⟨(R u113 Z2616 113),(R Z6146 u71 71),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3375,(R (R (R (R Z6991 u28 28) u64 64) u70 70) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3735,(R Z7239 u28 28),(R u1 Z99 1)⟩,⟨Z1394,(R (R Z5137 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2219,Z5578,Z2219,Z2219⟩,⟨Z2818,Z6576,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4134 u14 14) u78 78),(R (R Z7500 u64 64) u128 128),(R u12 Z567 12)⟩,⟨(R Z1552 u78 78),Z5226,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2316 109),Z5749,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2991,(R (R (R (R Z6747 u64 64) u68 68) u71 71) u128 128),Z2991,Z2991⟩⟩,⟨⟨Z983,Z4356,(R Z7716 u28 28),Z983⟩,⟨Z1815,Z5329,Z1815,Z1815⟩,⟨(R u113 Z2513 113),Z5868,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3104 u128 128),(R (R (R (R Z6862 u64 64) u68 68) u104 104) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u88 Z1229 88),(R (R Z5066 u14 14) u78 78),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u39 Z2001 39),Z5455,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2654,Z6210,Z2654,Z2654⟩,⟨Z3495,(R Z7040 u71 71),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),Z3793,(R Z7265 u104 104),(R (R Z268 u8 8) u14 14)⟩,⟨Z1448,(R (R Z5155 u14 14) u78 78),Z1448,Z1448⟩,⟨Z2244,Z5616,Z2244,Z2244⟩,⟨(R Z2861 u64 64),(R Z6620 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z750,(R (R Z4154 u14 14) u78 78),(R (R Z7563 u64 64) u128 128),Z750⟩,⟨(R u93 Z1592 93),Z5251,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2334 45),Z5778,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3019,(R (R Z6771 u68 68) u104 104),Z3019,Z3019⟩⟩,⟨⟨Z1024,Z4514,(R Z7741 u104 104),Z1024⟩,⟨Z1832,Z5364,Z1832,Z1832⟩,⟨(R u49 Z2531 49),(R Z5992 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3208 u128 128),(R (R Z6892 u70 70) u71 71),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u29 Z1266 29),(R (R Z5084 u14 14) u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2115 109),Z5491,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2680,(R (R Z6292 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3570,(R (R (R Z7094 u64 64) u71 71) u128 128),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R (R Z7146 u71 71) u104 104),(R u65 Z26 65)⟩,⟨Z1342,(R (R Z5105 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2165,Z5533,Z2165,Z2165⟩,⟨Z2763,(R Z6500 u28 28),Z2763,Z2763⟩⟩,⟨⟨(R u12 Z463 12),Z3860,(R (R (R Z7352 u28 28) u64 64) u128 128),(R u12 Z463 12)⟩,⟨(R u93 Z1484 93),(R (R Z5183 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2271,Z5695,Z2271,Z2271⟩,⟨Z2947,Z6694,Z2947,Z2947⟩⟩,⟨⟨Z905,(R (R Z4183 u14 14) u78 78),Z7619,Z905⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5282,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2409 109),Z5812,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3048,(R Z6814 u68 68),Z3048,Z3048⟩⟩,⟨⟨Z1114,Z4608,(R (R Z7793 u64 64) u128 128),Z1114⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5397,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2588 49),(R Z6046 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3331,(R Z6953 u70 70),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3694,Z7181,(R u1 Z43 1)⟩,⟨Z1359,(R (R Z5124 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2189,Z5557,Z2189,Z2189⟩,⟨Z2784,Z6552,Z2784,Z2784⟩⟩,⟨⟨Z531,Z3883,Z7379,Z531⟩,⟨Z1500,Z5203,Z1500,Z1500⟩,⟨(R u45 Z2300 45),Z5734,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2976,(R (R Z6725 u68 68) u70 70),Z2976,Z2976⟩⟩,⟨⟨Z942,Z4258,(R Z7701 u28 28),Z942⟩,⟨Z1761,Z5307,Z1761,Z1761⟩,⟨(R u49 Z2492 49),Z5853,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3086,(R (R Z6848 u68 68) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z1161,Z4719,(R (R Z7829 u64 64) u128 128),Z1161⟩,⟨(R (R Z1974 u70 70) u104 104),Z5416,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2640,(R Z6160 u71 71),Z2640,Z2640⟩,⟨Z3432,(R Z7003 u70 70),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R Z7243 u28 28),(R u1 Z103 1)⟩,⟨Z1402,(R (R Z5142 u14 14) u78 78),Z1402,Z1402⟩,⟨Z2224,Z5583,Z2224,Z2224⟩,⟨Z2831,Z6586,Z2831,Z2831⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4139 u14 14) u78 78),Z7522,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1556 29),Z5233,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2320 109),Z5757,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2995,(R (R Z6753 u28 28) u68 68),Z2995,Z2995⟩⟩,⟨⟨Z988,Z4401,(R Z7720 u28 28),Z988⟩,⟨Z1820,Z5336,Z1820,Z1820⟩,⟨(R u113 Z2517 113),(R (R Z5958 u68 68) u71 71),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6866 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u88 Z1236 88),(R (R Z5070 u14 14) u78 78),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u39 Z2033 39),Z5460,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2663,(R (R Z6231 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3505,(R Z7049 u71 71),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u14 14),Z3811,(R (R (R Z7271 u64 64) u104 104) u128 128),(R (R Z273 u8 8) u14 14)⟩,⟨Z1461,(R (R Z5160 u14 14) u78 78),Z1461,Z1461⟩,⟨Z2248,Z5637,Z2248,Z2248⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z6628 u64 64) u104 104) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4163 u14 14) u78 78),(R Z7582 u28 28),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1604,Z5256,Z1604,Z1604⟩,⟨(R u109 Z2357 109),Z5784,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3029,(R Z6775 u68 68),Z3029,Z3029⟩⟩,⟨⟨(R u88 Z1033 88),Z4533,Z7748,(R u88 Z1033 88)⟩,⟨Z1836,Z5370,Z1836,Z1836⟩,⟨(R u113 Z2551 113),(R (R Z5998 u68 68) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3233 u64 64),(R (R Z6897 u70 70) u71 71),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u93 Z1287 93),(R (R Z5088 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,Z5500,Z2133,Z2133⟩,⟨(R u113 Z2714 113),Z6374,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3589,(R Z7101 u71 71),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3651,(R Z7154 u71 71),(R u65 Z30 65)⟩,⟨Z1346,(R (R Z5110 u14 14) u78 78),Z1346,Z1346⟩,⟨Z2175,Z5538,Z2175,Z2175⟩,⟨Z2771,(R Z6513 u28 28),Z2771,Z2771⟩⟩,⟨⟨Z495,Z3866,Z7363,Z495⟩,⟨(R u93 Z1488 93),(R (R Z5187 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2279,Z5701,Z2279,Z2279⟩,⟨Z2959,(R (R Z6699 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z920,(R (R Z4188 u14 14) u78 78),(R (R Z7629 u64 64) u128 128),Z920⟩,⟨Z1712,Z5294,Z1712,Z1712⟩,⟨(R u109 Z2424 109),Z5839,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3052,(R (R (R Z6831 u28 28) u68 68) u104 104),Z3052,Z3052⟩⟩,⟨⟨(R Z1119 u24 24),Z4651,(R Z7800 u104 104),(R Z1119 u24 24)⟩,⟨Z1924,Z5401,Z1924,Z1924⟩,⟨(R u113 Z2602 113),(R (R (R Z6100 u64 64) u70 70) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3341,(R Z6962 u70 70),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R (R Z7187 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R Z1382 u28 28),(R (R Z5128 u14 14) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2203,Z5568,Z2203,Z2203⟩,⟨Z2792,Z6564,Z2792,Z2792⟩⟩,⟨⟨Z556,(R (R Z4122 u14 14) u78 78),Z7389,Z556⟩,⟨(R u29 Z1505 29),Z5211,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2305 45),Z5739,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2983,(R (R Z6735 u68 68) u71 71),Z2983,Z2983⟩⟩,⟨⟨Z957,Z4280,(R (R Z7707 u28 28) u104 104),Z957⟩,⟨(R u39 Z1770 39),Z5316,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2505 49),Z5857,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3093,(R Z6852 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R Z1171 u24 24),(R (R Z5057 u14 14) u78 78),(R (R Z7836 u64 64) u128 128),(R Z1171 u24 24)⟩,⟨(R u39 Z1983 39),Z5428,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2646,Z6170,Z2646,Z2646⟩,⟨Z3463,(R (R Z7012 u70 70) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,Z7248,(R u65 Z130 65)⟩,⟨Z1408,(R (R Z5146 u14 14) u78 78),Z1408,Z1408⟩,⟨Z2236,Z5602,Z2236,Z2236⟩,⟨(R Z2837 u103 103),(R (R Z6599 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4144 u14 14) u78 78),(R (R Z7538 u64 64) u128 128),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1566 29),Z5241,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2324 109),Z5768,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2999,(R Z6758 u68 68),Z2999,Z2999⟩⟩,⟨⟨Z999,Z4430,(R (R (R Z7726 u28 28) u64 64) u128 128),Z999⟩,⟨Z1824,Z5343,Z1824,Z1824⟩,⟨Z2522,(R Z5974 u68 68),Z2522,Z2522⟩,⟨(R Z3180 u64 64),(R Z6871 u68 68),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R (R Z5074 u14 14) u78 78),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2041,Z5466,Z2041,Z2041⟩,⟨Z2671,Z6254,Z2671,Z2671⟩,⟨Z3528,(R Z7064 u71 71),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u39 Z320 39),Z3826,Z7279,(R u39 Z320 39)⟩,⟨(R u29 Z1468 29),(R (R Z5164 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2252 12),Z5645,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u88 Z2879 88),(R (R Z6651 u64 64) u128 128),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4168 u14 14) u78 78),Z7591,(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5265,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2363 109),Z5796,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3033,(R Z6796 u68 68),Z3033,Z3033⟩⟩,⟨⟨(R u29 Z1050 29),Z4556,(R Z7769 u104 104),(R u29 Z1050 29)⟩,⟨Z1840,Z5376,Z1840,Z1840⟩,⟨(R u113 Z2555 113),(R Z6004 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3258 u128 128),(R Z6907 u70 70),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1307,(R (R Z5092 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2146,Z5505,Z2146,Z2146⟩,⟨Z2734,(R (R Z6400 u64 64) u128 128),Z2734,Z2734⟩,⟨Z3614,(R (R (R (R Z7127 u28 28) u64 64) u71 71) u128 128),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R Z7138 u71 71),(R u65 Z19 65)⟩,⟨(R Z1329 u28 28),(R (R Z5098 u14 14) u78 78),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2156,Z5516,Z2156,Z2156⟩,⟨Z2749,Z6422,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z434 65),Z3842,Z7315,(R u65 Z434 65)⟩,⟨(R u29 Z1473 29),(R (R Z5176 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2258 12),Z5666,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u113 Z2921 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4174 u14 14) u78 78),(R Z7606 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5274,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u45 Z2386 45),Z5803,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3041,(R Z6802 u68 68),Z3041,Z3041⟩⟩,⟨⟨(R u93 Z1076 93),Z4567,Z7776,(R u93 Z1076 93)⟩,⟨(R Z1865 u104 104),Z5381,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2575,(R Z6016 u68 68),Z2575,Z2575⟩,⟨Z3317,(R (R Z6924 u70 70) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,(R (R (R Z7166 u64 64) u71 71) u128 128),(R u1 Z36 1)⟩,⟨Z1351,(R (R Z5116 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2182,Z5546,Z2182,Z2182⟩,⟨Z2777,(R (R (R Z6530 u28 28) u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R Z509 u76 76),Z3876,(R Z7371 u104 104),(R Z509 u76 76)⟩,⟨(R u93 Z1493 93),(R (R Z5192 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2291 u76 76),Z5712,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2967,(R (R Z6714 u68 68) u70 70),Z2967,Z2967⟩⟩,⟨⟨Z930,Z4227,(R Z7691 u28 28),Z930⟩,⟨Z1750,Z5300,Z1750,Z1750⟩,⟨(R (R Z2459 u16 16) u64 64),Z5844,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R (R (R Z6838 u28 28) u64 64) u68 68) u128 128),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u88 Z1132 88),Z4684,(R Z7805 u104 104),(R u88 Z1132 88)⟩,⟨Z1945,Z5409,Z1945,Z1945⟩,⟨(R u113 Z2613 113),(R Z6136 u71 71),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3359,(R (R (R Z6984 u28 28) u70 70) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3722,Z7220,(R u1 Z90 1)⟩,⟨Z1389,(R (R Z5134 u14 14) u78 78),Z1389,Z1389⟩,⟨Z2213,Z5575,Z2213,Z2213⟩,⟨(R u39 Z2807 39),(R Z6570 u104 104),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4130 u14 14) u78 78),Z7494,(R Z562 u76 76)⟩,⟨(R u93 Z1531 93),Z5220,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2313 109),Z5746,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2988,(R (R Z6741 u68 68) u71 71),Z2988,Z2988⟩⟩,⟨⟨Z979,Z4332,(R Z7713 u28 28),Z979⟩,⟨(R Z1812 u103 103),Z5322,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2510 113),Z5865,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3101 u128 128),(R (R Z6859 u68 68) u104 104),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u88 Z1179 88),(R (R Z5062 u14 14) u78 78),(R (R Z7847 u64 64) u128 128),(R u88 Z1179 88)⟩,⟨(R u39 Z1996 39),Z5443,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2651,(R Z6191 u28 28),Z2651,Z2651⟩,⟨Z3489,(R (R (R Z7033 u64 64) u70 70) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3767,(R Z7257 u104 104),(R u1 Z195 1)⟩,⟨Z1440,(R (R Z5152 u14 14) u78 78),Z1440,Z1440⟩,⟨Z2241,Z5607,Z2241,Z2241⟩,⟨Z2843,(R Z6612 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4150 u14 14) u78 78),Z7553,(R Z745 u16 16)⟩,⟨(R u93 Z1583 93),Z5246,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2330 45),Z5775,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3006,(R Z6766 u68 68),Z3006,Z3006⟩⟩,⟨⟨(R u88 Z1016 88),Z4468,(R Z7733 u104 104),(R u88 Z1016 88)⟩,⟨Z1829,Z5358,Z1829,Z1829⟩,⟨(R u49 Z2528 49),(R (R Z5988 u28 28) u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3205 u128 128),(R (R Z6884 u70 70) u71 71),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1254,(R (R Z5081 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2083,Z5488,Z2083,Z2083⟩,⟨Z2677,Z6282,Z2677,Z2677⟩,⟨Z3543,(R Z7088 u71 71),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R Z7143 u71 71),(R u65 Z23 65)⟩,⟨Z1336,(R (R Z5102 u14 14) u78 78),Z1336,Z1336⟩,⟨Z2160,Z5527,Z2160,Z2160⟩,⟨Z2757,(R (R Z6446 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨Z455,Z3850,(R (R Z7345 u28 28) u104 104),Z455⟩,⟨(R u29 Z1477 29),(R (R Z5180 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2262 12),Z5675,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u113 Z2934 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z897,(R (R Z4179 u14 14) u78 78),Z7612,Z897⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5279,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5809,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3045,(R Z6811 u68 68),Z3045,Z3045⟩⟩,⟨⟨(R u93 Z1088 93),Z4586,Z7784,(R u93 Z1088 93)⟩,⟨(R (R Z1869 u68 68) u104 104),Z5386,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u49 Z2579 49),(R Z6024 u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3325,(R Z6949 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,(R Z7177 u28 28),(R u1 Z40 1)⟩,⟨Z1356,(R (R Z5121 u14 14) u78 78),Z1356,Z1356⟩,⟨Z2186,Z5554,Z2186,Z2186⟩,⟨Z2781,(R Z6540 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u12 Z518 12),Z3880,(R (R (R Z7376 u64 64) u104 104) u128 128),(R u12 Z518 12)⟩,⟨(R u93 Z1497 93),Z5198,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2297 45),Z5723,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2972,(R (R Z6722 u68 68) u70 70),Z2972,Z2972⟩⟩,⟨⟨Z934,Z4250,(R Z7698 u28 28),Z934⟩,⟨Z1757,Z5304,Z1757,Z1757⟩,⟨(R u80 Z2474 80),Z5848,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3080,(R Z6842 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R Z1146 u70 70),Z4715,Z7820,(R Z1146 u70 70)⟩,⟨(R Z1971 u104 104),Z5413,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2617 113),(R Z6148 u71 71),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3378,(R Z6995 u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3737,(R (R Z7240 u28 28) u104 104),(R u1 Z100 1)⟩,⟨Z1395,(R (R Z5138 u14 14) u78 78),Z1395,Z1395⟩,⟨Z2220,Z5579,Z2220,Z2220⟩,⟨Z2820,Z6578,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4135 u14 14) u78 78),(R Z7516 u28 28),(R u12 Z569 12)⟩,⟨Z1553,Z5229,Z1553,Z1553⟩,⟨(R u109 Z2317 109),Z5754,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2992,(R Z6748 u68 68),Z2992,Z2992⟩⟩,⟨⟨Z984,Z4364,(R (R (R Z7717 u28 28) u64 64) u128 128),Z984⟩,⟨(R Z1817 u103 103),Z5330,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2514 113),Z5869,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6863 u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R (R Z5067 u14 14) u78 78),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u39 Z2002 39),Z5457,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2659,Z6218,Z2659,Z2659⟩,⟨Z3496,(R (R Z7045 u71 71) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z3794,(R Z7266 u104 104),(R (R Z269 u8 8) u14 14)⟩,⟨Z1452,(R (R Z5156 u14 14) u78 78),Z1452,Z1452⟩,⟨Z2245,Z5618,Z2245,Z2245⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6624 u104 104),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z776 u71 71),(R (R Z4155 u14 14) u78 78),(R Z7579 u28 28),(R Z776 u71 71)⟩,⟨(R u93 Z1593 93),Z5252,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2335 45),Z5779,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3023,(R Z6772 u68 68),Z3023,Z3023⟩⟩,⟨⟨(R u88 Z1026 88),Z4516,(R Z7742 u104 104),(R u88 Z1026 88)⟩,⟨Z1833,Z5366,Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R Z5993 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3209,(R (R (R Z6893 u70 70) u71 71) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u29 Z1267 29),(R (R Z5085 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2116 109),Z5494,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2682 49),Z6350,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3572,(R Z7098 u71 71),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R (R Z7150 u71 71) u104 104),(R u65 Z27 65)⟩,⟨Z1343,(R (R Z5106 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2166,Z5535,Z2166,Z2166⟩,⟨Z2768,(R Z6506 u28 28),Z2768,Z2768⟩⟩,⟨⟨(R u12 Z473 12),Z3861,Z7356,(R u12 Z473 12)⟩,⟨(R u93 Z1485 93),(R (R Z5184 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2273,Z5697,Z2273,Z2273⟩,⟨Z2952,Z6696,Z2952,Z2952⟩⟩,⟨⟨Z906,(R (R Z4184 u14 14) u78 78),(R (R Z7622 u64 64) u128 128),Z906⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5283,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2411 109),Z5813,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3049,(R (R (R Z6817 u64 64) u68 68) u128 128),Z3049,Z3049⟩⟩,⟨⟨(R Z1116 u24 24),Z4612,(R (R Z7795 u64 64) u128 128),(R Z1116 u24 24)⟩,⟨(R u109 Z1905 109),Z5398,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2589 49),(R (R Z6058 u28 28) u70 70),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3333,(R Z6954 u70 70),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,Z7182,(R u1 Z44 1)⟩,⟨Z1360,(R (R Z5125 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2197,Z5558,Z2197,Z2197⟩,⟨Z2785,Z6554,Z2785,Z2785⟩⟩,⟨⟨Z550,Z3884,(R (R Z7382 u64 64) u128 128),Z550⟩,⟨(R u29 Z1501 29),Z5204,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2301 45),Z5735,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2978,(R (R (R (R Z6730 u64 64) u68 68) u70 70) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z943,Z4274,(R (R (R Z7704 u28 28) u64 64) u128 128),Z943⟩,⟨Z1762,Z5309,Z1762,Z1762⟩,⟨(R u49 Z2499 49),Z5854,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3087,(R Z6849 u68 68),Z3087,Z3087⟩⟩,⟨⟨Z1167,Z4726,(R (R Z7831 u64 64) u128 128),Z1167⟩,⟨(R Z1975 u70 70),Z5420,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2642,(R Z6164 u71 71),Z2642,Z2642⟩,⟨Z3434,(R Z7005 u70 70),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R Z7244 u28 28),(R u1 Z104 1)⟩,⟨Z1403,(R (R Z5143 u14 14) u78 78),Z1403,Z1403⟩,⟨Z2225,Z5585,Z2225,Z2225⟩,⟨(R Z2834 u103 103),Z6588,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4140 u14 14) u78 78),Z7525,(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1557 29),Z5234,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2321 109),Z5758,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2996,(R Z6754 u68 68),Z2996,Z2996⟩⟩,⟨⟨Z989,Z4406,(R Z7721 u28 28),Z989⟩,⟨Z1821,Z5337,Z1821,Z1821⟩,⟨(R u113 Z2518 113),(R (R Z5960 u68 68) u71 71),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z6868 u64 64) u68 68) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),(R (R Z5071 u14 14) u78 78),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u39 Z2035 39),Z5461,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2665,(R (R Z6232 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3506,(R Z7059 u71 71),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u39 Z316 39),Z3813,Z7272,(R u39 Z316 39)⟩,⟨(R Z1462 u76 76),(R (R Z5161 u14 14) u78 78),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u12 Z2249 12),Z5639,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2867,Z6630,Z2867,Z2867⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4164 u14 14) u78 78),(R Z7583 u28 28),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1606,Z5258,Z1606,Z1606⟩,⟨(R u109 Z2358 109),Z5785,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3030,(R (R (R Z6778 u64 64) u68 68) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R Z1039 u68 68),Z4550,(R (R Z7753 u64 64) u128 128),(R Z1039 u68 68)⟩,⟨Z1837,Z5372,Z1837,Z1837⟩,⟨(R u113 Z2552 113),(R (R Z6000 u68 68) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3234 u64 64),(R (R (R (R Z6900 u64 64) u70 70) u71 71) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u93 Z1293 93),(R (R Z5089 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,Z5501,Z2136,Z2136⟩,⟨(R u113 Z2719 113),Z6378,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3591,(R Z7103 u71 71),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3652,(R (R (R Z7157 u64 64) u71 71) u128 128),(R u65 Z31 65)⟩,⟨Z1347,(R (R Z5111 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2176,Z5539,Z2176,Z2176⟩,⟨Z2772,(R Z6516 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z505,Z3868,Z7364,Z505⟩,⟨(R u93 Z1489 93),(R (R Z5188 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2280,Z5707,Z2280,Z2280⟩,⟨Z2962,(R (R Z6700 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨Z924,Z4199,(R (R Z7631 u64 64) u128 128),Z924⟩,⟨Z1723,Z5295,Z1723,Z1723⟩,⟨Z2435,Z5840,Z2435,Z2435⟩,⟨Z3054,(R (R Z6832 u28 28) u68 68),Z3054,Z3054⟩⟩,⟨⟨(R Z1121 u24 24),Z4652,(R Z7801 u104 104),(R Z1121 u24 24)⟩,⟨Z1936,Z5403,Z1936,Z1936⟩,⟨(R u113 Z2603 113),(R Z6114 u71 71),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3351,(R Z6964 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,Z7202,(R u65 Z71 65)⟩,⟨(R Z1383 u28 28),(R (R Z5129 u14 14) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2209,Z5570,Z2209,Z2209⟩,⟨(R u39 Z2795 39),(R (R Z6565 u64 64) u128 128),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z557,(R (R Z4123 u14 14) u78 78),(R (R Z7391 u64 64) u128 128),Z557⟩,⟨(R u29 Z1507 29),Z5213,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2306 45),Z5740,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2984,(R (R (R Z6737 u28 28) u68 68) u71 71),Z2984,Z2984⟩⟩,⟨⟨Z959,Z4298,(R (R Z7708 u28 28) u104 104),Z959⟩,⟨Z1789,Z5317,Z1789,Z1789⟩,⟨(R u113 Z2506 113),Z5859,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3094,(R (R (R Z6855 u64 64) u68 68) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R Z1172 u24 24),(R (R Z5058 u14 14) u78 78),(R (R Z7839 u64 64) u128 128),(R Z1172 u24 24)⟩,⟨(R u39 Z1984 39),Z5432,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2647,Z6178,Z2647,Z2647⟩,⟨Z3464,(R (R (R (R Z7015 u64 64) u70 70) u104 104) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3762,(R Z7249 u104 104),(R (R Z139 u68 68) u71 71)⟩,⟨Z1409,(R (R Z5147 u14 14) u78 78),Z1409,Z1409⟩,⟨Z2237,Z5603,Z2237,Z2237⟩,⟨(R Z2838 u103 103),(R (R Z6600 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4145 u14 14) u78 78),(R (R (R Z7545 u64 64) u104 104) u128 128),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),Z5242,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2325 109),Z5769,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3002,(R Z6759 u68 68),Z3002,Z3002⟩⟩,⟨⟨Z1005,Z4432,(R (R (R Z7729 u28 28) u64 64) u128 128),Z1005⟩,⟨Z1825,Z5347,Z1825,Z1825⟩,⟨(R u49 Z2523 49),(R Z5976 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3181 u64 64),(R (R (R Z6873 u64 64) u68 68) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),(R (R Z5075 u14 14) u78 78),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2042,Z5467,Z2042,Z2042⟩,⟨Z2672,(R Z6262 u104 104),Z2672,Z2672⟩,⟨Z3531,(R (R (R Z7067 u64 64) u71 71) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3827,(R (R Z7282 u64 64) u128 128),(R Z321 u8 8)⟩,⟨(R u29 Z1469 29),(R (R Z5172 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2253,Z5646,Z2253,Z2253⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z6652 u64 64) u128 128),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4169 u14 14) u78 78),(R Z7597 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5268,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2382,Z5797,Z2382,Z2382⟩,⟨Z3034,(R Z6797 u68 68),Z3034,Z3034⟩⟩,⟨⟨(R u29 Z1051 29),Z4563,(R Z7770 u104 104),(R u29 Z1051 29)⟩,⟨Z1846,Z5377,Z1846,Z1846⟩,⟨(R u113 Z2556 113),(R Z6006 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3259 u128 128),(R (R Z6909 u70 70) u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z1315,(R (R Z5093 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2147,Z5506,Z2147,Z2147⟩,⟨Z2736,(R Z6406 u28 28),Z2736,Z2736⟩,⟨Z3615,(R Z7128 u71 71),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33057 ok33057)
