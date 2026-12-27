import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s41284 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13872496543863466033208) (lf 1130531060825522212) (lf 57349)) (node (lf 100617059360903) (lf 3375485) (lf 8781587010278994346006) (lf 100617059360903)) (node (lf 175926223011896) (lf 139651063988300) (lf 175926223011896) (lf 175926223011896)) (node (lf 827459) (lf 1008916278297755678) (lf 827459) (lf 827459))) (node (node (lf 13355901063) (lf 9408965512754617893054) (lf 1130531063778312272) (lf 13355901063)) (node (lf 12819226791) (lf 11544059948) (lf 8781587036667273412678) (lf 12819226791)) (node (lf 5167996939) (lf 94563100622864) (lf 5167996939) (lf 5167996939)) (node (lf 9076870068535266164902) (lf 9298167915131978907694) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1225023080250851340) (lf 3326231) (lf 9076626823570268815372) (lf 1225023080250851340)) (node (lf 31339772796951) (lf 878296495940796446) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443449493) (lf 95669054717996) (lf 16443449493) (lf 16443449493)) (node (lf 62129856929839) (lf 1135043458961997944) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14832345237) (lf 3293511) (lf 8560117990604973473806) (lf 14832345237)) (node (lf 1548467) (lf 963869282075697204) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 136353804124246) (lf 1827037) (lf 1827037)) (node (lf 68727329300533) (lf 140747891376140) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 1335431) (lf 136905641107641) (lf 1130531060959739942) (lf 1335431)) (node (lf 1908921) (lf 286736) (lf 8560226089090658467876) (lf 1908921)) (node (lf 1663171) (lf 1117015863829921888) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 9372026940224896368670) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 141304224555201) (lf 1130533264412213352) (lf 11476770955)) (node (lf 16174817455) (lf 1638563) (lf 9076861061328427384936) (lf 16174817455)) (node (lf 14027415695) (lf 1116992771199516688) (lf 14027415695) (lf 14027415695)) (node (lf 136904835899593) (lf 1117002670831239220) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1243008891726479364) (lf 3309861) (lf 1153052355886694412) (lf 1243008891726479364)) (node (lf 135802505339063) (lf 1080950779504255006) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426780905495) (lf 11677564974) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114718443) (lf 9150666047623862812768) (lf 17114718443) (lf 17114718443))) (node (node (lf 105014031999119) (lf 3277145) (lf 7969930266636251168782) (lf 105014031999119)) (node (lf 4362575917) (lf 1008913531129298998) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 6420241642551826022428) (lf 6510321741) (lf 6510321741)) (node (lf 16980549813) (lf 1062934733740933134) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 2483200005) (lf 2056435) (lf 1098979474550980664) (lf 2483200005)) (node (lf 1417261) (lf 105564055535632) (lf 8560226090190170095654) (lf 1417261)) (node (lf 14430052551) (lf 1144052856904466556) (lf 14430052551) (lf 14430052551)) (node (lf 15906709733) (lf 1144024268058640428) (lf 15906709733) (lf 15906709733))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 140754334613612) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 16107462768) (lf 1482805) (lf 1482805)) (node (lf 1071971074081079438) (lf 1117024657037197328) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9224444023324234301610) (lf 1117002670965456950) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10256632915856606773254) (lf 3457327) (lf 7969669057857863204878) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 963864884029186092) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 139650057355316) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1657386792527921232) (lf 1130485978969063432) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 417827) (lf 3195235) (lf 1153052356020912142) (lf 417827)) (node (lf 12684992669) (lf 1080971125838446656) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 9297978754052024352796) (lf 8523604055) (lf 8523604055)) (node (lf 140204444672243) (lf 1130534358286712852) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 1543577607) (lf 9445872513899808129212) (lf 1130537660042870852) (lf 1543577607)) (node (lf 15906218125) (lf 131954482479120) (lf 1153040264211398712) (lf 15906218125)) (node (lf 128106595147913) (lf 783712100156669968) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986864231) (lf 9371765740242601426990) (lf 7986864231) (lf 7986864231))) (node (node (lf 81604190059559036492267526) (lf 3178765) (lf 1153035862943596552) (lf 81604190059559036492267526)) (node (lf 134702322573461) (lf 783715955829489692) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990867) (lf 136349911810076) (lf 1990867) (lf 1990867)) (node (lf 110016382146554406048989228) (lf 1008911876090331200) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1269787) (lf 3375425) (lf 9076536752677232869390) (lf 1269787)) (node (lf 12953526453) (lf 95662612439086) (lf 12953526453) (lf 12953526453)) (node (lf 136903762043081) (lf 138551351017536) (lf 136903762043081) (lf 136903762043081)) (node (lf 9445818464107210014928) (lf 698136016963354636) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 15369281669) (lf 3408241) (lf 1153012774138593302) (lf 15369281669)) (node (lf 12953575599) (lf 139651400097918) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348688) (lf 9150359766565317345310) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957968363702) (lf 1130534358420930582) (lf 9372063017957968363702) (lf 9372063017957968363702))))) (node (node (node (node (lf 155655) (lf 136905775554777) (lf 1130537657895387172) (lf 155655)) (node (lf 12416508069) (lf 3473789) (lf 1153049058022850582) (lf 12416508069)) (node (lf 1581245) (lf 1080981565829988419) (lf 1581245) (lf 1581245)) (node (lf 942147) (lf 1116979577060163614) (lf 942147) (lf 942147))) (node (node (lf 1188959098322862084) (lf 141304359002305) (lf 1130537660848177232) (lf 1188959098322862084)) (node (lf 16040583343) (lf 11677491246) (lf 9076861042636729712710) (lf 16040583343)) (node (lf 44535388921869) (lf 1144008871808172048) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282196226605860044900) (lf 9372080992216517935150) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1543675923) (lf 3490077) (lf 8707800028486463782924) (lf 1543675923)) (node (lf 30239992635415) (lf 819744752982736926) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443285653) (lf 13423181868) (lf 16443285653) (lf 16443285653)) (node (lf 69826438324271) (lf 1117010363385823308) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 8117414155484147122316) (lf 3391821) (lf 7305793436785970806798) (lf 8117414155484147122316)) (node (lf 1564851) (lf 1080962874132160564) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 136354475212896) (lf 1810587) (lf 1810587)) (node (lf 136905641320629) (lf 1130485979371716622) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 1597579) (lf 9445854497302812360920) (lf 1130537658029604902) (lf 1597579)) (node (lf 1400875) (lf 89620666875920) (lf 9076734923155465437220) (lf 1400875)) (node (lf 1459221259480481796) (lf 1144037461594194016) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8929278100447367282850) (lf 8264925065921484406828) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 141303419248833) (lf 140754334580840) (lf 7453250302387237781643)) (node (lf 1974465) (lf 1335372) (lf 1153056760375722092) (lf 1974465)) (node (lf 16040845521) (lf 1116998268757737488) (lf 16040845521) (lf 16040845521)) (node (lf 16712081641) (lf 8265105214304626065460) (lf 16712081641) (lf 16712081641))) (node (node (lf 12147925139) (lf 3227943) (lf 7231790287708884205582) (lf 12147925139)) (node (lf 100617327796375) (lf 1134993975838007326) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415315) (lf 136351119769646) (lf 135804250415315) (lf 135804250415315)) (node (lf 140203773452463) (lf 9372063005305799114848) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 15101075615) (lf 3391835) (lf 9076734911060837531662) (lf 15101075615)) (node (lf 4094074909) (lf 1135007172595253302) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 8264916049926136627228) (lf 6241755165) (lf 6241755165)) (node (lf 66528440377431) (lf 140754333843470) (lf 66528440377431) (lf 66528440377431)))) (node (node (node (lf 10000343173) (lf 14020088513050675347548) (lf 140749836845083) (lf 10000343173)) (node (lf 11068316684945203691532) (lf 13422321680) (lf 9076861025044543668262) (lf 11068316684945203691532)) (node (lf 14430036103) (lf 11677319184) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 8855446056262632734764) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049477) (lf 3350935) (lf 1130538762775740532) (lf 95118293049477)) (node (lf 64324987412517) (lf 16643981379) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 1144052852273938448) (lf 1712209) (lf 1712209)) (node (lf 68726792478797) (lf 8265105215404137693238) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118208171532435) (lf 3359031) (lf 9002686725987477143566) (lf 118208171532435)) (node (lf 66524816023607) (lf 1080958479508570156) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798001593970114710) (lf 117659958689846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16175194345) (lf 1130511267736879112) (lf 16175194345) (lf 16175194345))) (node (node (lf 1466531) (lf 3178857) (lf 7305658332095684329492) (lf 1466531)) (node (lf 1564735) (lf 1144019869408149568) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 1116978477548535836) (lf 1843423) (lf 1843423)) (node (lf 140204444672215) (lf 738675561106538518) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 4764852231) (lf 14093884496544902529118) (lf 140754334285892) (lf 4764852231)) (node (lf 25841409253391) (lf 138549404860432) (lf 1153052358839484472) (lf 25841409253391)) (node (lf 119310502109321) (lf 1144000075715018768) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798631) (lf 1117002670428586030) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911371) (lf 3244303) (lf 1153051256106614792) (lf 96217938911371)) (node (lf 134702591025317) (lf 109964250284060) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309182611) (lf 95668115193886) (lf 16309182611) (lf 16309182611)) (node (lf 139104396091621) (lf 9298167925027583557696) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1302683) (lf 3506497) (lf 7305658328797149446158) (lf 1302683)) (node (lf 1116998273120780468) (lf 1080959579020197934) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136904298930377) (lf 16107765872) (lf 136904298930377) (lf 136904298930377)) (node (lf 111830139851395719213236274) (lf 1130494775330652172) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1368103) (lf 3391859) (lf 7305793441184017317910) (lf 1368103)) (node (lf 12819292319) (lf 123158389325900) (lf 12819292319) (lf 12819292319)) (node (lf 15101321425) (lf 8855220868584682405918) (lf 15101321425) (lf 15101321425)) (node (lf 9372058511608756486326) (lf 140747555692566) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141303956299961) (lf 828753601303609382) (lf 77978150488493595035746308)) (node (lf 1908903) (lf 3383707) (lf 7305658340891777351716) (lf 1908903)) (node (lf 17248559289) (lf 1135024764781297750) (lf 17248559289) (lf 17248559289)) (node (lf 1990885) (lf 9150548917749667250206) (lf 1990885) (lf 1990885))) (node (node (lf 145136608681990) (lf 141304358904033) (lf 1062968269717995608) (lf 145136608681990)) (node (lf 131403384971407) (lf 13087703092) (lf 1153040265822011472) (lf 131403384971407)) (node (lf 59928820162573) (lf 1135002771930857488) (lf 59928820162573) (lf 59928820162573)) (node (lf 1621361844068098150) (lf 900825490670485556) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 12013723795) (lf 3440927) (lf 9002983962463372509196) (lf 12013723795)) (node (lf 65424633159703) (lf 109964250300446) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098997070428668052) (lf 131952938975276) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 13503584176538450182190) (lf 1135030259721961548) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10551960982613777399830) (lf 3244369) (lf 8781532962685419290638) (lf 10551960982613777399830)) (node (lf 1466539) (lf 1144013272338382900) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 138554572243056) (lf 1826971) (lf 1826971)) (node (lf 139104933028069) (lf 1130494775464869902) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 1089541) (lf 9445854497302006923448) (lf 1130511270958104632) (lf 1089541)) (node (lf 7181033515) (lf 107212987154448) (lf 1153055656032239652) (lf 7181033515)) (node (lf 15369543813) (lf 1135039055815114819) (lf 15369543813) (lf 15369543813)) (node (lf 7047258181) (lf 900818893063749676) (lf 7047258181) (lf 7047258181))) (node (node (lf 42332338626571) (lf 9482770506746634698944) (lf 1130537662727225452) (lf 42332338626571)) (node (lf 7717953587) (lf 14362632278) (lf 7717953587) (lf 7717953587)) (node (lf 13624729743) (lf 117661166649360) (lf 13624729743) (lf 13624729743)) (node (lf 1925227) (lf 9298167918430513791028) (lf 1925227) (lf 1925227))) (node (node (lf 810733704834072708) (lf 3244331) (lf 8559955861018387841038) (lf 810733704834072708)) (node (lf 135802505322663) (lf 783720904101576748) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 105565196386356) (lf 135804116164807) (lf 135804116164807)) (node (lf 1974385) (lf 129752774959212) (lf 1974385) (lf 1974385))) (node (node (lf 123158188507292) (lf 3318163) (lf 1153040261392826382) (lf 123158188507292)) (node (lf 8389107741) (lf 105564055633984) (lf 8389107741) (lf 8389107741)) (node (lf 15101304989) (lf 9371720694350722990108) (lf 15101304989) (lf 15101304989)) (node (lf 66528440148023) (lf 747682760227078164) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 11074117765) (lf 114852565098911132447113276) (lf 936856485035114564) (lf 11074117765)) (node (lf 11068532865973856010252) (lf 13086851088) (lf 7674737348549831868472) (lf 11068532865973856010252)) (node (lf 119310502125765) (lf 1638416) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547813) (lf 9298276000423524368428) (lf 16443547813) (lf 16443547813))) (node (node (lf 94568470126730) (lf 3514795) (lf 1152998479547695112) (lf 94568470126730)) (node (lf 64325255864341) (lf 16912449603) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192721) (lf 98966515908636) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722662957) (lf 9298167919530025418806) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 118209782210711) (lf 3277113) (lf 6789140487533087719438) (lf 118209782210711)) (node (lf 1405189058732695606) (lf 1135001675037114412) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 189124053770326) (lf 138550679928886) (lf 189124053770326) (lf 189124053770326)) (node (lf 16175177961) (lf 1130522262853320712) (lf 16175177961) (lf 16175177961))) (node (node (lf 10773132750418740527108) (lf 3342697) (lf 7674737328758622568468) (lf 10773132750418740527108)) (node (lf 8523358271) (lf 117661167542358) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 9371909845535072895004) (lf 17114587351) (lf 17114587351)) (node (lf 136905775308983) (lf 1130504671606538262) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 9597689991) (lf 115457101795695841518534718) (lf 1130531063107223622) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 139646432993296) (lf 7674737355146901635140) (lf 11142112669538808283150)) (node (lf 128107668906121) (lf 86866519113744) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257863) (lf 1135002771931103278) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671480967) (lf 3490065) (lf 8707529812508821061644) (lf 10671480967)) (node (lf 6936804533563976614036) (lf 1008895937198424092) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443400389) (lf 13423067166) (lf 16443400389) (lf 16443400389)) (node (lf 1135039063399416036) (lf 131954818023500) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 33537050976269) (lf 3195205) (lf 8781397854696597929998) (lf 33537050976269)) (node (lf 499739) (lf 819754099167117364) (lf 499739) (lf 499739)) (node (lf 1007709) (lf 14362001484) (lf 1007709) (lf 1007709)) (node (lf 16577880243) (lf 1130512367516958732) (lf 16577880243) (lf 16577880243))) (node (node (lf 10847144912193109418018) (lf 3309943) (lf 8560181045397803286550) (lf 10847144912193109418018)) (node (lf 17114325151) (lf 136350381572172) (lf 17114325151) (lf 17114325151)) (node (lf 17248821469) (lf 8264952079822667284510) (lf 17248821469) (lf 17248821469)) (node (lf 66528440393785) (lf 828752501791981604) (lf 66528440393785) (lf 66528440393785))))) (node (node (node (node (lf 1335429) (lf 141303956283625) (lf 1130512369261789222) (lf 1335429)) (node (lf 1351817) (lf 3506559) (lf 1153022670682914852) (lf 1351817)) (node (lf 614467) (lf 1144031966183538774) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 9150593953745941037086) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 141304224751841) (lf 1130538760896692312) (lf 1006739467)) (node (lf 12953444525) (lf 12885426211) (lf 9076861048134287851600) (lf 12953444525)) (node (lf 100344827885064449117683724) (lf 1116991671687872528) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175145191) (lf 109963242995764) (lf 16175145191) (lf 16175145191))) (node (node (lf 1220629) (lf 3178789) (lf 9003074034455920082956) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 963857187447791646) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426915254343) (lf 98967723868206) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194343) (lf 9150593984532266614870) (lf 16175194343) (lf 16175194343))) (node (node (lf 12819095703) (lf 3490135) (lf 8560181040999756775438) (lf 12819095703)) (node (lf 2056347) (lf 100066497495094) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 139654889193596) (lf 2056395) (lf 2056395)) (node (lf 136905641205941) (lf 1130512367651176462) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 4630585349) (lf 1040507) (lf 1130531062167699512) (lf 4630585349)) (node (lf 15772000427) (lf 107214061027344) (lf 1153022670817132582) (lf 15772000427)) (node (lf 1468220762288046086) (lf 1144046259834699888) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 7315693605) (lf 9150404810258172526636) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740957921293) (lf 3195139) (lf 1130538762238869612) (lf 24740957921293)) (node (lf 16308936883) (lf 15033720928) (lf 16308936883) (lf 16308936883)) (node (lf 16040648847) (lf 131948912148496) (lf 16040648847) (lf 16040648847)) (node (lf 15906726091) (lf 900825490804703286) (lf 15906726091) (lf 15906726091))) (node (node (lf 47832446984211) (lf 3506477) (lf 6789077437138304417806) (lf 47832446984211)) (node (lf 9076653869361651925158) (lf 109964250415148) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 123157382692916) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129722695761) (lf 1130480481410842632) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1335331) (lf 3473761) (lf 1153049057485979662) (lf 1335331)) (node (lf 16980123837) (lf 1008911880586788928) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 7896017197248293535772) (lf 1826911) (lf 1826911)) (node (lf 69826975162423) (lf 1130512368053829652) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 13221798021) (lf 139104664527069) (lf 1130531062973005892) (lf 13221798021)) (node (lf 95119232770189) (lf 123156241842192) (lf 8781587028970692018232) (lf 95119232770189)) (node (lf 128107132035271) (lf 16107044880) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944167) (lf 7084369475098456277038) (lf 7449944167) (lf 7449944167))) (node (node (lf 17043571204103) (lf 3211529) (lf 7674584199774221926408) (lf 17043571204103)) (node (lf 101716973740181) (lf 17047249022) (lf 101716973740181) (lf 101716973740181)) (node (lf 16175079633) (lf 10469605404) (lf 16175079633) (lf 16175079633)) (node (lf 68726792429645) (lf 9298276005921082507318) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 963870386419851410) (lf 3473723) (lf 7969732108252646506510) (lf 963870386419851410)) (node (lf 136901614297269) (lf 819750800632234030) (lf 136901614297269) (lf 136901614297269)) (node (lf 14564384969) (lf 117660629778496) (lf 14564384969) (lf 14564384969)) (node (lf 141303419314385) (lf 1130534357481406472) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12148121765) (lf 3244399) (lf 7674584207470803320854) (lf 12148121765)) (node (lf 4228243487) (lf 136352865214584) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 6715389548831227346974) (lf 17114587295) (lf 17114587295)) (node (lf 140204310323383) (lf 1130522263792844822) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 10134610055) (lf 9445881521099734106334) (lf 1130537660177088582) (lf 10134610055)) (node (lf 11142328850567594819598) (lf 13087506460) (lf 1153035866970128452) (lf 11142328850567594819598)) (node (lf 8560262138234951729288) (lf 1144001175226662928) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911015) (lf 9298122879135705120814) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898509) (lf 3293461) (lf 1153011673955860492) (lf 44531361898509)) (node (lf 9002857884217955877012) (lf 1135014318951071772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443482329) (lf 131951999451166) (lf 16443482329) (lf 16443482329)) (node (lf 1135037413930598572) (lf 1117010368754810966) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10478164998020038606860) (lf 3342661) (lf 7231952417295469838350) (lf 10478164998020038606860)) (node (lf 1007679) (lf 109964250480692) (lf 1007679) (lf 1007679)) (node (lf 1007711) (lf 16912449612) (lf 1007711) (lf 1007711)) (node (lf 66528306159669) (lf 1062934733606715404) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 15503581351) (lf 3449251) (lf 9076689879462610255894) (lf 15503581351)) (node (lf 1441187619047702584) (lf 138546787221571) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248821457) (lf 9150404802561591132190) (lf 17248821457) (lf 17248821457)) (node (lf 66528306077785) (lf 1130512369127571492) (lf 66528306077785) (lf 66528306077785)))))) (node (node (node (node (node (lf 90117) (lf 13872496543862660726840) (lf 1062939682415673380) (lf 90117)) (node (lf 127005875364007) (lf 3391869) (lf 9002947939163911618582) (lf 127005875364007)) (node (lf 1581247) (lf 1008923975214694486) (lf 1581247) (lf 1581247)) (node (lf 827427) (lf 1080973872335814686) (lf 827427) (lf 827427))) (node (node (lf 13356032135) (lf 141304359002361) (lf 1062963871671484496) (lf 13356032135)) (node (lf 11745419407) (lf 11543273516) (lf 9076734941847163109446) (lf 11745419407)) (node (lf 12175328511995280900106) (lf 1080958476085461008) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1908841) (lf 9371954891426951331886) (lf 1908841) (lf 1908841))) (node (node (lf 1225023080250851336) (lf 3375389) (lf 1153022669072302092) (lf 1225023080250851336)) (node (lf 31339772698647) (lf 783713201077731358) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443482309) (lf 98967589650476) (lf 16443482309) (lf 16443482309)) (node (lf 69826572574823) (lf 1144050658216755320) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12684861581) (lf 3342663) (lf 8781478919489890746382) (lf 12684861581)) (node (lf 1548459) (lf 963877534721294388) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 138552827412566) (lf 1810643) (lf 1810643)) (node (lf 13724918087124272316468) (lf 140754333827084) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 1597575) (lf 141303956185305) (lf 1062940781927301158) (lf 1597575)) (node (lf 1908873) (lf 1335312) (lf 8707800041680603316260) (lf 1908873)) (node (lf 1728707) (lf 1117015865977405536) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 9372080983420424912926) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 141303956250849) (lf 1130534363923857512) (lf 13624254603)) (node (lf 1581229) (lf 1638467) (lf 1153055660595642472) (lf 1581229)) (node (lf 14966988999) (lf 1144014369366392848) (lf 14966988999) (lf 14966988999)) (node (lf 16712016101) (lf 1135017069340753972) (lf 16712016101) (lf 16712016101))) (node (node (lf 1243022085866012676) (lf 3326245) (lf 1153056753933271052) (lf 1243022085866012676)) (node (lf 101717107859607) (lf 1080971123556745246) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 117659421818926) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203773485231) (lf 9298240000213807661152) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 8191210140077751713934) (lf 3293529) (lf 8560226076996030562318) (lf 8191210140077751713934)) (node (lf 4362575901) (lf 1080963977066709046) (lf 4362575901) (lf 4362575901)) (node (lf 8389402717) (lf 6641602571436743295004) (lf 8389402717) (lf 8389402717)) (node (lf 16443547829) (lf 1107970730014720014) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630683653) (lf 2056427) (lf 1130537659237564472) (lf 4630683653)) (node (lf 24741897609229) (lf 105557613084688) (lf 8781587019075087368230) (lf 24741897609229)) (node (lf 15503794375) (lf 10469212176) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 1008900880974053420) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017446539126980612) (lf 3293443) (lf 1130537662861443182) (lf 81000834017446539126980612)) (node (lf 31339638579237) (lf 16107044931) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978771065159822) (lf 1135039055815114768) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1941613) (lf 1135017069474971702) (lf 1941613) (lf 1941613))) (node (node (lf 10256777031044682629126) (lf 3506479) (lf 8559964868217642598414) (lf 10256777031044682629126)) (node (lf 1515577) (lf 1008900885470511148) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 105565330604086) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419363565) (lf 1130493675550572552) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1351843) (lf 3228003) (lf 1153055654555844622) (lf 1351843)) (node (lf 16980091053) (lf 1135012670153392192) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 109961632383004) (lf 6376054815) (lf 6376054815)) (node (lf 136905775538391) (lf 1130537656821645332) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 2617319431) (lf 9335178535360133824700) (lf 1130538759554515012) (lf 2617319431)) (node (lf 130303739076749) (lf 136350381572112) (lf 1153049060304551992) (lf 130303739076749)) (node (lf 119311039013061) (lf 109961631989776) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927751) (lf 109962840342574) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961376916589078724614) (lf 3195149) (lf 1153040260990173192) (lf 9961376916589078724614)) (node (lf 103916265447573) (lf 810737553593761820) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728659) (lf 138548935098396) (lf 1728659) (lf 1728659)) (node (lf 139104396091627) (lf 1116998268757835840) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 237595) (lf 3408193) (lf 1153011674090078222) (lf 237595)) (node (lf 136902151184565) (lf 107214061273134) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101272265) (lf 139650862661696) (lf 15101272265) (lf 15101272265)) (node (lf 1990771) (lf 1130484879725854732) (lf 1990771) (lf 1990771))) (node (node (lf 99517413499013) (lf 3457393) (lf 7305739397988488773654) (lf 99517413499013)) (node (lf 12953575583) (lf 117658683621452) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457315920) (lf 9371720695450234617886) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9372063017957968232630) (lf 1130537656955863062) (lf 9372063017957968232630) (lf 9372063017957968232630))))) (node (node (node (node (lf 286727) (lf 136905775554745) (lf 1130538757407031332) (lf 286727)) (node (lf 15637733541) (lf 3506557) (lf 9076861016248450646038) (lf 15637733541)) (node (lf 17248559293) (lf 1080981571400237142) (lf 17248559293) (lf 17248559293)) (node (lf 106994141370981130044981282) (lf 1144001175227039774) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1188959098322862084) (lf 141304358969585) (lf 140751448268880) (lf 1188959098322862084)) (node (lf 16040452239) (lf 13087653934) (lf 8560262142076933308496) (lf 16040452239)) (node (lf 59928820162629) (lf 109962840096784) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282196226605860044900) (lf 900819993112264756) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5570207763) (lf 3522845) (lf 1153035863212032012) (lf 5570207763)) (node (lf 65424633258023) (lf 819741998096760862) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269854691524) (lf 11543347244) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 69826438291503) (lf 1144031961552699468) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1302559) (lf 3457357) (lf 7674728318260832927758) (lf 1302559)) (node (lf 1564843) (lf 1080971125033140276) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 138553498501216) (lf 1827027) (lf 1827027)) (node (lf 16980549875) (lf 738675560569667598) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1335443) (lf 9445854497302812360888) (lf 1130538757541249062) (lf 1335443)) (node (lf 3154485291) (lf 107212852920336) (lf 1153035864822644772) (lf 3154485291)) (node (lf 15369576645) (lf 1144037459110920259) (lf 15369576645) (lf 15369576645)) (node (lf 1876069) (lf 9150368781461153497132) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 9482770506747171700960) (lf 1071986464089030764) (lf 1155085)) (node (lf 131954281660588) (lf 622659) (lf 131954281660588) (lf 131954281660588)) (node (lf 14966988943) (lf 1135012667535654928) (lf 14966988943) (lf 14966988943)) (node (lf 16175145161) (lf 8855401024664405458996) (lf 16175145161) (lf 16175145161))) (node (node (lf 99516339626117) (lf 3260711) (lf 7305577264003856629774) (lf 99516339626117)) (node (lf 135801968418983) (lf 1135014319085289502) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 138550143057966) (lf 135804250415303) (lf 135804250415303)) (node (lf 16040911023) (lf 9372081019704308629600) (lf 16040911023) (lf 16040911023))) (node (node (lf 15101075613) (lf 3440987) (lf 1153035863346249742) (lf 15101075613)) (node (lf 8389107765) (lf 1144014371850010678) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 8855211860285916020764) (lf 8389369885) (lf 8389369885)) (node (lf 66528440377399) (lf 698140415546802196) (lf 66528440377399) (lf 66528440377399)))) (node (node (node (lf 11074084997) (lf 14020088513050675347516) (lf 140749837656120) (lf 11074084997)) (node (lf 11068532865973856059428) (lf 13423370256) (lf 1153055656166457382) (lf 11068532865973856059428)) (node (lf 127008023044231) (lf 12080021520) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676933) (lf 9150593961442522431532) (lf 15906676933) (lf 15906676933))) (node (node (lf 774704907278172292) (lf 3416479) (lf 140753864188020) (lf 774704907278172292)) (node (lf 64324987412501) (lf 16644595832) (lf 64324987412501) (lf 64324987412501)) (node (lf 62128917192781) (lf 86871887822876) (lf 62128917192781) (lf 62128917192781)) (node (lf 68726792478765) (lf 8855401025763917086774) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 118209782145171) (lf 3424567) (lf 9076473702282449567758) (lf 118209782145171)) (node (lf 66524816023605) (lf 1080958476085649452) (lf 66524816023605) (lf 66524816023605)) (node (lf 1777753) (lf 123157516910646) (lf 1777753) (lf 1777753)) (node (lf 17248952559) (lf 1130512367248523272) (lf 17248952559) (lf 17248952559))) (node (node (lf 1351717) (lf 3211625) (lf 7674674278363839266836) (lf 1351717)) (node (lf 4362592311) (lf 13423108172) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 1134992876326453276) (lf 17114603743) (lf 17114603743)) (node (lf 140204444672183) (lf 1130493676490096662) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 2617434119) (lf 14093884496544902529086) (lf 936857584546742342) (lf 2617434119)) (node (lf 61026049810471) (lf 138546787147792) (lf 9076897063737167347768) (lf 61026049810471)) (node (lf 128107668971721) (lf 783713199668314128) (lf 128107668971721) (lf 128107668971721)) (node (lf 6912794663) (lf 1144024268192858158) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671480971) (lf 3375377) (lf 1153052355618258952) (lf 10671480971)) (node (lf 134702591025301) (lf 89620667269148) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564352197) (lf 98966650126366) (lf 14564352197) (lf 14564352197)) (node (lf 132507057823917) (lf 9372062987713613070400) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1269907) (lf 3522881) (lf 7674593210272011567118) (lf 1269907)) (node (lf 516157) (lf 1080959575597277230) (lf 516157) (lf 516157)) (node (lf 1117015867454570696) (lf 16644636792) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16577896691) (lf 1130504670935449612) (lf 16577896691) (lf 16577896691))) (node (node (lf 30239724199943) (lf 3342709) (lf 7674728322658879438870) (lf 30239724199943)) (node (lf 17114325175) (lf 131952334995532) (lf 17114325175) (lf 17114325175)) (node (lf 17248821471) (lf 9371729702649489375262) (lf 17248821471) (lf 17248821471)) (node (lf 2039929) (lf 140754333909014) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1106053) (lf 136905775456473) (lf 1130504672680280102) (lf 1106053)) (node (lf 12416508041) (lf 3408255) (lf 7674593222366639472676) (lf 12416508041)) (node (lf 2105537) (lf 1135024762163740739) (lf 2105537) (lf 2105537)) (node (lf 1876163) (lf 9298122870339612098590) (lf 1876163) (lf 1876163))) (node (node (lf 145136608681988) (lf 141304358904001) (lf 1130533263338471512) (lf 145136608681988)) (node (lf 131403384938639) (lf 12215148598) (lf 9003056057440805912656) (lf 131403384938639)) (node (lf 59928551661581) (lf 1144009971319816208) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621361844068098148) (lf 8265006135112823734324) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 14161207443) (lf 3473695) (lf 1153040261258608652) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 89620801486878) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269451923604) (lf 136350985551916) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 140203907735787) (lf 1144037459110920268) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10551960982613777399822) (lf 3359063) (lf 9076680867865308987406) (lf 10551960982613777399822)) (node (lf 2056371) (lf 1144021519816441908) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 139654083887216) (lf 1728715) (lf 1728715)) (node (lf 16980582645) (lf 1130504671069667342) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 872488965) (lf 9445854496202495295672) (lf 1130512370469748792) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 94568939094032) (lf 7674674288259443916838) (lf 90068884478223274941366282)) (node (lf 1026930679425286276) (lf 1135039060579942512) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258149) (lf 8264952087519248678956) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143932939) (lf 9482770504547611443392) (lf 1108015258624950299) (lf 42333143932939)) (node (lf 7717969971) (lf 14362001475) (lf 7717969971) (lf 7717969971)) (node (lf 16040681615) (lf 131954818023440) (lf 16040681615) (lf 16040681615)) (node (lf 7449976939) (lf 9371954894725486215220) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 3375405) (lf 1153002877996924942) (lf 1237015)) (node (lf 135802505322647) (lf 810742501865848876) (lf 135802505322647) (lf 135802505322647)) (node (lf 118211661586583) (lf 13423247412) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856946281) (lf 138004682096667) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 123158188507292) (lf 3375457) (lf 8707908115977032499214) (lf 123158188507292)) (node (lf 12953559221) (lf 107215269232704) (lf 12953559221) (lf 12953559221)) (node (lf 2072797) (lf 7895990175650529263644) (lf 2072797) (lf 2072797)) (node (lf 69826975260759) (lf 1130494775867523092) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 13221601413) (lf 141304224719085) (lf 1130517868833275972) (lf 13221601413)) (node (lf 11611234469) (lf 117658683621392) (lf 1153030368606601272) (lf 11611234469)) (node (lf 128106595147973) (lf 622608) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 9372080991117006307372) (lf 15369543845) (lf 15369543845))) (node (node (lf 94568470126724) (lf 3547567) (lf 6124994647185017716744) (lf 94568470126724)) (node (lf 64324987297813) (lf 16913031292) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513262256791060496) (lf 100066027552796) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 68727060930637) (lf 9371954895824997842998) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118209782145159) (lf 3309881) (lf 7231862345302922264590) (lf 118209782145159)) (node (lf 1405189058732695604) (lf 1135014320024813612) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1549304248956297302) (lf 139650191573046) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 141303419347153) (lf 1130531058946473992) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10773348927599370608674) (lf 3244397) (lf 1153035863748902932) (lf 10773348927599370608674)) (node (lf 4228309039) (lf 131954818441328) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 9298275991627431346204) (lf 14967038111) (lf 14967038111)) (node (lf 140204310421719) (lf 1130511268676403222) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 10134560903) (lf 141304358953199) (lf 1062958374113345606) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 139651063988240) (lf 7969930296323065118788) (lf 11142328850567594852390)) (node (lf 8560262142083443769540) (lf 1080950779503951888) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 1144009971320061998) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745353871) (lf 3522833) (lf 1153002877862707212) (lf 11745353871)) (node (lf 9002857885867424759972) (lf 1080953531236483100) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14161584277) (lf 10603823134) (lf 14161584277) (lf 14161584277)) (node (lf 9298240007368016167084) (lf 136352864600140) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10478020865789331144716) (lf 3227973) (lf 9002758783581515202574) (lf 10478020865789331144716)) (node (lf 1007677) (lf 819754092724666420) (lf 1007677) (lf 1007677)) (node (lf 761883) (lf 15033172044) (lf 761883) (lf 761883)) (node (lf 16309182643) (lf 936833944040112140) (lf 16309182643) (lf 16309182643))) (node (node (lf 10847144907794593103878) (lf 3342711) (lf 8707754997987748134934) (lf 10847144907794593103878)) (node (lf 9371810785588483047582) (lf 136347495530563) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 141302345441489) (lf 9150395795362336374814) (lf 141302345441489) (lf 141302345441489)) (node (lf 66528440295513) (lf 1130504672546062372) (lf 66528440295513) (lf 66528440295513))))) (node (node (node (node (lf 1597573) (lf 141303956283609) (lf 936839992360697894) (lf 1597573)) (node (lf 1908901) (lf 3539327) (lf 7674728330355460833316) (lf 1908901)) (node (lf 680003) (lf 1080987066810892384) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 9298167906335885885470) (lf 1892547) (lf 1892547))) (node (node (lf 2885804043) (lf 141304224751809) (lf 140751984877656) (lf 2885804043)) (node (lf 16174669997) (lf 12886237248) (lf 1153051260938453072) (lf 16174669997)) (node (lf 100344827939109294114947084) (lf 1144013269854748688) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915977) (lf 963880283500363828) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 29139004465171) (lf 3195173) (lf 9076861010750892507148) (lf 29139004465171)) (node (lf 101717107957911) (lf 963877533244899358) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 100067235512366) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114734831) (lf 9298167937122211463254) (lf 17114734831) (lf 17114734831))) (node (node (lf 14966579351) (lf 3539287) (lf 8707754993589701623822) (lf 14966579351)) (node (lf 9224227824150015983770) (lf 100060658950198) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 6420178592157042720796) (lf 1663131) (lf 1663131)) (node (lf 16712114357) (lf 936833944174329870) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1409392645) (lf 1007731) (lf 1062950677531951160) (lf 1409392645)) (node (lf 11745452171) (lf 98966985670672) (lf 7674737338654227218470) (lf 11745452171)) (node (lf 1468229558381068294) (lf 1135043456478969976) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 7852564549) (lf 9297978762848117375020) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143965709) (lf 3219847) (lf 140753326931995) (lf 42333143965709)) (node (lf 12282388627) (lf 15033172035) (lf 12282388627) (lf 12282388627)) (node (lf 16040845455) (lf 136347495530512) (lf 16040845455) (lf 16040845455)) (node (lf 15906726059) (lf 8265006136212335362102) (lf 15906726059) (lf 15906726059))) (node (node (lf 30238650327047) (lf 3522861) (lf 7231799294908138962958) (lf 30238650327047)) (node (lf 9076653869361651925142) (lf 94568939356204) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068439) (lf 131953475846196) (lf 135804653068439) (lf 135804653068439)) (node (lf 1657386792662171752) (lf 698136016694919176) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 303139) (lf 3490145) (lf 9076861011850404134926) (lf 303139)) (node (lf 12685058221) (lf 1008911876090257472) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 8264952078723155656732) (lf 6510338135) (lf 6510338135)) (node (lf 69826975031351) (lf 1130522263658627092) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 7231862348606289805445) (lf 9445872513900345131228) (lf 1062957274601717828) (lf 7231862348606289805445)) (node (lf 11611185293) (lf 123158389325840) (lf 9002947957855609290808) (lf 11611185293)) (node (lf 114912455614601) (lf 16643981328) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986815079) (lf 7896026214343152943150) (lf 7986815079) (lf 7986815079))) (node (node (lf 25840603766799) (lf 3260681) (lf 7305658325498614562824) (lf 25840603766799)) (node (lf 134702591025331) (lf 734173611149213724) (lf 134702591025331) (lf 134702591025331)) (node (lf 132506252353737) (lf 117658213859356) (lf 132506252353737) (lf 132506252353737)) (node (lf 68726792429613) (lf 109964048302144) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 963870385950048390) (lf 3506491) (lf 8560027918612425900046) (lf 963870385950048390)) (node (lf 12953526455) (lf 864786796906020910) (lf 12953526455) (lf 12953526455)) (node (lf 16711885015) (lf 123158187999296) (lf 16711885015) (lf 16711885015)) (node (lf 17248952553) (lf 1130537656016338952) (lf 17248952553) (lf 17248952553))) (node (node (lf 15369347237) (lf 3285391) (lf 1153011674626949142) (lf 15369347237)) (node (lf 8523341871) (lf 138551888207996) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 774706002426953758) (lf 1843297) (lf 1843297)) (node (lf 140204310192311) (lf 1130531059885998102) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11208351879) (lf 9445881521099734106302) (lf 1130538759688732742) (lf 11208351879)) (node (lf 11745452199) (lf 10940039198) (lf 9003074065242245660740) (lf 11745452199)) (node (lf 8560262142083443769480) (lf 783720896249823248) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781959) (lf 9371909855430677545006) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898505) (lf 3162391) (lf 6789149493632830849036) (lf 44531361898505)) (node (lf 9002857885867424645268) (lf 1144003926019784732) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832836757) (lf 136350046027806) (lf 14832836757) (lf 14832836757)) (node (lf 1135039063399366828) (lf 1117024662405972080) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 85837127663780156267462668) (lf 3162439) (lf 7305739393590442262542) (lf 85837127663780156267462668)) (node (lf 417835) (lf 98966985867316) (lf 417835) (lf 417835)) (node (lf 778267) (lf 17046683724) (lf 778267) (lf 778267)) (node (lf 68727329415221) (lf 1130533258238197772) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12282290311) (lf 3539321) (lf 1153030366324899862) (lf 12282290311)) (node (lf 1441187619047702584) (lf 138551552344140) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9445746397716005191888) (lf 864777994974527518) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 66528306077753) (lf 936838892849070116) (lf 66528306077753) (lf 66528306077753)))))) (node (node (node (node (node (lf 155653) (lf 141303956300021) (lf 1130533259848810532) (lf 155653)) (node (lf 8486322024707295297670) (lf 3416479) (lf 9076734915458884042774) (lf 8486322024707295297670)) (node (lf 17248559295) (lf 1008923970718318659) (lf 17248559295) (lf 17248559295)) (node (lf 843843) (lf 963857187447865374) (lf 843843) (lf 843843))) (node (node (lf 7305658333200028598407) (lf 141304359002353) (lf 1130533262801600592) (lf 7305658333200028598407)) (node (lf 16040452263) (lf 13087637548) (lf 1153035867104346182) (lf 16040452263)) (node (lf 1925323) (lf 1116987273641295888) (lf 1925323) (lf 1925323)) (node (lf 66528037642343) (lf 9372026949020989390894) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1225023080250834952) (lf 3391773) (lf 1153029266142167052) (lf 1225023080250834952)) (node (lf 65424767508519) (lf 810737553727979550) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832672917) (lf 100067101294636) (lf 14832672917) (lf 14832672917)) (node (lf 62129856897071) (lf 1144052857240010876) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14832345229) (lf 3244363) (lf 9076626824669780443150) (lf 14832345229)) (node (lf 1548443) (lf 1008905283517022260) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 139652339056726) (lf 1810635) (lf 1810635)) (node (lf 139104933028083) (lf 1130484879860072462) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1204363) (lf 141303956185273) (lf 1130533259983028262) (lf 1204363)) (node (lf 15637880969) (lf 548880) (lf 8781587017975575740452) (lf 15637880969)) (node (lf 1613893) (lf 1135030262339436640) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 6641611587432091074604) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 141303956250817) (lf 1130537662458789992) (lf 11476787339)) (node (lf 1974445) (lf 1638595) (lf 9076870070726705397868) (lf 1974445)) (node (lf 16040730823) (lf 109964048203792) (lf 16040730823) (lf 16040730823)) (node (lf 15638241481) (lf 1144024268595511348) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516339626131) (lf 3162407) (lf 5534689832924518449166) (lf 99516339626131)) (node (lf 135802102669479) (lf 1116982328389730334) (lf 135802102669479) (lf 135802102669479)) (node (lf 103366625961301253300994070) (lf 123156980039726) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16040943791) (lf 9372026976508780085344) (lf 16040943791) (lf 16040943791))) (node (node (lf 12953313437) (lf 3342681) (lf 8781587005880947834894) (lf 12953313437)) (node (lf 8389140541) (lf 1080963973643788342) (lf 8389140541) (lf 8389140541)) (node (lf 6510321693) (lf 6715389547731715719196) (lf 6510321693) (lf 6510321693)) (node (lf 9298276040563618513076) (lf 1130538755930636302) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 4630814725) (lf 2072701) (lf 1107986673805738040) (lf 4630814725)) (node (lf 59926403964965) (lf 13422059536) (lf 9076734924254977064998) (lf 59926403964965)) (node (lf 118210990497927) (lf 10603446288) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 1116987273641558060) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017453136196747268) (lf 3318163) (lf 1130538762373087342) (lf 81000834017453136196747268)) (node (lf 31339638579221) (lf 16107724912) (lf 31339638579221) (lf 31339638579221)) (node (lf 1071978771065127054) (lf 1144046255204073488) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 68727060930667) (lf 1144024268729729078) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10256777044238822162438) (lf 3391797) (lf 8707538820807587446798) (lf 10256777044238822162438)) (node (lf 35737953558581) (lf 1008900880973979692) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 13423263798) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16175194349) (lf 1130494775062216712) (lf 16175194349) (lf 16175194349))) (node (node (lf 1368227) (lf 3309923) (lf 7674521155976508391444) (lf 1368227)) (node (lf 16980091037) (lf 1135012667535679552) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 1135017067730141212) (lf 8523603999) (lf 8523603999)) (node (lf 136905775538359) (lf 1130538756333289492) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 4764803079) (lf 2089087) (lf 140750642962500) (lf 4764803079)) (node (lf 8707709974640019669132) (lf 136347495456784) (lf 9076861034940148318264) (lf 8707709974640019669132)) (node (lf 128107132035269) (lf 1080949679992307728) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 963880283097710638) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961448974183116652550) (lf 3244301) (lf 1153049057083326472) (lf 9961448974183116652550)) (node (lf 134702859493557) (lf 878300893853155356) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309215443) (lf 139648446742556) (lf 16309215443) (lf 16309215443)) (node (lf 132507057873069) (lf 9150548936441364922432) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 253979) (lf 3440961) (lf 6789149494732342476814) (lf 253979)) (node (lf 16711622837) (lf 963865983540813870) (lf 16711622837) (lf 16711622837)) (node (lf 16711950553) (lf 1638476) (lf 16711950553) (lf 16711950553)) (node (lf 7986913395) (lf 1130485979237498892) (lf 7986913395) (lf 7986913395))) (node (node (lf 125906229502117) (lf 3482023) (lf 7674674279463350894614) (lf 125906229502117)) (node (lf 17114341567) (lf 123156241842252) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401323098192) (lf 6715398556030482104350) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9150697582724241866934) (lf 1130538756467507222) (lf 9150697582724241866934) (lf 9150697582724241866934))))) (node (node (node (node (lf 548871) (lf 141303956300009) (lf 140748495478820) (lf 548871)) (node (lf 1515687) (lf 3539325) (lf 1153055655092715542) (lf 1515687)) (node (lf 1581241) (lf 1117010366271782998) (lf 1581241) (lf 1581241)) (node (lf 1892581) (lf 8265105202209998159902) (lf 1892581) (lf 1892581))) (node (node (lf 1188959098322862084) (lf 141304358969569) (lf 140754334384208) (lf 1188959098322862084)) (node (lf 96218744414351) (lf 12080930868) (lf 9002983999846767853648) (lf 96218744414351)) (node (lf 44535388872717) (lf 95662612267024) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621357445551800420) (lf 8264961099116549947444) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10134659219) (lf 3359007) (lf 8560262104693537964044) (lf 10134659219)) (node (lf 65424633258007) (lf 864780749256523806) (lf 65424633258007) (lf 65424633258007)) (node (lf 990910679371776148) (lf 117659287601196) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 110621361578709332567834670) (lf 1080987063388209228) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10551816850382935736334) (lf 3490125) (lf 7969876223440722624526) (lf 10551816850382935736334)) (node (lf 1564827) (lf 1116991674574110772) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 139653010145376) (lf 1827019) (lf 1827019)) (node (lf 139104664576181) (lf 1130493675953225742) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1597587) (lf 9445854497302812229816) (lf 140748629696550) (lf 1597587)) (node (lf 3020251147) (lf 89620801110032) (lf 9076861023945032040484) (lf 3020251147)) (node (lf 13490495621) (lf 1117024659922944112) (lf 13490495621) (lf 13490495621)) (node (lf 7315726437) (lf 9297942734051098345516) (lf 7315726437) (lf 7315726437))) (node (node (lf 15944059559947) (lf 9482770506747171700928) (lf 1130534364192292972) (lf 15944059559947)) (node (lf 1466419) (lf 1597516) (lf 1466419) (lf 1466419)) (node (lf 16040730767) (lf 1144019866924613648) (lf 16040730767) (lf 16040730767)) (node (lf 16712016073) (lf 8855446060660679245876) (lf 16712016073) (lf 16712016073))) (node (node (lf 10537312389) (lf 3309863) (lf 7674512145478718750734) (lf 10537312389)) (node (lf 135801968418967) (lf 1144003926154002462) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441649815) (lf 139649654702126) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114718383) (lf 137997836312584) (lf 17114718383) (lf 17114718383))) (node (node (lf 12886196380) (lf 3490139) (lf 8560262105793049591822) (lf 12886196380)) (node (lf 4094009373) (lf 109964049014848) (lf 4094009373) (lf 4094009373)) (node (lf 1843421) (lf 9150359765465805717532) (lf 1843421) (lf 1843421)) (node (lf 69827109511255) (lf 1130485979774369812) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 13221568645) (lf 14020088513050675216444) (lf 140754334187576) (lf 13221568645)) (node (lf 11068532857727317475340) (lf 10939367440) (lf 7674728341350577111096) (lf 11068532857727317475340)) (node (lf 8486466154191170060422) (lf 12214255632) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 9298167914032467279916) (lf 15906676901) (lf 15906676901))) (node (node (lf 85771370446980) (lf 3449251) (lf 140754334679156) (lf 85771370446980)) (node (lf 31339638464533) (lf 16912449571) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395921) (lf 94568469331996) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727060930661) (lf 8855446061760190873654) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 100615985488007) (lf 3178809) (lf 1153003977508569102) (lf 100615985488007)) (node (lf 1405158271937331252) (lf 1080971124496269356) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 66526963769431) (lf 131953610063926) (lf 66526963769431) (lf 66526963769431)) (node (lf 16175194321) (lf 936833943771676680) (lf 16175194321) (lf 16175194321))) (node (node (lf 29140078338053) (lf 3260777) (lf 9076626827968315326484) (lf 29140078338053)) (node (lf 4362592303) (lf 13422395459) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 1144000075715411996) (lf 15101321375) (lf 15101321375)) (node (lf 136905775440087) (lf 1130494776001740822) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 4764917767) (lf 14093884496544902398014) (lf 1130517868967493702) (lf 4764917767)) (node (lf 34637770711055) (lf 138551552344080) (lf 1153055657374416952) (lf 34637770711055)) (node (lf 119311039013001) (lf 864777994168942608) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040927463) (lf 1008901980485681198) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745222795) (lf 3408145) (lf 1153055654153191432) (lf 11745222795)) (node (lf 103915996881045) (lf 107212853313564) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443449555) (lf 100066161770526) (lf 16443449555) (lf 16443449555)) (node (lf 139104396091565) (lf 9372081002112122585152) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1269899) (lf 3547567) (lf 7969741115451901263886) (lf 1269899)) (node (lf 499763) (lf 1135002774548742190) (lf 499763) (lf 499763)) (node (lf 778333) (lf 16913072252) (lf 778333) (lf 778333)) (node (lf 16443662515) (lf 882790748511567884) (lf 16443662515) (lf 16443662515))) (node (node (lf 56628540203047) (lf 3252619) (lf 7674737329858134196246) (lf 56628540203047)) (node (lf 12819226783) (lf 131948912148547) (lf 12819226783) (lf 12819226783)) (node (lf 15101305049) (lf 900818892124225566) (lf 15101305049) (lf 15101305049)) (node (lf 66528440393833) (lf 747687708499165220) (lf 66528440393833) (lf 66528440393833))))) (node (node (node (node (lf 1138821) (lf 136905775456441) (lf 1130511269750145062) (lf 1138821)) (node (lf 15637880999) (lf 3441023) (lf 7674674287159932289060) (lf 15637880999)) (node (lf 565315) (lf 1144031964036055126) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 9371909846634584522782) (lf 1876131) (lf 1876131))) (node (node (lf 13490004101) (lf 141304358772929) (lf 1130534362850115672) (lf 13490004101)) (node (lf 8781505959233624260750) (lf 12214362166) (lf 9076843033735778336848) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 864790088797028368) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803303) (lf 8855301945472603127860) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161436819) (lf 3490079) (lf 9003056020057410568204) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 86866519416862) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269854576788) (lf 138550008840236) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16175194347) (lf 1117024657037197388) (lf 16175194347) (lf 16175194347))) (node (node (lf 86441664369572064459407374) (lf 3408215) (lf 7674737325460087685134) (lf 86441664369572064459407374)) (node (lf 1400987) (lf 864791194952532022) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 138555109113976) (lf 2056403) (lf 2056403)) (node (lf 139104933028021) (lf 1130511268139532302) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 1409359877) (lf 2056315) (lf 1130517868027969592) (lf 1409359877)) (node (lf 11745468587) (lf 107213926793232) (lf 8707691956389057855526) (lf 11745468587)) (node (lf 1630279) (lf 1144046257687216240) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 9297969755648862617644) (lf 7852630117) (lf 7852630117))) (node (node (lf 15944059559941) (lf 9482761497348356702400) (lf 1108015261108060268) (lf 15944059559941)) (node (lf 12282405043) (lf 14362894422) (lf 12282405043) (lf 12282405043)) (node (lf 16040845511) (lf 136352864600080) (lf 16040845511) (lf 16040845511)) (node (lf 7449960491) (lf 9298239976024551850036) (lf 7449960491) (lf 7449960491))) (node (node (lf 30238650327059) (lf 3391789) (lf 6051207674188580175886) (lf 30238650327059)) (node (lf 135801968320663) (lf 819749701120606252) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 12080218164) (lf 135804116164759) (lf 135804116164759)) (node (lf 62129856946257) (lf 138005084799003) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 15033958558) (lf 3408225) (lf 8781695092272004923406) (lf 15033958558)) (node (lf 12953559213) (lf 963875884313002048) (lf 12953559213) (lf 12953559213)) (node (lf 1810589) (lf 9371729701549977747484) (lf 1810589) (lf 1810589)) (node (lf 69826975260727) (lf 828747553519894548) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 11074183301) (lf 141304224653501) (lf 972885277557686299) (lf 11074183301)) (node (lf 11611234445) (lf 117653516083216) (lf 7969930289725995352120) (lf 11611234445)) (node (lf 110514274869385) (lf 14362001424) (lf 110514274869385) (lf 110514274869385)) (node (lf 9003074085041038983332) (lf 7084360467899201519662) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171471) (lf 3383707) (lf 7305586267904576503816) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 17046986878) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206729) (lf 105563585773596) (lf 15101206729) (lf 15101206729)) (node (lf 68727060930605) (lf 9150666024534118629430) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 819742003734659206) (lf 3359035) (lf 7305649321597894688782) (lf 819742003734659206)) (node (lf 106115288719541) (lf 1144008874291871788) (lf 106115288719541) (lf 106115288719541)) (node (lf 189124053827673) (lf 13423345728) (lf 189124053827673) (lf 189124053827673)) (node (lf 17248952557) (lf 1062934733338279944) (lf 17248952557) (lf 17248952557))) (node (node (lf 10773348923200854310916) (lf 3162479) (lf 9076861015148939018260) (lf 10773348923200854310916)) (node (lf 4228309023) (lf 131954818703472) (lf 4228309023) (lf 4228309023)) (node (lf 2089183) (lf 9372080982320913285148) (lf 2089183) (lf 2089183)) (node (lf 140204310421687) (lf 1130512368188047382) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11208302727) (lf 141304358887615) (lf 1130533262130511942) (lf 11208302727)) (node (lf 11142328842320922066958) (lf 10940022812) (lf 8560226106682844512324) (lf 11142328842320922066958)) (node (lf 7969930299079227113608) (lf 1116979577059786768) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577847527) (lf 8265105211006091182126) (lf 16577847527) (lf 16577847527))) (node (node (lf 783713206178758790) (lf 3195157) (lf 1153003977374351372) (lf 783713206178758790)) (node (lf 9002857885867424759956) (lf 1080971123422527516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443400341) (lf 117658348077086) (lf 16443400341) (lf 16443400341)) (node (lf 1080994218402152620) (lf 138551887888460) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10478164980977407000588) (lf 3260741) (lf 9076545759876487626766) (lf 10478164980977407000588)) (node (lf 516139) (lf 864790095440904244) (lf 516139) (lf 516139)) (node (lf 778323) (lf 16107044940) (lf 778323) (lf 778323)) (node (lf 9224480056519836713138) (lf 1130517865075179532) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10847144912192639614982) (lf 3408249) (lf 8781541974282720559126) (lf 10847144912192639614982)) (node (lf 1581121) (lf 136352529055820) (lf 1581121) (lf 1581121)) (node (lf 15101272273) (lf 7896026205547059920926) (lf 15101272273) (lf 15101272273)) (node (lf 66528440295481) (lf 1130511269615927332) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 1138823) (lf 141303956283577) (lf 1130517866820010022) (lf 1138823)) (node (lf 12416491657) (lf 1335363) (lf 7674737337554715590692) (lf 12416491657)) (node (lf 1614019) (lf 1080987063388209219) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 9371954882630858309662) (lf 1892515) (lf 1892515))) (node (node (lf 5033287691) (lf 141304224686305) (lf 140754334449752) (lf 5033287691)) (node (lf 1581231) (lf 12885450816) (lf 1153055658985029712) (lf 1581231)) (node (lf 100344827939109294114897932) (lf 864791188308672528) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712016103) (lf 1008916279774150708) (lf 16712016103) (lf 16712016103))) (node (node (lf 29139004465157) (lf 3227941) (lf 1153051256375050252) (lf 29139004465157)) (node (lf 135802102669491) (lf 1008893184392585246) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254295) (lf 105564793733166) (lf 65426915254295) (lf 65426915254295)) (node (lf 140203907735727) (lf 9371954913417183887446) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12819095695) (lf 3178841) (lf 8781541969884674048014) (lf 12819095695)) (node (lf 1548349) (lf 963870386754863158) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 7895918118056491204636) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980549861) (lf 1044920335231418382) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 2483134469) (lf 2072827) (lf 1130533261190987832) (lf 2483134469)) (node (lf 15772016811) (lf 98960543219728) (lf 1153030367398641702) (lf 15772016811)) (node (lf 12027736550504384708614) (lf 1144050655733727352) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564517) (lf 109962706124844) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217707533) (lf 3252619) (lf 140753327317100) (lf 42334217707533)) (node (lf 16308953267) (lf 15033983072) (lf 16308953267) (lf 16308953267)) (node (lf 1071978771065159878) (lf 138546787221520) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16040943819) (lf 963880283634581558) (lf 16040943819) (lf 16040943819))) (node (node (lf 47830836371463) (lf 3359023) (lf 7305586271203111387150) (lf 47830836371463)) (node (lf 9076626847213796245654) (lf 107213927055404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 136351522422836) (lf 135804116066455) (lf 135804116066455)) (node (lf 1657386792662171728) (lf 1130481580922486792) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 319523) (lf 3514795) (lf 1153051256509267982) (lf 319523)) (node (lf 12685058205) (lf 1080969474624847936) (lf 12685058205) (lf 12685058205)) (node (lf 8523620447) (lf 819740899189112860) (lf 8523620447) (lf 8523620447)) (node (lf 113039213253971786519593014) (lf 1130531059751780372) (lf 113039213253971786519593014) (lf 113039213253971786519593014)))) (node (node (node (lf 1105927) (lf 9445872513900345131196) (lf 1130533261996294212) (lf 1105927)) (node (lf 15906218149) (lf 131952334995472) (lf 9076734934150581715000) (lf 15906218149)) (node (lf 128107668906183) (lf 16912449552) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274567) (lf 8264961095818015064110) (lf 7047274567) (lf 7047274567))) (node (node (lf 25840603750411) (lf 3293449) (lf 1153022668803866632) (lf 25840603750411)) (node (lf 99517816152213) (lf 774708756574732316) (lf 99517816152213) (lf 99517816152213)) (node (lf 131956429430984) (lf 123155772080156) (lf 131956429430984) (lf 131956429430984)) (node (lf 68726792233005) (lf 1080973874617516096) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963870386419851398) (lf 3522875) (lf 8707601871202370748430) (lf 963870386419851398)) (node (lf 136902151184567) (lf 109962841055278) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709622509769) (lf 131954281152576) (lf 123709622509769) (lf 123709622509769)) (node (lf 16175145169) (lf 1130538755527983112) (lf 16175145169) (lf 16175145169))) (node (node (lf 12148056197) (lf 3342703) (lf 7305658333195195957270) (lf 12148056197)) (node (lf 8523341855) (lf 138551888470140) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 8264916051025648255006) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 135805189939383) (lf 1062934734277804054) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13355835527) (lf 9445881521099733975230) (lf 140754334302278) (lf 13355835527)) (node (lf 11745452175) (lf 10603749406) (lf 9076861041537218084932) (lf 11745452175)) (node (lf 8560262142083443753096) (lf 864785690750451728) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 8855446057362144362542) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361882121) (lf 3277079) (lf 1153012773467504652) (lf 44531361882121)) (node (lf 1499191) (lf 1144021518205829148) (lf 1499191) (lf 1499191)) (node (lf 16443449541) (lf 138549069316126) (lf 16443449541) (lf 16443449541)) (node (lf 1957999) (lf 1135039060915486832) (lf 1957999) (lf 1957999))) (node (node (lf 10537312397) (lf 3211591) (lf 7674674275065304383502) (lf 10537312397)) (node (lf 94905178124558540946620442) (lf 98961147322420) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 614427) (lf 123159664394326) (lf 614427) (lf 614427)) (node (lf 68727597867061) (lf 1130537656284774412) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15503646887) (lf 3187075) (lf 7969930271034297679894) (lf 15503646887)) (node (lf 175926223028284) (lf 139648916504652) (lf 175926223028284) (lf 175926223028284)) (node (lf 843877) (lf 9150449838557864919070) (lf 843877) (lf 843877)) (node (lf 66528305946681) (lf 1130517866685792292) (lf 66528305946681) (lf 66528305946681)))))) (node (node (node (node (node (lf 90119) (lf 136905775554793) (lf 1130534359360454692) (lf 90119)) (node (lf 1368229) (lf 3441021) (lf 1153035863883120662) (lf 1368229)) (node (lf 17248559295) (lf 1008923977362178134) (lf 17248559295) (lf 17248559295)) (node (lf 843811) (lf 1008893184392658974) (lf 843811) (lf 843811))) (node (node (lf 1122313) (lf 141304359002337) (lf 1130534362313244752) (lf 1122313)) (node (lf 12819226767) (lf 11678277678) (lf 1153040265150922822) (lf 12819226767)) (node (lf 1663115) (lf 1135001672419213328) (lf 1663115) (lf 1663115)) (node (lf 66528037642341) (lf 9298276001523035996206) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1204243) (lf 3473693) (lf 1153030365653811212) (lf 1204243)) (node (lf 65424767508503) (lf 810734798842003486) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443482261) (lf 105564659515436) (lf 16443482261) (lf 16443482261)) (node (lf 69826572574767) (lf 1008923970718318668) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14832607389) (lf 3375437) (lf 1153022669206519822) (lf 14832607389)) (node (lf 2056381) (lf 1080962877555081268) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 131956428636256) (lf 2056413) (lf 2056413)) (node (lf 16712114419) (lf 698140415144149006) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 1335435) (lf 141303956054201) (lf 1130534359494672422) (lf 1335435)) (node (lf 1044936279761125512) (lf 1597456) (lf 9002947946860493013028) (lf 1044936279761125512)) (node (lf 11953940561512599404548) (lf 1135030264486920288) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990819) (lf 6715398563727063498796) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 141303956119745) (lf 1130538761970434152) (lf 13624270987)) (node (lf 16174817453) (lf 622627) (lf 9076897092324469669996) (lf 16174817453)) (node (lf 14027382927) (lf 105558217064464) (lf 14027382927) (lf 14027382927)) (node (lf 136905372803273) (lf 1008905279020564532) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10537312403) (lf 3211559) (lf 6124985643284297842702) (lf 10537312403)) (node (lf 135802102669463) (lf 1134996726899245086) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 131953073193006) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114718439) (lf 9298276029010826690656) (lf 17114718439) (lf 17114718439))) (node (node (lf 15100797085) (lf 3359067) (lf 9002947934765865107470) (lf 15100797085)) (node (lf 4094074925) (lf 1116992774085738550) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 774704902915325980) (lf 8389369933) (lf 8389369933)) (node (lf 2023543) (lf 140747891392526) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9463472261) (lf 68727329366077) (lf 1130538758749208632) (lf 9463472261)) (node (lf 59926403915789) (lf 13423108112) (lf 1153035864956862502) (lf 59926403915789)) (node (lf 15503909063) (lf 11543085072) (lf 15503909063) (lf 15503909063)) (node (lf 15638241445) (lf 9150548925446248644652) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293049483) (lf 3326211) (lf 140754334629998) (lf 95118293049483)) (node (lf 29140480991253) (lf 16644333688) (lf 29140480991253) (lf 29140480991253)) (node (lf 1071978770662473870) (lf 1144050653250650128) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722712141) (lf 1008906378532192310) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 100615985488019) (lf 3424565) (lf 8781325797102559870990) (lf 100615985488019)) (node (lf 66524279136309) (lf 1008913530458210348) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002144061472918) (lf 12214435894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303419363561) (lf 1130504670667014152) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1400995) (lf 3342691) (lf 7674584206371291693076) (lf 1400995)) (node (lf 9298023808193998979228) (lf 1135014321366990912) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321431) (lf 1008892084881031196) (lf 15101321431) (lf 15101321431)) (node (lf 140204444672231) (lf 140754333892628) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 2617368583) (lf 69826975227967) (lf 140750642700356) (lf 2617368583)) (node (lf 1433647) (lf 136352529055760) (lf 1153051259327840312) (lf 1433647)) (node (lf 114912455598217) (lf 1134992876326060048) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798663) (lf 1008916279371497518) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961448981879698046982) (lf 3162383) (lf 9076861008551869251592) (lf 9961448981879698046982)) (node (lf 101716973625493) (lf 864780749122306076) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 94568603549726) (lf 14430134419) (lf 14430134419)) (node (lf 139104127639725) (lf 8855446067257749012544) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1286299) (lf 3473729) (lf 7231871352502177021966) (lf 1286299)) (node (lf 16711688377) (lf 1008901984982138926) (lf 16711688377) (lf 16711688377)) (node (lf 16711885001) (lf 14362935382) (lf 16711885001) (lf 16711885001)) (node (lf 7986896947) (lf 1130493675819008012) (lf 7986896947) (lf 7986896947))) (node (node (lf 8412526040113556504708) (lf 3506545) (lf 1153022669743390742) (lf 8412526040113556504708)) (node (lf 12819292335) (lf 123151745384515) (lf 12819292335) (lf 12819292335)) (node (lf 15101321433) (lf 7895990176750040891422) (lf 15101321433) (lf 15101321433)) (node (lf 9372063017957162926262) (lf 140747891458070) (lf 9372063017957162926262) (lf 9372063017957162926262))))) (node (node (node (node (lf 548883) (lf 141303956299993) (lf 140754334023716) (lf 548883)) (node (lf 1368201) (lf 3359103) (lf 6789149506826970382372) (lf 1368201)) (node (lf 17248559289) (lf 1117010363385823299) (lf 17248559289) (lf 17248559289)) (node (lf 1925349) (lf 8855401012569777553438) (lf 1925349) (lf 1925349))) (node (node (lf 145136138895364) (lf 141304358969537) (lf 1130531064315183192) (lf 145136138895364)) (node (lf 131403384971431) (lf 12080144436) (lf 9076770976141740277840) (lf 131403384971431)) (node (lf 51132727140365) (lf 1080959575597105168) (lf 51132727140365) (lf 51132727140365)) (node (lf 1621361843598311524) (lf 9150404814656219037748) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 12013707411) (lf 3408159) (lf 8707836057283482812428) (lf 12013707411)) (node (lf 65425170161703) (lf 109962102816798) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098999269854691476) (lf 123156845821996) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 13503521126143666995246) (lf 1117015860944044108) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10551960965571011592206) (lf 3539277) (lf 8560172033800502018062) (lf 10551960965571011592206)) (node (lf 2056383) (lf 1116999922052169780) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 136355548954736) (lf 2056415) (lf 2056415)) (node (lf 16443662517) (lf 747682759824424974) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 7158066364012550996100) (lf 9187586568371679461560) (lf 140754334040102) (lf 7158066364012550996100)) (node (lf 7181017131) (lf 86865915133968) (lf 1153051257985663012) (lf 7181017131)) (node (lf 125907571875973) (lf 1135039058432458864) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852597349) (lf 9371729710346070769708) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740152582155) (lf 9482770506747171569856) (lf 1099008061853302892) (lf 24740152582155)) (node (lf 3691421747) (lf 14362001443) (lf 3691421747) (lf 3691421747)) (node (lf 16040681671) (lf 13422395408) (lf 16040681671) (lf 16040681671)) (node (lf 9150666052579048063176) (lf 9150593965840568942644) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12147990677) (lf 3326247) (lf 7969660050658608447502) (lf 12147990677)) (node (lf 105015642742935) (lf 1144021518340046878) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 100067638165556) (lf 135804250415255) (lf 135804250415255)) (node (lf 9372026984762366017710) (lf 138003205521435) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 15033680028) (lf 3539291) (lf 9076770939857856561166) (lf 15033680028)) (node (lf 8389107757) (lf 109964250579008) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 9297933718055750565916) (lf 16980386013) (lf 16980386013)) (node (lf 69827109511223) (lf 1130493676355878932) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 10000375941) (lf 14020088513050138345532) (lf 1130512371275055172) (lf 10000375941)) (node (lf 11068532865973856059404) (lf 5100822544) (lf 1153029269094957112) (lf 11068532865973856059404)) (node (lf 114912455614661) (lf 12885426192) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 9371954890327439704108) (lf 16443547845) (lf 16443547845))) (node (node (lf 94567463469188) (lf 3482023) (lf 140754334695542) (lf 94567463469188)) (node (lf 64325255864357) (lf 16912769148) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843418129) (lf 95667980976156) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722662989) (lf 9150593966940080570422) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 118208171532423) (lf 3211577) (lf 6125057700878335901710) (lf 118208171532423)) (node (lf 1405189058262908980) (lf 1116987276527599660) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 189122443157590) (lf 136351656640566) (lf 189122443157590) (lf 189122443157590)) (node (lf 141303419347177) (lf 1130517864806744072) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 55528894341157) (lf 3309929) (lf 1153022669609173012) (lf 55528894341157)) (node (lf 4362592287) (lf 13423370316) (lf 4362592287) (lf 4362592287)) (node (lf 1827031) (lf 9150548916650155622428) (lf 1827031) (lf 1827031)) (node (lf 136905775440055) (lf 828747553654112278) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 4765048839) (lf 14093884496544365527102) (lf 1130522267014070342) (lf 4765048839)) (node (lf 61026049777679) (lf 139648916504592) (lf 1153056756886061112) (lf 61026049777679)) (node (lf 128107132035209) (lf 109961766223888) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 1080959575597350958) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911367) (lf 3457297) (lf 6789041407241773760524) (lf 96217938911367)) (node (lf 134702322458773) (lf 963856087935901724) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564352149) (lf 105563719991326) (lf 14564352149) (lf 14564352149)) (node (lf 139104127590573) (lf 123158724870220) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1286173) (lf 3178821) (lf 8560036925811680657422) (lf 1286173)) (node (lf 499755) (lf 1144009973803499566) (lf 499755) (lf 499755)) (node (lf 761931) (lf 17047289982) (lf 761931) (lf 761931)) (node (lf 16577880275) (lf 1130511268005314572) (lf 16577880275) (lf 16577880275))) (node (node (lf 10846928735012479320070) (lf 3277175) (lf 7969885235038023893014) (lf 10846928735012479320070)) (node (lf 17114325167) (lf 131954482479180) (lf 17114325167) (lf 17114325167)) (node (lf 15101305041) (lf 810734799445983262) (lf 15101305041) (lf 15101305041)) (node (lf 66528440393817) (lf 1130494776941264932) (lf 66528440393817) (lf 66528440393817))))) (node (node (node (node (lf 1204357) (lf 136905775325369) (lf 891803996086911014) (lf 1204357)) (node (lf 1515685) (lf 3473791) (lf 9076626836764408348708) (lf 1515685)) (node (lf 581699) (lf 1144031961552699459) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 8855446048566051340318) (lf 1925351) (lf 1925351))) (node (node (lf 109960357789828) (lf 141304224751857) (lf 1130537661385048152) (lf 109960357789828)) (node (lf 1433773) (lf 13087719478) (lf 1153049061915164752) (lf 1433773)) (node (lf 100344237589254090412032012) (lf 109963242799120) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789404873) (lf 9371810779537410097204) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7748434236364146507923) (lf 3522847) (lf 1153049057351761932) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 107212987531294) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 139649520484396) (lf 1761367) (lf 1761367)) (node (lf 140203907735783) (lf 8855446079352376918102) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671546511) (lf 3424599) (lf 7969885230639977381902) (lf 10671546511)) (node (lf 2056363) (lf 109963377926198) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 139654620758136) (lf 1728667) (lf 1728667)) (node (lf 16712114405) (lf 891797947900542990) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 2483101701) (lf 1024123) (lf 1130522266074546232) (lf 2483101701)) (node (lf 11611234443) (lf 95668450738192) (lf 8781478932684030279718) (lf 11611234443)) (node (lf 1468229559387742274) (lf 1144046255204073539) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 7315693637) (lf 8264961094718503436332) (lf 7315693637) (lf 7315693637))) (node (node (lf 42332338626565) (lf 3162371) (lf 1108015258960576620) (lf 42332338626565)) (node (lf 12148170899) (lf 15033172003) (lf 12148170899) (lf 12148170899)) (node (lf 14966907023) (lf 139651399532560) (lf 14966907023) (lf 14966907023)) (node (lf 16040960235) (lf 9372026952319524274228) (lf 16040960235) (lf 16040960235))) (node (node (lf 47830836371475) (lf 3457325) (lf 6124994650483552600078) (lf 47830836371475)) (node (lf 7010591510958326464662) (lf 864785697394393132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 117659824472116) (lf 135804653068487) (lf 135804653068487)) (node (lf 62129856913489) (lf 698134917183275016) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15033958556) (lf 3440993) (lf 9076842997451894620174) (lf 15033958556)) (node (lf 12953559197) (lf 963875879145463872) (lf 12953559197) (lf 12953559197)) (node (lf 16980353181) (lf 810733699934355484) (lf 16980353181) (lf 16980353181)) (node (lf 69826975162455) (lf 1130504671472320532) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 13221666949) (lf 141304224522429) (lf 1130522266879852612) (lf 13221666949)) (node (lf 15906218155) (lf 117660831105040) (lf 8560226100085774745656) (lf 15906218155)) (node (lf 119311039013063) (lf 15033171984) (lf 119311039013063) (lf 119311039013063)) (node (lf 1892455) (lf 8264952088618760306734) (lf 1892455) (lf 1892455))) (node (node (lf 17043571204107) (lf 3178761) (lf 1153003977105915912) (lf 17043571204107)) (node (lf 93091568025198314593337364) (lf 17046683715) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948553) (lf 13423050780) (lf 16174948553) (lf 16174948553)) (node (lf 62129722466349) (lf 9372026953419035902006) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 963857191810515078) (lf 3391803) (lf 7674584203072756809742) (lf 963857191810515078)) (node (lf 12416639157) (lf 1144021519279570988) (lf 12416639157) (lf 12416639157)) (node (lf 15101272279) (lf 12885524544) (lf 15101272279) (lf 15101272279)) (node (lf 16175177937) (lf 1130533257969762312) (lf 16175177937) (lf 16175177937))) (node (node (lf 10773348927598900822020) (lf 3211631) (lf 7305649325995941199894) (lf 10773348927598900822020)) (node (lf 8523341879) (lf 136352864952440) (lf 8523341879) (lf 8523341879)) (node (lf 1826975) (lf 6420241643651337650206) (lf 1826975) (lf 1826975)) (node (lf 140204310323415) (lf 1130517865746268182) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13355786375) (lf 140204310388959) (lf 1130534361642156102) (lf 13355786375)) (node (lf 11142328850567594852366) (lf 10469531676) (lf 9076734940747651481668) (lf 11142328850567594852366)) (node (lf 8560226109437932765320) (lf 1134993975837704208) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911047) (lf 9150548926545760272430) (lf 16040911047) (lf 16040911047))) (node (node (lf 9346855575561) (lf 3277077) (lf 7674584201973245181964) (lf 9346855575561)) (node (lf 9002839869819446395028) (lf 1134996726765027356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832836805) (lf 123155906297886) (lf 14832836805) (lf 14832836805)) (node (lf 1135039063399415980) (lf 139651399532620) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10478164998020038606868) (lf 3293509) (lf 1153012773601722382) (lf 10478164998020038606868)) (node (lf 516123) (lf 109963243708468) (lf 516123) (lf 516123)) (node (lf 778315) (lf 16643981388) (lf 778315) (lf 778315)) (node (lf 2007157) (lf 1130531059214909452) (lf 2007157) (lf 2007157))) (node (node (lf 12282355879) (lf 3424633) (lf 9002902903167637831702) (lf 12282355879)) (node (lf 1441187619047702584) (lf 138549404860492) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248821465) (lf 8264961087021922041886) (lf 17248821465) (lf 17248821465)) (node (lf 66528440164409) (lf 891802896575283236) (lf 66528440164409) (lf 66528440164409))))) (node (node (node (node (lf 1204359) (lf 136905641238745) (lf 1130522264866586662) (lf 1204359)) (node (lf 1515657) (lf 123156241842243) (lf 7969930278730879074340) (lf 1515657)) (node (lf 1630403) (lf 1080987068958376032) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 9150666011339979096094) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 141304224686273) (lf 1062977065811017832) (lf 9597722763)) (node (lf 1974447) (lf 13087801408) (lf 9076861052532334362712) (lf 1974447)) (node (lf 14027415751) (lf 109963377033232) (lf 14027415751) (lf 14027415751)) (node (lf 136905372803301) (lf 1080973873812209716) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10182836931262867980292) (lf 3260709) (lf 9076870017950147264524) (lf 10182836931262867980292)) (node (lf 105015777091735) (lf 1080953531370700830) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426781003799) (lf 13423198254) (lf 65426781003799) (lf 65426781003799)) (node (lf 16175194287) (lf 9298239994716249522262) (lf 16175194287) (lf 16175194287))) (node (node (lf 14966579343) (lf 3211609) (lf 9076689875064563744782) (lf 14966579343)) (node (lf 4362575925) (lf 1008906383028650038) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 8855148809891132719132) (lf 1810525) (lf 1810525)) (node (lf 139104664461493) (lf 1130531059349127182) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630618117) (lf 2089211) (lf 1130534360702631992) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 100066497314832) (lf 7969930279830390702118) (lf 8633859947400709554314)) (node (lf 12027736550504384708614) (lf 1144052854756982908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778560549) (lf 1117002670294368300) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217805837) (lf 3260675) (lf 140753327054956) (lf 42334217805837)) (node (lf 8929043885775664726162) (lf 16107044899) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 999913480043151502) (lf 139646433067024) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16040943787) (lf 1080973873946427446) (lf 16040943787) (lf 16040943787))) (node (node (lf 47832447049751) (lf 3408175) (lf 7674521152677973508110) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 963864889196724268) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 138550545711156) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1657386792662138960) (lf 1130484879457419272) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 352291) (lf 3539297) (lf 9076870019049658892302) (lf 352291)) (node (lf 16980091061) (lf 1080969471201927232) (lf 16980091061) (lf 16980091061)) (node (lf 6510338079) (lf 7896026204447548293148) (lf 6510338079) (lf 6510338079)) (node (lf 113038991888536552793096246) (lf 1062934734143586324) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 1006706695) (lf 9445872513900345000124) (lf 1130534361507938372) (lf 1006706695)) (node (lf 12684992653) (lf 131948912074768) (lf 1153035866164822072) (lf 12684992653)) (node (lf 119310502125705) (lf 17046683664) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274535) (lf 9150404811357684154414) (lf 7047274535) (lf 7047274535))) (node (node (lf 25840603750407) (lf 3326217) (lf 1153030365385375752) (lf 25840603750407)) (node (lf 134702322573477) (lf 878296495806578716) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761491) (lf 131951865233436) (lf 1761491) (lf 1761491)) (node (lf 110016824881924623630630988) (lf 1144024269400817728) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7896026205551422750854) (lf 3350935) (lf 8781388847497343172622) (lf 7896026205551422750854)) (node (lf 16711622839) (lf 95668450983982) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930391) (lf 136352327729216) (lf 136904298930391) (lf 136904298930391)) (node (lf 17248952529) (lf 140754333794312) (lf 17248952529) (lf 17248952529))) (node (node (lf 15369412773) (lf 3375473) (lf 7674593214670058078230) (lf 15369412773)) (node (lf 12953575607) (lf 139651399835774) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348696) (lf 8855211861385427648542) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9372063017957968363734) (lf 1130533258909286422) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 11208417415) (lf 9445881521099197104318) (lf 1130522267685158992) (lf 11208417415)) (node (lf 16040452267) (lf 13087522846) (lf 8560226107782356140102) (lf 16040452267)) (node (lf 1663051) (lf 109962705862672) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 9150593962542034059310) (lf 15503777959) (lf 15503777959))) (node (node (lf 1224988445433233416) (lf 3293463) (lf 8707691942095406694412) (lf 1224988445433233416)) (node (lf 31339772796967) (lf 774708756708950046) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564237461) (lf 139648580960286) (lf 14564237461) (lf 14564237461)) (node (lf 69826572574827) (lf 1144046260170244208) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12684861589) (lf 3260743) (lf 7969822180245194080270) (lf 12684861589)) (node (lf 1564861) (lf 963869287243235380) (lf 1564861) (lf 1564861)) (node (lf 104576584825608356753915930) (lf 131955757547606) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528306044981) (lf 1130538755796418572) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 15503515783) (lf 3219847) (lf 8560226081394077073430) (lf 15503515783)) (node (lf 175926223028280) (lf 139646433067075) (lf 175926223028280) (lf 175926223028280)) (node (lf 942181) (lf 963880282023968798) (lf 942181) (lf 942181)) (node (lf 66527500640313) (lf 1130522264732368932) (lf 66527500640313) (lf 66527500640313)))))))
set_option maxRecDepth 524288 in
private def p41284 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45a40e282050cfa19e43398207041a467c8ce919922aa453c8bd512780ba0bf4140913101fa018c02f9323224e45aa898c19702aa009407a512780ba0bf41409323083e018c02f84a71f22449c296845702ba359c22681990336129433d888122ea1eec6b7512780ba129c02f8063264644c4206916d044245bc8bb9127021a056c29e91750fe64d129a8c7071add4d1600680010c62196c8ac5343917625c4214533fa3ba0714102867d0cf219cc103820d23f247d48f891d7229e478a89bc4a7226d47264ff891aa29f1fd49a9513180c6017c02e841f2646127c25384a5094645b47c88f8f22ca45c49a2916f0eba11649a84f978a2e1542140c0fd00c2018c032805f053a3e5c9a39131094e129425191371f0e451c14081a3036a0844103820d0bea450c89a913926b645027cbc2fd053a03f4031806500be3e5c99f80fd0156018c02f805d09560a14141867f229e46942968211040e08348d1915722fa4d4c3f587f50ff646a48d3876b0fc912ae80d84ab22d5453e07e805f050a0a0c8d291a10422081c10691a322ae4d6c8be4f9785fa0a74055806300ca017c02e914f094207141428283239246747cb85f5036e06d42eb84c708421614242848726ba11ac8cc9343031204340ad802f0ac24d7c095836922f54d0e1e283c126854d7614f84dca687135c23586f72332466c24987331ae9128680b84a122d14726032805f050a0a0c9ae919ca29f0a7417e80ab00ba127c251914f0bea14b40db815b02ce16d4089810d2691453e25184a7093e0bf414e806300be01748e48f911f1e453c893810d02b614cc2ce85ef030206da8a7c06300be45dc8b78459052e086c1108d09229e459405e9342a393128c253849f083e0bf414e80ab00be01740e2827b052e08348979335021a05a40ad80a9088214cc0178d551a1202e466b81810256167469983451f2544be02e820d04220a5c33f84a7083e017c8e4844d1a1214f405e912ea3930174106827b0502128c24f80ab09aa472422081b702d2056c08881132692161c0c3839aa6c30b041b4535f80c6019402f91690a5e467c3fa9353040e45529aec06300ca017c8b491970422081c106919922aa45ec9adc7ff26a54d662ed8552a2ef018c02f800d00120004318842912ea230447b812102de06dc2fc91768957065c25b84b1036a06b40ae93350b6214cc9a444a1832e128425581b5035a055499a85b102264d229abc52d08ae11329aac10f073545263fa87fb0ffe452c8a491410ed614ac3f253538cb218c400580012642248e34780bd13a20754464c8c912454d46338844d0a6616749a7c5ef09b948460b680a8a393135421280ab00c60194043800d001200040d9816f269e11e410891c9024223dc4608975085218fc908534f82ce018c02f805d093e129c25284a3088211640af811102264d242c38187269a45948b6916f268a45c29a6c28104f60e6a9a2c00d000218c432c87ff22b14cfe8ca828324754cf631891598d1e4c142144dab817602f46d55131a27a0a0c8ee512f840e0a14898933d22fe44bc9a19158a2634d148c0934322614cf699e91bf267e46129a5c9db13414d262ce838703114c4e989890ca68f44fc14191dea423116410d9210a68b0a0c103821122b54d0e166930aa6634cc44865341921a23544d985e0a67f1ffc990533d8fe6196c983513b850644ea99dc83f040a19e433e8880a673071410253378222055299ac10d02a94cce67781a719a94cc650889b2a65f04b4093802ea65b187c3d2532b835206ac6655329a62a1782993c83f0baa1cb443f5325834a333a991c1c50cfe0812990c659260d4c664ed88f68dbf00340008637084e4c6436f49d393da274a98fc3bf263b20f4430531b93fe25c298cc9d313da25ca4c9c9b31422264a98bc905136924d65028934a62b4b044da5313942228024ccc9bd13314c464668996a61f33fc986cd63034a3392985c00d0016000431f842703ae4c264bb89b1124121ee41f887aa60f00340008631084e1a3c982c97113fe272a981c77d07562132980c6b70de5277e4ef873c928f251c4fc8a06a5ff190c3d286190d5d13d627a859ca5fb24245054a0f8cea1f824efca0f1422277a4f1c73d119f233c4f152e7875a4b9a97dd2b714014bce1d492f2a5f31df469952f786820e4414a52f5838e07241cd52d7906e4b5a979c8370b561df442652d987964b62978c8cf11de0402977c963120b281448252eda5ba0fe2478c9690202234646888f0928b28144a252eb8842108c2ce4a479496291c01752c3a5861d02974c6d5049d4b9e2d586d5109d4b9615a92e3846a0eec1cd52e182c616ac0bb52df906e0d2c3be83f910964b769608962a5b70dec18b52d9855e0c5a96bc5ab10994b5648c92d393fa2492968d2b307fd4b3e50d896b87f2234e469896aa59b21bc50b894193ca2502965c27713be24f6508893ca593137c28752c783ba089a962c73d109e4b0e4f092c1940a280a95fc165079e0ff40c992bd92c24aee508890ca573286448ac9bd12294ade5088a0ea56b0ff4959ca0f14222582958c3cd255f0e8c0b183fd017225a40bc890991a22422956c163017205e4722c101190b241450288ec8803100472280bb1909100605c80bf19750ffe200836b07fd17960b285bf079e06422f1c5e50ada178a955c4850979) (ReplayFast.packedGroup 6 0x6b426c83c105550a36052828d01e9128e3df85ff0d1d001e0c380fd00c6017c02e80070946406c8b5901d095614b429e84f7247e49143fb87f32466088492044ab832e22f40ae815707ce09f40888113073612c425b84090956167227bc197203a406c29c853d0a6613dc22084b1097235146b5859d24861aa42558d6907be0a7414393511a3d13de299853d0a5a14e40cb8441096235146b5859d06be20c420984ab836a16c40d644a3800e018c02f805d094e128c3f584ab11aa45bc27b916d0bea115c2b544f78fd61fcc3ff87f922ea45948b9867b0ed60c9c3f244ab8a5a14f48b691750fee1fcc8b2822122dd128e02f8063000e129c7c78f9100ba248c46a916f093e129425191710cb212ac8b68f8b22ce13ac27b859c8957129c02f800700c612948b884a3093e017449188d522de3e3c7c8841f030e152c7ce9167089e11346a28d6b0cf612ac1af882f09e216727cec6591f170034000933c9247017c0318007094e3e3c7c881870a7214cc24f84410b3a35142f78151036a0aa426e490d857a0e6a46ac41f08b219c422640c5856a0ce2003c41f01fa017c02e800b000219fc003892306460cd47c58211040e2354296844d08a222f48be91a92346455c8c587f5018922f60cb88bd01e9235602e8f8b040e084449183350646001c07e806100be002c0008f8911aa45f48d491a322ae196c319868f139622ec48d81d703aa0b3c16680bd234e44b49838509231523560cb80f5004a055c2208cf11a3e35ac0b283d910620634209890d036a355446a889912c235b47cac3a507f93e2e0fb89229f133e2492a92570fe649727c4cf8925161fdc94a4f898ffe1fd4947494fa392253a491c18700ba4c8c472c2971a0a02f46a348bd804a055a293c9fd1391100646089a10aa10606004800122ee0d3a003c67f083e017c02e84a7000e06049918323066a0844103849f09461004226852d0a66054425088311ad6149c7d28fa309561672200c4a500ba002c0008457089e110426b9179231e46348c9915323221ffc32d86331f2a1a3c16689cb225222ec086891b02ae07542008241055506060fb800700be01740c0488182ce4d22003c4a70cfe107c0c3805f00ba002c0008881089a129426a84d708ae11647c4932306460cd41978329040e405c2938007236a457c062c6310cb6248c98340078a4e19847c5915b000e104c8dc40078c7e3e7c7ce800b000e000415581b704820f040b781d50736247412b88bd2366239424980c48803104c0d282a3106210046704f8b8c624c849a9868f09263e347c5915d22a22734460895106a20fd415581b704ae0f041cd5017a36e46bc8c291bf26b645827c4c1f70cfe017420f8881089a115c14e912f1f0f04340ad4881894e061c02f805d0a5a14f4220888126460c8c0a88211094220c46b58527236e46bc3ff9184910311040fb8d448a4f149c8d687f522fd149e3fb87f32301128620985f903690a1e41f88808503276c4a8418785fa03f4055806100c6019402f805d001600041408187050e47b489e91dd05060714102860d0c2e195c33e8673040e08348fc91f123ae478c31987f50d1e272c45d891b03aa0904123919723e50a1e17e806100c6017c02e828723be4d1c991428785fa0184031805f226e02a620f806100be01740e2867f264644ec227844d093e129c25284a31f123e1c8a3827b0422081c106829f0152450c89a9139269e16742738527005e450402b8f95059a44920c3c2fd01fa018c032805f00ba061c143919524760a0c8984287830e0bf4031806500be017489591692262018c03281872256017c17e80ab00ba45a413e8287032e406480b9337094210241cd5189883a070c02c802ea257061c17e806500be01740058001038a44ac102860d0c2e195c33e86732312467c8cc8207041a45548bd86330fea1a3c4e588bb1236075412082472336465e3ab86f4a3130174898512b830e0a04032805f05064624142912b08c617d49ae512b80be01948ce82fd00ba465c9af805f00ca465c8ce841d038a01742e784c7090e0844106919922f646848d2802f021a44aa9afc15b021a44ac10691a522f54686032805f00b2015c8aa91a122554696032805f0422081c8cc915523430b347ca517782464d144a74f958016000432c87ff0c6645da0c3c28105fa03f4031805f00ba061c9918f95226245aa7cac2fd2646129c8b38f911f1e113c24f84a309561674299811302b512ae9a78d65054a02f4684418785020bf407e80ab00c6017c02e81871f2a45ac0cb815d09560a649b14f95894e459c227829726bd061e20f828105fa03f402f805d0016000433f8187050a0a0c14b8211040e08348d2918b22fa468c8ab86590c664d8c0ad844d021a114489691a1059a1ffc8bb418785fa0174140805f0303071414b827b094e107c055849f0946061c99a810d02d2056c0548533088200bc684805701723e540c08cd6830f128c24f867f052e0a74253841f01564d8c0ae815b089a05a4088811309aa113c0db8f952692061c9a6536388824d7e68480bd1ac94d164ff88f4a67f27f44ea51778d1e075c8a7d1c91395449e329805908650a0617e806100c6019402e8281224e4cfc07e806100c6017c02e9323226e477a4bbc9b112ed06060c0859ca24f0a0417e806300ca017c02e9131224e)) (q (ReplayFast.packedGroup 6 0x4906296844ca47f06f40f9923da2d2023a91dc65f00d607d2902c76b10161f92901c1bd02120c0c0fa8145240324ac17dc9db11f90bde17d838105ed47fe0b288390b7a0f7443692b9032147f62e784410a7d47e62ea871b10f147de1f79326a3eb0e941cf83a11c6905762c3858107d621f20acc15d003e056237dc7cb01511bde08681308c1f1bec30786f6a3e720dc2d380bd1f461b7412791f1941224de4f28936a3df131425e80a701e924ee4b6893aa3db197434751eb939227f48f4c97b22e1478e402922aa3bf08ac13b51d78ca6079a8e8c4f30b39471604f80caa37f1dac3d251b78ed6193c3d251b5828e044417c8368a3670c8418e839aa35f1b5c26780bd221146b61f483ed0409469e329812f03cd468e1f38336a33346648d391a3251546a60868156a34f466492b51a58c961bea8d1c7fd252546861a28d5aa33f09dc41c92cc9b8f02f46e3511592be2742888c2e10261443688a91110ff6443288ac7ff0ffa44528cec97b10e9466e32e865f247507560dd803d048e07528ccd199251a1fec92a51998ffe1fe492d5197825e0bd28cac09f01e9464e04f80ce8fcf20fc41e88ae8fc74bd41cd8771057d18663f186190fcd46460e2918f8cfa08128c6c4cf0da64a6a8c5ca1b12bb0df44b6895ca30b0c5c50aca15129727e44a551818f621eb46a9517f8cea21cc3f044e989d216d4093850ea2fb1f843ef83350a8145ee0b68167019913862708774a2f30b640985177838e08dc017515f80ca457a8bac30503e945ce0108628a2e319ac43ac41708750a2614488750e5d45be20b806f087945b615a839aa2d707d48b4d2d311ad459e046891b923645964ff88d8a2c34b4c4e4515f882e10ec8aec08d22b725ec8aac9fd11ad3f0e82182cd1f85454e41b92c4a2a31cb407a84bea29718a4420876f0b3945261be896114222552503c5631169280e1e683f89197280c46589b50bbd27de5038801119b23344fb51478b4621228a2c415084d450e20b8436a283246489fc9fd12f544f60dd81d4909720dc425513b80e6025a424c837109144e641b83ab109544de20a8631084d44d612b839aa25f0b34319804103ad44b6318868e929b0d3c49289fd129944ae3d0885ea25317641f8887e81a3034400a80d2a24b1334080506d91f2177a835c83f0ba21f6c43e501b879a3e5280bc79d0f1618a2434c8390f5a21a27d1c3af0dba213a7cec3a50b4616ec7c7c5e111f30ff4430c9bb137a25a22b7c83f07ca172c44a887d0cea0ee42d788610d6e22ea24ec5cb11f1126624c856f0939254641e85b30f26218a491c5a70da64b1247cc83f112a23161f2887e9183121442185d50e4221fc1c586c0917720f442f88610ed61924314487b91b21b7e00888bb117114d601280a302b614d42ce428d8bc221bc0c3d2b71365047e1f78286801718cc0ea4009883e4d5a003c0fd00c2019402f8007001247b489e800b095a47d2005c00700c20024032806323ba08448f880fd23da002c10691e30ffe047c8f791fb0bea1d7c26e411f8fd60184032806323ba08448f887ff0ff647bc8fb91fb0bea118c209875f116a47a4422885323e6124c35987330dbd002e00380610012019403191dd042247c432c800a81530fac43d400b800e0184004806500c6477402f913d050608448f880fd23da061c0058001040e08348eb91e30c661a3c4e589cd1176230448d895103aa0d44120824707ea0aac3ab91f28013001c07e806100c6017c054913f23be19fc10891ff040e08348ec91e500120a3425c9200801318cc20f805d0ffe1fec3fa91fd24064814295844d08a247ac004850123890026005800900020b3498581d70176248408f88c511f10a368ff86590c664794005800126a61a3c8f589cb1176246c0eb82cd059e471428492028153001c030806300be44dc054800700c2017c25384a5228d02a633f800700c2017c02e8211041a02a42539143124644e2054c0a9041a081c1088007030e018402f800b0002129c8a1913522721964319868f1396273445d88c1123625440ea83510482091c1fa82ab0eae4512054c00700c2017c14180a903ee0a32491c41f0ffe1fd48a0914b08ae13de295844c851b1fac33f8211041a450c8a4913881530a0c0fb80070156018402f80a90422081c8a193532269001e07e806300ca017c02e800b0002001c27b919520d641b491d81970506071414680f504220054012848724fe248c9408679040a0c8c19a832f0652081c92892830736487432d87f50c661a3c4e588bb1236075c16082cd23a205fc098492380ba1bf425e85cf02ad239627888d58a06167227bc06300ca001c27b805f22d2065c250923c89ef001c032805f00ba071427b88e5233a0a1433c8211040a4664191833522f6467c32d87f511a92396003806500be13dc4728323066a45ec8cf89230fea08448cc4923800e13dc032805f11ca0cd48cf866103ee2352472c00700ca017c27b818700ba3e3c47289229f1f13dc0e2800700ba3e3c102865711a93e3e0c388e4924708448cc81c5040a19f4106919f0fea45ea46ac06500be08448cc818700160004103820d22aa45ec319868f1396273445d88c1123625440ea83510482091c1fa82ab0eae466a27bc05d032e0a340038065050603d40b684a122620cbc19484f720fa0e6a27bc409036a) (q (ReplayFast.packedGroup 6 0x14442c18514904b01bc41253dda38e485491382f705a234ca21cd2210872088c86c453b8a2e146429d815aa7af4dbc21e53d3a72e45d417e93d324514eee2c9858d0a7d4ea64b889ff00de4eea9cad19522ad4e3602380968873488411084392429199e4fe899d0aa110e69c6843927ae19c420f86670c0617f4108921300c6023c46e89b1125a45d40fa92292752201c226922708a618ec90d538da71a199c21c93e723b24f7491493d7011e23744d8892d22ea4e529eed3d70ce2107c30185fd0a7a1134229921b0c76489c3b587e505fa0cd4909806327b94f9e333843927ae018404788dd136224b49ca86030bfa4f9618181f4a78f10740298432a77f13fc28093c724354e76297832702b147ae133870e8873487403282110442484c90a93d1000a4e4c90f843923b213cc9148825a6e64dbc8ba46678cce47ac4125175837a45d28f5c6670fd61ab434e8211242606f403191eb243a107c22693a927ae023c46c88df11ba27fc4af89b112e2269449681f50cd248a4409939d243d4ea61828303275248a28f5c2112426018c33391eb24524efc497895f13064f0c90f939324794f8e35986e0a6874d0c49353e1863a0c8412f414582120512333c667271b018c9ca46678422484c333921d271a48a49eb923d277f19a40de93bea7bf05f40d652418ce2107c92053dda47a07d2920c45d24814f6e271859c8ccf01949c692290cce00e401a93932436471c90f93730a3225ec28489fd244e26743f78550a7b3105c188928b272e4dbe9b789808ccf4e349148065011e237c4af89830cce21d29d0c063011d4e361089213271a48749d093d7883e00c49d6c039243619142298432a7434eb4031808f11b223744ff89b112e224b49d08063037a19bc0fa86050cca48949cc874924364ece32293b2a7ab173c2ce53d38a5e056a9e7c19723294e36108921300c6088490a938d279e487c0478005087213cc8ec443980c60c0c28d814511fa276c21c53cf84224f3c90953d180c64e0a9e7c06327264e0e9c19170a79b023c46c89ff12e24e6227bc41f0cde117427b53cb8cc621d28aac17d009e03324ead15513a94f2613e8257014a08fa9e3c63b244d4f163e08628a78701949b953c186560cc41cd4a0790a61e94503834d85820fd41a653bf83ea0c149d653bd93fe27043054a0790a6281a412c82524294eee4be917084ab013c0be80a104aa032a9dcc41303694e76338939d083e3e5c22653b7882a10a29dac1bd00c645d6334917481271adc37a40918122000404953b388a61aba9d8c95f27494ebe28b82fd02b54eb61109214a73b114c9ce53ab8cd247ac91453a185fa0c0c9d093a98a7a47629d3c1bd0ce207d433292250e8e21cc35784410fbd2096412922aa74b26942a853a3847a0e6a9d0c671083e11343f284530ed6486c9cf9226a2cb45944b8539f80724d3a9ced21b273710549ccc03908514e5e0de866b03e94e561089212a72700e401a91c709fe486a8b5c1bd060645ac0485391882e06f433581f5087a0bf428b87e4a71f26049b781f2a71b237c4af898322e14dce20b86670a3210f28f5c80d245547a6160834ea33747ac02e937321b201dc039807500e248748ec9213233647a48ab536b89be15228f4d36b243e13f491391e913fa272434787fb2717087c90a536b837a105c28d843d130226c449689cf03e61a3c346826f0fd61cc49b553898bee15aa985d30b125d4e1e18187fb05a24e064a69256a6e7488c02e93810106020403e921323b2455c32f80f721ee4dcc8e38035011e237c46e895f13622744496868f0d1a1fac398873326d748949b5922aa70347ac9c0921d0cba01749c2d349011d4e0e4bd89fd11ae023a9c0d21d010e1a0c009801f006a4a4c8e3817d09fe487c23d938102620d9494a8d6aa703197420b868300ba48543ff91ed139227f44bd843d0a36476403f8226a6ff197c3f5808f2456237c46e895f13622744496868d0e621ccc9b5922484bf097c12a839aa6db4db42b5537da40a489a9bdc29f1ad147ae8f5805d21b2486c9bcc03926ef023c9bac415268623628f5d21b23d6010c01f91c721ee4dce009801d26e305f406651eba43601dc90e8075242601cc8ec919b244601748f5536f936224b29b6c5f7245547ae8f581bd082a1a3c34687eb0e621ccc912922b26d6249c49789ff12be27044b88983084e10f494586c70a2e48a4305867510e61d8c3ef536b837a07d499081f305fa48a413393698cea21cc8bf93678c3e1cba9b2c013003a18b4911936384c2033a9afc62d0d1d4d769a9868ea6b71a3c9abc87526a744fc4e4453b864e48a2279c035238e00e490d929300623ff47fd817d09e6141406680a30b3a14ec8d45351837a197c305534f882a18ec214534991be257c4c188748a8f21cc9154439882e25fc21c45458a8a162c2a3534789be150a99ec061028a001404753278072023a990c31124ad4c2e4af89d10d154b36228868f0c62486a962c40d03594a563ff87f9242a0bac9135293806e00cc87b528f882e10f40a182fb12fd4a3628d8d66a517199c290843ca353066c8d45283a3da0194940c9cf24ff023c92ec9b111b90cfe33d807708990cf619e8389067d496e0239192a25f06ec8975257837a48ea92ac15b002e025a922c1bd060a07d48b08690a48724a4474c9ed11d1) (ReplayFast.packedGroup 6 0x23f628291c68ec723744d8895311be257c4e884390d1e4d7c315862f2446489c3b5922b100a214c3f291e90f491ac69b387de8a0b14148e84667887213e6a0a868e89db109c90f90d9242a10e4341921d09da4764333922909f2089a333c06508721ffc9b985190c0f199c4bd44f9a6ca50b4a1744eda1b24874032842708721a0c23d921f27d6146c90993951cca0a0ca1b442788724364213851726c614ac914852d23b212ac90a820d24264c841888925125627f44ed88d711fa4cf2255c7f5060e2404251c65b0945109e86c8607084e018c1069212884f181c9b190d908721d8c8ec8427095613b4914865b09f2478c8e344f9810210e47c382fd0646484c0de81f5125e257c4e893bf0d1d13b625593630ec64764040860721b210e433d8327240a08347c392272426471c317865f006a1a3c982935089574d8c3b191d90102181c86c84391ffa3fec3f586b12452196c3f6922b244e083490981bd0a02471c27680350cee48942fb84ab0ad6455c228826f243607cc20a8631268513b67fd86070ec647643f584390d6248a491587ed244e103c21393630102107c86c8ffd0bee12ac0da81b722ae13e427685d7033250842ce8183095e121497a8287202e22ba358c7eb26c61d8c8ec80810c0e3ff433d939d064e18649028f8702b6151c894840f06d246d42fb83bd036d109e9b1876323b2020430390d90872236446f88dd273227fc4af89b1242627044b889d1125a06f432f81f505fa3e1c8e3803526a248a496684390f561fb49159227286610e420a8631084e182c34686b10e621b1c9118649280d4d4621c867b27f648142289227243618bc9db52cda86a1a3a3b1d2cd0c0e4d8c20f843911b2237c46e89ff12be26c44e089d1125a4e6490981bd0cbe4c840f9925724520bf440b867b240a18643f292270ec618bc3468547244a09bc380915726a201f420a941108994e6646c89ff12e24d8c20f90d90872020c33f844d08a2486c9c9c4150c624e62303d2150c0e4e4c86c8063242601848ec805d00be455c1418091000e4f3c87b5393a42a181c966d39321b1181e9b1841f21b210e446f860712be0174031806100be274490991d922ae19fc141844d26ca48a432d87f52599181e9b1841f0872237c46e895f1362274449686070102503c914865b0fea45d496692130cfe1132a07c4390cf64feca0792cd0cb2197c912942d2425503e21c942528520bf419a922524261964503c1bd03e9181e46e89b1125a237c4af89d126c6107c21c91d9140e4f9490980830cfe181c22692290cb64b329f2c1bd0cbe4f92303d3630cf6476486c8a0711be257c4e888d913fe107c21c8ffb0106113422892cd2436181430386590072489414284b9096a4c8c8ab83310346503c45c8d2919f6360409b80dd0021281e46e89b112a624b446f895f13a2107c21c87eb0ff61fd49139229245619ec3b5942528520bf491292570cb2484c041844d08a2486c318868d0e621ccc9118649140d50d63179434a7931aec9e4539584ce10e432e841721b2019421e897b13fa235c048808f00620014949928f2337466c0c580db272950de14284c0a86b489c318943389fa486aa18c41728570bf4a159396a85f0a0c260542d850a4d929c7c1bd279609bc9c75363a6c6487221dc43b11bd50ae497843b92be10eaa14c4390fd61fec913922b0ed6509e43987dea7274e4c0475421a1ee4a4c9e6c0f7011910ee4c1843aa6cb01fc0e28335231d4d8e86c80652842023c01a93cd238d466e21c801d26ca4d8c8cd542588721fac3fd87e50ed6489aa11c885055547a617e91e8a8434364032941f91be257c4c18439283b197443a49f38cbe06f40fa892f12be128e4e889f3094524064af88df12024cf2910c06123c648840a2541b82fa04c2a0cc62f0ff247b2a0bd12d0d1e486ca0ac62f2827142491351e3806a023a279c4f3011d27e628d843c9357478c91349978a4615fc4cb89f913555046228921aa81f203c915540d8cba4d5aa05c9c913fa25ec21d54098d721672a03c8530de1445646f91150d19501688a88dea8071cb408f53cd882e13fc9df921b00724f32a00d165011d4ffe497860b12be271a920c081248113be277859ca7fb12dc2ce53fb883e020429e844ca7f31acc387860b13ae27fc4e053f780d6480a9b8c05708650a362de828c898b0b443f8894c898313042c684c4929b0c144a6917491cf27f447349d993da27624f5d1c726e248523c1c92f0f06257c4f553d380de4f4a9d6c04d012d4e9e2ea92ea92ab28444aa837ca6e30bdc91382d10fe234f2910c8fd13b6236a21cd22108724dc411093a6a757184435753a78106484c03e915700ee436404091d900ba004c011801d242a4e9c9d593aca7eb1a8c31453ad860606f40fa892513fa235c9d6808ea74f484c90a91d906064fd43348665245248943a493b3243600e404788d911ba27fc4d88971125a4d3c913922b0c861dac9d353b38ce24eca9fac303037a19c48b581f501ee249487b89fd11ae023c01c80352436471c322845302fa1abc15280caa6e348849b88438a7e70eec17c53f18b9217ea9b8c223243a084402e90d92426004c00e9383006a4a4c9b891c6a7d7146c9f553ef806a4e0a9f5c41727d54fb61df82f0a7d719ac9eb93e986064e5a9f3c049012d1456429922a8a23)))) (q (q (ReplayFast.packedGroup 6 0x109c90d86310852484c21c865d095648a427691ed0d1a1fac398922b0bee104c0da88b3032e21cc8ab938f244913b6a06843889571fd48ba84a3a2c21a3a214c20f0009109e00284fd08d24f72195d3570d19044e8e39215243a00140898181841e484a0a1d3530d19044e21c841727ca4e1c493922713fe13f44b8921b0c62010c21440d38b261522051c8272711001686c84a32426018c21c84a32426197c0c081130146145c213921f21b20cac25591c7000a476429e8081245227cc17e933501a6486c33389cd139e276c4d889a111ba10340cb9157284205f49ac81b681a710e420a863100724562002c4ab238e4364213921f014606042519213065610e432f80d3243613e425591c708724364213921f0146060425192130656197c069921b00ae06f428b89c9139e27f44d888fb124a23740f9808f0122099c00292932336050a255d0d9084e487c05181810946484c19591e311be257c28b93a48657145c21c87eb0fe61fe49149227245614f43b591d90656471c94a8509243618c401c937f2446192442987a489470834089432b8ed610e401a91e32442042446c88df05fa27fc4af917f12e223d44e892250cb2081490d832b244618b4399868c8657214c8db82c10245081620a8631085106060518517084e487c86c8439243a105c32e8065087a26044bd89b113fa273c46b941909da489a089c0a30a2e109c90f90d9087248543ff811303020174031806100be484c8ec9157038a19fc29e82832452081417e81510946257c46f8091000e465487b4181a42a044c213921f21b210e43ff80a30a2e0604195853d2452196c069921b0cce100620089cc8657485408984390d060cac04182268657028c21c8427243e48543ff811321b247641959229095619ec298853703023ff47fd84f109e617f432c865f0d2648949098731050a08143e887db0e5e1afc35e93c10b3a48ac2048857115913ce21c80d30cce486a278c11308724364213921f23b20cac914867b0ffe028c28b89c9139a273c4fe89db136223ec49289a111ba4f942a9808f267a484c2ed800525260bf4102814302fa0a740c581b2895710e4341843b838a089a0c0d215084e487c86c84390ffe028c28b91c723c64ec446f4113884e487c86c84390ffe028c28b8683243a11ec20b865d00ca10f4069898112f6486c4d889fd139e235c347808f0c564f1c94940a3a1b210e40518181087612ac914865b022613c4040820d1f0e484c17e81bd00c607d4497895f13a2505a278c113087212ac914865b0302109c90f90d9243a01949b989811362273c89694192826486a089c0a321b208349098063030210e486c8427243e471c25592290cb6034c90d91e311be257c4e8868f26be488c34887310c5e489c27890f70c0623744d8892d014610ec279921d041a484c0fa82fd0c0223644ff88b9010200d47fe8ffb02b6056408381130bae004404c915709622352278c51509e113ce032937322b6478a255c43b014643647fe8ffb064e12ac8e3810d1f0e056400e801300ba020403c8199243a455ca0f942102fa45e412f80ca8957028c21d83270302436421c84ab243a19ec902820d244e484c317865f00c61a3ca0291e289570194a0f91e2887710e48ec80a30876484c0c0865f21b2109c90f806101a6486c25591e3238e023c9498667139a276c4d084f28a8f4bbc1fb44f3881a05f40db85db0aa912ae21c865f11be23744af89b113a224b434793210c5e48a425592268877083405141818146109c90f90d908721fac3f987f92452489c915876b0302484c32f806309e64764193920522fe19ec912921d271e105c8ab80791f0e471c21d91e289e710e43f992290ff2489c0c0921300c612ac276d1e3011e471c01c8509243512ae21c81812426197c46f88dd12be26c44c1892d24ae0bf4902867b243a0cc620b89f8830319f41929204814710e434180a3044d034e01c92812259028e27680d30102107c21390d908721a0c7fe8ffb0cfe113423e80a300be455c25b84b111fa034c276867f0102071486c80a300be455c141820505fa107c25884b708721a0c213844d08fa487c90a87ff1ffa3fec0c082d111ca489a051c4390d06109c27680d30102107c33f844d08fa071486c8ffd1ff60cc48f1808f238e00c4949810d005e46a40518504866310e41988683084e13b40698081083e19fc226847d243e48543ff88df12be10e4914865b13a21a3c31792270d221cc49af92230c5626947fe8ffb2456104c25544f184c24692255c8530a0613c42aa86f10bb61ae445885d50b390cc621c842709da034c040867f243e436490a87ff26ca50b4141922522ae196402f876309e5034e213921f21b2485421c868323b20cac91480d3044d0cae28e84aa81a710e4341842709da020c20f867f089a11f40e290d923b2018490f92150ffe3ff47fd854723c6023c8e3929304aa034c33385fd0cb21a4c9128731050a463c198832b2782097c20482aa81a7436421391d900c2151c8f191c7242a023c9498031139a276c4d080d28d63104c0db40d38872487c3ff85550bb605f40db82a301a5151e21c8683084e13b4041841f0cfe113423e81c5243e48543ff8ffd1ff6237c46e895f136227444a987630bfa196434992250e620a1425a84af231e0bf42a3834f0d6248ac402922705a2) (q (ReplayFast.packedGroup 6 0x15346b34f8b8c621a32732c8e514234dbc47e4a05891a44da4ffc64b086527f63518813103e1dd431449f98b16164c25f49f381ca490c0f949ef930627b642b81f293cb16044f24011a63200424f5c67f089927a6338844c93cb161425f49db80de4e4229ac01d0a69274620e9370938f19f48be49c580da4a3a4e1c07924a9270632f9244937b018c91f49bb8386469a491c837124526c61d692ac91ab013c46a44ab8cbe12aa4d7c663271d2536031894c935b0ebc8f949ab80f244c245ec079117926a60e2933a934f0ebc97444c580c613124d2c06f27b1268e20b928a934301bc9f4499f821e4442144c74b0511002e0dd800a933b20dc7d1456f907a44aa24ec56f093921a62e0886893234cac999417782c605da0c6c1650319064e0b2819290a320dc42841d38376074a0e8c1bb03a1075e0dd81d682f3058c0bc417b82c605ea0b9c16302e505d60b18174931b0d1496c419582ca06520c8c1650321063e0b2818e83df06f40f741f3837a07ca0f8c1bd03e121ae41c886a90e320e4438486d907221b24c5c83725cd25b641b9302909b20dc426443f882e10fa427c837109d21be41c886e922f25b448b490b92da242a479c96d11e524c64de8930931326f44dd495f937a2632463c95f118d237e4af88de918726c446149859362268a4c0c9b1130123fe4d888fe92f727944c548ef93ca23ba3b4ca050ed124be502892e917f281445f4975940a26224a9ca1112a52526508894892e3276c4f7448393da120a119c9ed0465256e4f6899091c727fc47148b793fa22da3b4c9e90ed1182e4e3860a92b3271430549579386182a2bfc9af0afd254e4d3857e926326b42bf492f935215fa241c98509050df64ad837c924b25641be48bf92ae0df2119c9310465004645f8010916f22dc00848c391860042463c8c70021240603493ca91fb01bc9cb48f78386475a270c84109c1075631c81d491eb20fc8fc48e580de45c2462c83f118900260408008822f05ac08b477590821dd211fc1c7047d21e641f887890fb20fc43e487f907e21fa0c4c1670311079e0e181e68d83210c360485f907a217a42ec83d10b9216e41e885a889b107c22642bf83920afa0d1c1690345218e41e88628ccf0ec496b4433883a10ca2aac5d5280514ee33d93fa8873071c9e4443787d641aa214c83f2251102e0419322867f107489341f58cbe13b2089c39107160ce2002c005243a044c03786668303197420b935d086d041e26f853e800b0cfc08380050fd607d490f852d26d9001621c8107067e060433f93fb2452196c0028073083e1134296921f0a2e102c90d84012259102e083833f0cfe4fec914800500e6107c22685390a5a084c0e284390d063fec7fe804d11ea20bc4f5810d005e121c28241818302484a147c073275906060838005067e01cc21c865f03021a3c4e589ff12e2239404b4181800a10e43178631244e23d490d4107800a117c90f81f5020e06020fac33f08721ffc3f987f9242a48a4913853d0cf60c9c9024107800a115490d84390cbe041c3188f8b0243197c0de84a303e9041e2149213067e001417e8213242a14ec22f922b00e64c8c33f81c508aa486c90f8ffb08723ff4220815b02b2041c0868111235a471c02188dd09da25c44ba865913fe276c912899f11ee0a3c2aa81210736176c0b7840b036d10a617e800508aa486c22f921f0872110422184290ffe1fcc3fc921526fa48a2214c4390cbe0bf4002833f00e6056c08684ed238d0cfe214833e91f7161426148f5809a107c3278432867f001410f833e8d131ccc344414580d606f40a2920124752396002843900620134102921a867f4764909806b067d10f603b8096867f10f490f91d90226107c0028439242a1ffc2149213037a197c181923b125e257c4d289d1225a486c22a85510a2e147419f922891bb010c10248d582fa04c401280ca887b001410f843c8ec7196c2519320887b10e400281130ec648a432d843d242a12ac0c0476388be107c295833e8a7710e43ff853b243d149e32e87630a4e47b245cc64b278d180e1f392e489e3065c07a443da86a10e2089c439087a044c90f87ff09e1044e0898005087a180c9c5485792be24ba301c4390ff61404913453b8fea48a433e852f066a509221ec439243a180c90f81130d0610f46b584730872197420b940b08725064a09443d88724874301921f0cba105c29d91d90a3610f229dc85708724874301921f000a044c32e841700e6043429d843d8c0e10f242bc66708724874301921f0cba105c90a885723b2146c9eb93e490af485490e8603243e10e4333882524520014089865d00e604343b189fd139250644d54763837a105c492897b03ea4ebc21e46678852484a301c113243a10a4909860309e313c490a4603a77e001421c865d0d1e27244fe892527ca4764039810d27a514de20881b48a2b19d4a1344f9a2c21a32089c11309e3087c002411f8ba2047a089d21d0226487c90a91c708721974214921309e2476428d920289e3487c21c865d238e48543ff8429242613b490d8825245213c44fe899d13921a3ca0c935f0c56489c9118f970ed6107421c865d082e50ac0028073087219740ac815b032e00ac8ab938f244a13ce33a86b70c5113c621c865d233913b6021912d084f4c141024113a42a10e490e811323b2) (ReplayFast.packedGroup 6 0xc40018037007200d4916927d23aa194c9a1929926a212dc8dd8207249209bc0729243244112de25884b70a094d6e4dd80caa6a301a487380fb26a246ea9a1c44f278d4b661738130865701a48738065254a13c49508659268600c40298051009e49f491691d50c620cac95284f1254201a487380650cb24b6427892a125521cc4318892d1242010c00592650482103c155820d04ce4884924534380d2439c03292a5268646ec48089831302237c4e7808f086a130427892a100d2439c01b8039006a48b493e91d50ca64f1c23193598a124a7ca0c92a6a68701a48739343006e00d491691d526a305f412d91c4828719640a1534389e24a8403490e700ca4a9432c9384a677128495453338c8a11949e352e78c8a4b3291ec4b127f927a616793428cc7190c40c86ae8a0713f495344f1a54a0844924866500d2439c278911b006648f428192990a6646ec253933a8a7318fc8a245338cca00cc07b92e68a074a9410892490cca0884932821b245a01a487384f1223600cc91e90b9216a03f433192e9266602348b591bb25122364905807d263647244f493390a7214cc258927d0b3a19144e891d5059a075c31e8503254d4d0e31e81d6a6774e14944466380d2439c278911b006648f495280fd011a236498d93390cc649f299cc63f1ff9198e22992890cc64cce01980fd22bd4cae15a833aa6474b5c944494f929e0d3a91ec06921ce018c108924889e34a9410892490cca01a48738063043648b401b84f1247a07cc13791bb094e4c669c19288a2f345e446b523d80d2439c01b923ca5ef17d426e44f1a54a0844924866500d2439c031821b245a00dc110926525324ba48dd809f25ee023c46b92d32526482c03c84f0a5ef01a497b90e6a607065c9ef52f784ce26f2974c66500c603ec973c26f011a4b968b481f2a5b3260443a52d7894e46ea966c4530865238645b88e101854ab628b85f50ad54a568a293050d19010e02182cd03ad4a4e0358303140d4a3e02281d7229e47b2913c043244d4a2e26f93d4a4ab011431f93b7059a48fe4bc88c903ad48ae8bc891886a70b34897894f06a545fe038938c88e318fc89e9309276d11a68c5886a80d348fc234929f00d24754111821f04324a84932922d0cbe44bc8a7922a88d301a48ea917f08d2117c238927d25124a840218631244d48960eb922ca2ff087c932917f2376019c03491d504460864950922d225e18cc020891912424b4c4bb9225276e49f2912d3ad27ca01cc905406980d24a2403b9225253e117c9f34069841e492403493e7043e01cc932833d24160c0c6a2522988264aa2034d225253e11a493e8471254245fc8dd80690cba21d44be898310ae4724318821f043249948f988fd245a0d1c02281d6a44b01248bf91bb2452482c039810d244a4a240348223041e087c10c92a12492499491687ff0c66149a922c5cf0a7d48962a58073041e025c9129248a453152c024820f249248a49448077012e489622a8461244a4a82914c20f043e48a291dc74b255148a62a58133086a151428d924924ca0cf41818d48a44f4ea49db517fa45249f410c922d04464a8410f9265041e49248bf922700924a648ea912f123245e492a522984464a84914820f249248ec2348455253e4a248be922aa47701340388096a453197c91f517f80e2025c111820f25424924914865f223645fc94f922b1396272498d9179140a4a2422d9298a2ff11b422f929922fe4a22914c04724764a64914820f04324924916865f2516491493e528b8c66197c038868d139245e49448455012d48ee03880472476025a92ac4a72511491602286330d1a272c8e4913d0482496a91dc4ad254a196422d846d25124a7c91d9179247f083c924523b939248aa914c04700e2025c39b92a5041e492425c928911ca26044e7865f245249f4234929f2457087c10c9265245a1ffc319868ea4531cdc952820f249212e494488e51302273c32f809f008e18c434792292532116c2369289253e45e43ff891924ca08749168045227a090406752298c621cdc952821f0432499491684b9008a4a247329179068e24640eb522780960124023922d23aa446c5028979119244bc10f9264a44b49f494f86310cbe087c93287ff0d1e272c98d8219245a488e02293b688af114422b927d25321cdc7c552218cbe07ca90fc06323c50a4e149867926714876017814701e93e8e7d18a0489f70fa419d44ef89f613ba8a1c413036525fe4bf9142866301b4198521b834e33ea90ac9371249484e2ef892f1369481615a82f0a4070af42705201847a18a2283c58b0b26130a27ac50709e947e62c8859b097d47ce32e863126b547a62eb81a2a3b3028411f51d79b1e15346bf51d18c86142a8e3c3e9036944de2459136a36b0fac1cd51ad8bb606ba4bfd34b12fd469e0b781b6a34b01ac9f24145862214740a247638c621d8a8cec54d18a9466e8be8692828721d439b8142a31f1dac4028514a2ff4ea4502517d939245e689f88e4a2e318b439c868ca2b318c43ff8120825304a408b51578c5e1fec3474a05807e2812898c5d707d2068a895c71f098144a61818e64a24f0adc08b51118576045a87bc4330c9e143a349c6930bfa1a424e0c7f5138143662ec81a29fef3fdc7fc859ca0d70f9c97b4ffd891a45127fdc8b712dd3e8e9828f8a9f2f))) (q (ReplayFast.packedGroup 6 0x492402f810b251219ac0b8915d09e905c6060864513a1042e32280c101c7015c96640c3880a0e6a060d22923aa01a487392d724ca002492480352376017c25a85fd0c0226f494c80fb0112236446b91c925a607cc503826704d209b417f80c30556090406081d12459030e91d8002818301a487391d5006a002492491bb00be03ec04488db2696235c473913f11b2238c0de90b3216e090412d911b0132030c06086df091a12242478171021649f44ae833f0afe239407192890b8616fc228854f253d26f625a86010bfa475403490e725ae49940049249006a06f48dd805f216642dc912808f137a236446b826704d209b447191c925a60aac503824105fe0744916825b03b2446c04c80f701821b7c0b8811b12aa32544b083fc83a30b340e844b5a3aa01a487380352376017c0478009249212d4950865f194a4a648ea922500d2439c96b9265006a46ec02f80030dfa42cc85b88d911ae497447191c925a6273c8979221140e48b4133826904da0bfc155824104b6446c04c80f7018205c449288cf0e7a1a3225acca525324754912806921ce00d48dd932311b2235c8e492d32676099c25a532380d2439c02f808e896b0024924806921ce46ec02f800303e619ac25a52258e9a000a652d1d500d2439c0049249006a46ec02f800301f6022492e89cf194a1cc43a492a10cbe1a32652d2d724ca0024924806921ce475401a91bb00be03ec04488d725a623648e4932325424cec13381ef227e4c6c4729289276e49f42298ca504360d14912533b8556086c120913d24594c8e03490e723aa00d4004924925ae49948dd805f01f6022492e89cf11ae4b4c46c91c90cbe44bc9108a07245a1a3c13382ab068e0d240ec8c94a5af475411092a124864aa420782212542002492491bb00d2439c02f921f006a49744e7865f0d1e1fac9c1865f11ae4b4c50382fd11b24724952d36103ad490e3199382a41718fc911511580d24e6c873476d87361afe3b682be89eb01a4873805f09e91a46140834e89eb114c88a432b8c660caa278c23f0735128635f823e8013002410892a0801346ec00484a0896b129494444a180d2439c02f8207041348b4072c037011d0026004820724590026001806921ce46ec02f803711b24724106926513d24a9c89791d500124a2485c90b5096a12bc27a400991ae44fca0e40038942492400191bb00120834932400381ca4a9427892a1041248b400186330cb21a3439b929900d2439c02f80652645000e001911b00d2439c4e7925d26da01a487380032236273c92e85032376272495284f125420824916863308ae4b5c94c44a180d2439c95280630006446c29991bb01cb4aa403490e7254a13c4950800322360824916863308ae4a64072920b032e1282004c4f125420824916863301ca482c001911b254a196403490e700be140c22b88d724ba4a6489f89cf12021a3c94487ff0cfe002494f45038066017c9e6420980d2439c001911b006613c4950933b11b24c6c104820524f9082695284f12542140c39b929904124a7c231833e8a07082494f933b24ba273c2814209a67649744e792a509e24a8432c820926e21a42104c06921ce4a94104924900c6000c88d853323764cec46b84f1254244fc9214209a676235c89f84f125424a949c482090e6e4a649c5937d237624049444209a67649744e792a509e24a8432c86910ffe0824932538ba676235c89f84f125424a94921c73724864a629c4d33b24ba273c27892a1254a01a487380652512082493287ff0d261cdc9be9298a677000c88d806921ce4cec9b6c00701214cee072920b00d2439c001911b0066023407e80f7253246ec0cb933a81cb01a48738003223600cc030808f00d2439c030800322364a9427892a10cb2236492e931b139e4db494c873708ae2814348862f24fa4a9c07292650ffe13f494f40e581ca4e0e10b922ca6fb4df493e937f889e0cfa9bec8d9263601a48738003223600cc278820525414dc63ff821724c9140e95284f1254219643468f8b0c5e140c93e536d81ca48b403490e700c2000c88d92a526da46ec299820724914db646b92d7a27e490e95284f125421964253911590ea4a22072c06921ce0184001911b254a13c495086590c66115c94c80e525124d2403490e70006446c0308033011d115e019865901fa1cdc195d1150119039603490e70006446c19584f1254218cc03490e700c2000c88d8033254a196404688d911ae49748e488e7139e002c34682410e624aa425391bb01320394133841305550cae07b92d6800701a4873800300c64924106926500d2439c001805f2376027c0319249038a0184905805d09e24a84921922d0c660cac944841f254a1964141840b243a129c029804f253249f48ea87371f16453c021400389e24a84921922d0c66000c1959289254a196403490e7011e236446b925d23924b4c4e7800b03ae1a3434782410e621cdc94c92a926da492410692650ffe4a7c22b85f309b94db695284f1254219649108a0704ce0d1c155840f24c94d9e027817d0dee48fe160923f276d4d8e20681b6a487000c03490e726c646ec02f808f26c6490c8dd536380a2096c8c9535d8c5e4d4628492a6a48701a4873805f09e24a8495288d725a6081c92484b784de4882001c32b251213c495092a500d2439c85c90b50002) (q (ReplayFast.packedGroup 6 0x2394839808102a922de137866513e503860de88e725a607cc0f780e10c0a04d445b432b8cbe0caaa3ac5c5032551ce0b6816900e203d2a38c62d0d193e6e2d583b1109d3d8695e83fa904320842b54f4d8c66115a79dc93712cd3cde79d8f3701ee03e47a64f379e6e03ec7b94f3b9e763d8407e8f9a8367059c0b481b2a2d7408c7ee9073207619ac8b5546f82ce05a42fc81b280230044091546d82ce05a40d7546b8a3612eaa34c41f0979519e0b5816d083a013401754659106217a63fccaf18c602fc63f54638f0a1dd2892c5c5224951861668d32a5b305ac0b3805525b14cb699686f2a8bf0d6417a545da5aa07caa10c0552841516e02b86f6891f00cc2475459864e0552a2bc065087d515620e841f08f1514e32d87f30d1d514632584630865513e032808ea89b185c37c544b8a3212eaa20d44103a951262538fa0a88f420ca22c16702d217d40d7544389264512a20c92124ba123aa1fc4a7000950f620f84c6a8770f3c1fd4f6da87612442458f6ca8773dcc24990508adf16cc1df856ea87302fc0bc54378846107c2a054358c96192428554338b464bb44275359912e4d62a17c897078a16dc9f4931d0f0a507a895c4d7088203cc895542d87960c4ca15c3fb1297252c4b246bd90861af42ce54298292053c01754278b7a20e40b185a5125d509626f85590a19508617793dca83f1ba43718628a82f1e343cf8628a82b16f485c81870bbd504e2d293fca1730f5c85c54118b4a4ff498b85dea81f16949fe93170bc1502e2f1810111e723cc4df54078b2616342a14251a662177a126c25106de0932a02d2b725760f749d481930dfa500e06a84c681a7173c06984c6a803137c2e784410ab247f42a091ff8f4e04cc8ff53fd875a02e40bc53fb87c60fc445953eb8b6a22643c993e9878a217a9f2c5b726b14f7e1d0936ca7bb19440f353d98f92174443e53d791161f2447a53d58f9215524cec5a123aa26729e9c1f706794f3e44893cd8e3a0fbc43f53cba56621b29e4c20d05294e662d79398a77f168c4b653b1845626b29d7c3b926394eb638393a987ba171443753a58dae3bd29cec487242148ee08c923aa733228498e53978b4e213a9cac8390f5e0abc8c5886ca7234e2413b538f8baa23129c5c7cb10f94e2648a8942a70715b4427537d893615dc2ee53718e0e21aa85cc5bd21714db6115824ea6c31b742d38850a6bb021c1135359878a4c729a8c5a713394cee44c879510bd024e3248092a6471bf443746eb91862562372c6eb0dca18a2932c5c124c946ee1e8886c92231df448849e193be1cf42bb91bb13c14a662d783c30b96221c1f5931d10fa21fc3739298a3bb0f0c8ee53198e0e21ba984c2b505e94bee976884ca5af1e9c099833ca59b07ec19b52a98b8a434a953d2dd109d4a861e188990b5e217a94fcca50929285618b8947942a21b2488c2af0756251c426419587aa170c09f87b1032a0c5c4a58910a3bb16bc8ee52998cea22ea944d2b710dd49f615d927b89c6045a4fdc8d313f5477644e91dca4cb1eb4436524989be1502921c4470c5148ee3bb82f4a45b046417b52298e0e277a912c4cf12454776376931ca3ab282c4c485dc93bf277c43751bb92ea126a8aec6d5131647c4125515b8a9a178a892c3dd10da446e95c8192a2331b0c24d5115a56e21b24a3c94705ad443e50992c112d9439e2bb849aa1b74bec42650d58f7621b2869c3d721731ebc43650b7855e2552859c49712f6241a4ccc999143132964af8a0a93a328244bd849a937b142c02b89fe933f04cc3d3833a929f43fc88787fd2231249605e80db03264494471c8ef1225180630088e300de01b486948e38c02436c03590d48c030184031806523b912ee031866b011e456c21f425593d20b3c4a740698c86191493d4009808a27a4984934e80070024001806921ce42e485a84bb0966095401c803524fa14148ea44f58cd607ca12ac4f5001208449248255000601a487384b926310956001800900d2095487344f58012000c03490e709ea0956032825489eb002400184f504a9153e08782be89eb4a8432e806921ce13d401c927d006a475443a92a11302273c27f935889eb4a8432e934909e90a4e03d829289eb01a404790e6896b18cc01b88d911ae4724969800b03ae48841d3822b0911123e9b6808e8913197c0319221140e0abc1e9826d84ee2504492425589724a220e8c03928024d3a0afc19702bd03063298463278d002603490e72376017c004927d0072030404688d92636074488a42098cbe1ffc89641d1801249f431f8631245a086c95040c1a37601a487380fb253203042fc92a8818301a487391bb01ee446c060825502fa013c004927d0072017c85c90b5011e236498d934f254e06dc2048403133e0e6a004c0c1001213fc94f41718c6600dc32f805f11b2235c8e492d30016075c9108a07055e0e9c134826d02172554499824e80130024085911b018201a487391bb00be05f4068825b0411002692e89cf00124a840e8924302e24992004c8d7227e030402b80092492191447292cd2511074692e89cf01820024924865f0d1e1fe49a8410b8182002492491bb00d2439c08592a10cbe1424953862f03a24a7c3fc8503080b501434741d189fe03020b8c0092492197c06087ff26ba1a3a085d1bb00d2439c07b80330012) (ReplayFast.packedGroup 6 0x119c7aa8033089e41cc0328465213e19749c2407588ae3de201fc03f0246020c839841700fe3f7403d8fa100ea3d54070905b00ba05a422b8f79006603dc281809918de291446c81fb0dbe04d464f412380ea3d54070905b007e408c0918fa100fa01e422b90731fba3de4019946b02c1048e81180751eaa038482d803f02463f7404090730cd6115c7bc803301ee457a091c0d5204601d401f8133010a01d47aa80e120b600fc02e80692106115c7bc8533094a42aa03ac169007e017403490830b22165c038807500ee01cca228fa1204641cc7ee90910a8219ac28d83311bfe32c44c180db13d9038601f8069210616442cb80e11eaa01dc039944520e63f7484885412519038601f80e12046020c839807b1f4200e4034908300ba023c46b913f120242ac3a6812325ee4242091c03f00fe3f74041907306621974108909e81c300e401f805d01c64244091903b01c2023c7ee88d911ae4974040931b25a644fc4e79073273e45d410490af216a427c337876b100e276a091c069096a420a070c0e32122048c01f805d20760c0c8ac80e0824700fc801863f0072011e02e9376807f011c7bc8123213e081482d832b05063e8404c8631007e10541ca838502ce1d247aa80f718fe318c522826500aa078c7df8c9702364edc02f8ffa8e930cac102858900d2420c2cb944508c10a0e034908302da05a4141432b8246427c034908302da05a43a48283894e03d483982830cba408c037832a8e933e840238f7902d605b452380f7012e3d52269cae101722cc2102c4d31eaa081404b44d38246427c0b6816b083a081401781c52046197c034908300c6134c7d084a7065641ca269c16d02d608140238f7901ee291a195c16d02d20caa102c16d02d64624091909f009a3d541ca8047070a09947bc816702d20814839865d00ca31fc07b8fa1065703d4133828310ea27bc8114205809a3d541ca8047070a05b40b5918904ca3de4034908302ce129c7d080f718fd011e091909f08ae416c023803100a2400c10280692106115c82d897911920cac81d84b5881a51bc85e40478246427c0349083008e41cc25290ab0cb2107c22b905b0c6205ac0b3816d0196134c01784a70482408c0e18fa12006019c1378045096917f696a913c808f048c023909e82e3011429c8979119244f2023c65d08ae416c318816702da03340688031008e01441208f552006019489e81711231115e029917a82e344fc43a4123824605c403490832666416c01c82110436088481190032076018c1958921087b4974993432b8c7e059c0b6913d008609047df804f019505c603490831ef205c483984a7094a3e84855809904463d5407b805f042222dc81141719ef205b40b48211204601bc33588e51306215c46f81f304ce03d47d085030245058607190908247088c7aa40e3a88e01a62cd859109920cac25f812300d23de402980e308aa10f2071c0691ef2048c029841d06563e8407190031e6205847aa803701f6017c22b84d3204617f481d808d25d2236446b817121564724969909f0e9227a48ba93b3215e201c85a45fd824610740348f7900a6115c26990231eaa0cac7d0805f01f6038c80180371e62058404681710442427a269c16b02da0714041802e88af0cac2c8859b099212fa091d05b06563e84071900300d23de4091917b0482011c7aa80fb00be18fc022916722790cae1958456896b517489e44578992115c03d902320e6132422b80791fba059c0b49129258a40ea22bc59b0b2205b40b480f5051612f2195c0691ef2048c0b6816900fa0a5c07a412382ce0342071c0691ef201440b3816d04b6032a034c0e300d2081c811406981c601a4070c21b213d01a60708f5501fa00cc031808d11ae44fc96988d9268a4c6c0f480e300d23e84264858902d60e140b681690d06197c5028a0720b6462419f807d00f241cc23d8fdd22d610fc96c84fd0ace04fc09c8fbf215e218c67e8cfb0efa048a071c0e11eaa00cc07e80691e62058480180e3213e18cc195902300c6115c25a808c865701a47d0816d02d201ec14180f481c7038c108902281c7400c071905b072a02ac1c2826501c23d54031803301fa059c04688d7227e31fc22988e520e5038e0708f55006603f499c89790422237c8118063011903860348fa10992166c2c8947305160a0c8559023097a038482d832b01c51186024850c8657199439b8fa280d301a47aa80d50992166c055839502d60e142c8816d097e107c03b80e120b612342308bcb065600bc025826488c313242cd80691eaa164406a84bf01c2416c24680f902ce05a4230909f140a25cc4ad84d30bb6450c85e432b81f2059c63f40e38446427a070c077009a519c22a8615086501a6070903b00d200cc10382110a06400c84f88d92636472499c89e9225e416c85785091f7d038610680698a0645a404c80f900be408c45b90ab0bfa3f740de80330a06236446b925d2636472489f80e1139e2394839832b140e495c302909f0dbe04241108fbf207601a410d900280d34ce44f4905b00d2038a195c26700660bf418181ed062240ec0018221213e085c801832b0c661cc434790bd0fd64da22fed0230066017c28188d911ae4c6c89f88e520e617f49698a0705fa239a2fec5fd0cbe19a484f90b50a76114c7fe905a91cf235c89f816b02d2))))) (q (q (q (ReplayFast.packedGroup 6 0xab44aa538586f609ac18a4ffba70a3feaa5ac3d9032503be2d583b1295a05da074c0ef01d1481e92392070606497aa59c2b7024a49eaa58c1cb05e152be06d83d926dd52b697e8666a9574f7ca54c937120d529e8ca80132325529609782f0a94716d497554a18b564ac2a4fc125025600baa4ecd890692352aa4dd2ef07f9526695e83fca92f4d6c6b95197877a465aa4ad2bd0325524e3d18628a8e7036c70b5365825e06da4d4c0eb005d01ee9b289a900f6256a149c293135201fc0d153e9a8e60e941fe896325824fa2a48c5d510f9523e6be813f19ed52361c8838305e503a6074802ea87b1084a1e548b85721dd25a3cb43168e18a260fcc1b183e18a2a44c6d51c85098e1dd812f0b6a062413182f6823f1f2408f5487890a1b02a42c2b7005d520e1ec9390861309c4184818c948f0ebc2d58a47267152060558188a8ff1ddc17c53c58fb24f12a3ec8d112d151ee2c984bc8a6b033c8c985350345480697a9201073551e61568391062a07a414a5473879a51caa3bd2ef07fd51ce1e58e5ca8e304bc17c546f85720e6aa34c41d083e11caa33c0db0325517e73f80db1c311846308860d0fc91f3e3e782f8923b274c48e545d87364bd411c8628a8b31084a345449a5d645daa23c02502b51dbe3b78628a88b01c44ad5441814a08faa1cc5d907e20a1aa19c12f03114fa61d28d8727ab4d146b947298e5218a29e2c7d50c514ece64b81b4a73347dc15552f78dba4bda9cbc0bd02014e163e58554a5db0f2c97653758cce04643bb8510a6df170c0c95369920a276a9b0c6fd0e794d6e1d29351135a28341ba935991a60ff29abc3e907354d2609f85c303214b0e36984cf25864d163699396a67316ac9fe5329931616ac97e93fca63318a43e2820306711f3e1c882648f8b1f143e78628a5ef02f4127471984ee24f44b047158e2a1c6431444fb856a13ea96fc5cf09854b662208544924b0f64492522987b648a28aec3b122b94b5602c935a851b20e41464f878b923e1a2c8c66b0b2101a63aa8068a58b197ca38528f874a50ca93fc03d2881495e31f928e8a67019c29949bb80ae26ea86cc79b21b148ee1ed9318a04716d481152218cb21a2225ac62f0969128e31e84a2a417019443a44b780c612da41dc03d267111c602284708ed320ec3b44233837e08ca241c4190905468e1d6915ea16b171485a509f87ae427a64fc3bf193d31be1d88c6e8f8f17543e34539808a14e227ac06f09e946262db935893470ebc9b0406d80da268a8bdc3a525bd416e2eb905a916f0b8445b517387724e628b5c5b727d127ae04189ea91ef016447b44f387ca2314279887ca2d30f7495d92b70b8a42d40c887a70266150a8b3c5a1099617828afc5a92871450e2d483fb25de50e2898c5f909b904b60968188a1b30ad4097945ea1ab283485ec8d3203542d61ee886ca15f0ec42d58905258205dc91d8666a15707dc8d1509f8b824352848c5cb07d621f2841c3a107ed41ce2e292bb256e0644183886c93b716a44ed505b87da03cc0d1503b8b7a177a811c12f0f36143a801c89311893ff69ea8ffb916a47da7eec5bb0b4a177a7dfc71d111610a27d1c15122613e8695b886f10d615ec185895491c7064c47181029f0f136404cc4c30b0a17ea008c099007600427bcc5df1eab061c4364f3187a248a2658c5d907e221f264fc79510b9325e38d842898df16ac0bc47c78e4e1f1c43c4c63899e04025e5c179148f242c506884e948b13642fd49ff87ca35524d7c9af098527ce390862893df176c0da49eda682064a4edc0bb02f126be8ca807d097925ce3e393c492b70fc486c48e786f60f2c1fb82ff04e1237601c863126ed232601b8633250522de08786be8e93018c91046dfa636482a344c62d0d11165e0398f868b230cc49b7929289f317cc45544b58cb61fb434744a385a6075a237c06f0285119610b82f488b7104c45a445989f207ca22bc4a303e50cae181812085071e4c42f41718c7e05c210ec06f135d082e022863f22790816011917282db010c93f8920808718fc0214161a6ae455a071d14f0015038622789fe80eb4ca4427406990a6012e20788ac808f1d4432086f4807f00fc034908300963d5422d907308de427c32e846d212201d482d8047200618fc0b5816901c225bc98d913f13960cc4a2991ed1fba42d43ff807328b240ea070c07520b6011c90590028097012c839807520b6011c801804501c2513a025c07520b6011c80180450096023c070c047200601d482d808b8c7e01149ba404b80d2420c02f9448808f01d482d803f00d2420c023804b00aa3d547df808b20e6116484f88dd01c625e446f80908117011c0258f55007e01a4841806501c24244235909f0cba4d2404541238fea1a3a045c03f00d2420c070909108d6427c071804700963d5403280310115038e023804b1eaa004c0288f7901ee0a0c7d040e1808e015403a85890b2e152c286404780ea416c01f80692106011c84f846f08b23d54839803900ca082c04791792045011e03a803f00d2420c2c48597008e3d54236850b007e01a484180471eaa116c839865d08da424403a905b043a40ec3ff80e109da3efa070c16b02ce0bbc098404780ea416c31881c302d605b401c80e120e6107c023802e81c300fc043868300ea10d4071847880eb01d40349083007e) (q (ReplayFast.packedGroup 6 0xb6468794971b1511a62348d5aa6af02040ad52cd877a02ac0be94b0a4f726a415b927a9c9f0fa496649a3856a4d5a234c571077a059c234883d0b6e45ac4d183e525ea20f49d3957a934715c40d28cf71a4a0aa4a9d8d8c88d3362c692957d296e15c472789a3034a33dc6c380db0baa11a29c8c0db2721533e097958c9347362c2b881a5296e393cabe87771a4a08ac4d18e0704560f9406d951f14020ebc3bb95771b0d21462d386d310a14e469c894669c9f52dc2b881a51a4a3874a964e299c9e38a2a5bd579296d0df648a837ca96f55f42b881a51b1634946c68cf7075e08ac70e9467121e24d497b8d729e2715b442845718ae233722bec24f021624e42be895f093515c60db8163296e0efcac095951a4a565c444957d075a02e411594cf2aea0ab415a8ed312aa20e42b88f2527fa241c49b936d0dae3c4aacbc56f296d5656a5b9593913e15baac8d4a9049d563e0f48338a60319349804fa187b624f47d0446987b205941f283b3106e0ebc115951f118a24cc37e94bd04ee072c49f846905e552dea5b8cdcab170f441fe54b7836e362c692958b07665604abe80b9045652dc15a957483db07b40f586eaab17562c6c554cf875a240c4998173299e0922abac3ad05e60bd40e581192ae9562e69283b302c6560441b83b12afa02e411593391206241c49b824903960bcc1568389056a255476988932b154e161e992b712924e144aa54b7845602e41d68163106e4ce44818907126e09244d381cb1d9a0bcc1e994b6ab1b156c9645575aaea05caac5c163106e0ec4abe80b904564ce44818907126e09240e582f3055a2554a6b8ed2a99f0464a6755898d4e20caac3d2dd0ccd544615a9510ab031e84ac05585891614e2ac1c3db0e0e09daac0d58119b9268e1d789a323e24bdaac0d57d0eee52b46c5557f8cf61f82abec2d91a1d3b4e1e983db1da5547e1ec92bb127a064c13b85b92a3d55ee4449557271d55e61f294d690f721ec04755778daa212aa8ccf2b2a32386a727ce4f1bba549c72454ada95a4ce2abad4a9049155064859540990b02e46424e1d87b20f6c70e53e987ca4fa2053c599014e121427855718c92190c3b0555d8b2a161c28653e99126535a89ac3db2576519a16cd3e9077655c42db957510c61bb48b58167107a55dc1b2955d27f644d41dd82d904c20622aaed55d036955de9f483bb2ae216dcaba826310c555d63d093e8aae717649755539a88a089c336c66d2a7155c6aae81b6a80725d4477849b020211fca0149e1899e0f6c38389e0aaaf1c84aab556f80c6281aab6c0d5020151260cd814d028e5122ab5c4410a8155a62eb92eaaacf20f465884290bb219d4149552daa5a3492ab2c3d326e1558e1758188aac30c5c099905aaabf22242b7555d882615bc9f4555b8cf21cbaaacc5d510fe21f439093c4aaaf1c9ca0b54d38f4e04cca695555817605d2908c0c72421554e1d889daaaa31bf49d4554f87624b82aa6c4430981552e27287c30f12522aaa4c6e5290e18a2aa3c72d052955162149439102222d2a68c3dd0b8a53449d449e38d86278aaa1c2b5066d51160399444aa0b0ec4a824bcb876216ac5e55541941a2142a9fc9a923d154f62c08585098d54eea938d86aa7319bc1434469855a22fa17fc2ff08d154de22085cf097953862e794e0aa6b0e6c2cc9210aa670f6c95c8cf6aa6319bc3f04015802a03d2a97c26b0e7d54a6a948e5caa5b361c67b92b91b1932166378c8501fd27ce2ea87c713e621faa95c5c307ba427c09f94d0aa533b346fb8ed32a4f0f6495c552587b6499216ec2dd073511a61e9830504d211a20f1c1e305ed548e1dd81e302560bc2a90c125025626a2a8fc6fd10fd5476039815aa7d34fa41518d5aaa370ce43d38870aa334ae47915517802e056a9b3c04526cd4ae6383946725724ea2966c14d25994fa61fa93e91b1554563e58cb0a6b34d6450653e9852e4fa2a52c5c124754fa60db83bb03b24fa415a835729494fa615293e8aa271f44a88c151067550ce2da9432a9731c6ca5c550f8b9e0fac3ed94faaa1b169c248884eaa17137c811550993f21502a83c3f11116535a98cc2b5298a180c4209318aa0b4b84333947f823251faa81c5d907e201eaa80c963203553fe1d2884ca9fb1f6c14354fb8e360a1aa7cc79529ef225c8b553918e0e4e42a7ac57b10d953ce3768897193d4dc63d79370a9e3133c383873ca70b4e144355319856a180c1f38843263152c6a588248a9df5264a3354ed91061f2c0ae885ea9d71b5c78854e98d86093aa73c79903be0bdaa66d3df074224d4a6654e5899e3c1aa71c863282e08f611e9486a9c351ec2a054df890a1c8436054dd888211d2a6dc0c91351526ea4d89da85274bac45d41dd83ba0bc203dc07b052650e2722c0bb1c895366118870104ed535e38d94ba9ccf0e8c4ed4e019cce036c70054d588821302a61d4c31c6d534e85a94d1a57206424cfd0b5133e0642a67c1cb05ed53364b183fca9970724a4254c98e3a10a2a60c3d12981531e4218239073553161dd81e50f320bca184c165257624f41848954a987392c9548ddca8cf1714a334fa19f4209caa3ed47d020553065008a0d20e625aaa5fc7cb292152f636a822b049551cea398e7ca977175443f54b991161bea978d2f11225234608088d1127126a607889a8a96f) (ReplayFast.packedGroup 6 0x56761e8953b86960feaa8dc311216953f64b092b724c950ae95d92b70d2e4ea406a942a91e323c41ff549daa76356a835c3d10b8a4afc1fe80d512c24aec95b8191216a4ea409987a70dfa41aaa15c6fd052905ce0b981b6a31709148c553918ed61f820b9c29d02e5216e3c8885aa42b0faca7e515f87b24e423bfc7790efe182a769c6710c5105ce0b981ae9d6715b491d4e838f26216a6ddc885192d11a6441951482e705cc0db42c581aa3e8a124c2cd058a485412442c7874e50aa0b9cd0f293a05cc4448c9701d211a41638dbb1d5a395cace8ea7075a24e69b694a922bd0b1e6928cdd04560e9c2348d871ae61b5cac8915e82e7343c1548cdd058e349449c80e91a72363411580b9075a20e46c381730e0e284c437856d27fa240c7d08d4a92733b4c72e83d71d050b1ea4e82c71b1a0f6c69242c788260d6c05c83ad02c60f8c07482c71d5a3acc72b8707107208acace824f021624cc49c82ad256e24f4484827327fa07a42b6951aab3b1b5c75342c79b1a349441c80b9075a08ac0b98a13058e4ff42b6959c858f241c49b824f0d8616cc9d74173875a058c4828935117e05cc1638248ab4f07dc835558787d61f2c447887caaeb1ddcac654bf87d652fa16ac24505a955a61f587cb111e5242aa0c88b2a2954ee1a58d88aa7308ac72e472987621ca2a4ed49d036d0a4614582aa814b0a44052549da93a362aa15c903120e255449b942aa93b0aa4a9d542b86f60b0c124518587ae1eec8c2909ea7932574506884aa65b224ca64427b8c924cb2089c27b022509e695d869684eb09e41ba8274a69b242c50692f2a69350ac4c64f29a5c2486416986669e330f2c1fd4797aaa64bf49a2472b87aa4d22394c90525824b8416886668e47190c3d24535874a1196ac383f685b31e5c31442b98b560ec4aa08c6e8477009c00c80cc83f3108c20e850a809f014402782f083372214a6440ff81fe3ca43d88f1c81ff1ebc3dd8f1881d31cac1df883d01fe55d4ad381670b6e06d41f692f501d20ad41ab8e4f21560e6c0ee819b028e08ec975802e81d31cacad383bf28661cac1df95a70b6e07e4ad694e302ce20f407f9575036a0b640be80e9116609f41c885d907da03cc2aa872d279236a429a427d88ca0be2074d5a702ce1cac41e9575036a16dcab4872b077e569c2db81f902fa0d94a7380ff2aea06d41f682f5072220f40b392f5056e36a407482b905ed07e6ad694e32b4e059c39583bf107a03fcaba81b507da4bd42db82d90f2a1e343cf88531166176497581f903120bac170812b024a5084900934d2a7252720fcc167077e20f41f692f50f1a1e7c2db85d925d609f41c881f884ff1c8c39441f987da0efc079872d03f20a5213ec5d925d60fb41cd9201047609fc13e943912b61f5ca8bd5a52a2e033aad6c29f01fd56ae263844109b956a61d0824eab4f55d40db447780e211da0cfc4130add015617a805505e503a60cf92eb01d1569600e8013019d568e30c926ea9c715bc39541f983f2538aad0c5c507ba0642a3ac3bf0f4216cc431507387ba41ca34bc3dd28e9110e26b8697088611daacdd2ef2105329624c8ca526a155f636a90c0aaf71b74786472b8e56362aa4bc2290dfa4f22395d575292d0ae615c82070e560a52a4bd57d292e356a916c777245955d614e80feaa77361c687932919b9548622095098b9e5422a58c61f0c2e1f92a4ec02f01d208eca9a546f8c921bca967d2cf10dd519611d939ca847121494553a38ba20a1a9b1c64d0de54d7642193a28e571c943958628a1b305340a3802e861b0f5c2e290b5061a06426e3c84128dd36a6027805105ed12861df879528c911a66e38da90176390a052c0a5094103fe16c957b107a0efc86c846902ce06d407f83f125ea508c8804c2387e21764143895b0a7a130207fc0ff06ae308a966c75510c5308e6928ed321b255ec23485b705b20efc07f83431ab61e8461151018b6e059c9f295670d6e10a286cc40d01fd371e05c8dc69e7706946ad4469a6c603fea9d82d92af611a4a1180fe8ae3137c289850f0ab222e207fc5712af603fc783c2b5232d26664cc852283bb0ef409581dc81ff34942b883bd2af616dca9d82d921b23b4c6ad949d01fe308e43186c31e7503fe6c68d4b08d254ec86c88b305b215c4abd83bd0b6e55d4692957d04563b4c6ad83a1293a56644b188390e961d6c3af879f0f1a259c477893512c224f495b8167213e03fc3d7886d0af622fc15692cd29620624205812b2842089c03b80970882186478380bd220103fe11583bd1846308478c85d72486035413881e901fe54840c440ff81564b3407f82df26b943662b883bd21b2566aacfd2b32b31566e692957d1da6566c6c6559da476361aacdd57b08d2225ca9d88390456356c6c38d4b074256643838fa112c156661d083fca32f1e848cb559783860724179557baaf6362a921c4c3098212149215595877a4362a89c3e92a2555ee692957b2af956065f28be9005d55ee11589ad1ae555e63cd9196a99f1e6c2da94ceaa333874a8c557782ca036ca339125121e244c45f8941061609c2abac1b52a77104c234499f8b8a0f7495d92b7133d4e2e1f5938a88d315bc234552d8f4e152279dcd0f1ae608ac1d09083017a3cec12754b787d20ce2a58c5d7098212f40ce80a6a74f121c263446988d2))) (q (ReplayFast.packedGroup 6 0x38cc9cc4ea9a1d2447407b91bc81f303e48c341f5a472493c93181f5239d3a367738ead1caf0f2c9a44e33834a05ca70ed0e521c21ce48744e1b8ba221fa70bc025003e03d23b7d2eb0ede16726eed38f0135309e102802901e9263625c84ad08e524a6377879110b923a6a5f809a85ab0444165c771057d0b1e2d9850a849304fc8c2417b82c60b1c124817a825b16d41e080c902590b2603f933681f3440c07c925e85870f6ca3342b18ba64d1a13ac2cb117d090e1d38243059e0b0c9e4424b8fa2055a116c0bd1e1903fe1dc8282813736341648e33013603a41fa80e7a93a34e204dc0e7052e026c073817327ca45ac3bb83c50b6e20f470e80e90d860ffc4b388cf045a258c4a2816704c2095c0c4811901fe0ab4157839b049609d472e94f11d8d09d61f482b08497385c1f48ecc845b395c75694f11d4d03fe1cf82d681cf38741588e1d07ea0aac1e88e3302e6026c9f283ff12c24adc8b583c502ce03a40738eaf24ca416c75481510459039e70e83f505560f44719817301364f941ff8961256e45ac1e2816701d2039c1b480ff045b0fb4324905b02921afc11640ff8c3249bc07f8ecf24ca3b22073ce1d073e0fd415583ff12c624d44b092b702e6026c9f2916b078a0f440fb82ab05fa05cc0b383ed0316099c361864920b603cc68780af01ce0c6c116d35d0de9039e91c91872a5207c403380e6815f08b4057824e81373874719817301360f44074829707fe258495b824b04ea23a416a8f2b1e4d23a672b8eaf26e23a3213ac3ff0496258c96080e904ea3ac41d288e884eb0ffc4b092b70496259c467896325820a5c15882750d8624a4740870729dd24a61cf83d1109e45ec2b6923b1cfd09d61e883ff12c24adc49e829707820fa416a8c25184e3a0438395b110d605447d187a701aa09dc13a822903d20cf41a082170576536c13242d5873e0ffc4b092b712c64b0414b93451e1e39b4759896c84970ffc4b192c101d23ab47918f2112da169c786409b9c3a0ffc4b192c101d247d46c389291c3a0fd471982ab1b0e0ffc4b192c112c24adc07491f507a2026c12594c3131a4d1436a82d4931b3b4479392a91c35092e1e883ff12c2258c960894923ea092c36d934505ab45ec787424b9da23c9c3d7905b0266263204dce1d07ea38cc1558d8705aa0ffc4b092b712c603a48fa83d1013641ac1258e191c363774726c6d522f5092e1f383d1258220e4726824b1a1d393679392651e3538ce9ea8d8c9be32584acc4b1d8b9e45a2494ceb111d34d1475346dba91253ac72640e7925223a4073424b8daa03cc427884b0ada15cc125949710dd0b5614b8285041a084493492630e66183c93342b187ea06d204dc1f701d20b541ff829712c2258c8fa92b7258241ac04d8eb11c6637c436a93830561026e1e881f724720ffc4b092b72a52258c960829720920bf413388390136386c58e8ddd0daa1b6a04dc3ff12c64b044b092b7052e07dc91c82fd07a20ac42b685c101363c6e78d8b4582a2416a04dc09b109d0ac61f381f707a246ec43787a70dfa4f4c08981970529026e13392b72a5207c449488e9209220e436686c50daa2d1407993ff230e0ac403380e70136255216ac1f724720bf41e8883901d23ab4791839f07f625844b192b72a52099c0f889272582251460e81bd20920a5c72482d50db744e43c0877b049608bc9ff42d58db61b2c16a93bcaa531994334886aa7ff06f49ff81f085ab0ac43bd82d512a9546613082aaa9eb0e9491254ef8e7a133c7884eef899e3bbaa69d2b7107253d49c253d582e63c949ea4e1787a203a47568e7d1c2e0e7ca7753d59c3a362c1d28d872b16258c96093d4a8e70e94427515fa56e55d42bd90d2a2971f0c272853ea15716d49454f13ab4a4e32714c67b2295387616482a91ab51aee2d3896c85930b2471481b502e60a8c14e8f1327ca45ac1e2816707be0a746c6883d0d7654cc69246bb8c923874156839b0d761bd279dc5cf2b564b7a789cd8d1e7634947898cf69e7703a47568ecd055e3872792c3c505053c4e8af822b1a1d387641c80e91c9239f4a398ead1c2e0e9c1158e1d0d2e05941be4e299e7605ca164c1731e760b240da493f87ce07dc1ee85c52156534c19c42c985460b24a8c829d1d010b2614e8e29106e0ebc49f8d252a663632125c935117e0b2412549438ae6213a49fcf251cfa51cc70b83dd28ce449411581650f4e55dca9483df06b655ea136c6d504560ebc41b816504da09dc49f8943126a4b0448a94bd03260b24789557b921e244c45f8941055a563c1385489aaf61b4ca44557baaf639224a5c2af07963c644a58314ab930f0c3c2885eab8f4af478c55c587860e6a9a4c3452691570e013802101e91c1638286850e7d570637386ef2789559e1f8883f02d24bd4ab3931cab671f24ad955678dce559aadfc3d3216d381e73683d91c0d56f62ea8629278a1c9c143479787621e5a3b9c77309ce0afa47dc58111f54b3e1e892cea85b0abc1a2942cab77189401682beab5b0e7cace5575855e56b2a4dc3a329354b869708667023255d2adcc3ab268956de2e995b292d70ec45098a1b0e5225aa0b9c173036d0a0e2d9828282e70a8c0b955b58cbe281aad9c55b268d56c679194a51e3556be9c28a00ab5b20e43d793849e573cac7408ed12aca3c8a13cc27912c1) (q (ReplayFast.packedGroup 6 0x51f41ff45298bb6496c02984430ad61442279c4cd1ac913be4ad90d9090e131c26184d70a7513ae2dd852288f7416c07980138e3650e400b801302b614f423bc75f0981119e1de8167286616d46d4928b0f46121431440a782560ef40b394330b6a137c029928b0a260b6c053445d877a496ca1944378a7a4e9ca14401d803a511a0f0c3d902ca078216cc78705b10d6e8d192ef2b310c762d98e82852702fc36b893884db05a423381a284bf192437a42578b66405c42f41f5845645720f0d2bb129225540c682690625026e0b3809a82e7523c6a5409b8b6e0a4a00ac31d002a026c1f29491013605cc0b385b727ca45ac324883f078a0f9497a876b0baa20fc97584f2802b005418e416d874a4afa00ac01501360f94a484015802a47dc04d410f8ca21e92071c03902d9005607181b5081a026c0b983b707ca0a8c00a94e303ea377412b80e30dfa043c12f81730136078435291bf06b619d443b883f0e42059c97a845d08d616d425f92eb04d9097e071825e83c3038c37e810f02e6059c04d8877107e16d4975867525ea1c840f0876f04db18a4243877109e107860f091b9230e1fec8e1827b0a0219448de913322c60b3436d8eac83eb05cc1db809b07ca538c151801504ae038c41f84371bba1bf443b8675021e09b423d847703e911ee0b385290b6a167435e8487047e0e6c1658127065a0622136c7e5275609b221bc09b29c6038c21b856b1bba1bf4087826d08ef4bfc700835ba362461c3fe91c284db15ac0fac0e31c0207868d891b90ffe461a087d45f04d9005607181b50136038c2ea8e1701aa095c0b98167107e0edc1f282a3118a1bf43908675014a0e6c3b8822d03c20054a7186a5021e09b20f0c35b06c20afa00ac0e3002a026c2ea88c50cea12b437e82a302e60edc06a825702ce538c0fa826d086e0784087422dab86309c31441e181d2038c2b586af25fe1904a538d870db6253c94d80fd21d1043e0b983b701360f940b380e3054607d41ad883f0baa231405293c1086e0bf41cd82d50ee212cc25c8675095a1c84ae181e108ee11ec4c69469043201c48db8629232a4664325810f221a08b436d84cf245e42ec85f8f111c0e390c1218ea6821f043c91c422d845a392223bc1670b6a13bc2ce818909d611dc8ca41e181c612e404d87212b8615ac00a8601044e4c0447b85970ca207848cc91930e32443407e8e1d21ae437c871851b1e2d1c6686e926311ba493a2cbc6290036079a136cf211d5e392c70c8e7f1e4e0f64136401580e2005404b446785aa0e6a21cc0f72215095e12b831d81c606d212bc0e302e6059c04d83b707ca0a8c14e93d929c623a40fa85d5118a1bf412f8159229a523c18e8256865b005c01280ce863b54e471b425f99ee036c69242579bee3b2472e9483295d07d61f2883f1c2e1754462887d014a1f8a0c2c36529cd04562da850c81f30fc40b3883f078a4bd488040e787e254549ec815a81c705cc04d883f07e23acc14b82411c6617642148cb129c6038c073818506d2540c91c80f912b6045488184ad0972497c92980fd21ba0864111921908ce498a07cc3c102ce065c16a839b04be095c12980f92206499c90c84a503aa48ac92941859c6605cc04d883f07e2059c75983c125ea440407194e301ce0a5c21486fd19620bf40fa895b01aa06141068221043e4f8418e839b045210e425684b9065a38742cb80fd21fa39948834597a48e3994942432d9dce3c8c73e901b079a1c620c2c09b107e05cc658842907e23acca718e3301c6039c0fa895b030a440c17e832d247212e4087432d841e437425680fd24bd061604d883f07e205cc0b383c125ea1764064818504be4bac15d89a883eb0bf40b38197066a0b54193825f01f248e4252810f9cca494a071c09b07e23acc14b8241196210a43f5951527b2540c08782170442087c40b880b03ea256c0718d87095a12e423d8eef25224a3494240e3a41a435c90491e123b618bc01b865f01c61a3a0fac09b07e25454a718173107e059c1e092f5220238cc65884290dfa1e9c099819705aa0e6c12f825703ea165c1968ea90da639b47708ea7079a0e949a445979d763b44a7a8ec683eb07d4766432d9d623a0477483cd073e4d220facee71e460e94746410f81363acc14b95152a06538c0b983c102ce07d4087832d044e1a8c04d895b19621f04a8a8173107e0fc40b392f5085219d439084ad13e6307c5f48ba1099e481a196ccb10f82545441f83f125ea076c129839b2b7627ca08ac4b30229043e04d81f512b63acc14b95152a0632c41f887eb29c605cc41f816707824bd488082411c6610a42ec821904461c8425684b9096604542cb8d8b1b0e3a4c767825707360b2c378832d021e192426791d3253a491c9c392969d9f46341964e93a412478487a91fb08ce476a2cbd23924c64864929865f0c6645f43474467807a48ac005411582ce061412f859d022a0b2a0fac09b1d660a5ca8a950319621f041f893d929c620fc0b9816707824bd4214867505aa0e6ca63825303ea089c3518973040a00b40ad41f5813632c4759829708520fc40b983c102ce538c16a883f04be065ca8a950327b21fac97a91011c661bf411194450b2e547400b809703ea362c6c3832d244a0eac1d28e92865b3b1c8d08ea683eb03e423381f485ab0cb416a4eb38136) (ReplayFast.packedGroup 6 0x43f63d390f587a217049e58e5ca1d32414aa7456b8b7a15ac8dd50e58b5a142a871c5bf0bc2061c85a4ef1996613347784eb38b7a3aca86fc4d1195d435e450885ea17f16c40c450bb8b5a155c96447cf877607643e7506ba86a1bc4421940884f309e41ff5049874a40ec70b89b5137e4b044698f97a9fe1fc41fd49f793ee53fa7bcc3a50daa4a9cacc4f6d91364eba75dc7951d753d5639e88cf137103fe44d80fe9e57178c430959c9e4f061c2f14f23912e0c72790c3491d1b3a348ad4f1b87ba4992788c39f2a753c3e2dd854d0bbd3c361ed8e169ddf16a4aaa48dd80ca2372034c81d00d13ba601b944e92530f0c49444a38082128a392c0ed28c908f6392823c8a4f01bc2934ee78b8a5012772c3d727293b8603c921c93fb1a744fe40758b4601d218fc31f280d39661eb8e588a8f0e8c2a34eb18b7a3ac42ef4edb8a5a1e8a730c3d1079a0f2c7304ed18c361874a4f4ecf875a05e22a3c54702f13b362de85bf0b763852051c5db01464ee2764d2fd26a13b1e06d94b49ca7394caa98db09c0f166426149bd936a178249cc5cf0a8111de2c584768f4702042264753927217823a1c67f0c510b9e287850d0f464f1a051c74b05ce0eec2eb80a30bb650f43a988a5137a206c4118827101e565c3aa875f0986164ca458743098255342288e071c0126f63a988a50146176c3af89bc9c0f1e640f286549c0318a411c95488ea70b9c00985db086e3802173c74b05cd1d0e9b2875285cf1d0c17388270f36229405185d71d8e176c9b287530ebe130a3a9c5930b0a0cfe19f85128e871d2c3a188a51d8e175c05185db137a381c3a984c69c0f06dc3cd812f09c6542c28895a52686183422649bd8bae130c3a9c593204606da3a1c0a30bae3b1c70394750f4216cc3a987430986164c4de8ec89d8f175c05180130bb6135c76388a50f36159c9b28ec90e96130a764c5930b0a143a763c41309ae175c45794750f4216cc3a184c30982164c9b2850f08a2144a75dc3bf10c515ae2b58a189d673d542f04eb1a51226ca4c9c5df13261492757c5bd23753ab61c4837f05e53aa62de83d107423e3a753c5bd07a23e3a749c5e31d1b21841ff40a38e96028a741c5b710c53a061e8828c9cff107c4d14e01854e22ba4d1c58f0b3212f2051c2e7114a028c4f7453787a20d6a051c0f101d6175c0b480a30bb6067417388a50f3606dc1de95790b6a138c1c883931b524bac30f44e3877a50ca173c0130bb61d542099475115d028e2ed80a30a6d04a62718128814f05a44d140a381e203ac2eb80130bb6104417394590146029c0db44378dda51d2053c3bb033a104407880eb02d204bc09694cb014e070c97a82f9103a1f9a173c41109ae1d4ca3a88af0f36209c0db82e720460ef409782f9084650cc28880532995028e20880130bb606dc2eb9459033a10440798169086e028c73f844386ca22ba051c3bd286616d40978411104e22bc3f394750f424bd42b88e01283e028c02984429cff0ef4a19812f28ea1e8470080530a2139f621186250c361f8429f4e6d8b7a1782731c3a302f139761d2958a9c9736a48c9499d8b7a26724a3c7af0f763b9218cc947063139261e8906c9c870f4423d4e37a62a2132719c5a1282938761d691429c330efca0b886289df16042774e178b7a3de2703c0130bb6104c4574e018b6e1bb48c981889bef0ef4a6582f505e6070ca4f48e9826623a221dc1c3087537761d683b11a290cfe19f82f6856f10cc00c862882530adc09442518c1a51320c7c5bf04a2063a174c3cf07f90b9e17382e89b971e8c1794c278b4616942d08dca97d3168c2d08cbc9743467462d4b2b899a3b6a580c3bb28b9263648291a2929f3db401f4939a6620642474c5bf04a2064243bc3cf29291f8e41f82b523691e3e2dd85de8f0f01ac19545318a6248f2009c01311261dbe2ed81b68027224c2ed801303691c661d083a516a11b6e2d194fe85d30cfc17485108cdb0ef40b3861fa5ea52141cd456b93121782294d2dd07fd13be2c284bc89d31ddc23dc3a526b253fa233d2c126a110de1de81670c3e51046e3431587960c5216dcb1716024d44595407b899a398a009c3bd02ce222c38d85d5107e176c1f8943925ea01ec009812f0b6a4bac053895b086e184416d8467086614ec28684778b26131a233c4d72a9a13043f293570f1e13a216dc56b09ae553426184c10fca164c228878f0a2509667cb8d6a814f065c93d401380260ef441f816707e24bd438d94390baa0ad43ea87d90736531c1de8167025e50cc2da825925d6524c17c407b825a004e1de883f02ce0fc497a871b2872175400980f320b650f403d843705b60074067943280f71c6c009905b287211ec15a832703b9004e1de883f02ce0fc497a8013056a0e6c03d80a705b71c6ca1c85d5287a13ba053c0eb288218844d490d9296501ee15a835703b9004e2ea83f10e3650e41de883f02ce4bd4445807b287a256c00984372962007411f8dc70fca19ec23b40138026256a03dc3bd00f6464ca19407b8baa0fc403d871b28720ef441f816725ea222c00d80a705b61f5c3e9846688bb0e841d28c8685b70ef40b385d5296251046e387e508ba19b496340a7907e0fc4053888b07e21754095871b28720ef40b3883f296251046e3839b0fca0b6c33d8529031216143af84bc8b2f)))) (q (q (ReplayFast.packedGroup 6 0x27249de931b25a61acc89b81f3207e40d4133874d0e5d079e20f88430b3221041cc858f0b0e20fc29e867b1c521fa43ef862b0d460bf43f581212071030610c838f07260cdc10d80c11e8e404c81c8fd100c6197c0f3904712e240c421e8631108220fc7c5868f0e621fac4048a0f0bfe40f221ec43d139d25c610c8f47043640e403188430b320e642c78587038610743298e29206650348c68675207e163c0e1841d0b0e210c2cc83990ca638a4819805904323d1c10d90390cbe210441e9171208625c40ec825d021e40f43f5935ea2e3197c317941908de1a3481b90350e66514481e49718b1e070c20e8587108616641cc86531c5240cca108fb7006a51ac27e903683cf08640608f472026018c7e8821b20724c8449692d324ba27240f384b5208650848f18fb683cf086c060903920263f4499092d31392197c12e81e722e240f23dfc841107a18c434784b50fd6043c82141e78436030481c90131fa24c84493931b04323d1c12e825b207a3dac0f3862d20263f4499092d313921e9c32f91b90d1a1efc2ffc733207d079e019862d2885030610d80c10bfe079c8108063276a24b492e897123c34c9c82c4971843640849da892d24ba1e9c8c6897111ee0b044a687f10fee429427e908e92e3086c810806304b63ddc019808901ee03f47cf9081094e12b434041e781820e4c1c7833703ce25c440491e11f9a409418387331a9947864b888090fea196c2ff8063276a24b4969925d13921a244a682c123c24c9c82e51e1901223dc12d848f1ef525c63fa85ff0e620a944b88692a30b461447b51dba03a40549bf901892e31fd44e489cd139e4b4c140925d276a3f340308307069e4c9c16088f72029079e06085ff07260e3c19b81e712e2409c3a5902e92e325c48e9c06313814616160894c83cf25c440491850c5a079c8125185a30a46d603184aaa30b3f341838d4c92e31fd432d87311012079c8128fcd204e18b439c80610d1e27244e7913f24ba01b499387bf20312026421883d2309079e031917525a62724496925d0fea196c4a682c10956023c247935f0c5600c40f3825d04b63dea3dfc677231a46d22ffc21b04323d4c7a28f410fea20242ff91c31eb219dc4d28f4a8bff4c8496989c9125625c418287f50cbe086434585ff0c6218bc3df8f491eb6147427e8f50a387210c41e87310e663d5c8c2c25d26c5202610c918d0ec63d22060c21b07260e3c19b8219108220fc06088091ea63d147a08f5d0cbe469433d92d3231a1f844e48f490fd644b2404c41f108616641cc858f0b0e070c4048fcd2056018433d8e29231a194480a81d12051202603188090cae19ec8e990a69013018c20f8843108220fc0e1918d0c5218ac328918523861fa42958808a3873f9486487fb0655202632f80631082163c41f85950a861f843f5832b0d1e3f4c7f188091395461682c81d12149202698d939e85f714ac3f440c184360e4c1c78337043203048c68601108220fc8c282fb1ea63d147ae8f4906061f8431887eb02410bee8c282fb10114616420883f1fb63f947ea8fd321ae1fa43f085170fd610fc9a9918485f70c0c17d89a1234a41c217dc841107e24ac49682fb24ba4cf4047851700721fa48314809908220fc8109019205640543f0863100721fac94140c18432180410d8393071e0cdc41f8657238640847a28fcd203240ac33a90270182235c92e913f139e10fc19891570a2e407c81488090c310306247808f1ed200e401a825b202a3ecca1090290c5e455c0a189c9203a44fc0608331203d470e32b82190c02086c8e18675214e3d748e9cfe5234a24b4969925d1392123c04791571efe00d4864825b28423f128e1c6570432180410d8393071e0cdc41f868123a60c0c7a08fdb1faa476c30c940d2385476e7ea86570b1e165428b8541087e25f44c0931b139e455c7f184fd27263f4a8e9c6570432281c495892d05f649744c091d30a2e10fc7ea933d1e95474e32b8a0725a6272410d883f0c32474c32b907122ae41f44029078a3a720fc30c8657140e4b4c4e4821b2252470e7ed91571fd620147f151bd907a20fc2fb88aaa373404c7e89033134a411a8dbd04d0fea433a8dac4a520a546c63f987ff208d468633d853d0fd14676819806f202546663fa87f3206d270e22f852d138546364218841038610743298628a1af197432f9018a0c318c43179060997b0ee486b407589961b4c03a4cb9997a330c36e8cb8997b1b5c36a8cbca30b18c48f6517b8cbe1a3a370c7350d66091c37044598cbe11620f0c3cf073e0abc1fb81e112c141261e885a3209145be1e6915d87fa0dbc13b514d8e0e0a3286ec4d101b6437289cc3cf0b7e3e3a880c3af0daa01d286ec5bf0b4627b240ac3bf0b5e4cea31bc3491e31181e01c8637276d140e40688152202203440a881324c2140c8f390dd24a6146c3f582112472181c88650dd901a205486e880708a64b9c936805700b20bdc8e7921905a634ca281d0dd102a2034281925308a614ea4c1c7d102a9140e4068815042248e486e8815101a45e4281898311c9140e0329139230e140c92f80fb2286086c90c5143806e0232281d3330a06440a89cc07910ae065c03291e311fa473c17e9334a1bb203440a924f100e49b411190dd273e25e446f803904224e8491c510d8cd645ba880c22321b9) (q (ReplayFast.packedGroup 6 0x18ac326865103b6428485285ff0a7a1f7a2ffd021037a0e3c41e83930672429c3348305276a1fc43b288571db238e4365860a821f086c0018035204241c41a6810e89574c6c303434d908220fc3ef87e10a2e0bf42284035884e000c10d9021107e043c33d867520e2428c01a861905fa399201ac517097608740188039006600d47cf90591eee3ef412d89bb2389043e001821b2042109c0f380c10b32163c1c783930672429c18293b512560a0408782a9053e42a43af874b0fce4204851834d1cbe328413780fd1f3e3ddc0cb89ae869b1fdc84785630955043e420883d107e202485085ff0fe242a485288ad069a043a2ffc83d107e3b5476c86d51c7242a415188ac896f1eb486744ab9a8a0d246aa448f8bf241fa228ca112219109e001821904363d4a13ec52f0fbd05864218841083e3b4a001c1e70182086400181611e8a3d2432f863104fa3d2c228800100ce3cf42478f5d0fea109c34591c309723d62247c41f0432210c2cc88410732163c2c3883f038614f433d8e290fbe129c32687eb260e3d3c2458f5688a3086413e8f4b0cbe210441f845113924b4c8ba8a071eba0bf48d04451843209f47a586310cbe08247a8852d08a212ac7ae4451908220fc33d87df0fd61a3a13ec6310cbe086403784ab1eba09f41048f8b22ae3d448e18f5b1ebe14bc8c78f5884fb01bca0641618006058413e806523e6197417784510d250bbe032940c84fb058400181e70182070c13e901500c60bbc9da92d31392197c4e08451a6be1cc4404905c85df413c420883f20c6123c29e867b0c561fa417e812084fb058431893932636272c349868f22f61cc432c90d71012409c81284a50e7240720b0c00303ce0304420883d107e070c3f587ff0fea1fec0b08651021e0bbcaae845104fa123c9cd896f12f24b4c46f84b70a5e18643ef82fd0cae19ecab79018896f40ac0319326891f210c2cc83990b1e161c831904f083e38a2228c6310c5a41a482e8755101109f603280c100061fac0f387ff0fea1fec0b08841107a043c177827d1f66405401a937684fb0194aae87eb08a209f415485f70fcd114632e87eb107e46dc29794310c3109f6aae87eb23790586420883d107e418484b90c9219a40a4297851500c61f7c861867b20f2050c844875f09f1000e0f3800308a20584323827d0ffe1fec84b427d83ce000c22881610c8e123c13e85ff00661a24316862f216212dc9d0468980664a0a323c509091d17fe2ff918d107a18b43178f7d2162096c12845ff83ce000c2288161091e09f48be917a84fb463480f827d00663da412d88f7284240a4a0c89c9227e4f0c8158675204e24047258f9084fb09f4941825d0c5e5084814448f80ca123c80f8fb30ffe00d48f1827d096f497440489cf0e621a4a247d18d00b24f4401a848f1f76096c41291931f8a3e1433a821d1f8109f6812862d25050586001845100ca079c13e816109fa40a20b0d18d0cae058213ec451000613f41c3839309fe09f447b825b27a2123e01980351ec51146001821903ce03047a2845109fa01bc8c68219070e0e4c7ad862f0ff613fc79f827d05a223dc15282a3091e3d748ba87650f05123e41e883f0f4e19d42978f5923863ad474a8eb721ea3aaa228c219231a3d443ff88251eba19d47ac91c32335000e8c686570ca6107410c81e7108616641cc858f071e161c41f83930386000c7a28f4b037a38a433b83391eba3d643fa830523863d7c22888091dae2e947ab862d0d661a244e593bd0f66111c7654451a31a195c10c82a50eaa23dc7ab82c10d121a444e6400388a2000c83a88090eaa41f2001c45103ce17fc329841d108616641cc858f0b0e070c714800304ba202447b8755058246dc817894d219d000e81291d3000511460f385ff0ca6016406084b7091e1144219448fa31a19dc2c78653038610742c388430b320e6471480810c5a195c3df87f50c8e1a2c81389c9139e1acc99f925d091e02447b49343203a03ec7c8819723d646523dfc62d231a195c81590c52132018c8d8935f08b2273c137925d1f4a487c2478fc50f7e3dfa25bc62d03ce17fc8c686572032191c83d867520ee4b144e489cf25a6497425b8f99243e123c7dc8f710f7f096c04f92d48c8f1fd498593b48bff463439888090bfe406483a80630c5a1ccc83b8675095641ea2ffd18d0ca6107442185990732163c2c381c31c5219dc2ff90c50e66000a2ffd18d0cee17fc85690270c5a46d22ffc653084a1ccc39b91db210a4ed49a1892d1ef6497421ec0332741079e0608219071e0e4c0e18f472026018c21e9031231a191c81981e70ce219dc19c9039207e25c48c68677207e19c481c865700c617fc8c686710f7e40e2323c647043640e2323c43d2062463410c8f472026018c323940d0f7d283e01980fd01191efe962903d10121d5482646478cae1cc4404903d0e661ce481f904d206a19d48238647281a4d7a323c83d107e1fac27c9198887b10f4819821b2072086446e8f46887b210c42081c3083e10f481c86471da510f680981c3018208647a3806303ce411c3348393071e0ce420f843d0cee40fc3df8f8b12e31cc4399880920791efe03185ff93924b4c0f984b704ce26ac7c9443d8c6219a410c8f470072105403181bd1086210441f81c30c52193432881df207a410c3df87651396) (ReplayFast.packedGroup 6 0x32f62b38aa49833108421190cb219a16725e8c74d08512bf609987a70a891d4e2668f8e8e8f13342f04493830e177201fc747092600fa3a3c03f1a121d7465e803f1a12172458b87470bf500fe684841f083a00fc26a822308e917be1128afc807f1724684861b0c26107c21086af007e22344538899101a17e460c8be1175e2f743a984bf034e0e945e880d51622170495f403f8c26342430d86af0b923aac2f782c7179e2f5431086130842108c5ee86f10da600fc860859c9d57292c5ea8bcf099e17243108613003600a42fd85af0b622f743788ae9019a3aaa603c5af107a10842118c069d6b16bc2e588870bf53aae36980bb221139f62679108935f059c2d889ae96af30049a88b569a13107c20e8aa509aa11ca65ec5af0b6230665ee822515d1301e0b48c06969b30645f786dd1699306636986d51679302e515822514d9301e2e6859c858f1e4c1634bf5844a2bb2163c41d08460b1a3a9c41f084649121eac5bf07aa1d4a58bc5c928b1299e20e85f70bce17b4834906525d5296e76491a294af16e42f049c1936a178a4dec1bf038222fa4ddc3d921b917c62d5929f1f3517a62fa85f70bce17b4845908d25d5123e247909c8927107c20e84db08b71aac2394225954a08942b189ba844b2af4556822508b626d448292c118de124c7cd445b997a2a942d585e30bc2152c2dc85bf0b7616f422d85f10bd225e620f842109ae27022f8ce7d183117a65628797144d116e2de85bb0b72107c211845b09ae17a429f87c918721e5c53945e998161e5c52b4225997a089455284d70bd217c455685ab1d562984aa980bb120e24144bd89b5092e1fb62bb85e08be300b4011801b0052296cac04515817642ca112c225197a17a4552841f083a108c93c92710a2a34249398473101a49dc28c91fd180d145665e841d24f208942f48aa50b5605bc28a85e1136a159c58b45158b7616f422d85611832223c0db445b883e10743568472844b32f42f485ab157a3ad41128bf5044a02ec5334225997a10742f892790bd22af455285ab083e108455680bb1d5608943338a0b1312178c2f0854b0b7211cc25e874714c108962f88cbd0bd22af42d5841f044a516427785b912f226f2112ccbd083a17c4552841f08b6152c3fe847508e60894926445b997a10742f892790bd22a9431292730ab2116c28a874724ee1fb493a445b908a116a2f8c5f1197a17a455e85ab1d6b31bc483890512f626d42f08577092e2ab22f8ccbd0bd22af455285f114a23aac26b8a609d570ec42d58075268a1b4c2bb929e8be302ec55645e98be217e42f785e88be3107493c905320a217c272fc1192a9d32f665e8aa49a1315a455e4cbd997a34242b18abc9a1332f42a585ab155a34244da85591cbe177a65ec9bb19793a561e883fa997b32f455e4a5b8c42186c309862514b61e5c60f45f18bd617c49754e7da86e107c73e8151165d397e2de85bb0b72132420f8421183212f438d8c0b09a2295a725caad09962b1271ccacb0a9a2ad2684c3b1120a4b04a868c6e997b2ab42668a26962f241496093752a9d284651884cd162d270638d84bc9377107421185ad13761434077c777023203ba4ddc41d084643924d7c83f0b964baa4bcc41d08462414960954f0cce04643bb85128bd3107483290690bd24baa30bc60d0c2e1bd24b8c17d01a20904238492b80be03ec046482780c2039240dc6330d1920261d786d50b46213a3fcc7f7069d09563fd82548feb16bc65e47bf8f9a14fa3c1c51b1fd51d6682687ff21511d0e3fd8651212d1a462c785950a7e3d147ae8f4b1ea20c1428c8ebc8d1746648d89098806b17dc01a4689899a3c52329c7390e6a428a255c75f095519463fc87ff208501669a7930500b1193641388ac8c8f0a2c25f4607882622b22ffc6a728d117ce21e903e89f319749054035904e00d2262c841107e19f419287e089771ed49de44ad904e085a255c83d107e10442fc88b0887b210c41f82852ab5109e40d821685f7104c458421da1521fb48664217907a20fc27c42078be620f441f88230eb222aa0f3c841107e19ec17d4003840e000a0edc061264d057e6b68d650dba3422087c8431082107c3a140c1908220fc33e83350fd1000e10b80028113210441f957e80b31fe4896403588221f9a001c38f072603040f38003084e086c81080350fd6043c19c90a7011241c410e8059087a076c0af8fbc887b429c9da892d24ba096c21e8f76843b043c82c8039214e07be9da892d24ba4e820edc10d284220bc296935682bf13144a690a505824f72044c1e70006086c8108427018200d408790a7276a24b492e806323c2086c00184270182079c8108035021e429c9da892d086a4974031918d0d02057c12d8f770066022407e80f7210212b47cf415fa14e1fac8c2410f83b641648c686752146163c08781c30b0e210c2cc8399083a38a483887cd0f8a018c0f7821d1f3e01e4086815e83df4fbc7de41db821e210c41e81db2142097437c41db8072181c4bc88df2741043e0318219108220fc306864d0ca6428482c803903b641c4335810f140e0bf43f485170975076e82c80631086210441f853b0a7a1fa417e810f140e07bc332826721461cbc3a6856708f9043e2558926806b086c213800303ce03044218841107e070c01a918d20b21054087841f0c52))) (q (ReplayFast.packedGroup 6 0x3544da8a57098d179e44d8c9e88b70d54995403f8bce059c01f85b525d600b410b82a908b5179e2da86210c260aa437a8413275d12b63d690e288b72af426485b9150a2b148808ad2884f22943538830883b25b42a691d4870b0354a0542178c42184c15486f5040e006c20f8413042e188430986f50c8e4a6a10bc4ef275d081e0168abd0552392a01fc01b083e268c41e883f005a085c31086130de6081c01f841f083a191c83a905d2142430445584dd0fd6515410791f300de409210bc4d7107a2f7459c86210c261be45e786dd042d081e103883d005a188430983850de6191c41e883f21821ab4455438589ae081e264883d107e2ce45ee8be10eba00b455e85bd22022f5201fc03f0552081a10bc75f2181081e310883d0c261be4001841f083a191c83a900520ba430410384ad084e085c850903d21621fac167925680db232c427403f803639fa016c01b005a2c5a00dc45b157a006c0d5806d08b62af401f8563175d01b622d8abd0036069c036845b157a006c4d7803f0ac62f82036c3d1070a179c22d8abd003616c401f86fd0bd217dc533806d0eee17b450092b710d24ea42ae8b108bdb0e9401f884b0916158c5e745e788b62af42f3803e870b0e14569406d80da306200dc38516a6006c5fa8bfa805b17d401f401b94560e142f7845b157a00fc01686210c26006c20e80290bda179c06682a70df2253c975871f017e02ec51a471f883a1c7c7bd848b1edd28ae1c285ef08b62af401f802d003600a45a985ed0bce033451582a715f21884309841d0df22b7c4a786dd017a3dec97545ef8bde2a7a1c2c45b157a00fc2f385ed0bee00b441e92eb070a1d1498e4869a75221bc2e08b1a8bdf21a45528a4b0bdd2a9638d802c9497116c55e8c07035921a6513845b157a29e41d1803f0dfa2ab44ed8aa5120615742b492b7156a21a4565471f807e17d401f8f731eea17b42f392ea88b71c7c22d4a11878a225c141471f855200b222dca9f08b62d5c37e8b4d1559116e37e8b57142200b4528871f14720f6c2d08b531d62292c20f841d0a96116a508cb570b7a2d4c01686fd083e1084266871f16c60f6c4378a171432286c4a0891511a60b0c50885d7097e0354576915d17652bb62668b57005a1c7c5b186fd0b7a0f6c4378a19122a0b0c50881a50dfa2d5c2de84cd005a1c7c5b183db10de284c4828aed28260a9c59e4a4b949613345e745ff8ace17fa5c7c50105e12d5e016897915b12d4e3a6802c969b1684740422587ae0a32016c02d04492cbe1e795988c8f2d346198b530dae2fea254c3cd07f908968658224805b089401685f5200617b476b44759eaa178a16dc0ff03610896310861b05b61724397822521ca00b437e8abd0a96392c86e85e285b7186c310872f044a108420f8646844b00b42fa86210c3612a4397802d0dfa11d455e84c90a96178c4d989b5256e4b045978225034a0a6416d42258bde08942de886f15ea2bb457c836b26892cbe2a58abd0bc626cc95b8b8315b216f4437836b155a152c55e85e3136a241453c89db144d11d655e84a9099200b42a586fd0bc626cc4dc89bf256e233c4698475170606da23acabd08ea13245ab8b2f0b7a21bc72e836b178201d45d94b2f98723004536c6d30e7911d6832883d1e7d00b601f8475005a06da112c2251e2a13242f78bfb0b7a0a342f0836b14da4da44da402d8c361884016829d0e5d00b623a802d00362cbc4448b8f0ade04c2149c3ad05252cbe23a84b68bdf17bc620447582ce11d425494a3007e2af423a910909522e0c37e86210c361cbc79f86130de2132420f841d00520e1c1cb8003165e22c4860906920fa403c31c8b57169a09941429155205e489c7e34b57978e3a046204b2f9e7e069414c82db0bc216f42df8b2e85b726cc4da92b725820b6c9d48b571881442641f816708ea12a4a514475883e10745528475044611ca86ec9b3256e4372872c41f0842175c07984bea1bf4bc40c950dd94fe4ea456c41f98b6a07e2865cabd20c7418c76b85b520c63b5c2d984b6a1670e949a2508b874a41b2844c345073e571c39550658b3e3c540b392eaa0c7175441f85db035e51b4a5150618b460e9489c50518992400e2ea841f00461084014915109793f06214880f28713e965ea84d114953bc677884cb21bd3e664bd89b892f325e40b3883f0baa528a7c2c34b0efa1e9c4fb486190c20fea7bfc01329ad3df64c689b49daf05a476b497992f23dc61fa876e9ec70fc49ec49798baa1c6c4bc9003175d3cfe2d185a117f53c562d285a115d93b663ca889b22d53b5e41f95729dab4b348b54ed38dda4622765c3c30dda2172764c5b31d6f227c37693ae997b4b74a1d442387a232f208ac41d08460452755c3c503110bd61d982f49a134d143698a0912f6126265ec39f29fa56725ecc8b300292e4e1d292fa971f107421185b30a192e0e41e81670b6e4baa5bcd2ef02ed0bd615a835505e925be1ef83368c770d940ec82f680db01b4975838510be059c25bca79044a2b4a191c3d11c2d01b60fc8cbd083a41a4001900f008a18ec91f806d064615645bc4323907e2e4c5c7861b0c4a1f7c25b8b8280db000c807841d20d218ec20f907d107e186c01680230c4a0b3c8268bd90ab2488c3ef896f219e44fc0368feb02b60c8c472902e97b320f45ee877d17b1) (q (ReplayFast.packedGroup 6 0x41f221ac25500061bac113433584aa0cd441880230cfe27ac2058edb0abe0a7482d81b4866b09548548023040a1bac7af8003201e0cd4464907d086a0714087840b0c920a1414f90c1218e1ccc77d44358006089a19ac023040a4134001900f070e0e4c86682f309e909560118205209a000c80783870726095419a8435219a0bcc41684f5859e3a8221ac01b066a433c3758f5f04aa4274001900f006e210c4208643086a18a40b0867320fa512c8174435866a433c8268023038a40bc1a8c305172d0cd600d8023209a000c807884310820e1c1c9866f13461a8c4038629219a0bcc1678b7684ab008c12a90cf1026268a12ac01b209a000c80786eb1ebe00dc42183930b2a095440f90cd13d2246496993b5205e07144fe4255a09a28ac011820500060e1c1c98a2705e63a82102d04d0fd608144d190cf0fe21fdc8668a27213908163f5904d000621041c3883d107e0e4c85487590ff646dc84e90cd0fc218344bc4023840a0cd483e89eb086a42a40118759236e14ac84e40238dd63d7c21a90a9040a0cd483e8003201e413401b82fd04aa27ac28b867f071e20f441f839309ea3fac19d88270a561f4446d909d1e063c04140934b06a2008c2a944f58a763b6c4188d6a886b08140e2833520fa043c8268003201e1bac7af80370c861914866906913d224844bb939e866b081419a821121510cd621a8205209a000c80786eb1ebe00dc420858f071e20fc1c985950c660cd47f5833b104e232446c87eb2392271c4a781d6866b000c80786eb1ebe081419a91b71191081617e8003201e1bac7af838f072640bc19c83370a7613d20f3c003201e1bac7af838f0726079c17e8205205e0cdc04084f5a0fa23f451a892c840b07ec0f3d04d0dd6163c2ca81e7010601fc83e8feb040a433c2a483070a423af2102c08320fa3d7c001900f1086210441f867d040a1f8435187eb119242a20f3c01b00ba008482688430b320e642c78587205e28c486784f520fa02040f380891c523fac84e86a31066193c18190a922b241a227aca31219e40bc82688430b32163c41f84350cd628e449684f52526099c7f580791f5209bc86386750e5e1d3425f4a398006403c3758f5f146b49747744a31a05e41341828a310102399483e4a31a09a000c80786eb1ebe40bc02e9175125a49744138fea84fb21041c7883f07260ce419b866f04f9289e0018841070e20f41c98a269457000c8078841107a0b0416790cd103e1c8a513cb8f0e4526be3f883051d1d268e420883f2a6125e65c791be929f000c80782cf059a43342808fc690d319d4420883f0fd2145c21f46eb8dd621a411190a890d34134001900f0c66197c434909d0ffe1a3c4e589c923924b4c89791a51f8e3fac465c049227521a632f8003201e18cc8268841070e20f441f839310d23f1c178912f1232472496989cb234a455c8bd8feb219a1fac8db852f237e18343ef4869a09a01249f3913b00ee3fac894907c8dd7083c817464d8cde0d32312c4df0aae142a310c1890a1a143c029864f0865186e80d92bd0585184e2688f8e896f0f949d1441f888e034a1c8c39107060bc2163c83d107e208c45641f9907a20fc32641158a9a385a01fc1bb0c7e0114375402d874618da00dc01b005a2af200dc61b14f2006c2a581f90036152c01f812f022900fe01f8777058d00fe00d86130c4a38e43d2803f170616e42e985d1083d10864b0943a883f108400d854b083e2b645488a7f073e50ec25b8960858f108400d854b20c60b1c56c8ad30047168c721401b80462a7c30d801b14f1081e2688e928037188456c8869040e1fac2ed801b20a22b4c8308a7e90d318842ed80230b6e2b6476b81b48c43081c8248ad31706175c2ed8023036917fe2e981b4840f008c54f820720c62b62103ca2715960f442de8621150a0e84acc88c520da25a44c485e3099213442ff8869040e3e92434ca111e2917fe61985ff17b9188656583d10b7a186c3108869107a2a2c46589b3137e4adc46991bb07fa0e7c53c816717062a442e78603156a1eec54b48cb8bc6232c1038ae891973b4c72548c587a216f42d1908a8c430f442de861b0c4221a44628eb120da1c1c1cf8ae51da62e2a462c5a1078616f44a882070d861bb47d2922917dd188630d862110d33cfc1e885bd20da0e9456946218b7a53cc72585e313664aec95b82c324762bd43108b228c37176c01191a6898f13442f144b7a5764adc2f28afd237510860118a9e842f172c43c42078ace0b1a014c3a31d29006e55e801b12f200a4214403f80462a7c565834b152100a601188b5116617645c14023803612dc011803f14e600a40d28c0a807f00b455e84b714a21684103821714c200fc2de85e113664adc91d8299147100a62ec85ec804712dc518803f004600a430d802d157a12dc52885a1042e392c530803f0036107c2108299098e28e42ea83d9229a29ca18cc2af063118862eb8b828c370a6407a44b7896e069443482170036188430d8613083e1084312822d098e175446244b7805a06bc0b485d7096e20f42d992ea88b70f7c22d48c5958a2b6453f9527151522ae2de923a90d30a6401f471f89a2191e1ed914c8bdf16f43a345e9892642e210bc2a7007f00b455e8217099200fc2f445ed911223122f4c01b083e10845428a79144e16949fe89b1120a) (ReplayFast.packedGroup 6 0x1fac025403d8036087c01a8023044208340408343000620d47a78f451eb23d0c796840f037a197c39b8633103611bc4e589c91e964c6c8e492d3267e03f479e807d007a02ac04f81f3001a000403581d700163d041d382410a763d7408581f104d607ac1339195055605443aa844d1eae1874ac28ee100a63d220f5c835107e3b1475c88670e120fe49de89610ece2552085c3a7001a06f40f5830f055e042c25d870c82171ad4359810a83e7000c7a1865f1036272c8e4803d00fa2724969863308b2281c13382fd03ce46547ae9321032e3d020f3c811011100f60018f43107a3ce401e81d500163d5c12081718eaa183a07ec26f00ce116201ac22102e208840119081041a408404090a3006a423c0019001006e4ba47cf80fd00fa01e4838946b1fb503f641f81e71ade088441f90810046083404090a3000640040dd90210cca018c01b92e91f3e103c41e88ad103a429431e8811214e1d9407e8f7706860d7c0f98ebf1dba0c4413c8fdb032e380a0f9c0630006400485186650376194c37f8707214207cc45c892720b210549de40fd81fa283c6598cb71492236437f93bc83cf08848408023041a020485180032002408401b92e91f3e103c3aa90a103ce1f9c152829f03f23ddc07e8491048e32020fcd195034e03420f3c2210046083404090a3000640048409021006e4ba47cf80351022429c847858f0b2a0d7c14f89ab1fb6150c28e8d668103163c41e883f0b2a103c3a588ad03f21fac40e8811043e020414584b90a7e0aac45e82410c02079c1099071211e4a347ed4213800616642c785870b2a081410989cb1392472489f941d1fee00dc89e4205800618cc317900883cf3d2c7ae8f45134a3d02040c5990b1e12fc0018843107e19dc39782670102079c7ae8f431e7a3d1432d863300ce115a0f3c1e70c6600dc10989c9040a4b4c3a4901c842745ec347865b205508164e489cf25a649743a4892b1f21079e0018fef2012402c3a49161096902060019001210240848538f9f0cd2019c7a980fb010105c610f8f528117161c2ca90f681034b948a14023804609548544023810241f4001900f0c66022c84e8023219e14643f981808047079c863808120fa022c84e8023107e0814262902f069a18340b8861905fa0c9c3c1845082e3020483e81e7218e000c807865d0046145c886821f02e200dc7af42058cba000c80786330fd6202c34790cd139627248e4913f09460cc44808fc71fd63ea4086832700f2149c0ad902f0a2e084ca2b8f5e83cf020483e808b213a197401188410b1e20fc2ca81e7205e19e410289c7064a084c40587e91ebe433428b945726a65062102c01b1086020483e808b213a079c8178679038a1a0c2c78595219e14fc28c87f31df20b6441441e78006403c319806f03ce433ca29935326e5079e0378003201e19743198675069a1fac8bd812113920bf489f88688117079c011808b102e1314817808120fa1974001900f0c6600dc1a6860d0cea431c237908d02e24ab4a2b41718006403c421883d12fa26048e489cf0016206c12087310e661bcc860408b810241f41958f5f0006403c01b90cf0cba18cc3418417037620f441f808b205e0bbc8f6881b043a081439882fd02e223f422890c1124e215c3d687a92392182c78286cb00150816040907d0006403c01b865d0c6620fc102827b0f620854a2b9141227909ee22887ad1d8908561208683043a1fac001900f006e19743198417037620f43d887ab28ae25f44c091c9277a273c0eb86cb10360b04860873104f5081641e883f1e0a1ebc76141718006403c421883d28de090427e847120d1022e10680228103006c10290cf0046210c420838f0726020484e808b02e242a433892410c8a3fac10a8629205e0d041888a9282e3020484e808b040a433c001900f09fa13fc8668fc7096a453c251408b810242740118003201e161c2ca90690c7e0cac7af817101163fac76d852d094a19fc25390c7205e3ea42998f830bea4d9c41085128117076c001808b201d094698d922282e342341958f5f050a3e0c10290cf004608348178669044242a48348081213a210c41e81710916430413082510df23b6c3248feb043a1d8a0b8c003201e18fc022883d02e23bd494a82410e621b5430790c0850b423483480fd091a32ba040c01b040a433c0408335215219c44218841050a152c2c3859523a10cd6001900f20d2196c3f9912d0dbe272a0f3c32b1ebd02062a58205219e000c807858f0b2a0954854863328a6272496980811fd6150c99089eb205d02061028255004602041958f5f03ce000c80790cf215218cca2989cb239200dc0eb82c1139e49744e492d30cb6152c0118063243e281c7e382fd0a12015c37b9335105206941b4432b843e008a12ac221004508160118343040a42a4281825513450a16550862884ab008c420883d06ae1c8c8668d6d25f235aa102c023040a087c7af42058a763fac0118003201e00dc030808f11ae4b4c10287eb098a022481782fd2b690816011853b1fd6000c807803700c2023c92e89cf0c6645ec0f3c20d205d008e001900f209a1bac7af81e70046081412a90a90c660cd421a907d0a763fac03088270656497481789cf23221a3c32c8285218d10d600188c9201d0cd6001900f04aa42a401182050dd63d7c21a83351192)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f2a032c0031fe63fbc3a180651f960c0c9c0403d807a01962c385951196143a01ec00b008608140118065007a40dc80f8fd90e861e1a01ec077040a194401e9043202645ec4e591c909464f9c7db403d8036194401e858f00ee08140018393070e0bcc34188430b320e642c3883d107e104c456882f00ce40a480e82cf00122ddc74f90151c521ce4325902480cf45ec4e589c923924b4c89791a527ce3eb2032c00b071e0e4c19b8043040a1a0c01188410b1e20f441f85950a82104c45688b10fd620bc3f4867521ae1a3c4e492d3227e019c040806500de123c0a19094810340cc8d28fd480cf407c80c8065866223947e64061a06e0b3c84b404ba0f20b3c81940438086088c0218023001601940258f470eb60e3c1c9821100c23d6c331866f0ce20ce434840619e8a3d440018f431e8e210c4208387071e0e4c3bb87fd059e0bcc0308f5d101a3a82030c01b0f4e0c1419c8b7100c23a3a025c0031e863d1c1c383931046289c10882f31eb63d1413e82cf009626bc7ae40658086008c3ad806508260b1a032c0430046002c108800300ca3ffc040900900063fbc0318ff30b32163c2c3859503a23fd432280671fee2094044900a80cf000c7f78ff3071e0e4c047816106720d4480540658086008c0058211006e0204032808f01c6019c823809f2055019e01b8065011e038c1c9838f0672000c1c382f300ce40dc80f82cf060a3a2a033c67100060e4c1c382f300ce1fdc04682cf1299038e821902903de4322047c38f072614ec19b804a811b40a4167800916ee4054322816080cf00dc3ad90432026018c03388d9011d019e00d863d1086210441e931b23924d3c89e9031048219140338629207a2f4c36a8bda80cb00dc01e80e300ca40d48199013233a51ac7e8917923c602345078fb701f63dac7c984132605038e01b9037212e41bc80f922b13d1019601b806520f2406404fc9e912364e82032c03700ca3ba446c88d7239244fc4f4937320524324044c80d0c99020602180230eb620f441f88190c0d01f6001807d1fe640241688fae80fb3f0c16782d31f6d019e320806680d30c1c81540678e9e1bca030c69d27e90176001900b059a3f12025c80d1345010e001800b0046010c113801b000640047a980372072210c420883d107e07140258fdb00c2209c46c88d72636472489f803513d24204852805d021e18a4838865710e9017600190010c9e192482c95852141012e0e28f53009614ec4f5810f0a5a429c81c908f0fee000c80083870726017482c864f05e6429441784f480bb18ac001900124aa00247de90a50c92428493f805c809740e40258003200240e41c3839300ce142417990a5059e34ca033c003200240e41c3839305e251847de404b9ea641c403280032002416431f80e31f7a012c02ed3671eed012e0019001107a20fc02580352101012e41d9165141d010e005804b041e000c8009039204244ec00b8049009a3ef482c82cd0086246448f92d3227e0a0402e951d00d2429c8ba830500de019c3fc90711f3e270c84740698a2e14ec886907080bb40841c7839305fa0ce447e853b20e1012e0019001001640e40118387071e0e4c7ed804b05820bcc178850920b2083c31f8045066e408403581d712324b4c8ba89a1214e41c4402808880973f6c0019001001640e402582cf059a42947de8049041e408404b807720e214042c8908e8097002c1078fdb20720e3c1c9833720420c0c697403d907a20fc01ac75f0bf20bea005c0230956008c001883f006a002c319862d040a01a4802400b807a008c1068221010200d402e807d00c60bf4001800b0096272c4e489cf239244fc92e8411013e0394805409f800620fc40881e70c32145c8868ff9006e4a92025c65f107a20fc025400b806a008c1068221010200f402e807d0cbe20f441f800b1396012e346804b22f5002e551809f006a008c1068221010200f402e807d0cbe06f48e4800b2779027e011820d0442020401a803d00ba01f4185830f0cbe0d0c41a883d107e1d943d587b50d1e3c0c78289c9103a0d9c9698f3521863b7c3a4826b074a45241fc400b804608341108081006a00f402e807d06160c3c1a18835107a20fc0058f05081e3b7c1d283f912c2258c960809f1c820a5c1528e6b1dfe08c43808f3312a9027e11786cb12862552005c65f000620d43d7868f1392273c969925d0e921c241189087200e3ccc01b81d7001624ac1d3848880fb0bf4001883d1fde407481381bb0c6600dc39b80fd0cb2206c0068065139640648e481e7001640ac120807d277a1acc0b8407d907e1d943d587b520522074781405d807a00d40118221041a0204001883d107e01748039027081e18cc32f80630242281c3f592d3115a2724398881a80bb00f401a8023000620f441f865900ba018c04f8a0700fa4b4c002900b1392103c39b8811258a22b43aa900480bb00d432c803d041a008c001883d1fde407401b87371036272c4e791c924ba002c495824101fa01740308fcd02163da40ea817182e24092085c20d1f22065c9bd919481fb000c7f780370cb21cdc40d89cb2392002c120863303ae0b044e7925d1e9a3da446a91e31f65027e32c8003107e018c50392d3139212d403e800520121cdc03492c5200901f632c8a0725a6272441e883f0c66206c090804b8e62) (q (ReplayFast.packedGroup 6 0x20f441f8009107a20fc2af829d053e22c2004c29d053e22b2000c01b0012002c01881c50002043c327804300ca000c1c9838705e61a0c01c882f1d4201f402b80830b2a27ac2c78543021a00bc3258ef300ce20f47808003072e0e1c13287251c7e39a49d88cb48073010c005800900620714000810f0c9e01940018393070e0bcc4f580390b1e20f441f85950a7601047518ea11d4a1f44205905b052e37b4718916914024d4474c404193d6145c0e2810f0c9e192c0208401038a043c315868f0d2619643988059059e17ca02cc731087a430a020c0030a2e40142a88985139e488434990070e6210f2000c0390062010c00580030b32163c2c38595011200047fb865d0b2a1664001858f0b0e3fdc020897f0aa1010600185170a32146c80580c11f95000600d800b008600c40448009038a000c4218841070e163c41f83930b2a18cc000864f0a1218a417886570cfa1a3c29f89cb239201647528e9b03ae07f40208e8b0f763f1202cc01b008618cc00580310112210442181c50012000432786290a1219f401c804b00b214640c04059a0660b347dc404b80ba411a000c01b008618cc0058031011200e400481c503d21a0c001884310820e1c2c7883f0726165417980010c9618a432b867d0d1e14fc41789c91df23c0c750913f0b8207f402583311d8214641eb83188003000c1c9838700160bcc02186330062022401c868300b240f483a90b10cba47b416789cb13923a848e4913f105e075c19880011fbe10fc28b80c080b3000c1c9838700160bcc02186330062022401c800900b2012c03e865d23da015c4e589c9139e472489f925d03aa0cc40308f6b1fa2019e086941a80c30b3c7748fe31eb601fc04b405980060e4c1c3800b05e6010c319803101121a0c750882f0f4e01640e98e3123920a944e5843d23da488483b4059907e3a9441e8ea300461b5474f88a3114a3a7474885bd07a2567c8dd4039801200c4021800b00063ffc81b8633007241bc04491ed139647248978fbb0a12425c4f4803700d100e602180031ffe002c81b8f2f001200c40e28683070e20d441e883f0726043c4f5864b0c9e424c1798065212e01847528ea31d42211c41787d10f4e14ec2058e8b1fb2416c14b83d7060237b4718918b2169002601881c50086002c011800300123ffc82b8059021e00e446c89cb00ce14ec7ec882700d1019e0018fff0c661a2c84c865b0d1d00e60018fff008a18cc41e931b239214e410581d70072018202cc0031ffe18cc837808900cd00e63249093226e1b5c36e808120fd002601880430016008c01c80590c660224004904f23da273c92e8ee900d50026044800900de40ca044c8410b1e20fc2ca87eb138e1a2a040c75f1df9002600486331082163c41f8595010241e412889cb28a641ec40289c681031ffc037c63300cf47b412889ca80b3000c2cc858f0b0e16547fa8ff711ba083c7a140398062010c005800300ce3fd40018ff30ffe27ac28b81c5021e18ac1078f430072016434989cb139a273c98d934b24ba45142a993270122017c266943f1f1901660018731087a401c32c873300b24014324900880cf00c40e2810f0086002c011883d107e083c03780670e6210f4040905f0e6e00d482940818ffe18ac040820b1242472492e89cb225a514c32c8f59218a076c29d8fe081031cc441e82410c1e20f404084a7011242b439b908481131b549d240818b32163c41e883f006a130a033c1c5021e01bc3ff86830d26272c98d8d69038a043c3158003107a1d5432a82a52446057c033406f8c5640c4022806f01021d543af874b207a40d481f848b0cb24a52040c04500de18ac41e8efd087a40fc32c80591f164a5482189cb0c92472481e86dd041501be398843d207e19643998059207a1924821406b841e3d22034c20f1ea1019e327864920b900c602186830016000c018822680cb1d0c3289036807b4a0434740318046000c2cc858f0b0e20f42ca8087007a1d543af82a500ca035403893e722fe22040188f67000a40142488c7f1dea38f46428dc28063008c01e8755054a0194005804300e24f9c8bf874b00d2197c39886331036272c8e485870b3216542c7888100060e4c1c382f1055201ac01881d7036e01f4451806680d7161c2ca808b0a1901a600190131fde407c81290270ffe48844e591c903aa496c7b44065804600f42c7875f0e96381a01ec0430016008c01e806511960a3caae40679082161c41e85950f4a193c286406580ca210c41e883f00ce40dc80f8fd9234a249c98d91c9225e3eec2849057008a082c120946f212644dc01a907e80cf0e3c1c98337107a20fc03390131f9a104c4568d45100a01a2033c39300ca000c4208387107a019c7e8806b05e23edcaae864f0f4a20140a2904680d720f441f8049082622b404b880500ee46e2033c83d107e019c0358fad0a123f4c10489cb263600d44b88fd7140a3d92035c7ff107a20fc89782cd06a6247c1fa8281115a0d3c40283051fc9019e3ff86330f0d0196001838707263fcc7ff8fef0ffe0194178850911963fd47e586310f0d01960018fef0cbe3fcc7ff87ff00ca3f2c4658faf09da0a3c7fa40658cbe000c420883d060601ac8ac8ff50a12193c7d787a527ee201428e900a807b010c0058003040a00f47f98fef0e86019403e88cb0f0e) (ReplayFast.packedGroup 6 0x69c53a443f91460eac0e283cf087e2b542e28e5d12c24aec95b95a110da04cc3d3833d089f2a4c1a28311247110fe1e788a303ce2a4c1a283f712c24aec39593d7156110f64518a8d038610fc4518ad50b96079c9e6843d07960f345ac443f875639744b1890525821ca4794443d91460eac0f38435120a258c1fb8345152510d6aa98aa88867062c0d6440b838a07244b744078aca16b42e384df081617ec203850c881f22347b1440b8abe171c010802b2492260c08344078c2a006422784328803172452243f9879e0f44596438d91462912182c35f0d5a20ba144c3e72855092e2b293eb049509ae00c802723ba033a125c019005604c444c85af0c2a00643c9850f049614442c5843309b617ea125c6230c2a0a0c18e83c30de909263c9958c80970e2c0258a8c83eb413497a41a1964e0fb45b6407d8a7e15043d381331429012e025802b00320e2c098824b038629d403e8a9b0796068497a883d1f6e3fcc56782d30a69068603e8a9b079629d41d48163055e012c0158019071604c40fa830515aa20e412483ed150e0e3409981a11e3225844a489550626188c30e826904d60a248c1438d950e20e41d48163055e0e343d3938512c2280a1c6c8390752058c15781c3071a47349c2921714020b4c333926b0f262b3a1c6c7bb2b6e2ac2124ca9b14ea0ea415780210056055453d943b0492258455892b7216a1e9c2ad84df036217ac2a1430587e222340d841f580fa2a6c025802b004207d456a83f107de055453d8a8705062b3c41b8305156204fc0f043058ba256ca0fac07d153629d402581c503ea2a1c1f68a7b060a17141e583a912d60bbca8d923883eb219403e826707e6066453a804b005600641c5813103ea0c161418ace80fb29d4025802b00320e2c098802100fa0f8c1f083e502aa2a1c56a840703ea03fc56741f590720ea40b182af038a070c8e792392432479c16983112b5e199a03ec24b25ea165441e85870b1e2b3c000904d0ace22948358aa915821b4c81e404b805600641c58131049600840e181f502aa0e641f192f507f22a34166807d071a0c140258805201d0fe6015801902622a340e28fb3060a3f1403e88051f8d0e665468345153507d60158019071604c412581c5038e07240fa839907362a341a2840315350e667d983031f590e360e281c70392070c1a282cd15363fbc1f1839a83eb0e341a282cd14ea2a6c14e80ff05460aa45438acf150207d4560438d87162a32125c0190056059c1c58131071a2a34015802102d2092c0aa81c503860e648088ff11f9e3ed418882d3208a4104402904a873307140e18399059a3f241818fec87333ec41818faa871b2a4c125c38d02d20714010802b0392092a1c5c1c903861e6c179438782ce20f41e292f4870718740e2862703920cdc19e83eb0fbd0d9e459931c86a7168c78743518b8a0b621a7cb4f16661df45a8434d958e2a343be8ace868321dc1ff433b8fb61552125c33704960ce219acac10daa2b3a198ca75065702e454043258dc60c9443f85810b1a4c741c186c0864b0dfc1c5931d0b0a1b02054c08b01510c663eb820e861f1c74143430b83ee0312180c0bd017636c217dccb91902320c3698c8685df3d840c842e98b5202ec2a342d9879e526476342cf879e0e8c95a42638f42098ca3a42c78b42133489c42b78dba097a147d509098204cc37e94d0851723cc0814025808621f200fc025003e074a142c7d70fa60102140d265256600a213fc5c90a8a150c25285830bf509f62df8ec684f702e4ac8941284bf0e9495383fc84af110449c42558f921e140fe820e81db08d406380ed273909462e5889507ca21f2111c3a316f200a210ec90525824b8210ac11921d1084e287945b0a1508467cc8494841f174443c420d8b6e4f948b581eb04bd038626a93f080af16bc2e385fb063a1e4c85d86252492015c070420b89aa3ad2104c5cb0b5e21f4021887e840b1df41a589f683fb1c9c3908040806f00dc03185fd140d07e600a8a5883e7217c2c0858910fa4bd404441f193f247f20f7d47727f907ae1e195c912524c743738040808719d498e86b70085079e3e5909083b70e9417440118326553c0088c6e820f171c08341d78fca1f8c3ef401b80360ada0e9c01b1bed074600d8b008377006c7004181803638620b8c01b0c3d058600d866c82bf006c12b41458036527a0a1c01b05b1048e00d95c0821f006c86c410d803656f2085c01b04fd03f600d955681f7006c92140e580361c52071c01b13e5030600d953e813f006caac4091803626a2047c01b2401023600d93188117006c9e24089803625ca041c01b0dc9020600d87c480df006ca14406d803650ba035c01b283d01a600d941680cf006c997406580364a62030c01b22ed017600d901680b3006c24e4043803622ea020c01b0c5100be00d802e806b1d7435740318cb6048a011c5d10f9221e2005c04d08aa10ca004c5a30b7a385c2ef836b1c6d0006004800100861a0c005802300060e1c2c7838f0b0e00d411385f7082606d40d18073119600c201ac00b008600243418003006a089a01cc5a30b7a01b201ac0710002008c1c3858727ce00c601c938d03110026011800b000220f400485990b1e20fc01a80310e9612f201cc5f70d6100c62fb82fa80130e4c4f5852b071e19fc76d833b0816))) (q (ReplayFast.packedGroup 6 0x29d40088343074607bc5678a7b079e0c9ca1d41ef94ea0d0c56785ab144607bc54083bb0aa6127456a40298052004453a8acf05ca087602583590686012c2d585c7074600842d684df0f36563410e854302324cd44b18223081e3c645d542e58022185400c802b0c4e17f453a8011159e13141e480290b8e0fd426f854309da21f444882e5093a06b2276c3cb07a20fe40a88baa898b0d0c1d183fb064f11944b1877709d90b8e3bb84c48053004453a802900960d643e4881110162b3c2fa83430b562a4c56a83cb0b1a154a014c029159e004453a8615003200ac31385fd06860e8c0e481c305c61f6c172849d0a060fec23289630eee241472f82f885cb0d0c1dd8ac10b222a02171c34315aa154c17182e5217500a61a180110b8e29d430e86270a1a1f8419386010c0e0b9426f92490b0e071c61f802912c245a45938535014d181e1a18601002229d485d811905c6161c61f83d10052088c4b0856d222918060088615003200ac31385fd8f4a04c485d450d80220fd43ed889106d214342fac6230c3a185431385ad0c4a17d427f450d8c46187430a862705d616b426f84ff0a1a17d626d801a89db241427645f38b560e8c1fe821508f5039e5af8b1301b62932016c3bb01dd00460738a75159e16ac0168011093a2b1c2f9834b151a0eec54085f515824ca451145f58a5a2a1c9588a228be72b3c0738a75005a004424e85ab0be60d341dd8a8103de288a2f9c5290ccd0046015802102ae0e8c0dc8a1d156229ec1e785c30bea17cca1d82ef058225844b18137027a4aec48280108beb2b1c1a1834907062a4a2f9c5ab074617cc506834d109917ce1d188d3287629ea2c6c3bb0b191646294898a8b1f07240e193f281cf0fd407381ac8b1b2a047bc8ac081cf00b4a83802d07e2189c1fa804b107e185430e81c902d207444468429004200ac073829112b50c2e1e5825e85030d5c185402d959e2b54016804b05020d0c53a81c30b56390c72e82158eee258c10a82f681df07240e182f301de0bc2140c02d009629d430e81c50c4e072414087a70fd20d641c5837f07760cdc2c68c3f16aa16ac0f78a6e8b1b00ac010815700960e2c1dd8a750386154460885c116a2070c53a804b0aa20f441c583bb06fe071400c81c7004e163406590fb2106065c4b090ef256e21c437e826f052a2db22c6c0b914d115461e883a30b561542140c02d009629d414083bb159e012c2c3cad50aa70f442a94281805a012c1408a751562161c56783d1074616ac1fd8961256e427c59a92af147d161e61f8bab16aa29bc1e5959b2671154e1d181c9038616ac232947f04451546232922d04450a060e283590aa100b653a802d158e189c30e87df038a0a041a1855182b60cf2140cad507a215441408c108aa32b541e883a30392070c2d5855108ca088c3bb877d02322dfc17c83bb167e07bc529455187a20a02016ca75074607240e18551187e2eac61e8553079600b423289630eee1df44828b912a9e046417c83bb16aa4ce45374551874607240e183d10b0e00a44b08963256e2414960855124ca3044232954f18de4bcc3bb811916fe0be41dd8be3017e2cfa2c3cac706922ea45ce87ad21e9154e5d5834918791546606909f174d14ee56387af1525115e22b8c3a8a7348f429ac441000114ce4488c968a5b172c9e7452b8f4e47f2293c9d70e1d14861a2851b874a4bb442645198b4614461d2834b197a25b2283d3151e1d0cd619a8a808a0b1854313835706be1e9224ec1690939140e1e783cb161112fe1de84be89ff171c2ab85fa89eb168c2ef431f82ce071c41e83870a0a46cc18f44edaa9e131608c90ba897f07240e1947089770e7c1d08b32895730445f19351167d129e443916a894b20044fd83fe8947168c23d449d907e0fc497a448f92c24aec53d8ad505862a1a246d2b32b39122e2db8eaa89130fec4fd880287330e64549445188a22dea237c56301c1102e099840a88af1ebc5d4445590de1cd42f044518efa2fc2227cb87185a1df4617443f94c629a43be8a3a887b0f8c1dc92f4886b188c30a81c7038608ec378826482b70714010802b0392055ca5b815a880f3e545ba8bbd2b722ec2168cb13268a2c7a15ccba9166a4d6c5cc426997624ec45ad424b96924d445f5404b9446012c1a182b904960e9416884512876258c960856514ea16c41d2838d04d22b021c6c5c907190b4612582b900960d0c1ff8963120a10d2125c24b159d0ae6025840d153503361a283fe8097012c0668a8d049600640158acf153604c41d5816f087a114456083cf07fa258c9608269a68a2aa2066c019005606ac098404b819a06a445381ab004200ac204840702ae102c0258a92819b092c5678a8d049610fc134818b034e114451180cd158109a61348a2d08a22c7c0b780cd819a2aa2134ca9b07560f3c13482b907fa258495d869715a90ae60e1888d23ee570c15c4269879e0eac06a82d1111a079c8fb83fd12c20f3c0b283ab106e071454982af068a255491c8269150d0b461e783ab07fa258456a92b725760714ad090b502661e9c19e844f038a4aecad08133256e42d43d3833d27521bf42e485f70bf2141c8b48a932a562ac215cd18722660b348b140cd8c46185400c80270da602ec06686f121fe43c416882b8887f2a6c21eca23151a10f421f845194f6) (q (ReplayFast.packedGroup 6 0x5712005c00b14450d961f7839a867b0064010802b0392070c013884b28e61ddc2d185a705e65604025845085d70d940254289889a130211dd2d1275906e6207855316b503de1a28e1c8017002c41e80f7078606e497a82a3036506e620183c901ee0f0c0e381c305d60fb41f4819d03720cf41c5823b04ca1b0c14443838b7a48a2144c289150e2b542de9229158108ee00581b705d60fb41f4819d07920cf4144823b03721314232423b801622cca8c823a867b0a9407b423ba7ca08ea0dcc00b177203a45c2839f16ce2e7c1a283f712c20abc1448c2901ee0f0c0e381c329a61ebc61081b91da61bb411d82648373002c5cf8289185203a45c282af17720e7c5b3834507ee2584a6987af18424adc84f8c0301ee0f0c311861d0e5e00540dc85851e750cce1cf8612851303dc1e1849d00160ccc1f28288866703dc1e1849d05d503d6010802701e903de00c8027019e03da07ac19d01e90cc605180e8863f0e8416c4289870e06ba07bc83d0c46185407b828908260ee421e840325ea16249d786f50eae0a84ae18f3685130a24175c00b03690a2607b8623038a070c144838709160fb41f482ab063e089c19082eb0f260da2190c3c50b6e3b5218fc0470eb64f92144c00b036d05d62d292b081ef002c04380f702322aa455c800b0b42133418f810511da23bc4828967137205d419081b705122b72190c00b070e0f2420181b507e22a04acc8e6d17910c7e05e8a80859b137cab540f7843e021c00580f709160cc4166810506422f9418f838a864313342678c1b063f0aa40db42cd8662002c4768905063e0b345c28b3328262b8a18fcbe515d62cec2d28ece859b23b4482800b02622b740db8af1051310f414e8adb15c209ae2df892482630ea44ed40f78392070c9f6400b8b5e143407b8387078a0f24098800b23ba09ac44e818922d64f940d3828907ce0fac3a295c30a121d443ab831f043e0c8416685fa864300842e391a907050c7e0e281c3044e0d0c28082eb08fa12ec1fb896117be2d7489a8b0e851303dc1e2800b113a16bc8ee93e522d609ac0c4850d05121d5c2808eb48513187431387e115aa14ec5408aa9017a448a005c13101ee0e1c286800b07da0f9c1f7832707fe056e4b092b702b508c62ae92d883e311040f8415b95aa29ec29d90b4801703dc0d3800b02620fd407b83c5070e14342d795c302b6221c1f593e5064e2a1c53d80db230e0da4a8c956282b703dc1c383c900372b0456a8a87257229ea005c13107ea03dc1c383c50a1a16bc253916b10c61b0c1558261034e17ac2fb818907e62a1c00d800b068608c41ff828912c2259c95d88cf02b62b04267873d0e0e2cb4a578c1482b70f142d7831f0c49002e311861d0c2a0714313833d02b6189400581068037188c30e86150c4e1f7c19083330c4a4924005c01b0016114c21d448d873e12322a8c2eb06d104c607b81ab153503de07b85510261154e1ec8b0c8aa3154415480f70263154c2d7846f175903de07b83ff12c624145548e6714e903de286832701ee47742a9850d07ea08ec41e81c7035a04c41df80a68b0f0f441e68b6e859b0064010809708be130210ac0db099e391473340f787ea06b4166834307fe258c48280f7073a29d44ed8aa881ef188c30e849d038e20f40b481c907360fb4397819d059a154c11d850d043e085489091c101ee43aa166c1690aa6143441e86230c3a071c0e482cd093a0e6c1f683e90e5e0c9c10a9268859b08ec1e183bf02620cc488141318056006409881c30662161c87c90f3059a2e322c3c34b1519154e45081ad02d217dc2f585f9110e2274286883d04762aa42a992f5078621542c38af3235e2b722c3ca9b29360f4456a4553835a188c30e862707920fb41f4819d03321cbc3f084c3280e29d405d949b1792154c5ca8947223d0a260e281c716f62ec45fe8beb17e22c4c1cf959d07f24ae44b0828916bd154e5de8b5b0e0e2f222a8c6230c2a45cc15186f48a1b2054025443d82d220f421e421587920fb41f4821507460ff44b08963256e24147338b5f17d62fc45cc956517f908c61ab83f28373188c30e82670e5e18540e281b9038e189c0e188991772287c60f8b9f185203a43838839170a0e7c157834507fa25844b1896729a63e844a288ef119e1ed43dc823104562d0c286873d0e7e1b0c316886304ca4ef43bb881d0156236416b9237243e0412286c4cf17c913161c383e3079214342a884c5158115465de8bc90a6b13448a6450d870e0f8c1e2856d12a21b0c2868bbd09a248a45e4450d8b422fac262c3c509a213142b685a117fa48a4276c6c312a1131626883cd229a2b52232c3ed150d103e5ad8a41177a2c3495c8bc8871713342688bea85cb09f410ec0db25e108565708af30e0e2bea0f7c1c5076a104c201902f205a4bd2016c1c903860eec178402987760d641c540118022155c0088a75005207bc567802d043a07140e481c305ca1544077821506fe0ce43ed8ad4842b070c10a8b3514b62e6210ac3a307963c6410a846485cb0b94193cac706922a4a172c1c50392070c077837f2a860ce43ed84ed0be508760f78600805b07bc0088615003200ac31385fd159e00a40168a7483df012c014838b077629d45678a8114b62aa2014c01114ea00a43d381ef043a2b3a0f7c0110c2a006401586270bfa) (ReplayFast.packedGroup 6 0xbfc85490cd0c5e07b632f803682af20fc1f592f48037002c00d81a9005b0c4454d401b838a008401581c900360fac19b83390fb6055a00dc6150c4600a407a80cb001607b40d581b90b0e1bc4132817d005a006c5348a3714ba293421f83a521aa21420f6c0f50196002c00881b9081210d2014c0cb0052012a0eac16707824bd207ac2a5019503be2d684db0ac617ea065c00b0c46187430a81c50c4e03d411681d5081a104c201840904d20ae45348a33145a28dc41b83af02ca0f64065838b03ea4bd4537902f03da09bc51f840b29a1032e41b8a330032070c0138167201a412c0658a291f0203bc1218a3a8573075420484030826002c00c802705720c3497a81670196134c7c0430d96622db4311861505521bccabe8b68857303d431386150c46187411681d50826100c20482690016036c5938aff2762039a134cfa71f524bd20eac0f513de002c0ea8a691466290451b901b12c64b0419341d581ea002c311861d0c2a189c0ea8b3716a209a45a3830d16a9075615580f500160fcc19e82b903aa2d6a19ec00b01ea1c6418683f9091e0ff2186c00b055603d415cc6270c2a188c30e822d00421be415c41d583aa2f0c5938c3f0e320d420ead3b117622ff49d8861b162503d6186834f03aa03d40b48019004e104c2018409034a06a497a80cb15e2296419e8b4283ab0c340ea834f82d2002c00c802714d22f0c5a88413080610240d292f501962bdc19ec0b91f05075618681d5067a29040d28a28867b07540b4833d081206941c58afb15ba16f427482a915e50cf61868a9a83ab176c0ea8a230bb605a4195c019004e05bc06581b70806102497a832b1f050c3619e834f061a0fd4155800b0e322db464b858716de0ff42de843b12c21bf4944433d80161c641a7830d07ea0aac19e8c9715a90cf61e683fd12c24adc2de886f0dfa10ec19e8a6888770ff44b092b71d5e258c96085a30db6231412f8ea70fde1b0c26487610d521aac5eb434f80162ae4188c1a700210c362ed81d580160fcc18684130556222c00581d50e320c445348c3f067b2fdc2d084cd1d4d0c4600584130556075438c888b0b0e0ff44b192c1062228cc193d35114990c462d1800b08260aac0ea87191116161c1fe896325822aa426693511d4e2d520eac1d514810c36209800b159e0c3407ac0f514810c360058413055622bc00985a315520c3451b83cd0c7d0c369ad8a808573175438d84d911223e1c8f788f509ee1d82134cb310c362bfa122c5bf05b105c63be847a806b002c1bf803502e212745378245179105c61e4837f001609a40b88a69146629045168a3714de20dc1d2822b07fa19040b283eb12c228ec85b8a3e84d30fbc56a417180160aac0ea8171048b30fc5aa935b17f905c638c83c907fa258c9608961071e0fac15c817116da2d44593822b05b2036c2bc830882e305c4598935b16bd05c695d871902ce091457f8b3b295e169c59f817129fe4f5c1a74245906e4d6c11580e706122c4a0eacbc301eb09a459b403595360f24005861d0c2a00640e180270e320ff44b092b7048a0aac07a830d034e0fa406783f30b7a3abc437833d0d521aac01a875b064e0c4492f921903aa440a19ec019004210ec19e809687e7188c30e86150c4e29646128b67168e4ec45f2433d89ae185431186f90e320ff44b192c112c24adc43285bd1d5e21bc3d386fd067a1304457844108be12ac417909f0eee1b6c5d4433d8ec2132475385a3159d0c46193928f08ad0c36122800b0e320f241fe89632582258495d8865038a0fcc186831115fe4d445894311a56e4aec2e2862903210c365348b6d05862c9a122c00b0e320f241fe8961256e4aec41c86230c2a07140e1829f07da0f9c379833d16a22c9c5d481650b8a41cc0c890b5061a0c444aa920f048a48d219ec29f00161c641e483fd12c64b041bf824b067a4d1436a8b3a83eb104c201840903e913a6268910082e300640e380210392070c01383bd02e20bcc1e484e88c970eec3f14645a1b63c6a321c1332a5919060e481c305e203bc0978a288c7f298c5348a3b087e0d2c5c94265838e070c1e082648c7b168c12f462da5764adcad08629a5ae42d22a1c4df0aae150a270c14309c1189626f855b0b9e111c3df438d8b5a0e32270c5b500ce5632197c32f06520e6a1c0c5b30f26225c79186e90dc6217c41483810d2a1384020461f8dba329230cc3c51d050756248863903aa2474370460b875e14a44274607821e416a300c3a320d917f62e887c911060fbc43e45f786960ea22f5c54b0a1d13fe1cf85ea88df16b427f43258b5a11ba187c885064909262d98248820f155c083401f87de0c3a00bc017003d079e44681e685ff000c8074243848e090a0bdc3ad02f507b613782fe837b06f40f6430987a60c2204dc83d013517d61e994d28be720e47d04395872a51222f6c38928f10db61b688e68bd70d144a54591803a545a07dc5cf01f516361e694cc837703940dd4589873e395a2a9c39f285904361f5810c8a770ebc97b450d875e52f2046c359011913161e19566813f0fac04f44bb8ba211f61dc83e50049119626f855904ad009644480250bd90a0e441828288a7456c0c38f1a889b176c07f81b4887b0f9444793d8881f04cc06943a990c2177a104c88704110e2e0e381c9107e0f941cd4387907a)))) (q (q (ReplayFast.packedGroup 6 0x24c44b189951416148c3d387ad15ae094454e83a5079e3e5a132c3eb028909562e9924884970ecc8b6411383ee0d7c1f381130529091e1df879529d9090e2ea94fa8443062c0b7930e8253138c09782b5077a0d5c0ee82f10006029c050822101f604a2116c129013d088615a835703ba393c017421d8b6a0194289421781760874763420d838e082698b813083fb169c2f741f58c4a16d40b3844103e907e631285cf0b6a059c2ad84df0a7e47f40fac44900024a2c2428487001507be20c841b125d07b61a483471a6107ae69e83451abd07562d1910f217107261e883a52092168c1fd87f70ffa436c75741c78b4217ba0e2c0bd0456234429d41c392d226244b092b707a216f42d184550c7906ee446821680231b4c00841b989a2503a0d0c6b90081002e00584e08307002c1c04025801600920c0c00b08f905fe00584ba82fb002c30340a9801602a20b6c00b03f9058600582848087002c021415f801607aa0adc00b0419055e0058254828b002c1044143801606ea091c00b0301043e005815e821b002c0a2409b8016026a085c00b028503f6005812281f7002c08740f580160432073c00b0215039600580fc81c7002c07d40cb80160392060c00b01c5027e00580c08123002c04f408d80160242045c00b01190226005808a8107002c04440818016020a037c00b010101b6005806e80d7002c0364069801601aa033c00b00d10196005806680c7002c032405d8016017202cc00b00b101060058040805f002c017404b873e3a9a016c3db233d00a60098c96804f08acac1401ba2d606c200cc0bf2956468a008c5a704bd002e00d829f0036002c008801914d200a414b8bc304ce1c640168b270342012c61f80f3004d012e0e281c70b7a0f441fe896101e64adc9918294805b1c641638bf6804f07140e383ef2a8d0066008801b038a071c00c80270096018c0168a4114de28b42018299285628cc5008808805b004400c8027005a018e00c801b053a2ef2025c0110032176c00d81691446012c5de8413053206941958af2809700440138019005b006c14b829d166e2f242de84e8804f006400885db0036002c013849d08122ef45208297166e13a42dd8ffd1769009e00c801b004e0a7452040278032009c008801b052e0a7459b8b0d005716fc274402780362ef4010c41323ed006600885db07ea06d4008801b00320a5c01083a50b46258c9609473004e1b545198b5509a23a9a013c9632582092a010ce5d15a90066015801b07da0fd400885db001600640e38021004e20fc0b081d51ff600b201ac6d522a500b61fa839907fe258c96085a3066a51ca015cf710023006c005861d0c2a189c0e4802d0826004445881b314b203a441f83ef011e00ac14b83c6805700b420980110c3a002c458883f0c2a189c00d83ef14b230945dc862303aa2d1c9ad8be4802300b4209800b005622b4025803500221e6c25f403588262a6a015c01b052e002c567800b082600ac41f81c90c3a006c1f786150c4e059c047839d111a071c0138021003205840d38a811582002c2098a9b14f61b54597896325820d34425402d805a47dc00d402d95aa07e400d8297001600a400d82670c4618540e286f3005a087c11082eb006a000417f902f21823d7c854863900c6116439c84d5211900d61a1802b034e00d454d83e707921c640ad83fc806b00ac0d381670c2a187400c81c70042189c0e48027011e05841ce803501962c9c5868b1f164a2c141fc8e4c819707140e3942b07ba25845009599080e2f0a01ac1c5038e2bfc59b942b084100b600580290056069c0b386150c461bcc00d861d0032071c01086270392070c0138035005a023c0b0817f0306012c3d280cb239e49b490c910324ce0b4c1238b32819707241cc893f14f500b630a86230de60cd4860402b80222b9c59b8bbd14824ca45e14029853a006e06582a30052006c07a80cb001600ac5ca8bab17522d645d1901b01ce25845cf92b7115500ae00580f5005200ac45881f902ae00b456785870b460e9431e847b07fa1ddc4b092b702da16f44628eaf21723a9c437854b0f4e1cd44168c2c82db161c1d283fd12c64b040be402d805203d4015800b116207e40ab8587068608841ff896112c64adc960802d074a4a3c36d877702da05f661a934517f905b61d285a30b7a231475790b91d4e21bc2a587a70e6a20a4616415781ea00a45e48157177a29045ad815587b6168c29a402d96da30fc4558c2e8057002c07a80290036032c073802d037100a6014801b01ea032c00580e70056006c06582a3172900ae00580cb01ea006c01480e715360084015840d082610240d4838b03de055482583031fcd055e065800b05462f0a073cacf0622140c1d283fd12c64b040ab856d0b4e0e9416880e702d9055e1d283fd12c64b04008825f08f61b0c3bb826502fa163c025844f268a1142014c0cb0052055c24e83c1036d055e0da80298546032a00dc0cb054600a400d81b68053032c15180cb00520754311861d01ea059c1e081570e5e006c17e8241001607140e488b1205e431c0da81ed032e0cdc110821f0a0a07d20f6c26904de2a1a014c01b0806471a00dc2fd01ea032c120800b038a070c014801b081a087c2828357044200b40d681670782055c456834d249643b495192310c6607b20facf5f205e) (q (ReplayFast.packedGroup 6 0x90c7bf8378801f10ec0078a7c887710ec564445587e21f6ca88443b889e102421d834306922a543ed83eb08a24cac547445182a229f221dc5a3040e10ec4b1896512d24b04466898928e6178c36184c9099a2df45f684510e36004c3d387610d06200a228c71b11ea50e40098b0688770e941fa85d1108a18dc1fd83c908761f6c5d28f7f16e510ee04c828790fa0a1c38d88b48813168c1a5852912d9082e53b800d0132102456b820b08761144602843d1775114641b85a306be2edc210838a8877304c21e8bc484172b44105843a889f026455d428f89960a3a21dca5506bf1f240fc420b84160d7c183843b163210fca838c08887f131c4da89bf2582234c404901b16820a5c5b2443b8f9210d4658888b0aaa10ec4b48989098e2fb221dd01b16c110d61fa809903690d7e04c8be68417082c04c835f180a302418384cd1116178c58c89bf2992234c80d8b6486bf082c04c835f27ae30721afc20b060e13342f189b5137e4b04469901b086a2dac14b835e886b1f242e8801f111632c45814421883610640b285bf2425105e2738149024a449a204c4091e4a220c5ff440994220f1404c841508323c944418c2b186e168426589510d8612544ba89c0860f16fc1834407874a18da1bccf8514790c362d1883708361064909837720d90c1e0b28419083620dc2d1892f136a13d2006c099157629dc006826f8b422aaa0a0c2071449003e0d28a9c801b026455d8417083600343d3800e801b026455d841708360034007c4eb262226dc3c7400d81322aec2dd800d15a2050456b800f11062b243d88a9511062b244448a9d01322aec1b9834306963c1c547414181322aec2dd841b083220e41868ac91e4a226c44b8a9d15860f44512861306e2484a007c099157616ec20d841701f229f4a4883eb04de2a52006c00d152a026455d85bb0836105c2038525027e0c1c53e81a508422a72006c435106e026455d85bb0836106417e840906f220dc04c8abb0c12003c006841b0c0a10640c58141034a23fc2ef9213153a27c44da837108421ef496087f11099101e04c84071575102604c8409157510d63dd8a9501322aec1868ac90b76565454783ab086a392454e443581322aec41b85bb083610640d2837994fa05949094373883610642ef837913660dcc1b889528843168c1d283788817168c283896c86f3106c20c83a906ee0de490941818b660602204c417083616ec4c94407a62226dc2ef43f98baa06021f9c4b327b602321c0c1a5145d0c361c0837706190e6644391f68717069458c43819072106c20b84190b821eb44cb435f98624d445a5434f881a089a171d2c1120a553c1718666869b171c2a143478a3a42d202bc5ad09be205402b879304250cf6361936086730f341e78b028607224425393e50c921b8c0b088f481330264551428f882a106414742ff87de0512169c3cf04bd0a3e1d285a7051d0946979834b0a51026626a809884170e942d38326813309442b1820b01320c0c5178b29162a16bc169809905fe133c590889d01c10c0e1818a24866f10b4a1243038b9a158c19c85af1d6a17ec44e8ac305a60c0c19b8bfe8673082c5684337899e0bfa186c41b082e17043d6899924c9082e2b18a2504a2082c181c2d307a2526c555420b84a2082c186888d11460c0a186ca2504a22b5c18682d301320cdc58a8b211cce14b4482950116050cde1f894d715850cd615a9512864f105420c84cf051f1b4c94f934484a30c9c128420b84a2069c53b8a250b9a0a3c2d685fb15ae2aac448820b15850a3e169833504a2069c53b8ab30b560a3a19ac09914fa219416983f5108a11bc45683d1034e29dc2d592af054a2a0a193c1a714ed0a3e0b18837083610642e0828e85a72a740d48251813229f2105c4150832133c16940998132158c105825085ff105420c8e670b521452128cad71556289404c85af0ac6135407088a11132227412881651072171417f83271436234c53b8ac915662a742118b2f07fe2a3c541832b8686098a193c3dd1592499455942ff882a106c20c85a90176254c48189871cce125c2678bbe84a317141ee825101aa064c89289150f4e2864aa884d508820b469dd9536857304bc85d42698f9247f20edc1610a1e193ca12409995a20c9c1fa80990b862acc168832481332b4404c8327079e0e9415c9499064e0f3c0c881db159209a417f42b995a22b5c193816504d20ae20edc1e703b62a5409f8ab2864f0c9454e88a9035629dc5618311944a0c363cb8aaa86072ffc1d88415186e29c426780bb1a110bfe1d2883702ca106c20c895312c22804a1d87fd29fd0bae06a92be858f1b4c7cd40998132158c20b8ab3058e110494342d38da617c2163c09915662b4416382d1953a0f3c56883a50b8e158c26f82d115ae224456183fd12c64b049a28aaa85a32b4454e916912c23972163c5c70ac622544548ad71586137c8b489030356289453b952726722a2414c8a82857320dc20d8419051f15fc142c8d31cb90946220828e83b7158c44687c923fa160c070409984a22b4413488370b86059420d84190afe24c448b88d314321cac54a81e715ae1a5c06a81e715ae158c9d486fd0b92135404c88a703b62a72128c251159109be09f85251336245c395425195a20944134c5a7155509460b285c3106e106c20b8419125e) (ReplayFast.packedGroup 6 0x113e2278c551b0633d469189bb1afd113e21f93e91b0910fe6be844f18aa114414c843e892313446bf443f887e168c2478d232a4e35fa247cde70e3e383a228c2a7089f35f415485bd18aa360c68684e91afd10fe7098e792a4e3c7a21ac75727c910862db8eb688371b0c00c408189b20202124c7770d860b5c12493de883302ac24540c18baa030220ac883125203021dac35b0dae02fc8d18375295256a2060c87d0f8203020f2c3b50fc60d5404481e529190fee1e892b52475057e44280f882870f347c740dd8f8e057a040c8f50e361f043e3808102861a7c3b0403b81ba2414960803a871b25844d98a0107f613d43fe86da86f322548fb403b801a0ec42d5954f02f24d14084803b11c10dc615a8357127d070e00685c507ba0e7c1fe8961256e21bc4368661094618f40e1877b0f024fe2188c1c31cb907be7be9166813315941c6400d83de00340b78099036d0b6e1f587db050d07be0f78ad108a20034188837083df114456b81ef0302176453e41ef83de20dc16d8ad083df003416d849d001a113c2d285bf0832106c0b1857f121624c450582db03de3e6c5fc89db14d507be006844f0b4a16fc20c841b02c615fc485817903de26d42f0849115550b6e1bc82db0b6610540bf8a9c882b114456b4379831610d216dc37903162b24006816f01320b6a1bcc18b08a2003422785a502de02641bc84210362105456b437986f2113a20ac5b3082a222421f906709fa426a035c54b00d5114624b800d08a203fc247849d87622b42247c00d089e1694247890b02f2114424b85bd08361064a1389b50bc220e40b18931141603fc568950d15551146006844f0b4a106c20c9427136a284c5648f0f21722acc54a849d07ba0f6c53e845120b62a2224ec00d089e169420d84191072058c2de921315922a8ca1389b51e1e2acc2f084c90a96284c0214497953a113c006841b0832509c4b183a32b1512561dc810e85eb1e6c17a448f801a113c2d281630836106441c85bd0afd12363e5938b0b1612340ae86fb0e2e1c4c034885b0081123615e946288fb20f42508c9f077e1e542c185810dd21b8c0f9808307121dd443c871700d1117e0c186e90dc611663e687c30081115e26f8b1c888b0f44acf923a887f0ee4444885e88771394a45430f8e260c3a0a0d43909be17640a0895a803f1f6c00f43f9879a526a1bbc7ef10990a1e2ea828685a32584141d2b70085092605581190915084644180f882b7174c03681a2801b026455d800d14ed01aea0392de80871104437886d0dfa1e9c16840239106008c03586b702b5003e4398042801b003c006821115a20f141418ad6842300340078ad10b7a09241e289510d862aac20a84190b42132c10891668493284456141a1878a254441e85b502ce137c0fc8625251650d43e181a0801b003c5688ac9001a003c1fc828106ee152c547824914fa069454e83d1091a29f42de886d21721e9c54a8451056109260068aa309be16f441c854b02ca0f7455585a103de284c12443f995920de62a68ab286ef16d42a58ad115ae2b242a68aa3156617440bf8281153a2a3c1bc839f06ee29f42df83cf05de0b3609982cc86ef2b5c2da883d02ce174426f859d0a96121c1bb844104a90dde2da814f00da019419b437387e2027a193c6d50c15003e007800d07f20dcc2d188370836106456b8a7d034a2a7451283a5064e15342dd8ac90bc226cc4df895311a60ddc80d861315123efc561432795660e942d18aab064e2b0ca838c970026543c5648a8f06f22a543be851a87f316fc41b85a302ca106420d89531366062c04c85e1036a2894268837195ae4fa4561430d888a0952124c52b10d9003e1b985bd0b4620dc20d84190bc226cc4df895311a6059453e81a51cba2a72006ca77001e113c00685a30836106441c85bd24260dc42108a7d034a0c3454e400d801a2acc007844f14ee09240d283f914f910263bb82f487f32aac41c85a108410926568800f089e29dc12485bd1072105420d841906e62aac2d085dd136626d44a98975092a1b0c30c85090a0241521b9caab099a2892124ca9d07f2003c2278a77050209241b985a117e62df45f6839f1e56134452743f994ee003c227809914222a7414083730b422fcc5be95ad12c24adc75790b90f4e2e6c0da85d302a24d1c2ac8bcc86e7003c22785bd06e60de4564428189be16d414087a128ea04bc27188b90a250e2e3ee805c84df48f42a4400f8132003c55d420b891616dc2b88618801f082c564826f001d0e0638b8318860f174426f83f100da50e40d1814189721522007c00d14ee082c0078ad1060e29dc2db814102fe2b5a0a0c14115390ce62578548850316dc26f87a1025e15642874141860e29dc0a08ad705020dcc2df8a25040e0ce41c58b20867303e44428ac285030d0c1a48a950fb60fac22a8281265629f419c88e882830c1c1bc8ad706e616fc53b8381073e05041c58b2107f218dc1fd8b0b06760ce21fcc9691312178c2658b148717221447a916b0f4e1ddc252414194ee03e4442814115850e065838dbb147a081c5c4437986962a3a183c00d15650a3e2db83f8801f02640078c05181e0a3c5db830707150a3e52a8c17013230141838b1907e210fc2048c091efe2e02007cad7089e0c1c22785a3001e28bc1f88a650702290c527828f14be))) (q (ReplayFast.packedGroup 6 0x374040889d064a359a06ecc5501020e546ac80dd01c2040c30e91f71b09040e1e8846881c34fac1e282ff034e14546c28d8119ea17140708d37073e0d2cad692bf05de4b3c4b080d502661bf495b90b50f4e1ebcad38d4881c336040b3883d01c2258495b90b50f5e0dc46a440e19b0218a41ff86030692352206ecd7f1ae231546ac8081072a038431a80dd02060f44317410398aa356425784e7293637446ac84e718aa133c04083950b5e163c155949b0786018c5778db31b3a4c746df80db0d86040a06ecc5501020e546ac80e10c6a133c2d788150c0e03741e882ab29360ff41e18db312ce4c7438389e281bb315404083951ab2038431a863901ba374473d82151c2903766ac8081072a315407086350b5e037415546399b0a02041ca85af098a0aaa257cd5901020e542d78c5505561314257949b1ba118d644384af0c5f526c66d40e198aa0e5431a8081072a356462a862f1e4a36146c085af099e0f1498e86c310be1ddc07c826501c2139c6918aaf1a92036c081c34906820ffc2b6896112ce102495d88ef016202dc0c68135020503862e48df506920ffc4b388cf0e7a37fc37e80e110f2152c3d384a48c5f315431786358c6a549c6914635834e33d2317c0810c3b221c6c24395872a35f2041c9290105144e05e851327c90e561ca8d590c3a315431183d1137e234c314d5991a190e5615283948c4f13346b84623838e35c230ec1b7072a02046c2861582be06d2305c0c9005d1826342871113aa4c9a303c3a3073e36e20e7c6d1039e0932247c48f1c29181609985888be30afc196848a8bdf16dc2e6c88301b90e561ca8d7c896708a406a86fd09650e566ac83951afe31546868d710b8f0e8426885a1017a1b5c2e691670aee126c4c788d31276171a2e6c3a1136a26fc49a88d30b8f05f41ba9598849f07dca15417d817a1b5c12740ed81da04b40be4395852e0e5225cc6ef0dce0102250c0f903690e561ca8d7c824b0d5c0ec82b5024a029a1cac3951afe31542488d231ae236142d08646872b0e540da446999b6526c6b843959afa06dc04084b908d20f0c62a85b7092216e46ac8d371b020d2c1ff896711de04b4250839512b516e60b4835703b20ad43f181258722393ca918237024a00ba25ccd7d097206da2c7ce771e120fe46e744b99afe020410884b906d251d4a8c84e28b171a1c36787408b0f1c04363873c8973352462a84d101020f0c6ac84b90b0e0e7c15783451e32081c4b1896712d223bc46789890b16348c2508d7112b6459c09985790af616242a988bf0fe654ba2c5c2111b01161e1318d36859f0b3c85a403f8c6a00fa0fed553262e07f218fc5c5063d16061e8949a8207040c2bfc0070a1d15c613e92bb136616fc2d08746895f0f4425744b9879a12e201fc03f27c515a68f889a68ac7224c9e64543ab424ea43b2866101b2042427a84fc8a77168c2f0931526a114d673b8e471c2209ac784452d8b7e4d0413e452989a25392040c0811b05113e47588ed2a3e24141b789da81033154010844f1ae214a467a83cf26b634340408d23002214b2244c5c5079e00442d383a504be11ec1fe86d90d92258495b91bb275219843b28522810314a467a935b1a1a0f3c2d383a505b2186c1fc825f0b72361466d86c30da616c46bf871b1122136447a8761297602042fd87a70d060fac6c0854b1a920d242444529a6b634342948d23034e336c3cb852d853635fa295c6a9105514a61fc81a719b514960b383bd09c60ad41cd80ab0452269a291c70f13b2140a28ec841121914561e883cf1c29144e361858c807f274c281400d801a00fa287c00d10f5141e006877e837b00340de4505801a231a281c00d12ad13f6006895889ef00349de44f5801a230a275c23701f5139e1e783cd1bcd113e0108c551ab2139c1508d7f0356113c66d44e79ab200842738c551a4606ac66d8d7109d6554c48192bb27d20b0c6c244e7804235646bf8d2318aa06ac66d85ab1ae21b4c26784e709d706a467a44e781761022272c6d3099e248c39e836f06d64b2a270c22b0a75136e978869689a72244a6b44bf8eee212225dc88d23ed12762b480e08813036c08088eb11da4aec4ba90e71d8d00866be8409004231546c18d59097635fc24e8d23053612fa24ec4bb1afe0f3480d89691312134c24e8d8489a7168c1f895071efe36040b88d36897712ec6918297097f34349ad8d7089770f3431e86d31ae112e61e58e5a872f0fa48f48395872a03ec2cc8397242112ce1369438895f0f3473d44ab8dba02f45048a0b12f626243f6849a894316d406a80f101d604040329480872b03ec1ca8497890e4842228c0bd0b1910266be802118aa360c2288409092e4cb46bf9329052e3432204c4511b06008462a8d85081235fc24b844fa6520a646864409892e16f4227840888a3360c01084a108a1075e6e381d6894331540d28cdb27d235fc99482a31a1911466c1802108a236146c1802118aa125c204c5bd1b02168c204849d83fa35c2204c9b3136a4adc48292c121a6553c4b686671a9204642048d3688a3168c62a8d231b0a114438f8d7e88a3114424bc1a519b511462de844f889e34dc1068d70889f22941b182a71a1a52b4a0887770a9656246b3443f875601d2010c02103690a1614289be848b0e9412240219afa10fc22780211b09) (q (ReplayFast.packedGroup 6 0x1d2c3af84c10487176c0fa81b68347123c155874b0ebe130422385cf0986121447d87550bb60f1c0d18013024622ba0d1c3c7091e173c155874b0ebe130c2428487047e176c0da85cf0e961d7c261859b09820f240d181b7029214f412188af06420f143b643c7891e0aac3a5875f0982111c22485cf09861214a6a83c72a96028c0208097009206121e3c48f0556225c2e7874b0ebe130c2428487047e13041e485ff03ea0f1a2ffc5db036a173c2ed826d03f206da0a0c1510fb605022cec7a71d65166675893a907b631aa2cac5150b2a0f741ec8c9286bf16841af459583d614522c7c843284514566398c6b0c8e31e221cc44123f211042e794d50a2a27e421c4541998a132c65f4539832e1192230c079266d0fce41e85b3251501de2e8921480e726ac1f982cb0a91013626f804d00e6025a026c04d08c101ce0398077249114c667490b51a59145622089e4892f07f46c8416b82d64d52247c2a30011112e67f852d1a5910ee298924888731af4397441799d2191c67c43f38b2a1dcc1cd43c98b3254dc00043838b461684738432f8a92203c2a0414b89a213347374061829601841974365aada3e8a007c00f22d64f9418c86e700cd0d7e2658646866b17449e6430d8796346a183c4d10705010e88d8042803f174400f42f98ebe2f42177c8831ec50b9e03c91ee85bb1bb47914257991632dc3238cb2801300243b74255873e050a102c83f046a0d920ccc71b09ae13ba004c00906be06620f5c5bf13d906662ed81b502ce002441f85d1033216dc26f859d025a0fc40f58485090e049c183820b0f3a0582072c4d1099a35d2007c5b70782039439386190972003c21d41eb85de027a0ccc5db03d606d2042c199010907ae00483f102ce20fc2e884df0b6a167409685db090e056c1f98429054a22d20eac4d10d1106660f58d4f069634ba08bc4cd1aed02160f58d42801300240428c5e801300240d085db036a176c004848f025a137c08b83d10b6e20f404281670ba61674242848700ba01b42238515031f16846294117810a313a004c5db036a045c0cc8008822f533c004407d86b20cd2004c009010a3142004c5db036a156426f8009010a2fa42ed85d31f46045c173807d193633246638ca30efa148203ec5bd07a2063c6508c9903d60abc220807c831f312c62e81d51899045e2da841726ca138c08b8257092d0026004816709be16d429c400984aa152c06a85db010a2fa426f82dd05f200240c787a70bfe1522004c205064632ac6548009192908166568cc9198e081464d42f9825a16d41e085db0312049c17c42dd85ba138a12ac5db036a065c12a418f810a04cc08b818f18da31d463b904918f10b7606482dc83d707b40f542f9811a06d2173ccad195632a464e81d519290b760da841701190a2e14585e28007000c16e422d87b6396208bc0c7089502162ed81b5022e105c2e983c10b6a04b40949365299e0a0427180ab018e01b401782570a961564116808d08920e241e4936b0f4e0b9470b853505ce0214043839285cf19f40ec939105f10b962d185a11af1095e26f830d05cd045e08b85db036a163c172905b0ba6062c1e0816709be16d409682570a96156400085352516178c24389b5137e4b0446986070c1610e47d180f1011a0194888460b9d2e3bac9df8eec8c0f059c2da8001251612140b785db091e0174223936b0fba10e498742578b6a137c0b3825504ae1124000928b090e019431042e5832e04b40a7814905c9163e2ed8199036914d62668ef6871f176c26e8ef1071d14a634d86a100810666096855b03f2066425744399cc2365c7888d4083330f040b38149029e06640cb806d05aa018406395348727178c479810480131df4004438fa1c210e48d54117822e168c2d08d79022e168409685b509be176c0da85d302ce20f42ce8487090a01b40d0848f00ba111c12a85490ab21e9c6ab83d11d5e286c4698ef31e223a620d0c55b0341045e09685db036a045c0a482ee822f04b42da84df0bb606d42e981670726068c1c4838f079216742438515089200bc03281168a2b137c2e982550a92152c3d38e16872704b42da84df0bb606d42e9816720b603ac078808d00ca045c1c9851504de48f43d382550a963c3468e444b819201b20ffc44b03fe1a0228ad23d127215242a587a70645139e266839f1f1d12be26f81f51271125e063860a8923173c49c91ff0a7d123e8b586190dda22ca234c3a51d4d047e38e811e880732ec2658cc0872b135c02142ef811a053c172c06d04b3018424b4047808e0a9c06e4047804a46b406e829918aa00940238081042a16cc26241038bb600940d740e18b7a3612023ccdb092216946c28d230c8e35fa012c02501ba06ac62a86271af9009606e80250542038406e8047015606ac62a82e51af9011e06e80250542020424580dd0102009444f916b0a1216dc9d786e31d6e06ac0708c55081a1d5c02382ef020614046be85351f121dac3ef867b08e6096494842efa7d20372172ccf505ca348a012c025053a037210ac41301b9040e06e80ff0101009606e840318aa037407081ab010216dc0128395042a11a4766810305dd11a670285a1091d0e5678e8f171cea549c70642ef8c4617842d08f0a842b14a42488f16820726cc95d827d1a4500961dc85d5004903860d280dd872a) (ReplayFast.packedGroup 6 0x1052125c3df04950b2619482c8808f123c023427b910611f2116c885091907ce44181f283c30d140f041a3875a09ea00dc09b00860bec084801b02af13246908d751aca35ec2b085bd07f61c1c0f8836f01aa00b200dc09b0bb6220c0ab82ef0035038e3c5879d01c5026e04d80431ac9063e41e81692156121c2e78151031e3e8a04dc0430212176c0d18cf306ca026ca008d7a83470bec0218d771a42068c6dd8d7b091e342c11684671a8d0d966ba84d118a5010e021810905a313346284079899635a2021c07902120bec16881db019611cc2b084cb099207c406a8cf91b2616fc02142d18ac2132c26680cb05a20bbc1b242d189961334264848f191e320c215854108be16f416841f1a9aa10e433a81f088e70f341e883cf1bd510ae1e683d119250d962478cc3191e06c4641407982121334628810909920bec26684cb06ca3164239807908560f442de940119fa33ec1d29049071a152c141442b9b3233fc6cb83a50b7e0f3c1c692bb0856179203cc4410b9e543c03c447382121334265836518b2176c04d8459988a500462f442b826611921b2c109099a0bec1b2848f18ba311c0d88c4886cb04242668c510856042426682fb08b23124247836508cf054423244599b76317a215c1090717132c2668c5886ff168c1bf4067910a0c3c033437f874a0ea2033c3bf0632019c2c1885d0dd201a40b0948a84d30f341e88e7280d716fc509890f136a42d49d495a10d2e177c3d386fd026603540354199a6a2341a03cc71b03325354a9b92ab0b2601e20edc56109be09a203cc4410b9e11942ac8079266a076c29f40718bb60b6c0388c96841f083c6ab40cb8ac2032a17dc2fb1aad0c661df806710bd0bee084820f899a313a065c4df0b9e110426b86a723fa452c239842b08b2032c95541578f22055a105c6d328e50716032820a81c7032c07141b38b7e258495d8191026611946b241b1879a12820c1c6d30c79026e38d830f110a1744107809b1c35042608489ee81370c641bf809b0361042608481c5091e060c1c18d2b03660a442338e7326b638ba148cc7b191a129464941b3891e174c148838b0307123c0e2857703060bec80d81b312c6345c6bd893509c10bee0d98c5e8307123c2e9818305233e8c90a950f0521060e2bb81c5079a123c08480710306325c17d863c8aef123c0e2810905ca317468a8d7903063aa42e38d992a1e3642261c3cd1ef218f43698d0a838b071468e44c18a764d4436e857713a1071608481c48963355c6b0853b1a0d071624784b11f4603546ab8d61189e071468344b18306313a1c5c1831891042608485d302d2176c624838b030505061e68ce51af6387468b41098962174c0b485db028204241c5c1511f4606dc075818f81e20e2a084c48f0306063c2de83cd02110d9662d8c4d045a311a0a0c48f028212c468b845f1af6259c477836518bd0e2e2db883d09be01942c7826f0716082a25ed3e522d619242c786f4896300242588d571ac6341c2d085bd0bc226e44778c4f06cb060c05e8364896312c468e414182821dba258cdbb1aae35740048d07052633540a0c0f9028201c2252c5bd0a75128636e863c88d3333c69582c71a4d119e7548d0088bf0f34acc44359a02468c66743c9877e1e7c42e43c78dae1cf2190c55b08be3c8a116c34921724acc10fc3a1140506762de85e88307060c0ce821f064208b42d08eb3065f350c3d78d5e865b168447688ef12ea26e49be4321891e01c40c18d070bb6358c091810c843f060c6ab4219936a500c4dc419d83464f5c0c18071091e341c6b188390b7a08b4a0782191aae350c68e8cd50b4202f411594f927ca34c4361819c843304346834183834601c424781830432176c10f856f010a0da492f8435036d090e68990b91a09087e172821f1d52090c6bd421f9a2a06cc68b4219834601c42ed93b28307068c9eb8e61091e08649eb81830b42526c10f8ea900963334a7c8d02843f526c2d08d17074202f4acc8f8f12c615dc4ba849b0d8646246724183a7ae35ec685959912c225a495b89891d5e178c3d3854b030508660d193d7091e08642d0821f03663aa468a421fa7ae087c121d35b1b31087e9eb848f1a2d08666bd8d790367168c23441a3891e0aaa0cec2af074e15f2091c4a1036d04366ab8d1d27623582084cf8f0742311a051c3491a35025e62e8c5f188e2674629407b9d5a552c3cc804080e7043424540718b9e123c2ed82ab0eaa1d2c3af81a3048601cc00980a3115e496c10c8071043e01ec95584ef097a048c24381b71da2122a03dc441088e025c02482f70722521c03340738b9e123c155875f0e9606cc25e859b0b26068c955944109de090c1b4808507921d6c2ed81b7036a26ac0c5819d01e25384137919100f60c841e2850107360624196807280f71e9ca7085cf097a121c2c992ab091e145c2ed88af02c211942a5806500f632d4084821d0eee200425289f518fa329c2338caa821323dc2188097044d01ee1728109165601ec26683cd1dea3bcc0b88e98821348cc92c91e5239649443328109138906ce0d184b1091e0aac3a5875f0792176c0d990ab036d002e312800a8487123c15581a30ebe1d2c2e789ab048651ec19741a3891e0aac3af874b0b9e176c26184c1090a068c1e38447036e06d41f888af00ba0c821e3c48f0556))))) (q (q (q (ReplayFast.packedGroup 6 0x16f42f089b3136a4b04020805d00a614ec6954053a56e42e471680531c4e4efc1ef8e2506aa0ad44cf81a51bad017674393511c55014e6d081fd1c5901061488c908003123c00d8009000210f402e80411a2e4ec46cc40418b42006c0008009087a0174296848f038e26d44828053034a0102029c0970b42014c66640979bba276a02ecc5f091e16842de83db0bc23acc4da87a7120a07e462391a30a76319a029d3fd2762338a000c48f0036168400493e90002014c06980971ade135c0d2805c812f16842de83db038e3acc4d989b513721e9c95b890511de0e540d2809704864ff49d88dc481a7173c6288c5f0882137c1ed859d0a7d014e000800927d21684029852d09be33c467f91fd07b61672029c45918a101060288ce6800300249f4801b0a9600040d285e3136a241424785a10082014c72993fd27623752029c5e3137223bc4da89050b423c343d3809700a64ff49d88dc1282a374a04bc1511f46116c06a9397012e36bc1068e34812f4b0448295531b5a4efc6d140538b42014c0fe8e3b282a3942029cdad033a3692020c48f012d00062a585e3136a4b0400493e9091e006c2d082830a5a095c1ed828d0dfa152c2d0801b091e00249f485e3136a4b04141852d04ae3c343d391ad00020104028d3b119f901066f0819d1bb1000600483df076e059c2e7848f09be16d42ac858f00020bb4243823f049614741cd82bb00a209bc24381670b6a163c26f80d3083e112424f8041005e10c410e84132ae1014615d85b509be00241db848f02a60b2418d802f00ca0624789805100a6087439182268507152c00493e9091e006c04b426999924d4464442579c464d446f142199d124d4471741c59a564d4468041578882076a084d3e91a59032e2a59520818733f49a88ce680f333341638d1480b734449a88d90809b1b4c36b8d1480631e14020401b80620b440188d1f003635bc1ed85bd0012013444f83b90b664c74371849510be1e2c3618ec92b2620f42d085db0bc23acc4da87a712ea01e402d40938086076a03cc83d05da010c23f93bb093601b6280841880b7173c223936b035e05a41f1814902a24a2c15f848709e10136018801b107a1684004805b0a9616cc26f80791a3e35bc1ed8eb30b9e01b43d3853f02d206942478c51009a48f40688413071d01b66b7854b0b7a17844d98457082d016e02d80311de2178c2ed84dd091e006c0048d2d00da017606580d100b901b62e7848f0b420694021828304ad016e0188ef10bc626d448289b30bb61374247800900b601b406880931b560172036c1a50086076c67c405b80623bc42f189b5120a123c00d85a10012191c02d843480bb104c885405b8b42191c24781a5008608640364043907a0bb424385b302ce163c223844900ba0712018c00905520e2c01885bd091e11042d085e11366076c02d804302ae059c2db84bc80b7110401885a10b7a17844d981db091e00241dc883d0086055c0b385b700b6152c26f846505020fcc2c791fd090e08fc16a80c280b7168422080310b7a17844d981db003614542478109043237a2021c48f0012016c2a5804283b74adc95d85cf1dce56840ed90b4843316842de85e10b9e08641348dd6843316f42f089b32576173c77390e32b42076e2c9864280db16f42f089b3256e14542cc90e30dfa1e9c03641098b4200c4220801b07b6191c786828d0f4e1bf4036852d19f101b62de85e113664aec2ca851501aa103cad0405b8b4200c42de85e1136a24142478009034a10d42478009034a03441f185a1006216f42f089b512ea241422083b9107a176c1ed86471e1a0a343d386fd00da024c6d5810908da118c1c28169107a3e8c8f48f3b2a7a05240a7847f090a121c017849b047e1b0c1cd8863116e1afc16f805a821311048fe8545032e11da049cc652346320a036c1690882173ca6a953709de164c0cb826e8063123c00d85a100120b2c036801b0596076c24784410b9e16842f1803118be0a0c7428e2f02121b5c05e93e522d6024c10c42838b4214b4141403180360b2c2f189b911de076c2478441001206940658c5f01a2441c885911308da118c23590d1220a445c27c86311302273c1f1840d0202440c06a803123d214bc89142cb899a1502036c54b18be112c021c4df23fa11942d983b9107a05a41f1814902a20fcc2c78487047e01b41cd842d00860b2c170850a84d31b5c05e826908e90a0e4dc88cf18f238846f183c70dae02f4134c6fd0431076e209800882af16842de85e1136a24140ab86471bae07bc6cd41579bbe468c6cf41099d0a37ac7178db50b7e07ba065c30118d202fc64440438b660cda00dc0090ba20602005c1670b6a100c176858f029e121c00540098036002408482fb0086055c04dc0cb1ac9006e17d8043001209a400d8109099235e46bd8d7718a60e942de9049071a152c038c28309e5002604d801b05f6010c69083cd001233cc03881db1ac901c62df8d79074a0b942ed8d7705b614646a38d350692146c09785b509be0ea43bb85ea8013010c690801b05ca35e417d8009098635d49eb80708137006c613804319b2010c69082fb0012314c9588d0a8037006c190809a882b14d465b44038ab612ba0f6c1ed1a8504961e0812486530eec2dc41d583aa100a176c1672155000e17680028107220c04142ef8baa) (q (ReplayFast.packedGroup 6 0x6c6ab8d7b07a201e42478c531a160e841fe896112c625a495b890513123abca0987a719b201c46ba84c70a96173c26f80430a7d01c602d8d7b00f2123c6858c530036355c1d083d107fa258c482941319b2258495b80010bb628446bb90b900e2351a03cc05b0036355c1e885bd05ca35e41d28c530c2601cc6ba809b1aed01ce1d283d10b7a41240e4838d12c64adc96083771d5d01c65a281b480d70f441e78e0a80a30e841d18da68037089c02d8d750002176c0358d7b091e314c6858051003635e427485bf005f00bc679405180b6123c6858c5300d635ec2e882271aea014466c406b80b6089c6ba85bd091e314c68584d1281e01c202dc05b000201ac266838b22563142035c05b0002176c0358097005d01ae000805b168a062c071807300f201ac0b780d31b26171c98740d380b6000403581a500e62d140718079017a03cc2d085db1d52071c6ae8d4301a626d2035c0730002016c5a280e300f202f42d0813b1b26339436b940f00d6468a09dc0730002016c5a280e300f202f407985a10bb616f40e3940f136a337c66980d392ea1b5c0a9822480f3168462c8c5f0b7a17840f789bf1886234c0d280d3189d01ce071805b0002416c0a78b4501e6123c1f685a10bb6311c6888d051a2e0f5c11285bd038e3acc37e89b5137e1ebc79d89752582234c689847f0b0a121c0ad8079034a341c00880cd07fe345468183430f2a36a40394079891e311c2d085db036e333403c8f6d01764462071c29f0001034e0718c4c812b0f2c008402fa0b6155439680f318463cec0a4814f0a7a14bc26e8485090e00bc0b0842f012a1a9423c40978e3a03cc17c8c2280d7025c483405b80b601ac67785a10002123c6228ce7099a4d6c75485c719fa33fc0658cf8815f0e841ad8375005901ae02d80010bb602bc035848f188a339c069819d19f9034e67c80bd0996034a057c05b19fe16f42478c4519ce02bc02d848f19ce33e436b8c45017a13342de85a10bb617844da89b912ea23bc467817e815f1334a078ccb02ce02f42d0821d19fa227c9f285e10d8626d44ba849b08fe0fca02dc5db00b606d2049cd5f165e344a02dc1890126176c0ce85a1071616fc2f089b911de26d49608975126a123c000805b00f2013419d80af032614ec62e8acd1aa202f41ea813b026a093424d8499020a1204022850e832716fc2f089b52582123c68a8d05228e0f543bb813306c2064a057c04d0b4216fc2f089b911de26d449a820f0a7631745668d511a7e02f41ea813b026a0e9c1268105015e0734287420f9a2a10fc68141898002024c1f785bf00d6007c08f8335110a123c0c4820f099a317462d8f7f0a32312a0c4c5a10bc212c44df88d3031214ec1d08d950c6e35420c4cd151a26101c68241579a26468c67040938bb606d412185bf0b42176c247838b0bc2024c4da89b91b26317c68b897511de233c0c440938bb6090c24785a10b7e17844d98157136a4b0410c809323590866307805b009a104c94d4079843201e2121c9ef044f0a84000421d899a14ea10cc5a10bc214ec4da898d19c5071676c81ae811f185c3c88785011e153c2f8419d803606ba0c9c4df0b6a04bc232833e831302f436b817f8936040439e847f01aa1bf479d415782ae1372073d3e50c3222cc3c5879d01ce01da071c3cb2b31032e442833480d717442b140538b4226244af937c8083132c2668c8e805b468c05f959080131e9c213400180020024690401b8b6e05fa004c001001201042cf85a505ca314c66c817f034a137c07f8d7b19e6549c6ba80430036152c248401b80120004247804100a601ac11585a30ada0b0c06d92bb224a00b44d987a70dfa178c264801b113e45ac2e7804301c60b9c9b5406b834a376ca008e3c80a7173c2d285730ada167c24785db184e369c6e483b9113e564c98e84df045636dc37183a71dca12546de87dd088e014c2a44041891e000400485cf18a6342c0358d7509a21c7c2968d7b19e60104028d32900a101ae000848f18a600249f48d7b07b6342c035807199b23594a0081a519e501ae2de93fd2822503c481854b099201c2029c151035d01460c08d788083069466c401ba8023bd2000c0090b42006c00084c909961334028824100d63bc46618c8f0082296c5008a0b18ca4aec4c48053034a31ca035c05100021334264801b0b4200240658c9114b64d449f48c612582324c03581a518d5032e028824100021334264801b0b42002406593e9199209a420a8a5b1402282c63492bb1312014c0d28c788197014400084cd00360f6c62e85bd075e4d4436e8a0100724adc2a5839518a101761ae842680a716fc1ec81930322177c06a81330195014600084cd00a5000600d800100a2017405e80d31a55054e37e849b08fe3cea069c5a10981017602880010036002402e8c9080a300042478d008003002400d800101a6054c0c485a10a5a069402841898012006c00080d302a64ec46c8829319c5054e069848f1a2a16842968153034a339a0a9cccd0f2e3442069c05318ba017652d853b0b7e31140d28c4280a7123c623404199864d446414001891e006c2d0800900020104029843d00ba3a2410c84ab1c5d025e4bd90e680bb002400d848f000201040e389b525820712029c0010012014c0844041a7d20102029c001091e006c2d0800910ca) (ReplayFast.packedGroup 6 0x3e6c3338251023202ac36187770f9e34d2056cd7518a6052467981891a420e946a383cb07fa258c9608905111a32c43d381a719b216ac0bb81791f36199c08c80ab016a02b436186cd0d8a1ddc3e78d3509fe046c3bd81bc83130524679829702e3342c99481a719b105261d28d4707960ff44b1896112924aec0c5872b1ae2052469080db05b206342b6813308f61ddc0a68d7702e234d485d812f05c633620a6c88d0abe1f2413f812a82934b046a383cb0b960e9441f872d0aaa12ec6bb83490b5a155c1718cd902ce05240a68d0b0daa39344258d350eee0ae20a6c167078208120a4c7a70bda118421d4077907e01dc62c935b1a2205246a683eb03ce363c0a68cf9032605a40d3860319be34ec9a68e66829b4d6c68885a7074a0f3c2888d3b056a05349718d2707f20b6423d8cdf0b861ddc09790bb1afd05360b3814c829305240c48cf88327349c1fc81a719bd06261e581a7029b526c66f414987960e940a48d8f111a12ec693901b01b60b644b085c3257635fc0c6855f0f9204ac099827e82930f2c2d383a5069218dc28d89610eee1df495d8d3b0e5635fc85d82e9025e337a03bc3a5268a282c506890911a6406c03b8149052e33a46248e67034e333a0a4c3a5268a282c4848149188a311c8d181a7188505261d2934514162424733935b199a022e0d38ce680ef1b4c2d382d2802300346ad8d571aba05246ae8d570da6169c62784cf029a341c04581a719de0a5c68e80db0812139405586fd00ee0204a57890f258200420a6cd57189e133c36985a710ca043405e83af26a24ec425d861f135a4b0c8a98a091abe1ad4342871111de2774080810511be017c993408b82de26441e08d431aba313c26786d30b4e0a5c68e80db0812139405586fd217e046404592bb0e5635640958d5f09c634c40f6891082571f240dd408b81562804008d5b909c634c2006c08b001a36346b18d7b1b26366400883cf012b069c67f400d811602540958d791ac2362c006814f18ba133c1e885c52a4e34ac0a68d15009a02f4acc89df09b6258437e80d525764adcad090b502661e9cad3414d829a3172006cd61001a053e0d38cfc801b31746bc84cf1aa20f442e2814d1a2a013405e8b2f13be136c4b089630e061bfc06c80d725764adc49a89752b4242d41268499026a1ed4006414daa4e0a5c695412b812a022c0b7814d1ab6053c4c88d571a8604ac0c48a19122a568409984651aa9062685a87a703f20cba0bfc7a70699053e6ab816f1322313ca938d1d07ce053c6839351135a2804114824e829f313ca9382971a39053604a808b029e35cc72e8961256e05346a3909f004a054c72e8961256e4aa40ed81f51aed05360a68153834e33ca0a6cc531cba258495b92bb074a171495f861b2b4242d49d480d51a4204cc3d386fd2b4d02560458d751b0e316404a81a719f102566c88d5d157e186c244408b811635ec6728d931b321e5c62f408b812a0534045817f1af1022e04581491aad022e41c83d1074a053c6b98aa719b2314c0b185ab2652342c72e8e4304be25844b187770d9a1b1495b890502ee05e408c80ad02a633cc0b481891a422d146b885c124ca43d44378d770cc21d9404585031a6a08cc13a4189a94a42ec6b84153874a16ac72e8963120a05e405680b502ee258495b92bb07a2097c36286cd1c8617141678543257d05360a68d74812b02546b98d791aae35ec66c8d471cba25844b192b7213e0b8c6b8409582a6358c6a98d93012a36620a9c14d02a605fe6b08c5d0b02338a0a9c149029f1b4c2d383d104bd05366ae8c590b02337a0a5d49b19c50526627879719a9051e6cc952b1aa104aea958d591afe169c1d294c10415043e6c38d8b2166356a037d3e50dd20c3c1e2806e803b32c400e87e481eb052c64640a9910a0c3c18c860d015102263c5879d01e901a63ea808900d20f22054c7170151034e15a81d90776034a073c359056a05a4095864b047253143c480f4814f1344638409b814e0d54073401d88521c4ca648cb107e205a441f876b0ee23b2c1cd823f28820072037c0a90e2e043a02ac795193e0d6437486e300de14aa001c3bb02d20fa41ac82b52612015417994c7298a000c037809a8277132c0a1412b82d2192c1ac81d92919047e0eb80a5814a08fc00ec01d12b5040e09581e281fb000408140fb851e06ba078c36b13b503ae15a8357232d039e129839081c70eec41f88830f2a327c49486e703e5034e96089052a0901fe1f5883f07760ad40b3839b046e531c1aa952303ca074c22d807f0189032e37788530dce03f490180f4805f0ad41f48169070e08dc1dd94c7005d026e27584fa812f07dc14a407986b20ad41f4932b2a4605340a380fb011a0962032c12d0b6a0e5c0cb80f101d60234032927c80e30dd40be404380864d1202dc5670609010e1b59264805f0d643ca94c500aa01bc07d932a803f427c6f295251bf1004e3d68f0c8003016c00085db0086004c17280cb005e016c00d8d570bb600040218c5300260b942d28cd9019635d426885fd1aee0a0469a834b07fe259c467801f1a8e0f2c0d9401f819617f403b833d01cd004e02d801b1aae123c68583a118a6010c00085db002635d42689139005d004e02d801b1aae010c2e88001023e007c06593cd1aee351c6bc83cb02e2004c69a404380b6))) (q (ReplayFast.packedGroup 6 0x49946b88c5327fa15b421991bb19e61ebc5a28d46801b003c1e880d30866003482d80612b3200dc1fe406182660f44008896112c64adc4a48905126a499406e815100c233346218cd3074205f43d7834925b501862d48e62806f0e8c666400f9a2e0ed4672400d99fe332c29b8ce6800f0a5c00280070292349c6ae8d75001a003c6c98c59034e33e42e280db05b209e41cf834304c634ea007cc591b1e0f342d785cb00c6221c25380f91a9a33e41a480db006e244c95d894112c20db41fb8195073e35fc0078d3a806f03e467c80db07864c74373864902ce52bc0c68d7f0266058443c83f309be0ce2006cd271aba337c1fc8c58800f00140a48297000a0034690800718a600dc6bd952702a500de62981671aae0f346bb83c30b5e20f42e58063110e129c07c8d47263a192467983490dce036c1ff834112c2170c95d8d71031a0584007813309be0da41379186800f355c1e68d7719b20e8c1fe8961256e001c6bd8707275a5294ab2886b19e635c46a387a702a208c46b2400d852e0014006807b006e34746b1806102de313ca93899080c300dc6b18d1d078616bc05b8cd50b5201846778c4f017627843618863012a0854a528a13120a04c43d08d30812b13542ae853903e1018668e9527189d00de01b809500c20314083921b06960d240d38ced01d633aa083c70707a20ffc4b092b7294a21ac06e87a7026a11040834135834e33c2062c1a719d1018601b8095018a549c69481350686098c030413587a204d2062cc5b189208ec1a1834b04c6312a04acd971a5a025462f83cd01b635bc06283430696098c6a0414d89aa1574a6e40c58b920ffc1a089610b864aec06e818d0aba0b3201bc3c30b5e20f405b8037014602b41e68707029a13540a784cf07f2332c0b48171142e286c4a088cf11a61cf48b795ad09520ffc36180d519a20dbc1a1834910c609cc669879f0f1a07a41f48fa3056a0744062918f2a9905c638394a52aca21ac06e8cd30f4e0544118414f89aa053438383cd188a310c1d183fb07fa17044b080dd256e157443581f10f4e065c118414d8b8a549c1fd83a3188505263c992a0826b0ffc095c96125764adcad09265216a043e099817f01b9034e6af8ce12936316a05bc29700ed02b66b18ce507f2317a051cd5f19c20fe462d40979aaa335c6b7858118a101ee006800500f60c9414b83c30b5e4c7436181a7012e355468f8d6f19e217147984097899e314203bc0771a3d01ee0068297064a00dc03bcc511aaa0fe466b40379a3a34b41e8803680c334740568d28809b34740518d28806f3474624949b199d003600283c30b5e221c98e826104ba001c2f783c30b5e221c42f848b0a12018c1208551001a021490c8471249d0036443856e800f16bc44384c50359001600384130009001e003801518ad001e0028007054600dc6ba8d0b0daa314c523800c806f0014151860f000e00dc02680070546183c0d586d301a200445e585f91cfa310a008c011017a02ec6664037806e01366888a5b0356337a01bc6d30356034488e8011017a1e5c6664011988602fc623400d83563362003c41318ba35e40038d15017a3644026860f223a06ac068400798ba001c6cc8d911af20a64695800d099e171410b81ab19c5001e6c88d7918ba06ac671889507ca0de46958007001b06a467e400781b602ec2278c62800b003441f80111af236446b08d8b000e079c6ca8c5d000a33f401b8d15009a02bc0304037806e34ac1fc8061834e338a01bc169034e180c6718d3f1cce0d2ca3b40059b2231746bc84cf07d6001468a804d074202f4597858d12c6259c695893511de1cb40be81010452035404b400598ba35e46c883cf2936338c0b384cf03ce36541f582fd0b9609041e080771a56036c03080810b8652bc16c88e312260dbc1cf8941119e09c469f82770e0a162c01b81d90dfa001443f84d52261018606d83c102ce0f3c1f5883f0fb601ec25483ff073e0d0c69f82b5018a4cac0ee81fb00c101ee4b092bb031a04cc1188d6c80ef0fac41f82350c061cb42aa833b1a7e4f04040839f052a170c17540079ac236446a883cb1af23174a4d8ce3029e31746bc84cf1aa20f2c0038d15009a0e8405e95990b1a25844b189671a56252449a88ef0e5a155425d83ef02fa04043d38d9504520dec06a8349052a07a418a40079aa20f2c6bc8c5d2936338c2678acd052e34ac06d80771b2a0d241ff88f10b2e0d044b0896312ce02ac05b80b1000e15d495d893d119e0634a6c858b0e0a04d427a850509fa1eac15987690a0e138c69f40779a56317406d83cb00ee258495d872b031a360c099814c80ef35e4695888d0f8e0f2c62e949b19c6036c26784a9019a0ffc1b78d3f0686076427180ab18c6437c47585c32a3e360c03d872102550046006801100ee361c6b9810f141a234c80d8d251ff6169c369830b1a9501de0088077001902d61e682b6815b0d2c68c407780ee35d462980ad0292348480d83cd12c2258c95d817719e605c40f38d77034e336406980b482ef036ca57818d1ae204cc3ed834c829301dc05681e71aee0fac6ba8c53107e0a5c685932919b2054c1e78b2f1c9a258c69a89350a4902d61288d34815b01dc6ba8c53029233cc0b88d7518a6052467983a51a8e0f2c1fe8963258224140568d77034e33642d5817702f2) (q (ReplayFast.packedGroup 6 0x134c67783eb01b60c246a1403d80c601340d3802319ce136401e404d809a018c6b085cb11220f140a280ef13fd013602c8d2b1a020134031c53303590136448815f00de0c0c6748d1b004a0f3c3959089257634644b08815009a420a02cc53300b101862d7831880b3016468a8ce7035a224403783031a0a0094844856f1a0501660d684d90b62172c44885fb08be258495d805700a203742ae83031ad9015e67e85131889014639594af189a01bc62e4045813235da01ec8912036258426992bb08de0fac0284007800e00561548004800f001c14f8004800f001c6ad8d73000a349400a8d8b007a01146928d4b2a0e363402b83a50b4e0f341a282af019a14844b089630f021dec95b89490bea4b0484f87a728e635f436481f90ab6337415882230a8e04cc08e811b016606f418940459ab6008c6878c5707f2019466e403d9ab6349401e804500af34e40748c56808b352c67b80451b1a0334a9589611afa156c22b4045906e352c67b81e127ae05ca01ecd251ab633dca5c8d8d0c36315a011c5a7016900560038d5b1ae600140da803d1a96008c44b83cd008a363441c801504560e841e68345055e009c10f8cdd12c64624a7b8935128a0922022c21104f6337407b8d38807b356c01e8ed3036d00f61168d8d1072225c1e680551a1e34e4115802714223372013c5a9017e05ec70e402385ba343a00acd3929f2327c20d8cdc800f356c6b9800518ae001c00a8d8b26b60a6c6874015800e356c6c4800518ae03a469c834b036a066c6c683d1084656b46be896112922d146a582af0f5e5582003cd5b1b1235cc62b80e91a720d2c1cf8d25079a0fdc4b192c1000e1aec6c540079ae6001462b80e91a72356c1cf8d25079a36241a583f712c624140988cdd12c24aec0038cf702be363400a915f1a9500566ad8d891ae6001462b80e91a720e7c69283cd06960fdc4b18905026233744b092bb000e33dc0af8d8d256e54940c78d7c800f001416186151b190016002800718ae104c00a4005800e35cc6c380051ab6315c0db81b528da03a42678d39073e008c3f582111b1a0f441fe896312ce24d44ba88ef119e009c687803d1a4a0fb4079823520b603b41c381330222352c35f85530c3207a43619361052900f61cf82111b1a0f441fe8961256e52940d08d7c804f133c36b80bd0e7a1d0424c824d039e04040828703008a017c01e4023800e356c62b8015000a06dc6c38d73036a2f646c493fb107a03a41e28d39073e0d2c0118d0f07fe259c46788ef099e0a5c69285870e0a01946a58027091602ac06480c718c603544ad815b026635f43d88588804f03a469c82af099e0d2c1ff8967119e162c4b18945073e2adc08c82d70eee1de430c84f70d8604b409389cb0e82027c25a860480470ffc4b388cf12c624d42ec84cf0dae02f40be873d096623c2006c6c328e9001e0028007054645cc361800d1aea344414e8d27045606ac66f83ad0059003607f91730d8601640d5829d001a342c6908d7b1aee33641ed83ad004e24cc9b680b918a5003614e8059114245cc3fa86490dea1adc0d580d1001a34b467282931a2d003600891210e0e3124267910b09aa347a003c005000e00346ba8d5d1a22015c030881503ce34ec6a683cb068a008c70e8cde804701840f38d4d102a34ec44381a727ca33e430b8023211235fa030c8871a2235d42d78d8f0732349c1e6806119be006470e86c306964c741df8d3a80c3363c1cc8d27110e34446ba83c527ca09943618d4d0692087c4b1893527be02f462c4057801a015c44c85af093a35a202bc00d1aba364c1e88d111aea015c1ad8cde80af00346c9800d1aba363c1e881a719f2015c95d92b72b42499485a813302fe35fa02bc3d11be2344201bc46f1ae1009e49e92b704561c1c2f99265275a009c6a38d71058a33ca007cccd07f2311a006c2ab0b5e00346ab8d070dae313c26780bd001e33548d183ad1206241c01692b711de25ec1ba81050932021c2128399006e226424e8d54806f358c6af926501ba05346aa400f801a341c6ab83c5034e0bfc67793eb189e02f42678d6309b6036406b80d507ba1b5c54c8d5f001e00949328a13142e286449a897511de24541268499020a568402281370a1d003e2e283dd13be1bf46aa84d529a900360068899001e00dc8fb8d7a806f003c685800d18a64fac66c8899102a16bc1e89599255e25842b681ad093a03cc95b905b10de1e4c18e856500ae084c37e86170f4611da007c00d113200dc2d7806123ee003a030c865093a025a028cd050e56343201bd3eb001b0e6400681a7006e342c6bb8d7b19e601ac597896125764adcad09265216a04cc0bf8d70806f069c13380371a2e365c67f8c5f0dae0e8459784cf017a258c4b3893512ea23bc467817d0932040408287410e7a08bc06c8608806f069c1e8803719f6339c62286d72b32133c05e896112c6259c95b897511de499424c810501ba1094043814d19e100de1e8805100c204ac01b406180a20f44acc896125764adcad0869724ca4ea485a813301aa037437e87a70f5e569c1188d4480a3024c6898c5b12c2258c4b386d7099e02f495d92b7126a23bc4678741049a0414ad090b50cb618cc2028826806f56b41ff8d0306920dc4682400d873200340288d0b1aee33646bd83d107fa25844b192b7120a) (ReplayFast.packedGroup 6 0x2e8462d8c5f18a61eb42d08e1680ef1eb470b405780ae001c7b8806ba8ea098427140578006001c7b883cd07ea000406e85bb00d651d409484e30d8602ac2c68d0b00ae3412035cd131aee01461d085a10ea5001e7b88003000e0f340288047091e16ec5d08c5b18ba168c039837f18be0d241948c4c80a3001c22e8003079a316c62e85a3001b176c1fe800112d200844c48f0e800f000c7b8800d000e0f3402385bb091e0144033c047025236546bc8d5100af1334790400d800e0f3400085db004216ec00680518b460e94309906d23ae15340148d96806300a4155400d877a0fd40b485db0252138c6cc83f100520a1c45a94b10c2210a48ec8dc702d9001e1e6800d008e123c17280311b2a001c08a400d879a176c000802105ca00c46bc800d1a2900c67ce8073022d00563dd8eb2801b13347544003800601440068d1918920054023802f0b76348468d9167079626cca4d92b7199e427c1088d2c802b312468085c71a41003602880030e62003400a8c4b18a60e2c2d0864718be0fc40714015801a01440188051001a0f0c00180151a8213b41834015808e16ec1fa80151af6459c05689bf11a60cac1ff40158e62176c38f83070b3e1b0c033400d80a2000c1fa85db00ae003462f8c470b7a1112006c00d002a3502006c00d060e345c115858d034602ac2718ce480a3000c0288c4918ba0f340c18c5280a3000c26880511a5634641888d2d00d6340402380e7061a3e72035c3f5062234b42d18f7909d20c9c1e585bb0686346c22a80dc80a313441e680511a7e168c7bc8f9d008e340a028c3cd09a201440238f9d1af2526c671879b025e18ea028c3cd09a2176c00082e5004216ec7ce81430742345200ac4d10b7a48a41fd86c3073a2542001c051000634ec6938d91079a31641fa8d7500020e2c2d0949b01ba337c2dd82111f1e364c1d0856b1a221eec0178d4c8007000c44b8015189653e4a798c9f1886311c62986c3015d005600a8d19079a0fd40008d3501ba1684266949b0b763e3c66883a11da6340a00ac3f50bb653e40db400398ba34fc69583cd2a0e366400a81290f36338c00185a5255e345200acc5d1af2000417284cd002a15aa034c5a50c01015e441812280a3014442285db00ae34ec693807d079a01dc0104057aa82015c6248d2d050a01a202bc057189601ac037d0bd137d01ae2ed884500fa00841ac954118be168c81d854b18a21a9c3cd90fd105d015e1e69541203625844b492b7131201ac02b8d4080d718f436184a30eee55042d1884507ea176c03e80210b763e742ef84c9099a152c6bd886f1d5e1bf43d3806a80a301446938d4d07a601bc03bcf9d071635d2037c3f5008e0aaa028d50700a20e942d18c4d1aa63a9c036c4cd1a8d0146a8380511a5a01b41e583a511f101b66248069838e3482028c3cb00a201b41a18069094623143bb854b2036258495b8eaf0f4e20bc3ad882c80db0f2c1d285a3108a0fd42ed928f1e32146c361896112d21ddc95b898900d216f44378eaf2076178437e87a70a961324035c6a90ec2110c417406998be01a468b80471f3a13346bd406998be4ec46bd405180a2346480d8969131235046258057838e34d2028d5071a7500764428051077e10a402b87170039019e1df8ebb06cd018e9c491de80c3217c98e86490121016644b805480af22141c0806680a30c3c44280a902ba1f640344031910600c2026c5b310c6022411c94de808b4c4c395403192520f0c3e382ef0b9a0e2402288c100622172022c5830dce12e442c80830ee900f60df81c112a900de3be83ab0c8900b63dd8d4e804f0ec41d78ccc80470eac1d88cd08033334c3dd8cda802b35443dd8d82800b0054002400f9a521eb469140079b2a1eb46c14005800a0a94002829f000e001401e800f1aae342c6908c531af6006466c8023294235e2011c89d001e342c6ab8d21007a35ec26c804508be258495b9525006d00666298153063e342a007c03d001e34746808d2d18920f449ad8d2b00320d6c6674019834e00649f58d28803333a468e8d2d07a22cbc4b092bb256e56842989265021d003e01e800f1a0e358c627822b003235841d786dd09c200b44998cd52576069c1618cee803322742e480ef1aa9003e01e8019004e008c00740278046345c623861b01150066026800f009a00441e6803d00a2015c00c83f919c500662d7803d080202642d7822b079a016441c806119c2006401386c3263e34f2030c45f12c24adc03b95250aba037202ccce51b2e050400c834b0d864c7c6a04057913a052a028c22b079a31746218c5f0b5e22742d480191c3a20e4361817b263a0efc625404d834e00f40268d171a2a22749f286e300a24fac689405189b217246738c470586245450c92bb12c2036c44e95ad2a4a44949d48d0301ba1e9c37e8061088e1a640ff91ee809b00f402683a100a2015c1d084510d864f941a88d9880a322746cc835119f901362d88c5d113a4f948b586c30b9213642fd806d0b1900f601e8d571a163484629804d00a214cc6794051906e0e84115889101b601444b0845e80a30c24a8f83eb1a8d01366ab8d0b00c635e4448815f00de0c0c6798d47004a014484492bb1a6a258440a821f069235da01ec04d007a3474680935b189100f60268837112200f46838c4f075e08ac2708933192e)))) (q (q (ReplayFast.packedGroup 6 0x168c2ef8f0f022e2e8203cccfb06a633f200fd2bb256e012400f8cfe80ef019c02492bb1366067c02a80730b463c3c6c789bb18b501ce6c884d118b901ae2d0838b0bc101a62dd85170b4a3f742f091d709a22e82033ccf919f6311467f84d10a9a3c9ca524027800e4fa40018031000e01640068053136626d495d92c1009233e467e8cf3004e0b1c05584e31995014e17280551e1e0752013c2e50b7633e467d8c4519fa33cc26880270a9a1b4c029832d020a502c4da89e700be25d42c59379093101662ed80fa80ab16ec8ad85e10b463652024c72b04fa3132020c5a1001100fe6a3952b1af500c600180fc805308ac2b48808804f17848b380a680431344296401b808203d2006c00d1a31006610d82f6801b001c00c8003001a33a49f48d2d0bb60004691952b1a3656540d7400d99d200046908d230b7e349c1b1916713664aec3958d1b07be0ad44cf8d2d048e16fc151800c8033000c003801919d203f46948c491a42133422981088033176c07e8ce91a5231246938d210b7603948b385a108a626cc4da8d2d25764b043958d1b01f634ac00684690da612fc03f40178b7e00366248d271a0213a4695400793de000e00b8003000e00346248d271a4203fc69587972649003600680011a42348c6248d2d1a52168402085bb0a9a17744d989b5256e24140d2926501e2333a006c5d91892349c69484d100023484691800d0b4216ec2ee89b5258206940c08468800700649f48019000e000c0148e548033001c00b8d21189213340d28ccf1a5a16f4a0782a71a01005e00380031a39003e2d2800e800f001c62580070006005c00c85d91a6233449f48d3b1a6a1e5c0c08d3e802f005c003801b1a7a350466883db0b4a00040048d368037001c0018019834a34c200bc007000634c400b80ff1896350469d81551a7d005e0038003055234c2007c4d11361001e00382a3001d001e0038029001e0ecc0d280191112104400b8c5918ba310c6238809106e009c0b1822b1412282c506893712121434aa781cb023248141788c4d055a0f4c4ae4017801e001c00c8889005200c40d280171a2a338c6c882931af1005e2ed80270092000407280210b76153400b910100ea342a00cc00f06c2001c21487211962003c01883b3007e006c00c40499b1e344c9948ce0807f0ecc15a809103be372a018c3b30bb20fc441f843d2b0e223ca81842901821c8405286a3030a077c1a7816b2a3a01241b940198cea0fc40b4811e802f337ca088d10801f001c001800f0062123c06e80290bb606dc6278d5f1aae03948ad89b9119e01ac6ae88b51ac210a437e8a6c801f001c00185db036e084401483f10bb600c42478329008e16ec1728c4f1ac235740728d570bc21b4c4da89b92582233c4248a6d0eee1bf47e09545002e040c046809f26ae11dc81140098a9a01da003c0090006062c987803f001e16f40d28c430002336466d85a1099a00646709525000e124a00cccd9099a168400083db0bce1b0c1838eb319be016400c403f801e33546278d63007e357c2de8c4f0002355c06e85a1099a15342499524807f16dc75d94f90d860c1c6ae400f807e33546b08d630b4601546af8001001e020202ac3db1ac2168c62780010102355c08684cd1a0e3acc3d387bb00f2350a01fd30d034a00fa028c809188d00fe6718c43007e337c1538ccd2762336201fc5a30e3e310a017d09f1a85007668388091ab900260018051005e002400e9593189d00762de8001003a011c6b88d0d099a503a00ec5bd003a5044a07854d099a00fa00ec02f0bb600742a6803f099a02ec0e389b911de041404383310add00fe6bb80ff1aad00761df883d005e16f42d2816f0bb63c342ef87bb0f5a26d44dc890511de00fc26680bb1dde041408c808706620074a7980a30136353a00ec15700aa3412004c02f000202040048c4f18a6004e62e8a5b054e311a004c3db0b7a00742a5854d00260434a09940f1206133495b8d771aca21b41b180088027004c0fe803f9a160a9c6ab401d8e620f6c2de85a51d623c342ef94110e121c2c3d989b5120a019c00e85bd0b4a177c4da89052822554c01f40679a2a554c685402f87b616f400085a500d235d462c8d7f00ce1334a078eb31a221eec3d68d4d005e363a034c71f0c8e0e2c62940679aea125c62c40519ac6317c6bd80011b0a16ec2d284cd0bc226d44829553033e366201fc5bd0b4a177c4da92c11d6220e40b183b1007221344de803e803b0a9c6b040139ac20a9c68a400f8a9a004a006c54d1a45001e2a68cda8007001c68c80071892001c001800d003a011c694854d091e20f400780291ee2349c103834900d1003e696800f1a421684191401d87ea00c46808f711a520fd469683d12b32258495b926505020372006c00700060074006802900a2011c2dd8f7100ce0e9469380751a4101a60928d1a80a300341fa8030801b00340238d2d0a9a0f443d683831c2d0036028800d1a59014671685a300a100361e883a107060032028ce2d00e638ba00ec0031a52001e00e80071895007600180071a7a0fd400e8051008e34d42668e8d00ca0212028c007079a0fd400080dd0b76340c0288d34803b34f41e6801d008e16ec2a6806919a1015e00080dc803b33440ba8d02800f015c00380031ee201ac1fa83cd05560fd400e800101ba) (q (ReplayFast.packedGroup 6 0x18c02c843f09d2342a031c05900be00fc01382110016168c00785db188e31641938f79068a0f346268ffb1891016602c805f007e009c108800b1a2a36442e38d7880bf00fc0139507007e009c108800b00c6011c2d185bb073e007c02f406380b2011c2dd803f004e08440058d9109a20e7c03f805f82860a5c04a4059804e00fc1088c5c80170164013803f107e002a02cc00f007e009ca838d5d004e00fc00780dd0b760844019404d89d2341a019cd57087e3582013c02b007e00cc013800f02be357c1cf8c5b001e357c6c780011aee03742e385bb1a260a5c04f4033805600fc013815f001e00cc1a58001003e3a3406e4033807e009c0af800f189e35740198d07006b021c6ab854d00bd00ce007803f058200cc03281ec8067009c01f800f1aae313c0af8d5d008e13448ad89b911de26cc4a4854d001e2a6402682971a86347415787b107a60c5c099813912b60354631828b016200ca013c03500b20eac2d182c1001e123c02380110b76102c6af8d77004e133414d85e100de022a030cee30ae237f202cc03500b234ac6ca800f1ac20d2c62e80470a9a081c14d8d9080b300d40078d611b2a0e7c023807f00c100d601a800f00b2357c62d8d1326b635da02cc0350056102c022c001004900fe00789ee806b003c6b08d9506960ffc4b1896925822624000807f1e1e00fa015c00f0edd00a60038d3f1a0634ec99481a519a1008e0038d3f1a06312c69d802b19d5003e14e800e8043001c6818d3519d609ac625400f801e00842ec81808043016400740178b76364420e8d8e801f0a8c0074011814a312a007c017034a4fa400780111a4e333c68093291891004600b8003001e00840088ccd188e1e5c6854011802e000c0078021000e008c41b8c270daa20241158029140200446298a4709a213a401a857b0b761bf4adf8cdb096e1f6c6694021800e008c9f48d1119be31640b1822b106e4fa4a5694130efa240c6c795bf111e54546a6400f802e000c9f48d911a2a34ac6718c5d02c608ac1d3800f0372504c06a85790b76240c4ad8d832b7e05446a84017808a223c9f480630042005a031c00719f633ac67e840b01110086003802100c634ec4dd8c4a80c716fc1d58063137601d462940639b1e31649df931304f900866c88c5d00fe0082022c06307ca030431594bf087a1fac00393e9015201cc6818d3f19d634ec69b80451a5d01ce0ac938f0dfa4fa40398cfd19f233d42dd843f19e501ce9f480a700e634444dd8c4680e70eac41b83d902ca4fa41f2822b00e61b544048a01141224f4a8f95bf119e09cc06f81210e7502a66938ce91a56346c6918d01008b011440440739afe01cc6a640a787b234546c18d5104560e9c09f8fe900e5018e9c786fd27d246b4000800700c6009404580a5014e102c6c789bb19f5018e0068d031896018c67540a79a2a018c67e40a598ba102c62d40a3800e312a050c5bb01c1018e13e80db07b2018a039c16500e502360468d0680d70eac035403780fe34d46bd8d79006e35da03ec5a11a5a34a403e8d26813f16846c7813b1a51027669d83111a7d026e1888d4c81330e7c1fd4097800235fc041843f1b0502566908d27087e34aa049cd571a3a0d7c6ae409199b2333c672835f19bd02366868d170846344a045cd231a56102c69440859a46347469680511a3501de6918d1d1a5a108c694402d91660da4042802d2b4501861e68076809b0f0c2d9806101960f0c0264089800233d2043c0011ab1007e00f8004810700046b8407f85ca0012019c0330afd01f626584ac80bf13342f189b512ea24d405e86d70932502c1c981cf00bd01ee26e828880bf017c9bc40778b7601da03cc5bb0b42459c7878e1e80ef15342fb406b80d64d4202ac4cd00a9019e509890f136a019c2ef4073855e0df4395406b8dba280401c8069a5764adc033c3472b41015610485e080a724d4a74918880a3427c95980cc806b0ebc01a404f8a5220ba024c1991aad00fe6b88d8326a2343201dc1650bbe26cc95d89b507ba3ac470b86972b4226f435986610f66147c2819213013a120a018c001007e35c200cc0c319e5001e2ed8019036a0b0414e8006805f00bc6b1402da30200b46cb40198032145c16080070062138c094905b052e1642018c2c1000e176c14e81b6804f36546c780751aed007e1c583648033000404082150add001e00382a9000600340188007003e00641b185bb0bb60714013804907be0ad401d890313660bd4aca8119184e1784039954f1886008466f4049804e16ec02492bb136601ac01f402799f2311467e815519fd00669f4888f0bb655a41b185bb038a06bc0138049257626cc028854b0f3604bc00c8832804f176c0d781c506c616ec67c8c4519fa13a4673879b09c604bc12d82f6803f001c018800d0006007c01382a906aa0f7c15a8067007626cc034804f01d6014a027cce51886549c66f403ba576267ca578c5e804f001c9f4801f000e00c400680032abe0d5415a83b30b76014c4d989b52576013c02a83d9004e52bc0c8936f0482288462c8c5d188604f401d405599fa42bc665404f86aa0ad41d981670fc6138c097804f014248140ec80ce80a3177c2f185a300e5009e4d989b525764b04a578c5900a2317200fc003001a00c4003802700ee007c4d985170b76564c02a8079028e) (ReplayFast.packedGroup 6 0x5c1518032802734fc69d90b31a69002e014802280130084005800f0002009400480131422000c6bb85a1099a3aa414d8d1280130f44003842300560022009c00f000200940058021000e007c009801b0b4234d40288d4680370f442de80071d661eec6a683331a5d004e013800f003e008400583d10b7a001c009801b073e012c1fe85a112c225a46ba8793256e26248dd84c70f4e152c1828d64802700d40094027803e0004012800b0042001c013801300ca006c21180410095006e02c8d3a8027002c1fa89ee8017002c008c29f0005002e01080070002007c012800b1a620694675845301fe34f2005c013001603fc6ae400b8026003c0008025004200b400d81a5001600bc0088d568037000401283c50b6e20f4010800702ce000c01b83e111363db48b5801b011d00de677952b1a8500b6009800f003e0f1441e8021005a00d40d2800307ce001c6ab8d07038e0e9c36b89b5137224d4467817d0e7a175c07982290dfa09b4089403581da000a016c44d00270004012801f0042004c6c78d5d08a6069467c40278002009400f8021000e002c2ed802d034a009ca9584531a9d009e6798cfb007238cc6764013804e004c0d2800f0002002c6af80350119009e0078001004a007c01080270062015c6798cfb19ce26d42d08009074e24d4038403180060f7414e803e804f000c00080250042009c14c8cee804f000c1ee8299007d0086005802119fe08840058003004e0a7c6c94027801635ec00780030b8e0a5c68b40218316176c0da8015853a000a008c187038d003e03a8015004e003c0108c47002a002c62f800301fe31742d18011258220241508c58804f06946224021802a006e14c8002802b01d400a8c5d0b46002c62f8c4f07a2000c00d8c471ef20a7c62c401b989e002c62f80a300a2313400a8c5d00360194622401b8016317c0518a210006099c0e140158016003c62f8c4f07a216f40098c4714223164acc89691312459c6294013852e000a007c0a300060a740008025007600c4627400d8ace013a001c01b0026000c00780628007003400a800f0006002c62481a50002347403b8085142201946958d0126b6348200ac013001e0054031801b801e312200ac013001e003469381a5001e003462484d10006347402585a11a41004e030800f80360aa4009800f001a000c00a85a5041a1c7c6ba4015802a002c0484013803600540078c4307b60004629802718aa01bc07f801280371dbc00ac00d034a003400d800f0b7a000c00080dd007a00842d1801500ca00dc12a90f51c8613343d3877700b6359201bcd572762341a00ac00101ba0f6c2de801500a201b412a4015800203746ab80151a8500860068003001e006c01e80210b7a284403f8036807b000406e83db0b7a00fc211803d008316846bb403f9aae01046af40379ac200dc6bc403d9aee357c01bc4cd04a9008600785bd001a000c049801f073e0fec12a85a11ae9006e00d8c4f008a00340078003004201446268065188e06c462940318846316a010c00d034a011400783db004201cc62e4021801e16f40068003189e026462c401b834a0032007c00f001a000c00d800b000233946bd8c5f0142015200dc00b0b4a16846e6400f801600340018001004a16ec6bd8c5f0b42133412a8220801b0034674800f235900562668014801f003400d8031006e003c0108cf32762339a01cc54d19f5008600d800d006200dc00783db011233cc0108cfd19ce16840e3822b017a0e9c00489b500a633ea007c00f19e6071c4df88d320360a9c677400f99fa108402383db142210dc0078def008237ca007c00f0b4237ec2118e08801f0f6c2de80091c12139c0074037801a017a018cc45001b00348d640118b7e019a006c0790036004462480450e6201841ee800d0706348469581c7075620e42df8165136626d495b8069007a4b04437886d007221343db87b30d661e042914011808a01e400d807d002200dc06d803f224a1e9c13e890f258215c400580311aca35e42b3824500ba012201bc07d000e01e4625803f18ba314c0358c468023001c03c8011000e15c401b407d80360a9c4f74037801600da008c01100f346b400d8a1100f201f402283dd1a520104690407d80c201e603c85710106006c03c803f04fa245450c8571142254946bb407987b2006c01f807300eb000462a4073942201be62d804118a5018e0068d21041a333a01fc00b1af634b42b88c5e8037006c01f8cf880bf002c67f403f8016006c67f8ce906be33ca01dc00b18bd006e2df8165000200fc02f800d0036018c41b88450b460eac04085e1136626d4960884d109e1e043bd806f07ba3acc1468069137a1984359803b09ee10fc293406f801a002c739843f1d09018e0308d21001a00041068063004a36ca031c3dd0b4200342df800b00fa34ac693833301fe024a030c00b1a59017e2b8805f2a4e35d202fc571001635ea01fcc49004f002c62f8c5906be314a005c0070015003e0308ca88017017c007800b007e000c0138d3518964d6c14d8d0280bf00fc013800b0006066c69f4027800e002c69d800f004e002c14b80599a06312c2e38d34801f003c0058d3080af01e48ad8e088057168469a40278016000c01f400b805600fc0139507001e015c02f800b00c601642dd806f1a224d6c6ba406f80be))) (q (ReplayFast.packedGroup 3 0x4adc84f8d51087e351a003c0070139000e6b0804d1ab9000600480210b7a001c03f801f0bc226d496080010096004a000c00900fe00842de801f0bc226d4960801b000200746b04001802e0d7400d800900fe00842de801f0bc226d496080190c1e01fc2de801f0bc226cc95b800100060f9c2ed83dd03d642d49d4862d133e03543d386fd0402080c15e823d00f6042c006401b800e000c00d82991a61006e0018009004216f414c80331ab9005e004807f004216f400f85e1136a4b044d992b7000200940038023002e006c01980310033069400c40239a7e34ec69a80431a79006e0048001004a007c03f80210b7a) (q (ReplayFast.packedGroup 1 0x26c6a84003801200842de800f0036000c005800f004216f4004801b001a3644688821d1ae9003601080090002003c26885bd012e16f403f85e11366) (ReplayFast.packedGroup 0 0x5002a1dbc0088009004216f40008003000e002c02880968017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41284 : (runProg 6 (evenMask 217) (s41284,get4 s41284 0) p41284).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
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
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h36 h64 h72 h76 h80 h84 h88 h102 h103 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41284 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3075 u64 64),Z6380,(R u1 Z3 1)⟩,⟨Z979,Z3873,Z7373,Z979⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z4620 u102 102),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2493 49),(R Z5272 u36 36),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3263,Z6608,(R u65 Z129 65)⟩,⟨(R u88 Z1179 88),(R (R Z4062 u12 12) u76 76),Z7772,(R u88 Z1179 88)⟩,⟨(R u45 Z1880 45),(R (R Z4804 u72 72) u102 102),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2626,Z5579,Z2626,Z2626⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3430,Z6990,(R (R Z377 u16 16) u24 24)⟩,⟨Z1363,Z4196,Z1363,Z1363⟩,⟨(R u106 Z2178 106),(R (R Z4952 u12 12) u76 76),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2791,(R Z5786 u36 36),Z2791,Z2791⟩⟩,⟨⟨(R u80 Z710 80),Z3649,Z7122,(R u80 Z710 80)⟩,⟨(R u93 Z1485 93),Z4447,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),(R (R Z5044 u12 12) u76 76),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2964,(R Z6098 u64 64),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3094,Z6428,(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R (R Z3973 u12 12) u72 72) u76 76),Z7540,(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4698,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),Z5309,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3306,Z6656,(R u65 Z226 65)⟩,⟨(R u88 Z1236 88),(R (R (R Z4082 u12 12) u36 36) u76 76),Z7835,(R u88 Z1236 88)⟩,⟨(R u103 Z2007 103),(R Z4846 u72 72),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2668,(R Z5614 u36 36),Z2668,Z2668⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3495,(R Z7033 u64 64),(R (R Z481 u12 12) u42 42)⟩,⟨Z1393,Z4239,Z1393,Z1393⟩,⟨Z2209,(R (R (R Z4970 u12 12) u76 76) u102 102),Z2209,Z2209⟩,⟨(R u103 Z2827 103),Z5863,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z767,Z3729,Z7145,Z767⟩,⟨(R u29 Z1502 29),Z4496,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),Z5088,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u106 Z2991 106),Z6150,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u109 (R u93 Z3150 93) 109),Z6522,(R u1 Z43 1)⟩,⟨Z1095,(R Z4006 u72 72),Z7606,Z1095⟩,⟨(R u103 Z1796 103),Z4732,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2549 113),(R Z5472 u36 36),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z268,Z3324,(R Z6688 u64 64),Z268⟩,⟨Z1307,(R (R Z4106 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u103 Z2026 103),(R Z4898 u72 72),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2731,(R Z5669 u36 36),Z2731,Z2731⟩⟩,⟨⟨(R Z533 u12 12),Z3540,Z7061,(R Z533 u12 12)⟩,⟨Z1412,Z4347,Z1412,Z1412⟩,⟨Z2237,(R (R Z4990 u12 12) u76 76),Z2237,Z2237⟩,⟨(R (R Z2866 u24 24) u64 64),Z5968,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3767,(R Z7169 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1534 93),Z4540,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2394 45),Z5136,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3026,Z6220,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3208,Z6560,(R u1 Z90 1)⟩,⟨(R u88 Z1137 88),(R Z4036 u72 72),(R Z7717 u64 64),(R u88 Z1137 88)⟩,⟨Z1854,(R Z4754 u72 72),Z1854,Z1854⟩,⟨(R u49 Z2586 49),Z5531,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z321,Z3372,(R Z6862 u64 64),Z321⟩,⟨Z1343,Z4134,Z1343,Z1343⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z4918 u12 12) u76 76),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2757,(R Z5720 u102 102),Z2757,Z2757⟩⟩,⟨⟨Z618,Z3614,Z7093,Z618⟩,⟨(R u84 Z1450 84),(R Z4387 u102 102),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2276,(R (R Z5010 u12 12) u76 76),Z2276,Z2276⟩,⟨Z2887,Z6030,Z2887,Z2887⟩⟩,⟨⟨(R u84 Z925 84),Z3827,(R Z7331 u64 64),(R u84 Z925 84)⟩,⟨(R u93 Z1581 93),(R Z4588 u36 36),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5219,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3047,Z6280,Z3047,Z3047⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3081,Z6392,(R u1 Z9 1)⟩,⟨(R u84 Z1017 84),Z3877,(R Z7387 u64 64),(R u84 Z1017 84)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z4679,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2502 49),(R Z5282 u102 102),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3294,Z6620,(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 Z1183 88),(R (R Z4067 u12 12) u76 76),Z7789,(R u88 Z1183 88)⟩,⟨Z1928,(R Z4812 u72 72),Z1928,Z1928⟩,⟨(R Z2649 u36 36),Z5586,(R Z2649 u36 36),(R Z2649 u36 36)⟩⟩,⟨⟨(R u1 Z408 1),Z3456,Z7011,(R u1 Z408 1)⟩,⟨Z1374,Z4206,Z1374,Z1374⟩,⟨(R u106 Z2182 106),(R (R (R Z4956 u12 12) u36 36) u76 76),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2802,(R Z5804 u102 102),Z2802,Z2802⟩⟩,⟨⟨Z722,Z3672,Z7128,Z722⟩,⟨(R u93 Z1489 93),Z4455,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),(R (R Z5048 u12 12) u76 76),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2976,Z6108,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3099,Z6440,(R u65 Z30 65)⟩,⟨Z1042,(R Z3978 u72 72),Z7544,Z1042⟩,⟨(R (R Z1736 u36 36) u42 42),Z4706,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2521 113),Z5426,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z244,Z3310,(R Z6672 u64 64),Z244⟩,⟨(R u88 (R u84 Z1245 84) 88),(R (R (R Z4086 u12 12) u76 76) u102 102),(R Z7848 u64 64),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R u103 Z2011 103),(R Z4856 u72 72),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u84 Z2672 84),Z5638,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u106 Z495 106),Z3501,Z7043,(R u106 Z495 106)⟩,⟨Z1400,Z4247,Z1400,Z1400⟩,⟨Z2218,(R (R Z4976 u12 12) u76 76),Z2218,Z2218⟩,⟨Z2831,Z5867,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z813 80),Z3735,Z7150,(R u80 Z813 80)⟩,⟨(R u29 Z1506 29),Z4506,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),Z5097,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3002,(R Z6168 u64 64),Z3002,Z3002⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3179 u64 64),(R Z6529 u64 64),(R u65 Z63 65)⟩,⟨(R Z1116 u24 24),(R (R Z4011 u36 36) u72 72),Z7625,(R Z1116 u24 24)⟩,⟨(R u103 Z1809 103),(R (R (R Z4737 u12 12) u72 72) u76 76),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2553 113),Z5499,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z290,Z3328,Z6704,Z290⟩,⟨Z1316,(R (R Z4111 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2030,(R Z4903 u72 72),Z2030,Z2030⟩,⟨Z2742,Z5693,Z2742,Z2742⟩⟩,⟨⟨Z551,Z3572,Z7065,Z551⟩,⟨Z1420,Z4354,Z1420,Z1420⟩,⟨Z2241,(R (R Z4996 u12 12) u76 76),Z2241,Z2241⟩,⟨(R u88 Z2873 88),Z5992,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3793,Z7218,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,Z4550,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5162 u102 102),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3031,Z6238,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3232 u64 64),(R Z6568 u64 64),(R u1 Z101 1)⟩,⟨Z1160,(R Z4042 u72 72),(R Z7729 u64 64),Z1160⟩,⟨Z1859,(R Z4767 u72 72),Z1859,Z1859⟩,⟨(R u49 Z2590 49),(R Z5548 u36 36),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z340,Z3385,(R Z6877 u64 64),Z340⟩,⟨Z1348,(R Z4152 u36 36),Z1348,Z1348⟩,⟨(R u109 Z2128 109),(R (R Z4923 u12 12) u76 76),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2771,Z5745,Z2771,Z2771⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3618,Z7098,(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1462 u76 76),Z4406,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2285,(R (R (R Z5017 u12 12) u36 36) u76 76),Z2285,Z2285⟩,⟨Z2916,Z6052,Z2916,Z2916⟩⟩,⟨⟨Z936,Z3835,Z7353,Z936⟩,⟨(R u93 Z1591 93),(R Z4604 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2470 80),Z5231,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3051,(R Z6291 u64 64),Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3085,Z6406,(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z3881,Z7492,(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u80 Z1651 80),Z4686,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2508 113),Z5300,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3298,Z6634,(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1190,(R (R Z4072 u12 12) u76 76),(R Z7802 u64 64),Z1190⟩,⟨Z1940,(R Z4824 u72 72),Z1940,Z1940⟩,⟨(R (R Z2653 u20 20) u36 36),(R Z5598 u36 36),(R (R Z2653 u20 20) u36 36),(R (R Z2653 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z446 65),Z3463,Z7019,(R u65 Z446 65)⟩,⟨Z1380,(R Z4216 u36 36),Z1380,Z1380⟩,⟨(R u106 Z2186 106),(R (R Z4962 u12 12) u76 76),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z2813 u39 39),(R Z5809 u102 102),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z747 u16 16),Z3691,Z7133,(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),Z4466,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),(R (R Z5052 u12 12) u76 76),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2983,Z6120,Z2983,Z2983⟩⟩⟩,⟨⟨⟨Z35,Z3103,Z6496,Z35⟩,⟨(R u29 Z1057 29),(R Z3984 u72 72),(R Z7565 u64 64),(R u29 Z1057 29)⟩,⟨(R u106 Z1758 106),Z4715,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2525 49),(R Z5433 u36 36),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z251,Z3314,Z6680,Z251⟩,⟨(R u29 Z1261 29),(R (R Z4098 u12 12) u76 76),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2016 103),(R (R Z4862 u36 36) u72 72),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2681,Z5645,Z2681,Z2681⟩⟩,⟨⟨(R Z506 u76 76),Z3521,Z7047,(R Z506 u76 76)⟩,⟨Z1404,Z4314,Z1404,Z1404⟩,⟨Z2229,(R (R Z4980 u12 12) u76 76),Z2229,Z2229⟩,⟨Z2840,Z5935,Z2840,Z2840⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z3756,(R Z7157 u64 64),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1510 29),(R Z4518 u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2359 109),Z5101,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3009,Z6182,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3183,Z6538,(R u65 Z67 65)⟩,⟨(R Z1121 u24 24),(R (R Z4016 u72 72) u102 102),Z7697,(R Z1121 u24 24)⟩,⟨Z1846,(R (R (R (R Z4741 u12 12) u36 36) u72 72) u76 76),Z1846,Z1846⟩,⟨(R u113 Z2557 113),Z5506,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3337,(R Z6730 u64 64),(R (R Z297 u72 72) u102 102)⟩,⟨Z1323,(R (R Z4115 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2050,(R (R Z4908 u12 12) u76 76),Z2050,Z2050⟩,⟨Z2747,Z5700,Z2747,Z2747⟩⟩,⟨⟨Z557,Z3585,Z7084,Z557⟩,⟨(R (R Z1438 u12 12) u20 20),Z4362,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R Z5000 u12 12) u76 76),(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨(R u88 Z2879 88),Z6004,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z904 u20 20),Z3800,Z7257,(R Z904 u20 20)⟩,⟨(R u29 Z1557 29),(R Z4568 u36 36),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),Z5182,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3035,Z6252,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3237,Z6580,(R u65 Z115 65)⟩,⟨(R Z1169 u24 24),(R Z4047 u72 72),Z7733,(R Z1169 u24 24)⟩,⟨Z1864,(R (R Z4775 u72 72) u102 102),Z1864,Z1864⟩,⟨(R u113 Z2604 113),(R Z5557 u102 102),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3397,Z6912,(R u103 Z344 103)⟩,⟨Z1354,Z4170,Z1354,Z1354⟩,⟨(R u106 Z2170 106),(R (R (R Z4927 u12 12) u36 36) u76 76),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2781 u102 102),(R (R Z5757 u36 36) u102 102),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z688,Z3633,Z7103,Z688⟩,⟨(R u29 Z1471 29),Z4422,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2300 45),(R (R (R Z5023 u12 12) u76 76) u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u113 Z2934 113),Z6068,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z958 u20 20),Z3856,Z7364,(R Z958 u20 20)⟩,⟨(R u93 Z1595 93),(R Z4610 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u80 Z2477 80),Z5242,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3056,Z6358,Z3056,Z3056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3089,Z6416,(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z3885,(R Z7521 u64 64),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4692,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z5304,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3302,Z6648,(R u1 Z195 1)⟩,⟨(R u88 Z1229 88),(R (R Z4077 u12 12) u76 76),Z7810,(R u88 Z1229 88)⟩,⟨Z1947,(R Z4835 u72 72),Z1947,Z1947⟩,⟨(R u84 Z2661 84),(R (R Z5608 u36 36) u102 102),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z459,Z3488,Z7028,Z459⟩,⟨Z1386,Z4231,Z1386,Z1386⟩,⟨Z2197,(R (R Z4966 u12 12) u76 76),Z2197,Z2197⟩,⟨(R u103 Z2819 103),Z5854,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u80 Z756 80),Z3722,Z7139,(R u80 Z756 80)⟩,⟨(R u93 Z1498 93),(R Z4478 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),(R (R Z5056 u12 12) u76 76),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2987,Z6136,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u45 (R u29 Z3121 29) 45),Z6512,(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),(R Z3996 u72 72),(R Z7587 u64 64),(R u93 Z1077 93)⟩,⟨(R (R Z1787 u36 36) u39 39),Z4720,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u49 Z2529 49),Z5451,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z261,Z3319,Z6684,Z261⟩,⟨(R u93 Z1287 93),(R (R Z4102 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2022 103),(R (R Z4872 u72 72) u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2713 113),(R Z5653 u36 36),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z528,Z3533,Z7057,Z528⟩,⟨Z1408,(R Z4332 u36 36),Z1408,Z1408⟩,⟨Z2233,(R (R Z4986 u12 12) u76 76),Z2233,Z2233⟩,⟨Z2852,Z5956,Z2852,Z2852⟩⟩,⟨⟨Z830,Z3761,(R Z7162 u64 64),Z830⟩,⟨(R u93 Z1530 93),Z4534,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2382,Z5121,Z2382,Z2382⟩,⟨Z3017,Z6200,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3201,Z6548,(R u65 Z71 65)⟩,⟨Z1127,(R Z4030 u72 72),Z7708,Z1127⟩,⟨Z1850,(R (R (R Z4747 u12 12) u72 72) u76 76),Z1850,Z1850⟩,⟨(R u49 Z2576 49),Z5521,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z305,Z3352,Z6798,Z305⟩,⟨Z1336,(R (R Z4120 u12 12) u76 76),Z1336,Z1336⟩,⟨(R u103 Z2064 103),(R (R (R Z4912 u12 12) u76 76) u102 102),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2751,Z5705,Z2751,Z2751⟩⟩,⟨⟨(R Z561 u76 76),Z3594,Z7088,(R Z561 u76 76)⟩,⟨Z1443,Z4374,Z1443,Z1443⟩,⟨(R u106 Z2270 106),(R (R Z5006 u12 12) u76 76),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2883,Z6016,Z2883,Z2883⟩⟩,⟨⟨(R u84 Z920 84),Z3821,Z7312,(R u84 Z920 84)⟩,⟨(R u29 Z1567 29),(R Z4580 u36 36),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2424 109),Z5210,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3043,Z6268,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3258,Z6592,(R u65 Z125 65)⟩,⟨(R Z1173 u24 24),(R (R Z4052 u12 12) u76 76),(R Z7747 u64 64),(R Z1173 u24 24)⟩,⟨Z1868,(R Z4783 u72 72),Z1868,Z1868⟩,⟨(R u113 Z2614 113),Z5575,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z357,Z3418,(R Z6958 u64 64),Z357⟩,⟨Z1358,Z4184,Z1358,Z1358⟩,⟨(R u106 Z2174 106),(R (R Z4933 u12 12) u76 76),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z2785 u102 102),(R Z5776 u36 36),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R Z695 u16 16),Z3641,Z7118,(R Z695 u16 16)⟩,⟨(R u29 Z1476 29),(R Z4432 u36 36),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2304 45),(R (R (R Z5027 u12 12) u76 76) u102 102),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2950,Z6082,Z2950,Z2950⟩⟩,⟨⟨(R u84 Z969 84),Z3861,Z7368,(R u84 Z969 84)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z4615 u102 102),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u80 Z2481 80),Z5255,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3066,Z6368,Z3066,Z3066⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3077 u64 64),Z6382,(R u1 Z4 1)⟩,⟨Z980,Z3874,Z7374,Z980⟩,⟨(R u88 (R u80 Z1640 80) 88),Z4674,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u49 Z2494 49),(R Z5273 u36 36),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3291,Z6610,(R u65 Z130 65)⟩,⟨(R u88 Z1180 88),(R (R Z4063 u12 12) u76 76),Z7774,(R u88 Z1180 88)⟩,⟨(R Z1894 u39 39),(R Z4809 u72 72),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2628,Z5580,Z2628,Z2628⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3451,(R Z6991 u64 64),(R (R Z378 u16 16) u24 24)⟩,⟨Z1368,Z4199,Z1368,Z1368⟩,⟨(R u106 Z2179 106),(R (R Z4953 u12 12) u76 76),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2792,(R Z5787 u36 36),Z2792,Z2792⟩⟩,⟨⟨(R u80 Z711 80),Z3651,Z7124,(R u80 Z711 80)⟩,⟨(R u93 Z1486 93),Z4448,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),(R (R Z5045 u12 12) u76 76),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2970 u42 42),(R Z6100 u64 64),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3095,Z6430,(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R (R Z3974 u12 12) u72 72) u76 76),Z7541,(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4700,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z5312,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3307,Z6660,(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R (R Z4083 u12 12) u36 36) u76 76),(R Z7841 u64 64),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R u103 Z2008 103),(R Z4848 u72 72),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u84 Z2669 84),(R Z5615 u36 36),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3496,(R Z7036 u64 64),(R (R Z483 u12 12) u42 42)⟩,⟨Z1394,Z4240,Z1394,Z1394⟩,⟨Z2210,(R (R Z4973 u12 12) u76 76),Z2210,Z2210⟩,⟨Z2828,Z5864,Z2828,Z2828⟩⟩,⟨⟨Z776,Z3730,Z7146,Z776⟩,⟨(R u29 Z1503 29),Z4498,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2332 45),Z5089,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u106 Z2992 106),Z6162,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 (R u93 Z3151 93) 109),Z6524,(R u1 Z44 1)⟩,⟨Z1101,(R Z4007 u72 72),Z7608,Z1101⟩,⟨(R u103 Z1797 103),(R (R (R Z4733 u12 12) u72 72) u76 76),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2550 113),(R Z5476 u102 102),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z270,Z3325,Z6692,Z270⟩,⟨Z1309,(R (R Z4107 u12 12) u76 76),Z1309,Z1309⟩,⟨(R u103 Z2027 103),(R Z4899 u72 72),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2734,(R Z5670 u36 36),Z2734,Z2734⟩⟩,⟨⟨(R Z534 u12 12),Z3542,Z7062,(R Z534 u12 12)⟩,⟨Z1413,Z4350,Z1413,Z1413⟩,⟨Z2238,(R (R Z4991 u12 12) u76 76),Z2238,Z2238⟩,⟨Z2868,Z5976,Z2868,Z2868⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3769,(R Z7171 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),Z4546,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),(R (R Z5148 u36 36) u102 102),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3028,Z6224,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3209,Z6564,(R u1 Z91 1)⟩,⟨Z1140,(R Z4038 u72 72),(R Z7722 u64 64),Z1140⟩,⟨Z1855,(R (R Z4758 u36 36) u72 72),Z1855,Z1855⟩,⟨(R u49 Z2587 49),(R (R Z5542 u36 36) u102 102),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3373,(R Z6868 u64 64),(R Z322 u39 39)⟩,⟨Z1345,Z4138,Z1345,Z1345⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z4919 u12 12) u76 76),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2762,(R Z5722 u102 102),Z2762,Z2762⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3615,(R Z7094 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1452,(R Z4388 u102 102),Z1452,Z1452⟩,⟨(R u106 Z2279 106),(R (R Z5011 u12 12) u76 76),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2893,Z6036,Z2893,Z2893⟩⟩,⟨⟨Z926,Z3829,Z7344,Z926⟩,⟨(R u93 Z1582 93),(R Z4598 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5221,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3048,Z6284,Z3048,Z3048⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3082,Z6396,(R u1 Z10 1)⟩,⟨(R u84 Z1019 84),Z3878,Z7390,(R u84 Z1019 84)⟩,⟨(R u80 Z1648 80),Z4680,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2505 49),(R Z5284 u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z3295,(R Z6626 u64 64),(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 Z1184 88),(R (R Z4068 u12 12) u76 76),Z7797,(R u88 Z1184 88)⟩,⟨Z1936,(R (R Z4816 u36 36) u72 72),Z1936,Z1936⟩,⟨(R Z2650 u20 20),(R Z5588 u36 36),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u1 Z415 1),Z3458,(R Z7015 u64 64),(R u1 Z415 1)⟩,⟨Z1375,Z4207,Z1375,Z1375⟩,⟨(R u106 Z2183 106),(R (R (R Z4957 u12 12) u76 76) u102 102),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2805,(R Z5806 u102 102),Z2805,Z2805⟩⟩,⟨⟨Z724,Z3675,Z7129,Z724⟩,⟨(R u93 Z1490 93),Z4456,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),(R (R Z5049 u12 12) u76 76),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u106 Z2978 106),Z6114,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3100,Z6444,(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),(R Z3980 u72 72),(R Z7545 u64 64),(R u29 Z1044 29)⟩,⟨(R u106 Z1752 106),Z4707,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2522,Z5428,Z2522,Z2522⟩⟩,⟨⟨Z247,Z3311,Z6674,Z247⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R (R Z4087 u12 12) u76 76) u102 102),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u103 Z2012 103),(R Z4857 u72 72),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u84 Z2673 84),Z5639,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z502,Z3503,Z7044,Z502⟩,⟨Z1401,Z4248,Z1401,Z1401⟩,⟨Z2223,(R (R Z4977 u12 12) u76 76),Z2223,Z2223⟩,⟨(R u103 Z2832 103),Z5868,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z819 80),Z3737,(R Z7151 u64 64),(R u80 Z819 80)⟩,⟨(R u29 Z1507 29),Z4510,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2339 45),Z5098,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3003,Z6170,Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3180 u64 64),(R Z6530 u64 64),(R u65 Z64 65)⟩,⟨(R Z1117 u24 24),(R (R Z4012 u36 36) u72 72),(R Z7631 u64 64),(R Z1117 u24 24)⟩,⟨Z1811,(R (R (R Z4738 u12 12) u72 72) u76 76),Z1811,Z1811⟩,⟨(R u113 Z2554 113),Z5500,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3331,(R Z6706 u64 64),(R Z294 u72 72)⟩,⟨Z1317,(R (R Z4112 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2044,(R (R Z4904 u12 12) u76 76),Z2044,Z2044⟩,⟨Z2743,Z5694,Z2743,Z2743⟩⟩,⟨⟨Z554,Z3575,Z7066,Z554⟩,⟨Z1426,Z4355,Z1426,Z1426⟩,⟨Z2242,(R (R Z4997 u12 12) u76 76),Z2242,Z2242⟩,⟨(R u88 Z2875 88),Z5996,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z883,Z3794,Z7240,Z883⟩,⟨(R u29 Z1554 29),(R (R Z4554 u36 36) u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),(R Z5163 u102 102),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3032,Z6240,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3233 u64 64),Z6570,(R u1 Z102 1)⟩,⟨Z1161,(R Z4043 u72 72),Z7730,Z1161⟩,⟨Z1861,(R Z4770 u72 72),Z1861,Z1861⟩,⟨(R u49 Z2591 49),(R Z5550 u36 36),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3392,(R Z6880 u64 64),(R u103 Z341 103)⟩,⟨Z1349,(R Z4154 u102 102),Z1349,Z1349⟩,⟨(R u106 Z2164 106),(R (R Z4924 u12 12) u76 76),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2773,Z5751,Z2773,Z2773⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3619,Z7099,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),Z4407,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2293 u76 76),(R (R (R Z5018 u12 12) u36 36) u76 76),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u113 Z2921 113),Z6060,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z953,Z3849,Z7354,Z953⟩,⟨(R u93 Z1592 93),(R Z4606 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2471 80),Z5234,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3052,(R Z6292 u64 64),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3086,Z6408,(R u65 Z19 65)⟩,⟨(R u84 Z1023 84),Z3882,Z7493,(R u84 Z1023 84)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z4687,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u113 Z2509 113),Z5301,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3299,Z6636,(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1193,(R (R Z4074 u12 12) u76 76),Z7805,Z1193⟩,⟨Z1943,(R Z4825 u72 72),Z1943,Z1943⟩,⟨(R (R Z2654 u20 20) u36 36),Z5603,(R (R Z2654 u20 20) u36 36),(R (R Z2654 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z447 65),Z3464,(R Z7021 u64 64),(R u65 Z447 65)⟩,⟨Z1381,(R Z4218 u102 102),Z1381,Z1381⟩,⟨(R u106 Z2187 106),(R (R Z4963 u12 12) u76 76),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2815,(R Z5810 u102 102),Z2815,Z2815⟩⟩,⟨⟨(R Z748 u16 16),Z3716,Z7135,(R Z748 u16 16)⟩,⟨(R u93 Z1495 93),Z4468,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),(R (R Z5053 u12 12) u76 76),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u106 Z2984 106),Z6128,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3104,Z6500,(R u1 Z36 1)⟩,⟨Z1065,(R Z3990 u72 72),Z7580,Z1065⟩,⟨(R Z1761 u102 102),Z4716,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2526 49),Z5438,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z256,Z3315,Z6681,Z256⟩,⟨(R u29 Z1267 29),(R (R Z4099 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2019 103),(R (R Z4864 u36 36) u72 72),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u49 Z2682 49),Z5646,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,Z3527,(R Z7052 u64 64),Z512⟩,⟨Z1405,Z4318,Z1405,Z1405⟩,⟨Z2230,(R (R (R Z4981 u12 12) u36 36) u76 76),Z2230,Z2230⟩,⟨Z2841,Z5938,Z2841,Z2841⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z3758,Z7158,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1527 93),(R Z4520 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5109,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3011,Z6184,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3195,Z6540,(R u65 Z68 65)⟩,⟨(R u88 Z1122 88),(R Z4026 u72 72),(R Z7704 u64 64),(R u88 Z1122 88)⟩,⟨Z1847,(R (R (R (R Z4742 u12 12) u72 72) u76 76) u102 102),Z1847,Z1847⟩,⟨(R u113 Z2558 113),Z5508,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3339,Z6766,(R (R Z299 u72 72) u102 102)⟩,⟨Z1327,(R (R Z4116 u12 12) u76 76),Z1327,Z1327⟩,⟨(R (R Z2052 u36 36) u39 39),(R (R Z4909 u12 12) u76 76),(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨Z2748,Z5701,Z2748,Z2748⟩⟩,⟨⟨Z558,Z3586,Z7085,Z558⟩,⟨(R (R Z1439 u12 12) u20 20),Z4364,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R (R Z2267 u12 12) u36 36),(R (R Z5001 u12 12) u76 76),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z2880,Z6008,Z2880,Z2880⟩⟩,⟨⟨(R Z905 u20 20),Z3813,(R Z7271 u64 64),(R Z905 u20 20)⟩,⟨(R u29 Z1564 29),(R Z4574 u36 36),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),Z5190,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3037,Z6256,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3242,Z6582,(R u65 Z116 65)⟩,⟨(R Z1170 u24 24),(R Z4048 u72 72),Z7741,(R Z1170 u24 24)⟩,⟨Z1865,(R Z4780 u72 72),Z1865,Z1865⟩,⟨(R u113 Z2605 113),(R Z5558 u102 102),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3399,(R Z6916 u64 64),(R u103 Z346 103)⟩,⟨Z1355,Z4174,Z1355,Z1355⟩,⟨(R u106 Z2171 106),(R (R (R Z4928 u12 12) u76 76) u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2782,(R (R Z5758 u36 36) u102 102),Z2782,Z2782⟩⟩,⟨⟨(R Z692 u16 16),Z3635,Z7104,(R Z692 u16 16)⟩,⟨(R u29 Z1472 29),Z4423,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2301 45),(R (R (R Z5024 u12 12) u76 76) u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u113 Z2939 113),Z6070,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z959 u20 20),Z3857,Z7365,(R Z959 u20 20)⟩,⟨Z1604,(R Z4611 u102 102),Z1604,Z1604⟩,⟨Z2478,Z5244,Z2478,Z2478⟩,⟨Z3060,Z6360,Z3060,Z3060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3090,Z6418,(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z3886,Z7523,(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4694,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z5305,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3303,(R Z6651 u64 64),(R u1 Z206 1)⟩,⟨(R u88 Z1231 88),(R (R Z4078 u12 12) u76 76),(R Z7811 u64 64),(R u88 Z1231 88)⟩,⟨Z1948,(R Z4837 u72 72),Z1948,Z1948⟩,⟨Z2662,(R Z5611 u36 36),Z2662,Z2662⟩⟩,⟨⟨Z465,Z3489,Z7029,Z465⟩,⟨Z1389,Z4232,Z1389,Z1389⟩,⟨Z2198,(R (R Z4967 u12 12) u76 76),Z2198,Z2198⟩,⟨(R u103 Z2821 103),Z5855,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u80 Z757 80),Z3724,Z7140,(R u80 Z757 80)⟩,⟨(R u93 Z1499 93),(R Z4479 u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),Z5059,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u106 Z2988 106),Z6138,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u45 (R u29 Z3124 29) 45),Z6514,(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),(R Z3998 u72 72),Z7597,(R u93 Z1082 93)⟩,⟨(R (R Z1788 u36 36) u39 39),Z4722,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u49 Z2530 49),Z5452,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z262,Z3320,(R Z6685 u64 64),Z262⟩,⟨(R u93 Z1292 93),(R (R Z4103 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2023 103),(R (R Z4873 u72 72) u102 102),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2714 113),Z5658,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z529,Z3534,Z7058,Z529⟩,⟨Z1409,(R Z4334 u102 102),Z1409,Z1409⟩,⟨Z2234,(R (R Z4987 u12 12) u76 76),Z2234,Z2234⟩,⟨(R (R Z2862 u24 24) u64 64),Z5958,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3762,Z7165,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),Z4535,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),Z5122,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3018,Z6208,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z87,Z3205,Z6550,Z87⟩,⟨(R u88 Z1133 88),(R Z4032 u72 72),Z7709,(R u88 Z1133 88)⟩,⟨Z1851,(R (R (R Z4748 u12 12) u72 72) u76 76),Z1851,Z1851⟩,⟨(R u49 Z2577 49),Z5526,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z308,Z3355,Z6809,Z308⟩,⟨Z1337,Z4122,Z1337,Z1337⟩,⟨Z2073,(R (R Z4915 u12 12) u76 76),Z2073,Z2073⟩,⟨Z2752,(R (R Z5708 u36 36) u102 102),Z2752,Z2752⟩⟩,⟨⟨(R Z562 u76 76),Z3595,Z7089,(R Z562 u76 76)⟩,⟨(R u84 Z1444 84),Z4378,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u106 Z2271 106),(R (R Z5007 u12 12) u76 76),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u88 Z2884 88),Z6020,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u84 Z922 84),Z3823,(R Z7319 u64 64),(R u84 Z922 84)⟩,⟨(R u29 Z1568 29),(R Z4582 u36 36),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,(R Z5213 u102 102),Z2435,Z2435⟩,⟨Z3044,Z6272,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3259,Z6596,(R u65 Z126 65)⟩,⟨(R u88 Z1175 88),(R (R Z4054 u12 12) u76 76),Z7760,(R u88 Z1175 88)⟩,⟨Z1869,(R Z4799 u72 72),Z1869,Z1869⟩,⟨(R u113 Z2615 113),Z5576,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z360,Z3422,Z6960,Z360⟩,⟨Z1359,Z4186,Z1359,Z1359⟩,⟨(R u106 Z2175 106),(R (R Z4934 u12 12) u76 76),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z2786 u102 102),(R Z5783 u36 36),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z696,Z3642,Z7119,Z696⟩,⟨(R u29 Z1477 29),(R Z4434 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2305 45),(R (R (R Z5028 u12 12) u76 76) u102 102),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2953,Z6084,Z2953,Z2953⟩⟩,⟨⟨(R u84 Z970 84),Z3864,(R Z7369 u64 64),(R u84 Z970 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z4616 u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2482,(R Z5259 u102 102),Z2482,Z2482⟩,⟨Z3067,Z6370,Z3067,Z3067⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3079,Z6384,(R u1 Z5 1)⟩,⟨Z988,Z3875,Z7375,Z988⟩,⟨(R u88 Z1641 88),Z4675,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2497 49),(R Z5279 u102 102),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z139,Z3292,Z6612,Z139⟩,⟨(R u88 Z1181 88),(R (R Z4064 u12 12) u76 76),(R Z7775 u64 64),(R u88 Z1181 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z4810 u72 72),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2633,Z5583,Z2633,Z2633⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3452,(R Z7000 u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨Z1369,Z4202,Z1369,Z1369⟩,⟨(R u106 Z2180 106),(R (R Z4954 u12 12) u76 76),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2794,(R Z5788 u36 36),Z2794,Z2794⟩⟩,⟨⟨(R u80 Z712 80),Z3665,Z7126,(R u80 Z712 80)⟩,⟨(R u93 Z1487 93),Z4450,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),(R (R Z5046 u12 12) u76 76),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2973,Z6104,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3096,Z6432,(R u65 Z28 65)⟩,⟨(R u84 Z1035 84),(R (R (R Z3975 u12 12) u72 72) u76 76),Z7542,(R u84 Z1035 84)⟩,⟨Z1712,Z4702,Z1712,Z1712⟩,⟨(R u113 Z2518 113),Z5418,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3308,Z6664,(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R (R Z4084 u12 12) u36 36) u76 76),Z7844,(R u88 (R u84 Z1240 84) 88)⟩,⟨(R u103 Z2009 103),(R (R Z4849 u36 36) u72 72),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u84 Z2670 84),(R Z5616 u36 36),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z491,Z3498,Z7037,Z491⟩,⟨Z1395,Z4242,Z1395,Z1395⟩,⟨Z2211,(R (R Z4974 u12 12) u76 76),Z2211,Z2211⟩,⟨(R u103 Z2829 103),Z5865,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z806 80),Z3732,Z7148,(R u80 Z806 80)⟩,⟨(R u29 Z1504 29),Z4499,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2333 45),Z5090,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2994,Z6164,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3158,Z6526,(R u1 Z45 1)⟩,⟨Z1102,(R (R Z4009 u36 36) u72 72),Z7610,Z1102⟩,⟨Z1800,(R (R (R Z4734 u12 12) u72 72) u76 76),Z1800,Z1800⟩,⟨(R u113 Z2551 113),(R Z5478 u102 102),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z272,Z3326,Z6696,Z272⟩,⟨Z1310,(R (R Z4108 u12 12) u76 76),Z1310,Z1310⟩,⟨(R u103 Z2028 103),(R Z4900 u72 72),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2736,(R Z5671 u36 36),Z2736,Z2736⟩⟩,⟨⟨(R Z536 u12 12),Z3564,Z7063,(R Z536 u12 12)⟩,⟨Z1414,Z4351,Z1414,Z1414⟩,⟨Z2239,(R (R (R Z4992 u12 12) u36 36) u76 76),Z2239,Z2239⟩,⟨(R u88 Z2870 88),Z5980,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3773,Z7180,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1536 93),Z4547,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2398 45),(R Z5155 u36 36),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3029,Z6228,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3211,(R Z6566 u64 64),(R u1 Z92 1)⟩,⟨Z1146,(R Z4039 u72 72),Z7725,Z1146⟩,⟨Z1856,(R Z4764 u72 72),Z1856,Z1856⟩,⟨(R u49 Z2588 49),(R Z5545 u36 36),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3375,(R Z6873 u64 64),(R Z323 u39 39)⟩,⟨Z1346,Z4140,Z1346,Z1346⟩,⟨(R u109 Z2121 109),(R (R Z4920 u12 12) u76 76),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2764,Z5740,Z2764,Z2764⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3616,Z7096,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1454 84),Z4399,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u106 Z2280 106),(R (R (R (R Z5012 u12 12) u36 36) u76 76) u102 102),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u49 Z2895 49),Z6040,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z927,Z3830,Z7345,Z927⟩,⟨(R u93 Z1583 93),(R Z4602 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5223,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3049,Z6288,Z3049,Z3049⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3083,(R Z6398 u64 64),(R u1 Z11 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z3879,(R Z7396 u64 64),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z4682,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2506 113),Z5298,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3296,(R Z6628 u64 64),(R (R Z164 u20 20) u36 36)⟩,⟨Z1186,(R (R Z4070 u12 12) u76 76),Z7800,Z1186⟩,⟨Z1937,(R (R Z4817 u72 72) u102 102),Z1937,Z1937⟩,⟨(R (R Z2651 u20 20) u36 36),Z5593,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z434 65),Z3460,Z7016,(R u65 Z434 65)⟩,⟨Z1376,Z4210,Z1376,Z1376⟩,⟨(R u106 Z2184 106),(R (R Z4960 u12 12) u76 76),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2809,(R Z5807 u102 102),Z2809,Z2809⟩⟩,⟨⟨(R Z745 u16 16),Z3677,Z7130,(R Z745 u16 16)⟩,⟨(R u93 Z1491 93),Z4458,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),(R (R Z5050 u12 12) u76 76),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2979,Z6116,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3101,(R Z6446 u64 64),(R u65 Z32 65)⟩,⟨(R u29 Z1050 29),(R Z3982 u72 72),Z7559,(R u29 Z1050 29)⟩,⟨(R u106 Z1753 106),Z4710,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2523 49),Z5429,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z249,Z3312,Z6676,Z249⟩,⟨Z1254,(R (R (R Z4088 u12 12) u76 76) u102 102),Z1254,Z1254⟩,⟨(R u103 Z2013 103),(R Z4858 u72 72),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u84 Z2674 84),Z5643,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u106 Z503 106),Z3505,Z7045,(R u106 Z503 106)⟩,⟨Z1402,Z4250,Z1402,Z1402⟩,⟨Z2224,(R (R Z4978 u12 12) u76 76),Z2224,Z2224⟩,⟨(R u103 Z2833 103),Z5874,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z3739,Z7152,(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1508 29),(R Z4514 u36 36),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5099,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3005,Z6172,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3181 u64 64),(R Z6532 u64 64),(R u65 Z65 65)⟩,⟨(R Z1118 u24 24),(R (R Z4014 u72 72) u102 102),Z7689,(R Z1118 u24 24)⟩,⟨Z1815,(R (R (R Z4739 u12 12) u72 72) u76 76),Z1815,Z1815⟩,⟨(R u113 Z2555 113),Z5501,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3333,(R Z6708 u64 64),(R (R Z295 u72 72) u102 102)⟩,⟨Z1321,(R (R Z4113 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2045,(R (R Z4906 u12 12) u76 76),Z2045,Z2045⟩,⟨Z2745,Z5698,Z2745,Z2745⟩⟩,⟨⟨Z555,Z3581,(R Z7067 u64 64),Z555⟩,⟨(R (R Z1434 u12 12) u20 20),Z4356,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2248,(R (R Z4998 u12 12) u76 76),Z2248,Z2248⟩,⟨(R u88 Z2876 88),Z5998,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z900,Z3797,Z7246,Z900⟩,⟨(R u29 Z1555 29),(R (R Z4555 u36 36) u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),(R Z5164 u102 102),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3033,Z6244,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3234 u64 64),Z6572,(R u1 Z103 1)⟩,⟨Z1165,(R Z4044 u72 72),(R Z7731 u64 64),Z1165⟩,⟨Z1862,(R Z4773 u72 72),Z1862,Z1862⟩,⟨(R u113 Z2602 113),(R Z5554 u102 102),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3393,(R Z6882 u64 64),(R u103 Z342 103)⟩,⟨Z1350,(R Z4156 u102 102),Z1350,Z1350⟩,⟨(R u106 Z2165 106),(R (R Z4925 u12 12) u76 76),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2775,Z5752,Z2775,Z2775⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3620,Z7100,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),Z4414,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2297 45),(R (R (R Z5019 u12 12) u36 36) u76 76),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u113 Z2928 113),Z6062,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z954,Z3854,Z7362,Z954⟩,⟨(R u93 Z1593 93),(R Z4607 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2474 80),(R Z5237 u36 36),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3054,Z6350,Z3054,Z3054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3087,Z6412,(R u65 Z20 65)⟩,⟨(R u84 Z1024 84),Z3883,Z7514,(R u84 Z1024 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4690,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z5302,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3300,Z6640,(R u84 Z183 84)⟩,⟨Z1200,(R (R Z4075 u12 12) u76 76),Z7806,Z1200⟩,⟨Z1945,(R Z4827 u72 72),Z1945,Z1945⟩,⟨Z2659,Z5604,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z452 65),Z3465,Z7024,(R u65 Z452 65)⟩,⟨Z1382,(R Z4219 u102 102),Z1382,Z1382⟩,⟨(R u106 Z2188 106),(R (R Z4964 u12 12) u76 76),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u103 Z2816 103),(R Z5811 u102 102),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z750,Z3718,Z7137,Z750⟩,⟨(R u93 Z1496 93),Z4470,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),(R (R Z5054 u12 12) u76 76),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2985,Z6132,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3105,Z6504,(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),(R Z3992 u72 72),Z7583,(R u93 Z1070 93)⟩,⟨Z1765,Z4718,Z1765,Z1765⟩,⟨(R u49 Z2527 49),Z5441,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z258,Z3316,Z6682,Z258⟩,⟨(R u93 Z1281 93),(R (R Z4100 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2020 103),(R (R Z4865 u36 36) u72 72),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u49 Z2694 49),Z5648,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z524,Z3528,Z7054,Z524⟩,⟨Z1406,Z4322,Z1406,Z1406⟩,⟨Z2231,(R (R (R Z4982 u12 12) u76 76) u102 102),Z2231,Z2231⟩,⟨Z2843,Z5942,Z2843,Z2843⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z3759,Z7159,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1528 93),Z4530,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5114,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3012,Z6190,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3199,Z6541,(R u65 Z69 65)⟩,⟨(R u88 Z1124 88),(R Z4027 u72 72),Z7705,(R u88 Z1124 88)⟩,⟨Z1848,(R (R (R Z4745 u12 12) u72 72) u76 76),Z1848,Z1848⟩,⟨Z2574,Z5510,Z2574,Z2574⟩⟩,⟨⟨Z300,Z3341,Z6770,Z300⟩,⟨Z1329,(R (R Z4118 u12 12) u76 76),Z1329,Z1329⟩,⟨(R u103 Z2061 103),(R (R Z4910 u12 12) u76 76),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2749,Z5702,Z2749,Z2749⟩⟩,⟨⟨(R Z559 u76 76),Z3589,Z7086,(R Z559 u76 76)⟩,⟨Z1440,Z4366,Z1440,Z1440⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z5002 u12 12) u36 36) u76 76),(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨(R u88 Z2881 88),Z6010,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z906 u20 20),Z3818,Z7285,(R Z906 u20 20)⟩,⟨(R u29 Z1565 29),(R Z4576 u36 36),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5192,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3038,Z6260,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3246,Z6584,(R u65 Z117 65)⟩,⟨(R Z1171 u24 24),(R (R Z4050 u12 12) u76 76),Z7742,(R Z1171 u24 24)⟩,⟨Z1866,(R Z4781 u72 72),Z1866,Z1866⟩,⟨(R u113 Z2612 113),Z5572,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3413,(R Z6931 u64 64),(R Z347 u72 72)⟩,⟨Z1356,Z4176,Z1356,Z1356⟩,⟨(R u106 Z2172 106),(R (R Z4931 u12 12) u76 76),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2783 u102 102),(R (R Z5759 u36 36) u102 102),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z693 u16 16),Z3637,Z7105,(R Z693 u16 16)⟩,⟨(R u29 Z1474 29),Z4426,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2302 45),(R (R (R Z5025 u12 12) u76 76) u102 102),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2942,Z6072,Z2942,Z2942⟩⟩,⟨⟨(R Z960 u20 20),Z3859,Z7366,(R Z960 u20 20)⟩,⟨Z1606,(R Z4612 u102 102),Z1606,Z1606⟩,⟨(R u80 Z2479 80),Z5252,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3061,Z6364,Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3091,Z6420,(R u65 Z24 65)⟩,⟨(R u84 Z1029 84),(R (R Z3899 u12 12) u76 76),Z7531,(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4695,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z5306,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3304,(R Z6652 u64 64),(R u1 Z207 1)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R (R Z4079 u12 12) u76 76),(R Z7816 u64 64),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1950,(R Z4838 u72 72),Z1950,Z1950⟩,⟨(R u84 Z2663 84),(R Z5612 u36 36),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z476,Z3491,(R Z7030 u64 64),Z476⟩,⟨Z1390,Z4235,Z1390,Z1390⟩,⟨Z2199,(R (R Z4968 u12 12) u76 76),Z2199,Z2199⟩,⟨Z2822,Z5856,Z2822,Z2822⟩⟩,⟨⟨(R u80 Z758 80),Z3725,Z7141,(R u80 Z758 80)⟩,⟨Z1500,Z4490,Z1500,Z1500⟩,⟨(R u109 Z2328 109),Z5067,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u106 Z2989 106),Z6146,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u109 (R u93 Z3141 93) 109),Z6516,(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),(R Z3999 u72 72),(R Z7604 u64 64),(R u93 Z1083 93)⟩,⟨(R Z1789 u36 36),Z4726,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2531 49),(R (R Z5464 u36 36) u102 102),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z263,Z3322,(R Z6686 u64 64),Z263⟩,⟨(R u93 Z1293 93),(R (R Z4104 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2024 103),(R (R Z4874 u72 72) u102 102),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2719 113),(R Z5666 u36 36),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z530,Z3536,Z7059,Z530⟩,⟨Z1410,(R Z4336 u102 102),Z1410,Z1410⟩,⟨Z2235,(R (R Z4988 u12 12) u76 76),Z2235,Z2235⟩,⟨(R (R Z2864 u24 24) u64 64),Z5960,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3763,(R Z7166 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1532 93),Z4538,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2385 45),(R Z5129 u102 102),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3021,Z6212,Z3021,Z3021⟩⟩⟩,⟨⟨⟨Z88,Z3206,Z6552,Z88⟩,⟨(R u88 Z1134 88),(R Z4034 u72 72),Z7710,(R u88 Z1134 88)⟩,⟨Z1852,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1852,Z1852⟩,⟨(R u49 Z2578 49),Z5527,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z314,Z3357,(R Z6838 u64 64),Z314⟩,⟨Z1341,Z4130,Z1341,Z1341⟩,⟨(R (R Z2082 u72 72) u102 102),(R (R Z4916 u12 12) u76 76),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z2754,(R Z5713 u36 36),Z2754,Z2754⟩⟩,⟨⟨(R Z563 u76 76),Z3596,Z7090,(R Z563 u76 76)⟩,⟨Z1446,(R Z4382 u36 36),Z1446,Z1446⟩,⟨Z2273,(R (R Z5008 u12 12) u76 76),Z2273,Z2273⟩,⟨(R u88 Z2885 88),Z6024,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u84 Z923 84),Z3825,Z7323,(R u84 Z923 84)⟩,⟨(R u29 Z1569 29),(R Z4584 u36 36),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2456 u64 64),Z5217,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3045,Z6274,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3260,(R Z6600 u64 64),(R u65 Z127 65)⟩,⟨(R u88 Z1177 88),(R (R Z4055 u12 12) u76 76),Z7761,(R u88 Z1177 88)⟩,⟨Z1870,(R Z4802 u72 72),Z1870,Z1870⟩,⟨(R u113 Z2616 113),Z5577,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z366,Z3427,(R Z6970 u64 64),Z366⟩,⟨Z1360,Z4188,Z1360,Z1360⟩,⟨(R u106 Z2176 106),(R (R Z4935 u12 12) u76 76),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2787,(R Z5784 u36 36),Z2787,Z2787⟩⟩,⟨⟨(R u80 Z708 80),Z3644,Z7120,(R u80 Z708 80)⟩,⟨(R u29 Z1483 29),(R Z4435 u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2310 45),(R (R Z5042 u12 12) u76 76),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2959,Z6092,Z2959,Z2959⟩⟩,⟨⟨(R u84 Z971 84),Z3866,Z7370,(R u84 Z971 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z4618 u102 102),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2490 49),Z5265,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3068,Z6372,Z3068,Z3068⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3080,Z6388,(R u1 Z8 1)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z3876,(R Z7376 u64 64),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u80 Z1642 80),Z4676,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2498 49),(R Z5280 u102 102),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z141,Z3293,Z6616,Z141⟩,⟨(R u88 Z1182 88),(R (R Z4066 u12 12) u76 76),(R Z7781 u64 64),(R u88 Z1182 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z4811 u72 72),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2639,Z5584,Z2639,Z2639⟩⟩,⟨⟨Z406,Z3455,(R Z7008 u64 64),Z406⟩,⟨Z1370,Z4203,Z1370,Z1370⟩,⟨(R u106 Z2181 106),(R (R Z4955 u12 12) u76 76),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2796,(R Z5802 u102 102),Z2796,Z2796⟩⟩,⟨⟨(R u80 Z713 80),Z3671,(R Z7127 u64 64),(R u80 Z713 80)⟩,⟨(R u93 Z1488 93),Z4454,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),(R (R Z5047 u12 12) u76 76),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u106 Z2975 106),Z6106,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3097,Z6436,(R u65 Z29 65)⟩,⟨(R u84 Z1039 84),(R (R (R Z3976 u12 12) u72 72) u76 76),Z7543,(R u84 Z1039 84)⟩,⟨(R Z1735 u36 36),Z4704,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2519 113),Z5419,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3309,Z6668,(R u65 Z233 65)⟩,⟨(R u88 Z1242 88),(R (R (R Z4085 u12 12) u76 76) u102 102),Z7846,(R u88 Z1242 88)⟩,⟨(R u103 Z2010 103),(R (R Z4850 u72 72) u102 102),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2671,(R Z5620 u102 102),Z2671,Z2671⟩⟩,⟨⟨(R u106 Z492 106),Z3500,Z7040,(R u106 Z492 106)⟩,⟨Z1396,Z4246,Z1396,Z1396⟩,⟨Z2217,(R (R Z4975 u12 12) u76 76),Z2217,Z2217⟩,⟨(R u103 Z2830 103),Z5866,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z807 80),Z3733,Z7149,(R u80 Z807 80)⟩,⟨(R u29 Z1505 29),Z4502,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2337 45),(R Z5093 u102 102),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2999,(R Z6166 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3176,Z6528,(R u65 Z62 65)⟩,⟨Z1114,(R (R Z4010 u36 36) u72 72),(R Z7611 u64 64),Z1114⟩,⟨(R u103 Z1808 103),(R (R (R Z4736 u12 12) u72 72) u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2552 113),Z5496,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z281,Z3327,(R Z6700 u64 64),Z281⟩,⟨Z1315,(R (R Z4110 u12 12) u76 76),Z1315,Z1315⟩,⟨(R u103 Z2029 103),(R Z4902 u72 72),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2737,(R Z5675 u102 102),Z2737,Z2737⟩⟩,⟨⟨Z550,Z3566,Z7064,Z550⟩,⟨Z1417,Z4352,Z1417,Z1417⟩,⟨Z2240,(R (R (R Z4993 u12 12) u76 76) u102 102),Z2240,Z2240⟩,⟨Z2871,Z5988,Z2871,Z2871⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3774,Z7207,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1552,Z4548,Z1552,Z1552⟩,⟨(R u109 Z2409 109),(R Z5160 u102 102),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3030,(R Z6232 u64 64),Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3229,(R Z6567 u64 64),(R u1 Z100 1)⟩,⟨Z1148,(R Z4040 u72 72),(R Z7726 u64 64),Z1148⟩,⟨Z1857,(R Z4766 u72 72),Z1857,Z1857⟩,⟨(R u49 Z2589 49),(R Z5546 u36 36),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3382,Z6876,(R Z326 u39 39)⟩,⟨Z1347,Z4146,Z1347,Z1347⟩,⟨(R u109 Z2122 109),(R (R Z4922 u12 12) u76 76),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2769,Z5743,Z2769,Z2769⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3617,Z7097,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1457 84),Z4402,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u106 Z2282 106),(R (R (R Z5015 u12 12) u36 36) u76 76),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u49 Z2908 49),Z6048,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z934,Z3831,(R Z7352 u64 64),Z934⟩,⟨(R u93 Z1590 93),(R Z4603 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2468 80),Z5229,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3050,(R Z6290 u64 64),Z3050,Z3050⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3084,(R Z6400 u64 64),(R u1 Z16 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z3880,Z7490,(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u88 Z1650 88),Z4683,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2507 113),Z5299,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3297,Z6632,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1187,(R (R Z4071 u12 12) u76 76),Z7801,Z1187⟩,⟨Z1939,(R Z4822 u72 72),Z1939,Z1939⟩,⟨(R (R Z2652 u20 20) u36 36),Z5595,(R (R Z2652 u20 20) u36 36),(R (R Z2652 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z440 65),Z3462,Z7017,(R u65 Z440 65)⟩,⟨Z1378,(R Z4214 u36 36),Z1378,Z1378⟩,⟨(R u106 Z2185 106),(R (R Z4961 u12 12) u76 76),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z2810 u39 39),(R Z5808 u102 102),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z746 u16 16),Z3679,Z7131,(R Z746 u16 16)⟩,⟨(R u93 Z1492 93),Z4460,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),(R (R Z5051 u12 12) u76 76),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u106 Z2982 106),Z6118,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3102,(R Z6448 u64 64),(R u65 Z34 65)⟩,⟨(R u29 Z1051 29),(R Z3983 u72 72),(R Z7560 u64 64),(R u29 Z1051 29)⟩,⟨Z1754,Z4714,Z1754,Z1754⟩,⟨(R u49 Z2524 49),Z5430,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z250,Z3313,Z6678,Z250⟩,⟨(R u29 Z1255 29),(R (R Z4097 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2015 103),(R (R (R Z4859 u36 36) u72 72) u102 102),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2675,Z5644,Z2675,Z2675⟩⟩,⟨⟨(R u106 Z504 106),Z3506,Z7046,(R u106 Z504 106)⟩,⟨Z1403,Z4252,Z1403,Z1403⟩,⟨Z2225,(R (R Z4979 u12 12) u76 76),Z2225,Z2225⟩,⟨Z2835,Z5926,Z2835,Z2835⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z3741,Z7156,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1509 29),(R Z4516 u36 36),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),Z5100,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3006,Z6180,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3182 u64 64),Z6536,(R u65 Z66 65)⟩,⟨(R Z1119 u24 24),(R (R Z4015 u72 72) u102 102),(R Z7696 u64 64),(R Z1119 u24 24)⟩,⟨Z1845,(R (R (R Z4740 u12 12) u72 72) u76 76),Z1845,Z1845⟩,⟨(R u113 Z2556 113),Z5502,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3335,(R Z6712 u64 64),(R (R Z296 u72 72) u102 102)⟩,⟨Z1322,(R (R Z4114 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2046,(R (R Z4907 u12 12) u76 76),Z2046,Z2046⟩,⟨Z2746,Z5699,Z2746,Z2746⟩⟩,⟨⟨Z556,Z3582,Z7082,Z556⟩,⟨(R (R Z1437 u12 12) u20 20),Z4358,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R Z4999 u12 12) u76 76),(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨Z2877,Z6000,Z2877,Z2877⟩⟩,⟨⟨Z901,Z3799,(R Z7247 u64 64),Z901⟩,⟨(R u29 Z1556 29),(R (R Z4556 u36 36) u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5180,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3034,Z6250,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3235 u64 64),Z6576,(R u1 Z104 1)⟩,⟨Z1167,(R Z4046 u72 72),(R Z7732 u64 64),Z1167⟩,⟨Z1863,(R (R Z4774 u36 36) u72 72),Z1863,Z1863⟩,⟨(R u113 Z2603 113),(R Z5555 u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z343,Z3395,Z6890,Z343⟩,⟨Z1353,Z4165,Z1353,Z1353⟩,⟨(R u106 Z2166 106),(R (R Z4926 u12 12) u76 76),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2778,(R (R Z5756 u36 36) u102 102),Z2778,Z2778⟩⟩,⟨⟨Z671,Z3632,Z7101,Z671⟩,⟨(R u29 Z1470 29),Z4418,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),(R (R (R Z5020 u12 12) u36 36) u76 76),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u113 Z2933 113),Z6064,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z957 u20 20),Z3855,Z7363,(R Z957 u20 20)⟩,⟨(R u93 Z1594 93),(R Z4608 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2476 80),(R Z5238 u102 102),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3055,Z6352,Z3055,Z3055⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3088,Z6414,(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z3884,Z7520,(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4691,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),Z5303,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3301,Z6644,(R (R Z189 u72 72) u76 76)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (R Z4076 u12 12) u76 76),(R Z7807 u64 64),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1946,(R (R Z4828 u36 36) u72 72),Z1946,Z1946⟩,⟨Z2660,Z5607,Z2660,Z2660⟩⟩,⟨⟨Z455,Z3467,(R Z7026 u64 64),Z455⟩,⟨Z1383,(R Z4220 u102 102),Z1383,Z1383⟩,⟨Z2189,(R (R Z4965 u12 12) u76 76),Z2189,Z2189⟩,⟨Z2818,Z5853,Z2818,Z2818⟩⟩,⟨⟨(R u80 Z755 80),Z3719,Z7138,(R u80 Z755 80)⟩,⟨(R u93 Z1497 93),(R Z4474 u36 36),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),(R (R Z5055 u12 12) u76 76),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u106 Z2986 106),Z6134,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u45 (R u29 Z3115 29) 45),Z6508,(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),(R Z3994 u72 72),Z7584,(R u93 Z1076 93)⟩,⟨(R (R Z1786 u36 36) u39 39),Z4719,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u49 Z2528 49),Z5449,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z260,Z3317,Z6683,Z260⟩,⟨(R u93 Z1286 93),(R (R Z4101 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2021 103),(R (R Z4867 u36 36) u72 72),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2708 113),Z5649,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z525,Z3531,Z7055,Z525⟩,⟨Z1407,Z4326,Z1407,Z1407⟩,⟨Z2232,(R (R Z4985 u12 12) u76 76),Z2232,Z2232⟩,⟨Z2846,Z5954,Z2846,Z2846⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z3760,Z7161,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1529 93),Z4531,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2365 109),(R Z5118 u102 102),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3016,Z6192,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3200,Z6544,(R u65 Z70 65)⟩,⟨(R u88 Z1125 88),(R Z4028 u72 72),Z7706,(R u88 Z1125 88)⟩,⟨Z1849,(R (R (R Z4746 u12 12) u72 72) u76 76),Z1849,Z1849⟩,⟨Z2575,Z5516,Z2575,Z2575⟩⟩,⟨⟨Z302,Z3351,(R Z6778 u64 64),Z302⟩,⟨Z1330,(R (R Z4119 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u103 Z2062 103),(R (R (R Z4911 u12 12) u36 36) u76 76),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2750,Z5704,Z2750,Z2750⟩⟩,⟨⟨(R Z560 u76 76),Z3591,Z7087,(R Z560 u76 76)⟩,⟨(R u84 Z1441 84),Z4368,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u106 Z2269 106),(R (R (R Z5003 u12 12) u76 76) u102 102),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u88 Z2882 88),Z6012,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z907 u20 20),Z3820,Z7311,(R Z907 u20 20)⟩,⟨(R u29 Z1566 29),(R Z4578 u36 36),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5208,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3042,Z6264,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3254,Z6588,(R u65 Z118 65)⟩,⟨(R Z1172 u24 24),(R (R Z4051 u12 12) u76 76),Z7746,(R Z1172 u24 24)⟩,⟨Z1867,(R Z4782 u72 72),Z1867,Z1867⟩,⟨(R u113 Z2613 113),Z5574,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z354,Z3417,Z6951,Z354⟩,⟨Z1357,Z4182,Z1357,Z1357⟩,⟨(R u106 Z2173 106),(R (R Z4932 u12 12) u76 76),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z2784 u102 102),(R (R Z5760 u36 36) u102 102),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R Z694 u16 16),Z3639,(R Z7106 u64 64),(R Z694 u16 16)⟩,⟨(R u29 Z1475 29),(R Z4430 u36 36),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2303 45),(R (R (R Z5026 u12 12) u76 76) u102 102),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2946,Z6080,Z2946,Z2946⟩⟩,⟨⟨(R u84 Z967 84),Z3860,Z7367,(R u84 Z967 84)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z4614 u102 102),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u80 Z2480 80),Z5253,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3062,Z6366,Z3062,Z3062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3092,Z6424,(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z3955,Z7539,(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4696,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z5307,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3305,Z6654,(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R (R Z4080 u12 12) u76 76),Z7825,(R u88 (R u84 Z1234 84) 88)⟩,⟨(R u103 Z2004 103),(R (R Z4839 u36 36) u72 72),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2665,(R Z5613 u36 36),Z2665,Z2665⟩⟩,⟨⟨(R Z480 u12 12),Z3493,Z7032,(R Z480 u12 12)⟩,⟨Z1392,Z4238,Z1392,Z1392⟩,⟨Z2205,(R (R (R Z4969 u12 12) u36 36) u76 76),Z2205,Z2205⟩,⟨(R u103 Z2823 103),Z5858,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u80 Z759 80),Z3726,Z7143,(R u80 Z759 80)⟩,⟨(R u29 Z1501 29),Z4494,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z5069,Z2329,Z2329⟩,⟨Z2990,Z6148,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u109 (R u93 Z3147 93) 109),Z6520,(R u1 Z42 1)⟩,⟨Z1091,(R Z4002 u72 72),Z7605,Z1091⟩,⟨(R Z1791 u39 39),Z4730,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2532 49),(R Z5470 u36 36),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z267,Z3323,(R Z6687 u64 64),Z267⟩,⟨Z1304,(R (R Z4105 u12 12) u76 76),Z1304,Z1304⟩,⟨(R u103 Z2025 103),(R (R Z4875 u72 72) u102 102),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2720 113),(R Z5668 u36 36),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z531,Z3538,Z7060,Z531⟩,⟨Z1411,Z4346,Z1411,Z1411⟩,⟨Z2236,(R (R Z4989 u12 12) u76 76),Z2236,Z2236⟩,⟨(R (R Z2865 u24 24) u64 64),Z5964,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3764,Z7168,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1533 93),Z4539,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2386 45),Z5132,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3023,Z6214,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3207,Z6556,(R u1 Z89 1)⟩,⟨(R u88 Z1135 88),(R Z4035 u72 72),(R Z7711 u64 64),(R u88 Z1135 88)⟩,⟨Z1853,(R (R (R Z4750 u12 12) u72 72) u76 76),Z1853,Z1853⟩,⟨(R u49 Z2579 49),Z5529,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z317,Z3359,(R Z6855 u64 64),Z317⟩,⟨Z1342,Z4132,Z1342,Z1342⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z4917 u12 12) u76 76),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2755,(R Z5716 u36 36),Z2755,Z2755⟩⟩,⟨⟨Z564,Z3613,Z7091,Z564⟩,⟨(R u84 Z1448 84),(R Z4386 u102 102),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2274,(R (R Z5009 u12 12) u76 76),Z2274,Z2274⟩,⟨(R u88 Z2886 88),(R Z6028 u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u84 Z924 84),Z3826,Z7324,(R u84 Z924 84)⟩,⟨(R u93 Z1580 93),(R Z4586 u36 36),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5218,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3046,Z6276,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3261,Z6604,(R u65 Z128 65)⟩,⟨(R u88 Z1178 88),(R (R Z4056 u12 12) u76 76),Z7770,(R u88 Z1178 88)⟩,⟨Z1871,(R (R Z4803 u36 36) u72 72),Z1871,Z1871⟩,⟨(R u113 Z2617 113),Z5578,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3428,Z6987,(R (R Z374 u16 16) u24 24)⟩,⟨Z1362,Z4194,Z1362,Z1362⟩,⟨(R u106 Z2177 106),(R (R Z4936 u12 12) u76 76),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2789,(R Z5785 u36 36),Z2789,Z2789⟩⟩,⟨⟨(R u80 Z709 80),Z3647,Z7121,(R u80 Z709 80)⟩,⟨(R u93 Z1484 93),Z4446,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2312 45),(R (R Z5043 u12 12) u76 76),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2961,Z6096,Z2961,Z2961⟩⟩,⟨⟨(R u84 Z972 84),Z3868,Z7371,(R u84 Z972 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z4619 u102 102),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2492 49),(R Z5271 u36 36),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3072,Z6376,Z3072,Z3072⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41284 ok41284)
