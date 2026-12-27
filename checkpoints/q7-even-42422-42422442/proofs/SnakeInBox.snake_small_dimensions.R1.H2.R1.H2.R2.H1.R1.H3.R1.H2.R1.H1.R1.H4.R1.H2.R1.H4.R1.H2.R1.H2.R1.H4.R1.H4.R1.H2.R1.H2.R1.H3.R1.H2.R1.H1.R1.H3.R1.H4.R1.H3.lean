import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s23443 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033172003) (lf 57349) (lf 57349)) (node (lf 11611218065) (lf 7379508369780556333096) (lf 11611218065) (lf 11611218065)) (node (lf 16711852233) (lf 1130537662458789992) (lf 16711852233) (lf 16711852233)) (lf 2023543)) (node (node (lf 9887797121270128132100) (lf 123154966773776) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 66524279119913) (lf 8265096203806836424750) (lf 66524279119913) (lf 66524279119913)) (node (lf 942147) (lf 140746883760140) (lf 942147) (lf 942147)) (lf 115457101795695841518534718)) (node (node (lf 1843345) (lf 105564391079976) (lf 1843345) (lf 1843345)) (node (lf 1441187619047702584) (lf 9298167937122211463254) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 66527500509225) (lf 1108015258624950328) (lf 66527500509225) (lf 66527500509225)) (lf 3309867)) (node (node (lf 15637749925) (lf 123158724870216) (lf 15637749925) (lf 15637749925)) (node (lf 130306960629957) (lf 17181925396) (lf 130306960629957) (lf 130306960629957)) (lf 69826438291503) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 756694358199435294) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691421747) (lf 9298059825442386935848) (lf 3691421747) (lf 3691421747)) (node (lf 2056413) (lf 1130538762775740532) (lf 2056413) (lf 2056413)) (lf 140204310323415)) (node (node (lf 96217938911371) (lf 8855211853688846254096) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548459) (lf 8265096207105371308084) (lf 1548459) (lf 1548459)) (node (lf 8929278100447367282850) (lf 1044913185855307790) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 141304224751857)) (node (node (lf 88255274414891845003001860) (lf 123156845821996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728707) (lf 10402332680) (lf 1728707) (lf 1728707)) (node (lf 136905372803241) (lf 9076861061328427384936) (lf 136905372803241) (lf 136905372803241)) (lf 3391803)) (node (node (lf 59926403915789) (lf 138552693194836) (lf 59926403915789) (lf 59926403915789)) (node (lf 794697) (lf 140748495478820) (lf 794697) (lf 794697)) (lf 62129856946281) (lf 3473791))) (node (node (node (lf 1105927) (lf 918841537642201128) (lf 1105927) (lf 1105927)) (node (lf 134702322573477) (lf 8264925065921484406828) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369941) (lf 1044925280483049480) (lf 8389369941) (lf 8389369941)) (lf 1693419988264484920)) (node (node (lf 1187983) (lf 9297978747454954586128) (lf 1187983) (lf 1187983)) (node (lf 4362575917) (lf 9371954895824997842998) (lf 4362575917) (lf 4362575917)) (node (lf 15906676901) (lf 891802890870915108) (lf 15906676901) (lf 15906676901)) (lf 3293443)) (node (node (lf 56628540203047) (lf 139649654702126) (lf 56628540203047) (lf 56628540203047)) (node (lf 5839069255) (lf 1130494775330652172) (lf 5839069255) (lf 5839069255)) (lf 1941613) (lf 3162439)) (node (node (lf 1433647) (lf 139654889193596) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 127553751547960) (lf 14430150867) (lf 14430150867)) (lf 16577896691) (lf 10603487262))) (node (node (node (lf 9740205152082650513412) (lf 963880284506996808) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 135801968418983) (lf 9371954890327439704108) (lf 135801968418983) (lf 135801968418983)) (node (lf 778271) (lf 140750642249736) (lf 778271) (lf 778271)) (lf 2056435)) (node (node (lf 253979) (lf 95668115193886) (lf 253979) (lf 253979)) (node (lf 4228309039) (lf 9150593976835685220424) (lf 4228309039) (lf 4228309039)) (node (lf 15638257863) (lf 140748628885542) (lf 15638257863) (lf 15638257863)) (lf 3277079)) (node (node (lf 1384489) (lf 131953610063926) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 1044920335231418382) (lf 57729259970569) (lf 57729259970569)) (lf 139104396091565) (lf 3539297)) (node (node (lf 16040452239) (lf 8855301933377975222302) (lf 16040452239) (lf 16040452239)) (node (lf 12617996332616565440534) (lf 1130538759554515012) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 139104664576181) (lf 12214362166)))) (node (node (node (node (lf 1106053) (lf 16107462768) (lf 1106053) (lf 1106053)) (node (lf 16174653585) (lf 7822239234749645635624) (lf 16174653585) (lf 16174653585)) (node (lf 2040033) (lf 1071986464089030764) (lf 2040033) (lf 2040033)) (lf 66528440148023)) (node (node (lf 774698310208405636) (lf 139647641436176) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 516157) (lf 8855446057362144362542) (lf 516157) (lf 516157)) (node (lf 1990885) (lf 1107962482066391052) (lf 1990885) (lf 1990885)) (lf 9445881521099734106302)) (node (node (lf 319523) (lf 123156577386536) (lf 319523) (lf 319523)) (node (lf 175926223028280) (lf 9372063005305799114848) (lf 175926223028280) (lf 175926223028280)) (node (lf 108807751456828358694338600) (lf 140753863868472) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359023)) (node (node (lf 3020251147) (lf 139651399532616) (lf 3020251147) (lf 3020251147)) (node (lf 1062970472097464460) (lf 138001997414422) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 132507192090799) (lf 3539321))) (node (node (node (lf 2483101701) (lf 819744752982736926) (lf 2483101701) (lf 2483101701)) (node (lf 12148170899) (lf 8265060171711282511912) (lf 12148170899) (lf 12148170899)) (node (lf 2056415) (lf 1044912086343319560) (lf 2056415) (lf 2056415)) (lf 9372063017957968363702)) (node (node (lf 783705509597364358) (lf 8264925050528321617936) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1564843) (lf 9298167918430513791028) (lf 1564843) (lf 1564843)) (node (lf 7047258181) (lf 1153052356020912142) (lf 7047258181) (lf 7047258181)) (lf 141304224686273)) (node (node (lf 99517413499013) (lf 139649520484396) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 127553751547912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9150666052579048063144) (lf 9076897092324469669996) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3350935)) (node (node (lf 11068532865973856059404) (lf 136353804124246) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 794641) (lf 1130511269750145062) (lf 794641) (lf 794641)) (lf 1657386792662171752) (lf 9664225296))) (node (node (node (lf 4764803079) (lf 1080956280485314600) (lf 4764803079) (lf 4764803079)) (node (lf 134153036538034) (lf 8264961094718503436332) (lf 134153036538034) (lf 134153036538034)) (node (lf 14832804045) (lf 891803990382395400) (lf 14832804045) (lf 14832804045)) (lf 16712130805)) (node (node (lf 115460667555987) (lf 8855337954478412857360) (lf 115460667555987) (lf 115460667555987)) (node (lf 8389107757) (lf 8265060184905422045248) (lf 8389107757) (lf 8389107757)) (node (lf 9003074085041038983332) (lf 140748494667812) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3547567)) (node (node (lf 100617059377319) (lf 117659824472116) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035937878814244998) (lf 1062934733606715404) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 68727060930605) (lf 3408215)) (node (node (lf 11142112669538808283150) (lf 7822194193255813709854) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430134419) (lf 130852286480440) (lf 14430134419) (lf 14430134419)) (lf 16577880243) (lf 11275624488))) (node (node (node (lf 1006739467) (lf 1080976073842098252) (lf 1006739467) (lf 1006739467)) (node (lf 135252682399922) (lf 8264961095818015064110) (lf 135252682399922) (lf 135252682399922)) (node (lf 14967038111) (lf 1099005860212703240) (lf 14967038111) (lf 14967038111)) (lf 14020088513050675216444)) (node (node (lf 1302559) (lf 109961766567966) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 9371900864724097204300) (lf 8523341871) (lf 8523341871)) (node (lf 16040911015) (lf 1153051258119880742) (lf 16040911015) (lf 16040911015)) (lf 3473695)) (node (node (lf 31338833174537) (lf 109964048269376) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638012103) (lf 140747891392526) (lf 15638012103) (lf 15638012103)) (lf 139104127393965) (lf 3211625)) (node (node (lf 8781505959233624260750) (lf 8265060166213724373022) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101255893) (lf 1062958374113345606) (lf 15101255893) (lf 15101255893)) (lf 136905641205941) (lf 13087801408)))) (node (node (node (node (lf 1597573) (lf 16643981379) (lf 1597573) (lf 1597573)) (node (lf 16174817425) (lf 9297978760649094119464) (lf 16174817425) (lf 16174817425)) (node (lf 761939) (lf 1108015261108060268) (lf 761939) (lf 761939)) (lf 136905775538359)) (node (node (lf 918828891648401540) (lf 7379454313390888255504) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1007677) (lf 9372062977818008420398) (lf 1007677) (lf 1007677)) (node (lf 1990887) (lf 6125057700878335901710) (lf 1990887) (lf 1990887)) (lf 141304359002361)) (node (node (lf 1368227) (lf 139649252048936) (lf 1368227) (lf 1368227)) (node (lf 2105537) (lf 137998104625160) (lf 2105537) (lf 2105537)) (node (lf 132506789404873) (lf 9076843027138708570180) (lf 132506789404873) (lf 132506789404873)) (lf 3391797)) (node (node (lf 15772000427) (lf 131955086458956) (lf 15772000427) (lf 15772000427)) (node (lf 581647) (lf 138004682096662) (lf 581647) (lf 581647)) (lf 140203773485231) (lf 3391869))) (node (node (node (lf 4630618117) (lf 1116999920575774750) (lf 4630618117) (lf 4630618117)) (node (lf 1482805) (lf 9371864816135868874792) (lf 1482805) (lf 1482805)) (node (lf 1728667) (lf 78069083783176) (lf 1728667) (lf 1728667)) (lf 9372058511608756486326)) (node (node (lf 1187857) (lf 8855247882485865283600) (lf 1187857) (lf 1187857)) (node (lf 1466523) (lf 8855337975369133785142) (lf 1466523) (lf 1466523)) (node (lf 7852564517) (lf 135247849521174) (lf 7852564517) (lf 7852564517)) (lf 9482770506746634698944)) (node (node (lf 8412526040113757855906) (lf 109962840309806) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377247941) (lf 130852286480392) (lf 125908377247941) (lf 125908377247941)) (lf 9150666052578913616040) (lf 3473729)) (node (node (lf 12684992677) (lf 136354475212896) (lf 12684992677) (lf 12684992677)) (node (lf 5167980561) (lf 1062940781927301158) (lf 5167980561) (lf 5167980561)) (lf 16175194345) (lf 774708755769425936))) (node (node (node (lf 4765048839) (lf 1008913530592428078) (lf 4765048839) (lf 4765048839)) (node (lf 1499191) (lf 7896125292435443646508) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 107756703383560) (lf 1826911) (lf 1826911)) (lf 17249018101)) (node (node (lf 47830836371475) (lf 9150503874056812068880) (lf 47830836371475) (lf 47830836371475)) (node (lf 16980091061) (lf 9298167925027583557696) (lf 16980091061) (lf 16980091061)) (node (lf 7047274567) (lf 1153030367264423972) (lf 7047274567) (lf 7047274567)) (lf 3326217)) (node (node (lf 127005875314855) (lf 138550545711156) (lf 127005875314855) (lf 127005875314855)) (node (lf 4899528773) (lf 140746883817484) (lf 4899528773) (lf 4899528773)) (lf 110016382146554406048989228) (lf 3359067)) (node (node (lf 11142328850567594819598) (lf 7895990176750040891422) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327135043605) (lf 17180327963) (lf 64327135043605) (lf 64327135043605)) (lf 68727597867093) (lf 13087637548))) (node (node (node (lf 13624270987) (lf 95667175669776) (lf 13624270987) (lf 13624270987)) (node (lf 35737953558581) (lf 7896071250339426730030) (lf 35737953558581) (lf 35737953558581)) (node (lf 193520556818524) (lf 140753461166088) (lf 193520556818524) (lf 193520556818524)) (lf 9445872513900345131196)) (node (node (lf 86441664369572064459407374) (lf 123155906297886) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114341567) (lf 9150593979034708475980) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266164902) (lf 1044942872669356088) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195173)) (node (node (lf 57728185999397) (lf 123158187999296) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772262603) (lf 16844783636) (lf 15772262603) (lf 15772262603)) (lf 9298240007368015970476) (lf 3244397)) (node (node (lf 16174669997) (lf 8855446048566051340318) (lf 16174669997) (lf 16174669997)) (node (lf 15101255881) (lf 1130538759688732742) (lf 15101255881) (lf 15101255881)) (lf 139104664330421) (lf 13690830915)))) (node (node (node (node (lf 1597575) (lf 16913031292) (lf 1597575) (lf 1597575)) (node (lf 1080969475363537040) (lf 7822320299542938452008) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 104576584825608356753915930) (lf 1130537662861443182) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905775440055)) (node (node (lf 3154255887) (lf 9150341744470226436112) (lf 3154255887) (lf 3154255887)) (node (lf 417835) (lf 8855301945472603127860) (lf 417835) (lf 417835)) (node (lf 1925315) (lf 747675607227482126) (lf 1925315) (lf 1925315)) (lf 141304358969585)) (node (node (lf 29140078370853) (lf 105564659515436) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 16844505096) (lf 680003) (lf 680003)) (node (lf 136905372803301) (lf 9076861042636729712710) (lf 136905372803301) (lf 136905372803301)) (lf 3473719)) (node (node (lf 1417261) (lf 117661971955796) (lf 1417261) (lf 1417261)) (node (lf 630857) (lf 747687708499165220) (lf 630857) (lf 630857)) (lf 1144046262788374702) (lf 3539325))) (node (node (node (lf 11074117765) (lf 783718705078321192) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864357) (lf 9150593959243499175976) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810525) (lf 91262015422472) (lf 1810525) (lf 1810525)) (lf 66528440295481)) (node (node (lf 1140957193) (lf 7527091316375616405520) (lf 1140957193) (lf 1140957193)) (node (lf 2056347) (lf 9298122883533751631926) (lf 2056347) (lf 2056347)) (node (lf 15638241477) (lf 747687701855387684) (lf 15638241477) (lf 15638241477)) (lf 3187075)) (node (node (lf 1368103) (lf 123156980039726) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 17181138952) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906726091) (lf 3178821)) (node (node (lf 15906349229) (lf 138554572243056) (lf 15906349229) (lf 15906349229)) (node (lf 7584096329) (lf 1130538757541249062) (lf 7584096329) (lf 7584096329)) (lf 17248952557) (lf 918841536031588368))) (node (node (node (lf 40134926016521) (lf 1116992774085738550) (lf 40134926016521) (lf 40134926016521)) (node (lf 30239992635415) (lf 9371909854331165917228) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510338079) (lf 17180327944) (lf 6510338079) (lf 6510338079)) (lf 1024123)) (node (node (lf 10256777044239291965458) (lf 8855401004873196158992) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4362592311) (lf 8265060189303468556360) (lf 4362592311) (lf 4362592311)) (node (lf 7986798631) (lf 1153051257985663012) (lf 7986798631) (lf 7986798631)) (lf 3457297)) (node (node (lf 8486322024707362447522) (lf 112162400469046) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4899528713) (lf 747682759824424974) (lf 4899528713) (lf 4899528713)) (lf 139104127639725) (lf 3408225)) (node (node (lf 16040452267) (lf 8264961087021922041886) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 1130531062973005892) (lf 1761367) (lf 1761367)) (lf 112434528969722038816768052) (lf 12080930868))) (node (node (node (lf 24740152582149) (lf 109960827043856) (lf 24740152582149) (lf 24740152582149)) (node (lf 66524816023607) (lf 8265042160611307880494) (lf 66524816023607) (lf 66524816023607)) (node (lf 843877) (lf 639588116658765836) (lf 843877) (lf 843877)) (lf 2089087)) (node (node (lf 1843359) (lf 139648580960286) (lf 1843359) (lf 1843359)) (node (lf 12819226783) (lf 9150593983432754987092) (lf 12819226783) (lf 12819226783)) (node (lf 57731139051561) (lf 140750776483896) (lf 57731139051561) (lf 57731139051561)) (lf 3260711)) (node (node (lf 10920940896786378440740) (lf 139650862661696) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 5167947789) (lf 138004547862548) (lf 5167947789) (lf 5167947789)) (lf 8523751535) (lf 3178869)) (node (node (lf 12953444497) (lf 7379472340983537303592) (lf 12953444497) (lf 12953444497)) (node (lf 2040023) (lf 1062977065811017832) (lf 2040023) (lf 2040023)) (lf 9298276040563618382004) (lf 14228676692))))) (node (node (node (node (node (lf 155653) (lf 15033720928) (lf 155653) (lf 155653)) (node (lf 16174653609) (lf 7527082322370501181480) (lf 16174653609) (lf 16174653609)) (node (lf 1745097) (lf 1130538761970434152) (lf 1745097) (lf 1745097)) (lf 69827109511283)) (node (node (lf 112709673787531) (lf 131951059927056) (lf 112709673787531) (lf 112709673787531)) (node (lf 66524816023593) (lf 9150539919346505515054) (lf 66524816023593) (lf 66524816023593)) (node (lf 106994141370981130044981282) (lf 140746883776524) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304358953199)) (node (node (lf 1843393) (lf 109962437656616) (lf 1843393) (lf 1843393)) (node (lf 1441187619047702584) (lf 9150666047623862812768) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 108807751488355205487820872) (lf 140753326932024) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3375405)) (node (node (lf 127554691580068) (lf 131954818023496) (lf 127554691580068) (lf 127554691580068)) (node (lf 1062970472097464516) (lf 137999849668630) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 7449927727) (lf 3277175))) (node (node (node (lf 1089541) (lf 783715955963707422) (lf 1089541) (lf 1089541)) (node (lf 3557187603) (lf 9371846801737359360040) (lf 3557187603) (lf 3557187603)) (node (lf 1810587) (lf 140754334695542) (lf 1810587) (lf 1810587)) (lf 140204310323383)) (node (node (lf 96217938911367) (lf 9297933711458680799248) (lf 96217938911367) (lf 96217938911367)) (node (lf 1548443) (lf 8265105214304626065460) (lf 1548443) (lf 1548443)) (node (lf 1876069) (lf 140747018272782) (lf 1876069) (lf 1876069)) (lf 141304224751841)) (node (node (lf 99517413531813) (lf 131952938975276) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 16844783624) (lf 1613893) (lf 1613893)) (node (lf 132506789159081) (lf 1153055660595642472) (lf 132506789159081) (lf 132506789159081)) (lf 3440955)) (node (node (lf 11068316684945203691532) (lf 139652204838996) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 925769) (lf 91263223513115) (lf 925769) (lf 925769)) (lf 7584211053) (lf 3506559))) (node (node (node (lf 1006706695) (lf 954870334661230632) (lf 1006706695) (lf 1006706695)) (node (lf 134702859460773) (lf 7084360466799689891884) (lf 134702859460773) (lf 134702859460773)) (node (lf 8389369933) (lf 1062939679260966920) (lf 8389369933) (lf 8389369933)) (lf 1693419988130267192)) (node (node (lf 1187981) (lf 7527136352371890192400) (lf 1187981) (lf 1187981)) (node (lf 8389140541) (lf 9150666024534118629430) (lf 8389140541) (lf 8389140541)) (node (lf 16443547845) (lf 1044925280483213348) (lf 16443547845) (lf 16443547845)) (lf 3416479)) (node (node (lf 88858040197222780681601030) (lf 109963242962996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 137998104985612) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 68727060930667) (lf 3293511)) (node (node (lf 61026049810471) (lf 6420223629252828135454) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309199059) (lf 138004279394360) (lf 16309199059) (lf 16309199059)) (lf 16443662547) (lf 10940039198))) (node (node (node (lf 9740205152083120300038) (lf 1080973874818842696) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 135802505322663) (lf 8264952088618760306734) (lf 135802505322663) (lf 135802505322663)) (node (lf 8523603999) (lf 1044943972181000200) (lf 8523603999) (lf 8523603999)) (lf 2056427)) (node (node (lf 1302683) (lf 98966650126366) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 9298167929425630068808) (lf 4228309023) (lf 4228309023)) (node (lf 15638257831) (lf 1153030367398641702) (lf 15638257831) (lf 15638257831)) (lf 3359007)) (node (node (lf 31338833174565) (lf 136351656640566) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047028745) (lf 1130531059349127182) (lf 7047028745) (lf 7047028745)) (lf 132507057627309) (lf 3162467)) (node (node (lf 96218744414351) (lf 9371810767442782191646) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248672278) (lf 140750642962500) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139104933028069) (lf 13087719478)))) (node (node (node (node (lf 1138821) (lf 16107044931) (lf 1138821) (lf 1138821)) (node (lf 12953395345) (lf 7896026211044618059816) (lf 12953395345) (lf 12953395345)) (node (lf 2040009) (lf 1130534364192292972) (lf 2040009) (lf 2040009)) (lf 69826975031351)) (node (node (lf 918813498284261508) (lf 6641539514444890226704) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 499763) (lf 9150593962542034059310) (lf 499763) (lf 499763)) (node (lf 1876163) (lf 140746884055052) (lf 1876163) (lf 1876163)) (lf 9445881521099733975230)) (node (node (lf 352291) (lf 131952670539816) (lf 352291) (lf 352291)) (node (lf 175926223011896) (lf 9372081019704308629600) (lf 175926223011896) (lf 175926223011896)) (node (lf 108807751488355205487591464) (lf 140753998102584) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3408175)) (node (node (lf 90068884478223274941366282) (lf 116561923440716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 138004279394326) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203907735783) (lf 3187075))) (node (node (node (lf 4630585349) (lf 900827138461597726) (lf 4630585349) (lf 4630585349)) (node (lf 16308936883) (lf 8855355982071061905448) (lf 16308936883) (lf 16308936883)) (node (lf 1826971) (lf 140746883694600) (lf 1826971) (lf 1826971)) (lf 9372063017957968232630)) (node (node (lf 783713206245908618) (lf 8855220860888101011472) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1564827) (lf 9371954894725486215220) (lf 1564827) (lf 1564827)) (node (lf 7047258149) (lf 1108015258624950292) (lf 7047258149) (lf 7047258149)) (lf 9482770506747171700960)) (node (node (lf 125906229502117) (lf 98967723868206) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 138004279394312) (lf 117111747322053) (lf 117111747322053)) (node (lf 8855486620552901755048) (lf 1153056760375722092) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375425)) (node (node (lf 11068532865973856010252) (lf 138552827412566) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 925713) (lf 1130512369261789222) (lf 925713) (lf 925713)) (lf 141303419363565) (lf 13087408144))) (node (node (node (lf 1543626759) (lf 1080971124227833896) (lf 1543626759) (lf 1543626759)) (node (lf 134152566751396) (lf 9371765739143089799212) (lf 134152566751396) (lf 134152566751396)) (node (lf 16980353237) (lf 1044926379994693640) (lf 16980353237) (lf 16980353237)) (lf 17249018103)) (node (node (lf 46732801122323) (lf 9150485859658302554128) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953559221) (lf 8855355995265201438784) (lf 12953559221) (lf 12953559221)) (node (lf 1892455) (lf 7305793448880598712356) (lf 1892455) (lf 1892455)) (lf 3178761)) (node (node (lf 96218610196615) (lf 123157382692916) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466154191170060422) (lf 1130533258238197772) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129722466349) (lf 3424599)) (node (node (lf 11142328850567594852390) (lf 8264916051025648255006) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309182611) (lf 138004682096696) (lf 16309182611) (lf 16309182611)) (lf 9224480056519836713138) (lf 11274838056))) (node (node (node (lf 2885787659) (lf 86871082516496) (lf 2885787659) (lf 2885787659)) (node (lf 135252212596902) (lf 9150404811357684154414) (lf 135252212596902) (lf 135252212596902)) (node (lf 17114587295) (lf 1108013059601661960) (lf 17114587295) (lf 17114587295)) (lf 14020088513050138345532)) (node (node (lf 10551816850382935736334) (lf 112160789856286) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341855) (lf 8265105227498765598796) (lf 8523341855) (lf 8523341855)) (node (lf 16577781959) (lf 1153052357631524902) (lf 16577781959) (lf 16577781959)) (lf 3490079)) (node (node (lf 57728185999399) (lf 112163071557696) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638012101) (lf 140754333843470) (lf 15638012101) (lf 15638012101)) (lf 9298240007368016167116) (lf 3260777)) (node (node (lf 11745468585) (lf 8265096195010743402526) (lf 11745468585) (lf 11745468585)) (node (lf 14430150857) (lf 1130533262130511942) (lf 14430150857) (lf 14430150857)) (lf 136905641074869) (lf 13422362691)))) (node (node (node (node (lf 1138823) (lf 16644595832) (lf 1138823) (lf 1138823)) (node (lf 864786797510852752) (lf 9371765736944066543656) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 1007709) (lf 1108015258960576620) (lf 1007709) (lf 1007709)) (lf 140204444672231)) (node (node (lf 1171471) (lf 7527028265980833103888) (lf 1171471) (lf 1171471)) (node (lf 516139) (lf 7896026217641687826484) (lf 516139) (lf 516139)) (node (lf 1892547) (lf 738668407972724750) (lf 1892547) (lf 1892547)) (lf 141304359002353)) (node (node (lf 1400995) (lf 95669054717996) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 85221680726024) (lf 565315) (lf 565315)) (node (lf 132506789404841) (lf 1153049061109858372) (lf 132506789404841) (lf 132506789404841)) (lf 3424565)) (node (node (lf 11745452171) (lf 136353133035596) (lf 11745452171) (lf 11745452171)) (node (lf 909327) (lf 138005084798998) (lf 909327) (lf 909327)) (lf 140203773452463) (lf 3416479))) (node (node (node (lf 2483200005) (lf 1135014319085289502) (lf 2483200005) (lf 2483200005)) (node (lf 31339638579237) (lf 8265096200508301541416) (lf 31339638579237) (lf 31339638579237)) (node (lf 2056395) (lf 882783596853706760) (lf 2056395) (lf 2056395)) (lf 2039929)) (node (node (lf 9346855575561) (lf 9150395787665754980368) (lf 9346855575561) (lf 9346855575561)) (node (lf 2056371) (lf 9298059833138968330294) (lf 2056371) (lf 2056371)) (node (lf 6778560549) (lf 17180327958) (lf 6778560549) (lf 6778560549)) (lf 9482770504547611443392)) (node (node (lf 8412490009117514285188) (lf 112161863598126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747289221) (lf 138004682096648) (lf 117111747289221) (lf 117111747289221)) (lf 7449976939) (lf 3506497)) (node (node (lf 11611185293) (lf 138553498501216) (lf 11611185293) (lf 11611185293)) (node (lf 7584096333) (lf 1130533259983028262) (lf 7584096333) (lf 7584096333)) (lf 17248952559) (lf 878297594512916496))) (node (node (node (lf 11208351879) (lf 819754099167117364) (lf 11208351879) (lf 11208351879)) (node (lf 31339772698647) (lf 8265060173910305767468) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338135) (lf 108856349229064) (lf 6510338135) (lf 6510338135)) (lf 16712114409)) (node (node (lf 47832447049751) (lf 9371864802941729341456) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 9371954901322555981888) (lf 16980091053) (lf 16980091053)) (node (lf 7047274535) (lf 8707908128071660404772) (lf 7047274535) (lf 7047274535)) (lf 3178765)) (node (node (lf 100617059360903) (lf 139650057355316) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 140747891376140) (lf 57729259987013) (lf 57729259987013)) (lf 139104396091627) (lf 3391835)) (node (node (lf 91277957943849737030778894) (lf 8264925058224903012382) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308438262509879364) (lf 17181139000) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 68727597867061) (lf 11678277678))) (node (node (node (lf 7453250302387237781643) (lf 98965710602256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772813353) (lf 8265006131814288850990) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843423) (lf 639588114377064460) (lf 1843423) (lf 1843423)) (lf 9445872513900345000124)) (node (node (lf 999903581552459918) (lf 131951999451166) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292335) (lf 9298167931624653324364) (lf 12819292335) (lf 12819292335)) (node (lf 1908841) (lf 1098986069003108408) (lf 1908841) (lf 1908841)) (lf 3309861)) (node (node (lf 57727112224777) (lf 131954281152576) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 138001997414420) (lf 13758980235) (lf 13758980235)) (lf 9298226494919463764140) (lf 3285391)) (node (node (lf 12953444521) (lf 9150593953745941037086) (lf 12953444521) (lf 12953444521)) (node (lf 1843415) (lf 140750777180230) (lf 1843415) (lf 1843415)) (lf 134705544077493) (lf 13691805772)))) (node (node (node (node (lf 1204363) (lf 17046986878) (lf 1204363) (lf 1204363)) (node (lf 1080969475363504272) (lf 7896107275837910876200) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 1827037) (lf 1130538762373087342) (lf 1827037) (lf 1827037)) (lf 136905775308983)) (node (node (lf 25840603750411) (lf 9371702673355143708688) (lf 25840603750411) (lf 25840603750411)) (node (lf 94905178124558540946620442) (lf 9298023803242437673012) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925283) (lf 8560036925811680657422) (lf 1925283) (lf 1925283)) (lf 141304358969537)) (node (node (lf 55528357437477) (lf 112161729380396) (lf 55528357437477) (lf 55528357437477)) (node (lf 1614019) (lf 90170355646472) (lf 1614019) (lf 1614019)) (node (lf 132506789388489) (lf 1153051260267364422) (lf 132506789388489) (lf 132506789388489)) (lf 3178809)) (node (node (lf 24741897609229) (lf 123159530176596) (lf 24741897609229) (lf 24741897609229)) (node (lf 794701) (lf 90170355810340) (lf 794701) (lf 794701)) (lf 1144046262788341934) (lf 3359103))) (node (node (node (lf 13221601413) (lf 864783498371137576) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864341) (lf 9298167911833444024360) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510321749) (lf 108856348950536) (lf 6510321749) (lf 6510321749)) (lf 66528306077753)) (node (node (lf 1224988445433233416) (lf 7822239221555506102288) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9224227824150015983770) (lf 8855446061760190873654) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15638241445) (lf 8560036937906308562980) (lf 15638241445) (lf 15638241445)) (lf 3195139)) (node (node (lf 30239724216359) (lf 131953073193006) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670170696942895236) (lf 17181925384) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906726059) (lf 3195205)) (node (node (lf 15906218125) (lf 139654083887216) (lf 15906218125) (lf 15906218125)) (node (lf 6510157841) (lf 140754334040102) (lf 6510157841) (lf 6510157841)) (lf 17248952553) (lf 1008895936393117712))) (node (node (node (lf 9740061023700435124228) (lf 918841539252813888) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 65424633159703) (lf 8855446056262632734764) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523604055) (lf 891820483057057800) (lf 8523604055) (lf 8523604055)) (lf 1040507)) (node (node (lf 10256777044238822162438) (lf 9372026932528314974224) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592303) (lf 8855355999663247949896) (lf 4362592303) (lf 4362592303)) (node (lf 6912794663) (lf 1153052357497307172) (lf 6912794663) (lf 6912794663)) (lf 3178773)) (node (node (lf 8486285992611741450374) (lf 116560447045686) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 1130494775464869902) (lf 57729259986953) (lf 57729259986953)) (lf 139104396091621) (lf 3440993)) (node (node (lf 12819226791) (lf 9150404802561591132190) (lf 12819226791) (lf 12819226791)) (node (lf 65426781003799) (lf 1062957274601717828) (lf 65426781003799) (lf 65426781003799)) (lf 139104933028083) (lf 12080144436))) (node (node (node (lf 42334217707533) (lf 112159850332176) (lf 42334217707533) (lf 42334217707533)) (node (lf 66524279136297) (lf 7822338317239982850094) (lf 66524279136297) (lf 66524279136297)) (node (lf 942181) (lf 7305550241306580729868) (lf 942181) (lf 942181)) (lf 14093884496544902529086)) (node (node (lf 12953313425) (lf 94569274638376) (lf 12953313425) (lf 12953313425)) (node (lf 17114325167) (lf 9298167936022699835476) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642313) (lf 1062977062656868408) (lf 66528037642313) (lf 66528037642313)) (lf 3309863)) (node (node (lf 11342766245) (lf 112163608428616) (lf 11342766245) (lf 11342766245)) (node (lf 7315496973) (lf 138004682096660) (lf 7315496973) (lf 7315496973)) (lf 69826572574767) (lf 3228021)) (node (node (lf 16174817455) (lf 8264916056523206393896) (lf 16174817455) (lf 16174817455)) (node (lf 15101239497) (lf 1130533264412213352) (lf 15101239497) (lf 15101239497)) (lf 9150688575524852891828) (lf 14362632278))))) (node (node (node (node (node (lf 155655) (lf 15033172035) (lf 155655) (lf 155655)) (node (lf 12953428113) (lf 8264952085320225423400) (lf 12953428113) (lf 12953428113)) (node (lf 2040021) (lf 140753058881640) (lf 2040021) (lf 2040021)) (lf 69827109511255)) (node (node (lf 112709673787525) (lf 136349106503696) (lf 112709673787525) (lf 112709673787525)) (node (lf 11511308765289750364200) (lf 8265105211006091182126) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1892581) (lf 738667308461096972) (lf 1892581) (lf 1892581)) (lf 140204310388927)) (node (node (lf 123158188507280) (lf 112161460944936) (lf 123158188507280) (lf 123158188507280)) (node (lf 1441187619047702584) (lf 9298240000213807661152) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 108807751488355205487820840) (lf 140753461166136) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3391789)) (node (node (lf 1400875) (lf 136352864600136) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 16844783638) (lf 990904631520952460) (lf 990904631520952460)) (lf 8523735087) (lf 3424633))) (node (node (node (lf 872488965) (lf 878297595452440606) (lf 872488965) (lf 872488965)) (node (lf 7717953587) (lf 7822338313941447966760) (lf 7717953587) (lf 7717953587)) (node (lf 1827027) (lf 639588113840177160) (lf 1827027) (lf 1827027)) (lf 140204310192311)) (node (node (lf 6420178585566483398790) (lf 6641611572038928285712) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 2056381) (lf 8855446060660679245876) (lf 2056381) (lf 2056381)) (node (lf 7315726437) (lf 1153049057485979662) (lf 7315726437) (lf 7315726437)) (lf 141304224751809)) (node (node (lf 99517145063557) (lf 136350985551916) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734412128261) (lf 138001863180296) (lf 46734412128261) (lf 46734412128261)) (node (lf 136904835670185) (lf 1153056760107286632) (lf 136904835670185) (lf 136904835670185)) (lf 3473723)) (node (node (lf 11068532865973856059428) (lf 123159664394326) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 598033) (lf 91269867438118) (lf 598033) (lf 598033)) (lf 7584211049) (lf 3539327))) (node (node (node (lf 1543577607) (lf 1008898686447255592) (lf 1543577607) (lf 1543577607)) (node (lf 103366241173668) (lf 8264952087519248678956) (lf 103366241173668) (lf 103366241173668)) (node (lf 15101305037) (lf 140748494503944) (lf 15101305037) (lf 15101305037)) (lf 141303956300021)) (node (node (lf 1204243) (lf 7822284257551779889168) (lf 1204243) (lf 1204243)) (node (lf 4094074925) (lf 8265042170506912530496) (lf 4094074925) (lf 4094074925)) (node (lf 16443547813) (lf 1062939679261130788) (lf 16443547813) (lf 16443547813)) (lf 3449251)) (node (node (lf 88859811084653856798556166) (lf 112162266251316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575462789314) (lf 1130511268005314572) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 68726792478765) (lf 3391829)) (node (node (lf 61027123585063) (lf 8264898036627138740254) (lf 61027123585063) (lf 61027123585063)) (node (lf 14295916691) (lf 129752774836280) (lf 14295916691) (lf 14295916691)) (lf 16443662515) (lf 10603749406))) (node (node (node (lf 9740205152083120300036) (lf 1117002671837872200) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 104465887019174) (lf 7084369475098456277038) (lf 104465887019174) (lf 104465887019174)) (node (lf 17114603743) (lf 140750776483848) (lf 17114603743) (lf 17114603743)) (lf 2072701)) (node (node (lf 1269907) (lf 100066161770526) (lf 1269907) (lf 1269907)) (node (lf 8523341879) (lf 9371954905720602493000) (lf 8523341879) (lf 8523341879)) (node (lf 16577847527) (lf 1153049059096592422) (lf 16577847527) (lf 16577847527)) (lf 3408159)) (node (node (lf 22542605918217) (lf 138550679928886) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512069) (lf 1062934733740933134) (lf 13490512069) (lf 13490512069)) (lf 139104127590605) (lf 3309923)) (node (node (lf 131403384971407) (lf 8265042151815214858270) (lf 131403384971407) (lf 131403384971407)) (node (lf 16577650887) (lf 140754334285892) (lf 16577650887) (lf 16577650887)) (lf 139104933028053) (lf 12886237248)))) (node (node (node (node (lf 1204357) (lf 16107724912) (lf 1204357) (lf 1204357)) (node (lf 16174817449) (lf 8264961092519480180776) (lf 16174817449) (lf 16174817449)) (node (lf 1117015867253227720) (lf 1130537662727225452) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 113038991888536552793096246)) (node (node (lf 7527046280383705464964) (lf 8855148803294062952464) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 499755) (lf 9298167915131978907694) (lf 499755) (lf 499755)) (node (lf 1876131) (lf 1153030365653811212) (lf 1876131) (lf 1876131)) (lf 9445881521099197104318)) (node (node (lf 417827) (lf 136350717116456) (lf 417827) (lf 417827)) (node (lf 1581247) (lf 129752774959212) (lf 1581247) (lf 1581247)) (node (lf 108807751488355205353373736) (lf 8560181070686570725444) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3457327)) (node (node (lf 11745468587) (lf 117661435084876) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472097415308) (lf 129752774836246) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 132507192058031) (lf 3219847))) (node (node (node (lf 1409392645) (lf 918841536971112478) (lf 1409392645) (lf 1409392645)) (node (lf 16308953267) (lf 9150503887250951602216) (lf 16308953267) (lf 16308953267)) (node (lf 1728715) (lf 738668406630367240) (lf 1728715) (lf 1728715)) (lf 9150697582724241866934)) (node (node (lf 783713206245908614) (lf 9371729694952907980816) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 2056383) (lf 8265006136212335362102) (lf 2056383) (lf 2056383)) (node (lf 7315693637) (lf 891803990382395414) (lf 7315693637) (lf 7315693637)) (lf 9482770506747171700928)) (node (node (lf 125906229436549) (lf 100067235512366) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840344261) (lf 129752774836232) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150634525732254580904) (lf 1153056760912593012) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408193)) (node (node (lf 11611234469) (lf 139652339056726) (lf 11611234469) (lf 11611234469)) (node (lf 6510190665) (lf 1044926383417786406) (lf 6510190665) (lf 6510190665)) (lf 16175194349) (lf 734173610343907344))) (node (node (node (lf 2617434119) (lf 1116999921246863400) (lf 2617434119) (lf 2617434119)) (node (lf 1098981675319574692) (lf 8265006130714777223212) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16980353229) (lf 1062940778772611080) (lf 16980353229) (lf 16980353229)) (lf 16712130793)) (node (node (lf 1243039678052057092) (lf 9371846788543219826704) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16980123837) (lf 9371900858127027437632) (lf 16980123837) (lf 16980123837)) (node (lf 7449944167) (lf 8560172045895129923620) (lf 7449944167) (lf 7449944167)) (lf 3211529)) (node (node (lf 127005338443943) (lf 131953475846196) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575395639430) (lf 1130534357749841932) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 68726792429613) (lf 3490135)) (node (node (lf 11142328842320922066958) (lf 6715398556030482104350) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8929188018558074372242) (lf 138005084799032) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2007157) (lf 11544059948))) (node (node (node (lf 9597722763) (lf 92368640737296) (lf 9597722763) (lf 9597722763)) (node (lf 135252682399910) (lf 7527136368864564609070) (lf 135252682399910) (lf 135252682399910)) (node (lf 1144037465621446814) (lf 140753058463752) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304224719037)) (node (node (lf 10551960982613777399830) (lf 116558836432926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 8855401037858544992332) (lf 12953575607) (lf 12953575607)) (node (lf 16577781927) (lf 1153056755678101542) (lf 16577781927) (lf 16577781927)) (lf 3522847)) (node (node (lf 57727112241161) (lf 116561118134336) (lf 57727112241161) (lf 57727112241161)) (node (lf 127556839325892) (lf 16844505108) (lf 127556839325892) (lf 127556839325892)) (lf 9298240007368016167084) (lf 3309929)) (node (node (lf 12953444525) (lf 9298113863140357341214) (lf 12953444525) (lf 12953444525)) (node (lf 16711868629) (lf 1130534361642156102) (lf 16711868629) (lf 16711868629)) (lf 139104664461525) (lf 13423370312)))) (node (node (node (node (lf 1204359) (lf 16912769148) (lf 1204359) (lf 1204359)) (node (lf 1080969475363537064) (lf 8265006128515753967656) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 761883) (lf 1130538762238869612) (lf 761883) (lf 761883)) (lf 140204444672215)) (node (node (lf 25840603766799) (lf 8264898028930557345808) (lf 25840603766799) (lf 25840603766799)) (node (lf 516123) (lf 8264961099116549947444) (lf 516123) (lf 516123)) (node (lf 1892515) (lf 8560027918612425900046) (lf 1892515) (lf 1892515)) (lf 141304359002337)) (node (node (lf 1466531) (lf 98967589650476) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 137998238859272) (lf 581699) (lf 581699)) (node (lf 136904835915977) (lf 9076861041537218084932) (lf 136904835915977) (lf 136904835915977)) (lf 3359031)) (node (node (lf 15772016811) (lf 138552156323916) (lf 15772016811) (lf 15772016811)) (node (lf 7449698319) (lf 138005219033110) (lf 7449698319) (lf 7449698319)) (lf 1144046262788374758) (lf 3441021))) (node (node (node (lf 4630683653) (lf 1144021518340046878) (lf 4630683653) (lf 4630683653)) (node (lf 64324987412517) (lf 8265105207707556298792) (lf 64324987412517) (lf 64324987412517)) (node (lf 1663131) (lf 1044913185854963720) (lf 1663131) (lf 1663131)) (lf 66528440393833)) (node (node (lf 1140973581) (lf 9297969740255699828752) (lf 1140973581) (lf 1140973581)) (node (lf 1400987) (lf 9371846809433940754486) (lf 1400987) (lf 1400987)) (node (lf 15906709733) (lf 140753058463766) (lf 15906709733) (lf 15906709733)) (lf 9482761497348356702400)) (node (node (lf 8412526037914533249156) (lf 116559910174766) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172896167502018) (lf 138005084798984) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7315742763) (lf 3522881)) (node (node (lf 15906218149) (lf 139653010145376) (lf 15906218149) (lf 15906218149)) (node (lf 6510190609) (lf 1130534359494672422) (lf 6510190609) (lf 6510190609)) (lf 141303419347177) (lf 864780748316999696))) (node (node (node (lf 13355835527) (lf 1116991674574110772) (lf 13355835527) (lf 13355835527)) (node (lf 65424767508519) (lf 8265096202707324796972) (lf 65424767508519) (lf 65424767508519)) (node (lf 794719) (lf 127550328602632) (lf 794719) (lf 794719)) (lf 17249018089)) (node (node (lf 10256632915856606773254) (lf 9150539902853831098384) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1135012671898681516) (lf 9298239982621621616704) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7449927719) (lf 1153049058962374692) (lf 7449927719) (lf 7449927719)) (lf 3195149)) (node (node (lf 127005875364007) (lf 105565330604086) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 140746884603916) (lf 40136939708425) (lf 40136939708425)) (lf 132507057873101) (lf 3318163)) (node (node (lf 11745452199) (lf 7084360459103108497438) (lf 11745452199) (lf 11745452199)) (node (lf 16443416773) (lf 17181925432) (lf 16443416773) (lf 16443416773)) (lf 66528305913909) (lf 11677491246))) (node (node (node (lf 1155085) (lf 100065222246416) (lf 1155085) (lf 1155085)) (node (lf 66524279136309) (lf 9150449847353957941294) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843421) (lf 6051171644292049518604) (lf 1843421) (lf 1843421)) (lf 9445872513899808129212)) (node (node (lf 1302673) (lf 136350046027806) (lf 1302673) (lf 1302673)) (node (lf 12819292319) (lf 9371954907919625748556) (lf 12819292319) (lf 12819292319)) (node (lf 62129454227529) (lf 140750642249784) (lf 62129454227529) (lf 62129454227529)) (lf 3162407)) (node (node (lf 57728185999369) (lf 136352327729216) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 138004279394324) (lf 1679437) (lf 1679437)) (lf 9298240007367613317292) (lf 3457393)) (node (node (lf 11745435793) (lf 9298167906335885885470) (lf 11745435793) (lf 11745435793)) (node (lf 16711868617) (lf 140750776918086) (lf 16711868617) (lf 16711868617)) (lf 9298276040563618513108) (lf 14228414548)))) (node (node (node (node (lf 1335435) (lf 17046683715) (lf 1335435) (lf 1335435)) (node (lf 1080969475229286544) (lf 8265042157312772997160) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 1810643) (lf 140753461534830) (lf 1810643) (lf 1810643)) (lf 140204310421719)) (node (node (lf 3154370575) (lf 7084324422609508073488) (lf 3154370575) (lf 3154370575)) (node (lf 1564861) (lf 8265042163909842763828) (lf 1564861) (lf 1564861)) (node (lf 1990851) (lf 1153012773601722382) (lf 1990851) (lf 1990851)) (lf 141304358904033)) (node (node (lf 88253503491431971867082756) (lf 116559775957036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630403) (lf 91269867290632) (lf 1630403) (lf 1630403)) (node (lf 128108474212521) (lf 9076870049835984470086) (lf 128108474212521) (lf 128108474212521)) (lf 3277113)) (node (node (lf 59926403964965) (lf 131955623329876) (lf 59926403964965) (lf 59926403964965)) (node (lf 925773) (lf 1044925283906158628) (lf 925773) (lf 925773)) (lf 1144045712696983726) (lf 3383707))) (node (node (node (lf 13221798021) (lf 900827139132686376) (lf 13221798021) (lf 13221798021)) (node (lf 93089501971846011145191444) (lf 9371954888128416448552) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510321741) (lf 747687700647411720) (lf 6510321741) (lf 6510321741)) (lf 13872496543863466164280)) (node (node (lf 9731956877) (lf 8855256889685120040976) (lf 9731956877) (lf 9731956877)) (node (lf 1548349) (lf 9150593966940080570422) (lf 1548349) (lf 1548349)) (node (lf 16443613413) (lf 8707610890496253411364) (lf 16443613413) (lf 16443613413)) (lf 3219847)) (node (node (lf 25841275035655) (lf 136351119769646) (lf 25841275035655) (lf 25841275035655)) (node (lf 8412670172895966150788) (lf 698136016963354636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040943787) (lf 3227973)) (node (node (lf 130303739076749) (lf 138555109113976) (lf 130303739076749) (lf 130303739076749)) (node (lf 7584096273) (lf 138001863180344) (lf 7584096273) (lf 7584096273)) (lf 1153054011731837160) (lf 1080971122617221136))) (node (node (node (lf 9740205138888510980100) (lf 1080969474624847936) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93696104730989123407855654) (lf 9150593961442522431532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376054815) (lf 1044942872669356040) (lf 6376054815) (lf 6376054815)) (lf 2072827)) (node (node (lf 10256777044239291965446) (lf 92369580261406) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362592287) (lf 8265105225299742343240) (lf 4362592287) (lf 4362592287)) (node (lf 16040927463) (lf 1044926379994841126) (lf 16040927463) (lf 16040927463)) (lf 3277077)) (node (node (lf 8486322021408760414342) (lf 117659958689846) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028805) (lf 85221681070094) (lf 7047028805) (lf 7047028805)) (lf 132507057823949) (lf 3490145)) (node (node (lf 11745419407) (lf 7822284265248361283614) (lf 11745419407) (lf 11745419407)) (node (lf 65426780905495) (lf 1130533261996294212) (lf 65426780905495) (lf 65426780905495)) (lf 136905641320629) (lf 13087703092))) (node (node (node (lf 9887652990688889487364) (lf 116557896908816) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737953542185) (lf 8265060175009817395246) (lf 35737953542185) (lf 35737953542185)) (node (lf 843843) (lf 8559928838321111941132) (lf 843843) (lf 843843)) (lf 14093884496544902398014)) (node (node (lf 15101075615) (lf 95668786282536) (lf 15101075615) (lf 15101075615)) (node (lf 17114325151) (lf 9371954912317672259668) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642281) (lf 1099005860212703288) (lf 66528037642281) (lf 66528037642281)) (lf 3326247)) (node (node (lf 128104447402149) (lf 116561655005256) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 138005084798996) (lf 59928551661581) (lf 59928551661581)) (lf 7584210991) (lf 3342709)) (node (node (lf 16174669969) (lf 7084333443002902364200) (lf 16174669969) (lf 16174669969)) (node (lf 16711950549) (lf 1071984265065775208) (lf 16711950549) (lf 16711950549)) (lf 9298262528114529304756) (lf 14362001475))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 15033983072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174817453) (lf 7379517376979811090472) (lf 16174817453) (lf 16174817453)) (node (lf 1843401) (lf 140754334580840) (lf 1843401) (lf 1843401)) (lf 69827109511223)) (node (node (lf 112711552835717) (lf 138548129792016) (lf 112711552835717) (lf 112711552835717)) (node (lf 11511308769138242404392) (lf 9150548926545760272430) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1925349) (lf 747674507715854348) (lf 1925349) (lf 1925349)) (lf 9445881521099734106334)) (node (node (lf 303139) (lf 116559507521576) (lf 303139) (lf 303139)) (node (lf 175926223028284) (lf 9298276029010826690656) (lf 175926223028284) (lf 175926223028284)) (node (lf 108807456308923179341512744) (lf 1108019656671526968) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457325)) (node (node (lf 3154485291) (lf 138551887888456) (lf 3154485291) (lf 3154485291)) (node (lf 1062962225558880396) (lf 138001863180310) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140203907735787) (lf 3449251))) (node (node (node (lf 1409359877) (lf 878300893987373086) (lf 1409359877) (lf 1409359877)) (node (lf 12282405043) (lf 7896125290236420390952) (lf 12282405043) (lf 12282405043)) (node (lf 1827019) (lf 76969572139016) (lf 1827019) (lf 1827019)) (lf 9372063017957968363734)) (node (node (lf 711647915559436422) (lf 6715398548333900709904) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1564851) (lf 9150593965840568942644) (lf 1564851) (lf 1564851)) (node (lf 7852597349) (lf 9076861011850404134926) (lf 7852597349) (lf 7852597349)) (lf 141304224686305)) (node (node (lf 125906229469349) (lf 138550008840236) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 138001997414408) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9150666052579048063176) (lf 9076870070726705397868) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3506491)) (node (node (lf 11068532857727317475340) (lf 131955757547606) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 925793) (lf 137999849816102) (lf 925793) (lf 925793)) (lf 7584194665) (lf 10939924496))) (node (node (node (lf 2617319431) (lf 1008913530189774888) (lf 2617319431) (lf 2617319431)) (node (lf 1098981675319574692) (lf 9297969755648862617644) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16980386013) (lf 91263223513096) (lf 16980386013) (lf 16980386013)) (lf 136905775554793)) (node (node (lf 1543675923) (lf 7527172381168909221904) (lf 1543675923) (lf 1543675923)) (node (lf 8389107765) (lf 7896125303430559924288) (lf 8389107765) (lf 8389107765)) (node (lf 15369543845) (lf 1071946878650089508) (lf 15369543845) (lf 15369543845)) (lf 3482023)) (node (node (lf 88859811120682653817520134) (lf 116560312827956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 963880284776317062) (lf 1130531059214909452) (lf 963880284776317062) (lf 963880284776317062)) (lf 68727060930637) (lf 3359063)) (node (node (lf 61026049777679) (lf 8855193846986918133790) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 138004547862584) (lf 16309215443) (lf 16309215443)) (lf 16577880275) (lf 13087522846))) (node (node (node (lf 1138699) (lf 1144024269602144328) (lf 1138699) (lf 1138699)) (node (lf 1107989974220161190) (lf 7379517380278345973806) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17114587351) (lf 1062977062656868360) (lf 17114587351) (lf 17114587351)) (lf 14020088513050675347516)) (node (node (lf 1269899) (lf 105563719991326) (lf 1269899) (lf 1269899)) (node (lf 4228243487) (lf 8265096220299510841420) (lf 4228243487) (lf 4228243487)) (node (lf 16040911047) (lf 9076861025044543668262) (lf 16040911047) (lf 16040911047)) (lf 3440927)) (node (node (lf 57727112241189) (lf 139650191573046) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 1130533258372415502) (lf 128106595147973) (lf 128106595147973)) (lf 139104127590573) (lf 3178857)) (node (node (lf 131403384938639) (lf 7896125284738862252062) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951430) (lf 1130531063107223622) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 139104933028021) (lf 12885450816)))) (node (node (node (node (lf 1335429) (lf 16644333688) (lf 1335429) (lf 1335429)) (node (lf 16174620817) (lf 9150404808059149271080) (lf 16174620817) (lf 16174620817)) (node (lf 778333) (lf 1108015258624950299) (lf 778333) (lf 778333)) (lf 140204444672243)) (node (node (lf 918828891648401546) (lf 9371657637358869921808) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 499739) (lf 9371954891426951331886) (lf 499739) (lf 499739)) (node (lf 1925351) (lf 9076861010750892507148) (lf 1925351) (lf 1925351)) (lf 9408965512754617893054)) (node (node (lf 1351843) (lf 138549740404776) (lf 1351843) (lf 1351843)) (node (lf 1581245) (lf 85221546491912) (lf 1581245) (lf 1581245)) (node (lf 136905372803303) (lf 1153030369411907652) (lf 136905372803303) (lf 136905372803303)) (lf 3506479)) (node (node (lf 11611234443) (lf 123158993305676) (lf 11611234443) (lf 11611234443)) (node (lf 909383) (lf 138004547862550) (lf 909383) (lf 909383)) (lf 140203907735727) (lf 3375485))) (node (node (node (lf 2483134469) (lf 963877533244899358) (lf 2483134469) (lf 2483134469)) (node (lf 8929043885775664726162) (lf 9298077839840896450600) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056403) (lf 747675606019325960) (lf 2056403) (lf 2056403)) (lf 9372063017957162926262)) (node (node (lf 783713206178758790) (lf 7084360451406527102992) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466539) (lf 8265042165009354391606) (lf 1466539) (lf 1466539)) (node (lf 7852564549) (lf 140748628738070) (lf 7852564549) (lf 7852564549)) (lf 9482770506747171569856)) (node (node (lf 6641602578041397330052) (lf 105564793733166) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377215173) (lf 138004547862536) (lf 125908377215173) (lf 125908377215173)) (lf 9150666052579047833768) (lf 3440961)) (node (node (lf 11611234445) (lf 131956428636256) (lf 11611234445) (lf 11611234445)) (node (lf 7583932489) (lf 1130531060959739942) (lf 7583932489) (lf 7583932489)) (lf 141303419363561) (lf 878288798419763216))) (node (node (node (lf 4764917767) (lf 1135014319756378152) (lf 4764917767) (lf 4764917767)) (node (lf 134153036538020) (lf 8265042159511796252716) (lf 134153036538020) (lf 134153036538020)) (node (lf 1135030266232471756) (lf 140748628738056) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 141303956283625)) (node (node (lf 10182981059645083369476) (lf 8855355968876922372112) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12685058221) (lf 9150593972437638709312) (lf 12685058221) (lf 12685058221)) (node (lf 7986815079) (lf 8560181053094384680996) (lf 7986815079) (lf 7986815079)) (lf 3293449)) (node (node (lf 100616656707719) (lf 136351522422836) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646665) (lf 1130537656284774412) (lf 1646665) (lf 1646665)) (lf 68726792233005) (lf 3539287)) (node (node (lf 11142328850567594852366) (lf 7527055295275178770462) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1744981) (lf 138005219033144) (lf 1744981) (lf 1744981)) (lf 68727329415221) (lf 11543273516))) (node (node (node (lf 11476787339) (lf 94567664025616) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974220161190) (lf 7822284274044454305838) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843297) (lf 1108015258624950280) (lf 1843297) (lf 1843297)) (lf 9445872513900345131228)) (node (node (lf 10551960982613777399822) (lf 117658348077086) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575599) (lf 8855446073854818779212) (lf 12953575599) (lf 12953575599)) (node (lf 15503777959) (lf 891820483057057848) (lf 15503777959) (lf 15503777959)) (lf 3178789)) (node (node (lf 31338833158153) (lf 117660629778496) (lf 31338833158153) (lf 31338833158153)) (node (lf 5167996939) (lf 137999849668628) (lf 5167996939) (lf 5167996939)) (lf 8855504637150434525356) (lf 3342697)) (node (node (lf 11745468561) (lf 9371909846634584522782) (lf 11745468561) (lf 11745468561)) (node (lf 1761493) (lf 1130537660177088582) (lf 1761493) (lf 1761493)) (lf 139104664461493) (lf 13691543628)))) (node (node (node (node (lf 1335431) (lf 16912449603) (lf 1335431) (lf 1335431)) (node (lf 1080959579624636560) (lf 7527172394363048755240) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 1007711) (lf 140754334613612) (lf 1007711) (lf 1007711)) (lf 140204444672183)) (node (node (lf 2080514063) (lf 8855193839290336739344) (lf 2080514063) (lf 2080514063)) (node (lf 1007679) (lf 8265006135112823734324) (lf 1007679) (lf 1007679)) (node (lf 1990891) (lf 1153011674090078222) (lf 1990891) (lf 1990891)) (lf 141304359002305)) (node (node (lf 1351717) (lf 100067101294636) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 16844488712) (lf 614467) (lf 614467)) (node (lf 128108608430249) (lf 1153049061244076102) (lf 128108608430249) (lf 128108608430249)) (lf 3424567)) (node (node (lf 8633859947400709554314) (lf 139651667968076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449665551) (lf 17181925398) (lf 7449665551) (lf 7449665551)) (lf 1080995317913796782) (lf 3473789))) (node (node (node (lf 4630814725) (lf 774711505823563816) (lf 4630814725) (lf 4630814725)) (node (lf 31339638464533) (lf 8855446054063609479208) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956932425629850) (lf 140747017928712) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 66528440393785)) (node (node (lf 1140973577) (lf 7379517363785671557136) (lf 1140973577) (lf 1140973577)) (node (lf 2056363) (lf 8265060179407863906358) (lf 2056363) (lf 2056363)) (node (lf 16443580645) (lf 1108015258624950294) (lf 16443580645) (lf 16443580645)) (lf 3162371)) (node (node (lf 8412526040113556504708) (lf 117659421818926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 138005219033096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040960235) (lf 3547567)) (node (node (lf 12684992653) (lf 136355548954736) (lf 12684992653) (lf 12684992653)) (node (lf 7583932433) (lf 1130537658029604902) (lf 7583932433) (lf 7583932433)) (lf 16175177961) (lf 900827137522073616))) (node (node (node (lf 13356032135) (lf 1008913531129298998) (lf 13356032135) (lf 13356032135)) (node (lf 65424767508503) (lf 8265105209906579554348) (lf 65424767508503) (lf 65424767508503)) (node (lf 8523620447) (lf 129749620293640) (lf 8523620447) (lf 8523620447)) (lf 1153058410315284712)) (node (node (lf 10256777031044682629126) (lf 9371900831738748370960) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564735) (lf 7896125307828606435400) (lf 1564735) (lf 1564735)) (node (lf 7986798663) (lf 9076861023945032040484) (lf 7986798663) (lf 7986798663)) (lf 3293453)) (node (node (lf 6715398561535624495238) (lf 109963377180726) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047028807) (lf 140754333827084) (lf 7047028807) (lf 7047028807)) (lf 139104127639757) (lf 3375457)) (node (node (lf 11745452175) (lf 8264952079822667284510) (lf 11745452175) (lf 11745452175)) (node (lf 1098999269653364932) (lf 1130512371275055172) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 68727329169461) (lf 13087653934))) (node (node (node (lf 24740152582155) (lf 105562780467216) (lf 24740152582155) (lf 24740152582155)) (node (lf 35737953558569) (lf 9371810776238875213870) (lf 35737953558569) (lf 35737953558569)) (node (lf 2105569) (lf 6124958620587021942796) (lf 2105569) (lf 2105569)) (lf 9335178535360133824700)) (node (node (lf 1581215) (lf 138549069316126) (lf 1581215) (lf 1581215)) (node (lf 17114325175) (lf 8855446078252865290324) (lf 17114325175) (lf 17114325175)) (node (lf 66527500738633) (lf 1044943972181000248) (lf 66527500738633) (lf 66527500738633)) (lf 3211559)) (node (node (lf 10920724715757726105608) (lf 138551351017536) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7315497029) (lf 129752774836244) (lf 7315497029) (lf 7315497029)) (lf 1957999) (lf 3482023)) (node (node (lf 16174669993) (lf 9371954882630858309662) (lf 16174669993) (lf 16174669993)) (node (lf 1761481) (lf 140754334302278) (lf 1761481) (lf 1761481)) (lf 9298276040563618513076) (lf 14227767363)))) (node (node (node (node (lf 1597579) (lf 17047249022) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 9150485872852442087464) (lf 1466419) (lf 1466419)) (node (lf 1810635) (lf 140754334629998) (lf 1810635) (lf 1810635)) (lf 140204310421687)) (node (node (lf 96217938927759) (lf 8264916043329066860560) (lf 96217938927759) (lf 96217938927759)) (node (lf 1548467) (lf 8265060178308352278580) (lf 1548467) (lf 1548467)) (node (lf 1990819) (lf 882783596854050830) (lf 1990819) (lf 1990819)) (lf 141304358904001)) (node (node (lf 88255274378863047984037892) (lf 117659287601196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 137999849668616) (lf 1663171) (lf 1663171)) (node (lf 136905372803273) (lf 1153056757825585222) (lf 136905372803273) (lf 136905372803273)) (lf 3359035)) (node (node (lf 33538124849165) (lf 136353669906516) (lf 33538124849165) (lf 33538124849165)) (node (lf 630801) (lf 1062939682415673380) (lf 630801) (lf 630801)) (lf 1974385) (lf 3441023))) (node (node (node (lf 107763146522757) (lf 918826688060915747) (lf 107763146522757) (lf 107763146522757)) (node (lf 93091568025198314593337380) (lf 9150666016837537234984) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8389402717) (lf 90163711868936) (lf 8389402717) (lf 8389402717)) (lf 1693419988264583224)) (node (node (lf 9731956877) (lf 9150404794865009737744) (lf 9731956877) (lf 9731956877)) (node (lf 4362575925) (lf 9298167919530025418806) (lf 4362575925) (lf 4362575925)) (node (lf 15906676933) (lf 1153012775078117412) (lf 15906676933) (lf 15906676933)) (lf 3285391)) (node (node (lf 56628003282983) (lf 138550143057966) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630279) (lf 137998104690700) (lf 1630279) (lf 1630279)) (lf 9224444023324234301610) (lf 3342661)) (node (node (lf 8707709974640019669132) (lf 139654620758136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 138001997414456) (lf 5839167571) (lf 5839167571)) (lf 7986913395) (lf 1144003925214478352))) (node (node (node (lf 79791760605864921497911300) (lf 954873085252239432) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 93696104730989123407855638) (lf 9298167914032467279916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1040479) (lf 1107993268392067080) (lf 1040479) (lf 1040479)) (lf 2089211)) (node (node (lf 1269787) (lf 94568603549726) (lf 1269787) (lf 1269787)) (node (lf 8523358271) (lf 8855446071655795523656) (lf 8523358271) (lf 8523358271)) (node (lf 16577798375) (lf 1062940778772758566) (lf 16577798375) (lf 16577798375)) (lf 3162391)) (node (node (lf 8486322024707295297670) (lf 123157516910646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899512329) (lf 1130511268139532302) (lf 4899512329) (lf 4899512329)) (lf 139104396091597) (lf 3514795)) (node (node (lf 16040452263) (lf 8265006123018195828766) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248672326) (lf 1130534361507938372) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 139104664576213) (lf 12215148598))) (node (node (node (lf 9887797105876965343236) (lf 117657408552976) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 66524816023605) (lf 9150503890549486485550) (lf 66524816023605) (lf 66524816023605)) (node (lf 876611) (lf 9076437672385918910476) (lf 876611) (lf 876611)) (lf 14093884496544365527102)) (node (node (lf 1581201) (lf 100066832859176) (lf 1581201) (lf 1581201)) (node (lf 1581121) (lf 8855446079352376918102) (lf 1581121) (lf 1581121)) (node (lf 62129453998121) (lf 140753058463800) (lf 62129453998121) (lf 62129453998121)) (lf 3457321)) (node (node (lf 15637749927) (lf 117661166649416) (lf 15637749927) (lf 15637749927)) (node (lf 130305886871749) (lf 138005219033108) (lf 130305886871749) (lf 130305886871749)) (lf 7449960495) (lf 3162487)) (node (node (lf 12953428137) (lf 8264925063722461151272) (lf 12953428137) (lf 12953428137)) (node (lf 1843413) (lf 1130534363923857512) (lf 1843413) (lf 1843413)) (lf 9298276040562678857908) (lf 14362894422))))))
set_option maxRecDepth 524288 in
private def p23443 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcde18d8336867b0c6c19e453f8cc614fa339c65d0ce519c632e86708cdf1974337434b863a0d2a117c115045d0f3619083cc825f043c09740f381c603ca33bc65d0ced0ce618d8338866b0c6c19a46b980a61ae26dcc2f71b71024632f80909b130c6c6c44d5d889a3572717c6b30bca1ac20a3c4d3021238bc0a34347863a0f641a34d7f89ce35fa6abc2f31aad38660b58e189b9f373c2834e3388ce36826f8c16b1be138c60b5863900c638be6e7850888f7134412b863907ba11ec1434a9b89d62a6a3a2c0571afd0f4e1e987590f261d12194c02b00c10c4e18983289c5b04240a34e198212134c70c4e0b89ca382a715c0b300bd38a606080aa9c4f009c0304d6f80ae35ba712cd631bcd18be368862f0a0d37be6e9805a86930c741a4477d809a37ba1a4c34f06911c6e0b482550e36018a37ec6fd0bb21ca43be471f8f3a1c7c14d4e0d89c23832711c48f0a5138862e086269c3f094c7034d69822235a270ec61b04d50cee18d833a9c37121c2cb46df8f161b7a70cc253028d385e2db821c80c704240314e158a66154235cc1dd0d71384e24984950041380e18a825b09ae381c70187429c1b12e4706471d863a137c1b4871c8c1f183c250426384c2098c15d4e1186ce14aa0aec11102b9383e2708367097214b26eec06d017e02a2032c109008e018e26c8ddc8003018c00080649c1b0d9c2934e0b8a6e165a704c1950575381e08484db028d1bd60848253028e1bd43c586cb00c538160ef86b89be3094c31d823b0e3637c20dbc6cb00c106be0db81af0575380e3aa86fa9c03109c1c14dff894a14226fec7410ecd37ee3148591094135de11885fa81b7015c6bb4003808a036c00180609bf3096c6f844d789ae0f741a146cf9bce01243b6806104db1d54367426b84d60a9c1364df7896e194c2964033820e00ca6f8c1091be137d6084825502d6051c6e7850a9be704240b481451ba601826f8c4d3009a051a1a2c31d068937be08480c704a6051c06d86f90dc31dcc370424f824a092e127829f049535a602b8d6895370f941a24a43948e2a6c1648a42948f0b0c15f82c1148d37b6210841b05ee1a2a6f5c6171b35270e0878039025d17fe16e84591b6117e604b8099138515d62ff84890bf115c62ba84870ae106a632c844300f636cc2a781a91bd31e5c383c7770e0d379e26885089bcb061c0e74de3898e04da6f0c06d0111352617982648edf073c32d8d488c5f1ca43b7408d80da0232315c62b092218ba38bc7870e2d377e03680a69bbb09540a34ddb802e12826ecc31500a20d0a6ebc2270575375608884e90941374e2cd86ca9ba3017c378c6f10f1a1b326e7c59b0ecd373625086610b8e10da6e5c4dd0a51372614d872b0f3a1c7a3c8c2db06051b0e3c886c30eb211c23c2c63f0d8b1b143c24dc78586199a193c313064d1d063c58740823f041c08f46678cb2199a6e2c659058e199a2e1c6610b85370e1b088909b830c4c254835d064d170e2e18436806708dc255803302411c6e14286f50f161c6a6dfc5f10ce536f623480f2812311ac17e868c811f023c00580909b6336c42384dbb88920cac1c24db98cbe119c312868a9b6f0384173809d01dd365616d8d949b6b17b42ef84a09b670b242a7866a9b630c1c6d7c75d0ebe1cca6d6c65d0896179433b4dab85e21a326d4c3e30e961b9a33ac44d0ce9369e32e86730cea170425e84a08d7b1b3435dc0070d7a1aea6d2c65f0c1e1a2c21285ca9b471e6c3ab4da185f61a3a6cfc4b906693676255811e9b370bdc344477f87ee35fa38ec3e506951afe23781048d730444271817f02b511ee38d871d0d721afc3bf876b0c1a11ec2844d9988920e226cbc22704cd365616183069b270b0469a468f8cbe1a3a6c8c7730e39363e18d810f007a00826c6c24104860aea6c5c2cb02093626263803d0671361e3c686f09b0b13846bf407381ce01ca6c1c1db03aa0aea6c0c31d068d35fe18e83489afb02c40824d77863a35da6b9c241098a17142fe46e39ae61b8a6bdc5370b2935e60ee818282bf197c0af84e909da1a3a6bbc4ef069135d6088815e9ae71e743ab4d7188d6197c071868d03c203ca1a6c31d069935be18e84ef06991e061e083d68dbb1dcc36e47718f021dc26b6c5c10be935ae32e86748e771e3439d4d6989de05723a3c79d0e8d1c163c987049acf35043ac474d8ebe1d323a5c6c50e953596226838a8d13197c3444d638e761e343b445318ba60b1c334452f8a5e1214298477589ca18a2363c6c70ee9358615781e89abf044c08a82ba9a6b196c2bc8d349abb197416985690ced356e6a783028e231e4c3884d59863e0c8421b4087810e04a40df4d57844e354a6aac09708c234fa6a9c18d059e0aea6a8c65904fe174c18186671a9f350439646ef8dde166e3c586f48b331664247859a815b025c69c40ab8156004c0564d4d8e560c0a39ac7a506061b2636487349a97196c22f867e8ec71ae43b184829a93351433f4d47839e35163d0870d8eee1c32384c79d0e11350e09281829a831e4c3c84d398cb634e269fc0e105ba0c1c0778d3d8e5634ee3ce86e29a731184070857905d619fc0778d378f461bae3af86ea8f371e743cd4d3585be117c33f830b860e0c263cd879d0e550a261858289061134ce070845905ba03b2698c371070534be29f82b5086d) (q (ReplayFast.packedGroup 6 0x5ec0d980390266131c1948d148eef01040ef84e9194e1ddc66b817b02b6349e02b83911a311dde3668d870c9f340406bc033195501060208cb6819f00940218e2a817b02e40004041817a31bc0208c8f004a39b4022806101ae335c6378045017a01046478d27019e34842668e6d0d9a09b439d876d071e03143ce8d190946129c68a8d29007a393c1ea833a8c5f00f419d40d798de011405e8041191e349c0678d211cda12ac062c025099a02e42d2862f00bd02f60678d2106c631ba020c0cf1a4231bc1b18c6f017a010c653804719ce01040ee8ddc817b033c69080bd19ae12ac2958e6d18de01843668d870242340411b8caa817b14ac7368c6f017a329c0218061017a193c65340bd8072043c2958e7d1a320c740678d211cda31bc03680550042031405e8ddf01d237bc03086cb0b361b7c3bb83d901ae32da6f7cc6f008a32da3bbc05518de02a41a681c109de1dda327cc6f008600e40678d211a4e1b2c136859b0eda193c6738893838e0e323bbc38d19cd193e69380cf1a42133473681b302f604cc25184c51a02142431d8d288a5731bc293c027195512c62578d1486d308e425841db896e193c29340cf9cda349c6378369019e323c01281db02fe340467384d50a561ddc65380b3038e37bc0a24777869e39a468c80550eee0f647298caa8a57349c73781da896312c409041db9c06076c66b834f18de033c647802506d239b469380b900be1b3439d84af1d063452257c4b31be5076e6938e850a56345474081db097631bc0678c8f004a0da473680b906f20e1c02f88930d9a082439d8529064e12bc695864f1a5114ae74081db0976033c6478e6d1a4e31bc74380b90a563a0e1b38e828a5714ac10488909d0f349c742c4e11d070e3c68c4e81869e380a36ec3710a7d076e25d81330262002436e8ce709c6056c0ae81db1cef089c13446dd897604cc01e8d2709aa34540678c8f06d239b463786dd0d96166c0a281c7194e0e1c05c8d8586f2030444946dd98de0094030805b069e0d540598d191b0a329a1b4cc6f008e010c67386b9194d033e7368d2718de0da40c0817f19ae3404673802909aa39dc1a7835f1a2a00ec25c833b19560f3c65b80c7046e399406786dd0df139de69383691cdf05fc67384d518de011c0c08cd7005234047368e8086d339bc67386b9194e349c1cb8d1906d2380a737cd271cee349c26a8c6f008e34047368e6f140e39f468c83671a2a00ac740c0610d9639fe2cd8e65196d39f61c78d269b0b01546c24a078272340465b826b04a6281a737cc6f069e0d7c1ac8d151a3200ec25c833b1cde01541f687769cf7135402380b7038e017c6e981449c07380c6954e6d9cda349a73cc3591a3139be6378e0f06be3452736ce6f1a3239b473bc393194d39d61b383389cdb31bc73a8e6d1a4139d602a816118de05b467381dd1ce713bc0ad4e6f98de0e5c6538e6f1ce334840ba8d009cdf31bc736c6b919ce39ae0b48d009cd30d646374e67806a08dc0904e65809a094c7164e63898a04d2730c22705e609a272fc4bb0265397626381349cb7131c0994e59836604ca72bc3111a5539562d98d2a9ca71df465b4e5183c23772727c34f06ca34542d28d9c871b134c0b68144870f0e1c20f838c9c4b12a4712879c9aeb079c2748d748f0f079c3c34ccb99961e72726c2f504d10f2e1e585c90191035606380d49c970c440824e498bb61282723c4710e461d62722c2270489390e276815a9c8306542504e3f86ee370271ec4470cdd38ee25285a70a0538e6273834c9c6f013470c4e31894e18ec284479d80621e7270fc4af0625380e32a8e0291b3137c3238e20917b22f406988d88a1b10b41c2450b8a1a11e428547658c721d92701c5bb0a5d22561d088949bf718b431382f51beb11ac0794df386f20c9a667c65307ad332e6b18d9c8f271e4c667835d199536fe6ce84a9006a1da439d83129b6734ec0764d9d8952141a697c4e706951e761bc8dc08f270d5c1a88ccc8f1b172c250478b83be1e1e274815a8f0713bc1a5477789c20d2a04dc09b0d751dce2728dfa8ecb134c6fa475f808e37ca367c35b0d9d1bd60b486f48ebb134c718471b808e1c6a0d4c2c90351057e088815e8eab198c697475380a2380a26bc31509ad1d460288e1e820f041c6ce47438cb236ca39bc65d1b7d03ae07080ea81df0384077411d820e0472090c107024103c607080f081db038407641438212050a1a1c3150685051608481448cf7196c33d46818cb61a0233ec65b0cf914c632c85308cd31964334466b8cb219aa33fc65b0cfd1bb639b86ec8e531d7c3ae46d18e521b42360c7550d811c9e3aa87428daf1d5436b46ff8eee1bfa36cc7770db11c4e3c387128e471e4c39146b78f261ada20cc79d08311c563ce87148e4b1dcc3c146d58f1a1b52003c78b000d120e3b2848288331d4420c47238ea6106214dc72705351c86391829a8e031c9414d46b78e420a6a0c5c7010315001e35b80068d831b040034e3589ce0d12703c0511c0d378e0878de29b7b038c6de46758cba19d26dbc4611b6d00ce0b880329b57197c6d54d9f8636367a064c0e50191172e33085ca832f044c0cb46878cbe1a1a345c65f0d151a3632f868c82b704440ad41598222056209bc10f026d04d608781348263043c0984133821e04ca0abc11102ad) (ReplayFast.packedGroup 6 0x1e543cb87130e0e35d272bc3031cab0c2433e4d478b0a351c3404e538e120722728c4ed02b1393e27e8cc29c570b346b54e1f80a6055a70dc187013a073a70cc57b1c230bac231867e9c0b08cc38f4e0389fa190a6f9c713047d37be16489869bd313040994ddf888619aa6eec71f0e060692387c70f039d363626081309aff185c345470f8dd61c3a6bbc13b039135d608c81a51a570a6411f4d298af619ea0cfc457033d1d0e22187429a4f1a64690c58f1bd534663518d158bce19ca680c5410ced054e0a98d4899cf1b0424146f388b61bca66bc2df0cf91c0622f8700996f0b1c2eb86688e170b4c3854cad88f209aa655c57b0cfd323e113824898df109c1c44c499ab619a261dc3031873353c33540f185c61174069860901e2097c609c7170dcd1c2e223870a981f13a40ac47898f3619fa3a6c3c501911d1636487888e171a9c29547018af219fa379c6050cf91bc609182468dbf175431f46d58276097231ec60709fa18f2327c1d10e1a1c62295c5611ad5149e6f481a48397088409d87010e1a072a292c2eb0cfa0e3669b80ee86d31394313436789d60d121a4c5850cfd0c4e22085d10cd1076e0ce86b683a7182c33e41b785ca067e303867c83371d343d141438c0219f2090c4c50261035e300826881ab12ec098407d826204bc242800902b5014603e80d500a2013c61c40d580fa31240268c3a80fb011402380491959019e25c8e108003399c378800080833404693807d0a56010406a8def00ce13740a18c6f00c21b346c383691a521b540ed407d808201f406a87771a3231bc1ac80670336335c680804100fa03543bb8d1902fa339c2958def0286067c365859b01ad0356033836b01a9035e3a88cb681ab019c0cd85230a4a14741a7804109ba050c03e8c6f1a2a00ac0f081811a02335c2598597092e0354366873b1b0e0c4c1b48121079e35dc69440d59bde067a033c19b18de035c66b8067008e0352033c0d719ae019c68c8d210082139c03e8055069231bc6558027033e1b2c2cd819b02f634046738e19196d019e637852718de34841ad80d719ae066c0cf86cb0b36019c1c680d582f6339a033cc6f1a420d6c0cf86cb196e166c0a1807d0082019c12880d119ce1d4468040d180a635d2033cc6f1a420d6c0cf86cb0e82134465b859b06861b7c3668315028601f402085771c0e339c029806701aa32aa033c1c1012603a46db80d105ce02bc37480670e1a1aec08581d2833f050c0308c6e81af34840a1807d012601042bb8c6f181e304c01481b71a3201241ad80d700a6339c0308107895600a436686cb1b0e166c0838121071a0b140c3819e81af34840db8d1906ce323c637814306b6340405e86cd1b0e035a1b3c07d1ca201020dbc07d00820154695804109ce01f402a834918de050c0db86f304da02f20dbc64f1a41067e2698047071a1c2c716419b828601f404980410aee31bc6078c1308f2339c023874519ae00a469381b700aa35fc02f86cd0d96361c2cd8d8d1bba323c1b38d2109a612ac083838d1c5a04840cf819b0e170884170870a89631c343804367808201f40db8d8d00aa37746478d2718de11e4673804702861d1466b80291afe017c366873b0eee0d9c2584d8d8082078403e4d7f836e01f402a804118de02e4695ce51191d06de6938c6f0e8a335c014804100fa11e46738047028606dc68c804100fa11e467384db028639fc680470b8d6e1c2c0e74d2780fa01041a787771cd234623bbc0551afd1d160208c6f0e8a1ddc1a78d7f1cf11dde3a280410eee34642738d7f194f0fdc1a64a0787a2387a3c3c00b00de363409a474580fa015468c8c6f0e8a34841ad8777808201f423c8ce709b632dc6378047028634041358a0704a61bd420383a914191d16020807d08f2339c02a8d19196e00240a184bb026a08c4680875104a61be46c882850c661ddc6e5414380fa01040b084790286339a23cc0530f0d050e7358c6e80fb1d146738c6f194e010c65580271a0205a403e80b100b6026c65b411d807204ca04dc6cb0dbe166c36681091cca094c063847d0286026c06a407d9cae32ac6378d010e8a339c0b48027194e010c6938479016e016c36686cb1b0e166c0a281c10daa08640cc807d023a335a36ace55008101f66378cab004e1d146738d0102d2329c02180b700b61b3436a81990366323c034807c846f1cac183411d846e0472693ccab18de34043a28ce702d2009c6538043008202dc02d826d0eda349c2cf85b11a42134c1b185069a4f349c6908c6f1956009c3a28ce71a0205a46538043016e016c365859b0d9a361c69581c10286094c65b4d2b843608640c08199023e335a693cc6f1956009c3a28ce71a0205a46538043016e016c136876d0d96166c3668d8709a600cc1b1838d1c5a335c28481c10436086413a8279024622ba317c4c70c5d08be2e2822e83b7076c6954c15801204ca3bfc77f06991d263a483de866f00ec19b433d898e00f419e47778b5e34aa3a2c04118de1d143bb85b11ce1304629e81968eef01040ef84e91c3601040ef84e902c2056c004815902c231bc0208c15182234040b78cd7026604d40d881ad044e0aec17b85988e8b010465387451a42349c7024745808213a46538c6f0eee377c1a7835b0e8a34626efcc6f0086033c6478ddf19ae00a40304ddf98de))) (q (ReplayFast.packedGroup 6 0x3504189840315f92eb601c8e58974b0b0c1448d95060e0a0c13c8a8f05ba28f4560814913ee089c2574ba18132073a5cfc0d308ba03b25cec2270f192e6e2a38dde9733128430c815504cd1866308861909412e360e78b778e121caa2c6c2271c9916262c4858d09411e1e073878696cb134c6b14b6186ae38925aec35d19952d261748caa96630bdc7344b2d88be3a0a3cac2810f29149623185248de30b3c3784893808e224a0c5c10b03152c362318b0c83a70b940e944ab85a212aa54dc441196d281e01a8a0689af0c7454d404f809e135a594c2c31aa12c866ad8dc4963b00f472d478380ae1e0a58dc03d1bc52c4e69581a2961f1e643648d94961b0bac33e478d829235220e9c45b03a51d5616083008e3b115c23843e388b2034c1f18d33082206aa34fc69f1b551bd62c786ef8d32024235dcda901d9184e13b82888c1f11ac17e868f195a0e0226ac4711b4619f2259c46b05fa1a2a257c2f504c912ae2f3867088fb0b0c18944358ad219d2218c6130c1d0e0617e8df486ff0dfc1c0843687db13b40ae40df89be037a1b5c2e9039d0cf627385948563039c07180b1014a2c3a000c001036a130415182b1049204c20a2cdcf028906ee129814682ff1794339417d8032376a083c62507cd037e326852c80cf00e403340cf807a00ca021c0430001026e029809a815f06ec59080df1651010e0b084350546108c15880cf098200cc0da8039007a04c41c282490086041c057817c808716dc02186531c45041e0838b29163a05ac590417d886a108c0678161006600f401c838500121e2c0be817f067a2f240ba8bfc867b0e4c5b0817516b905fe5898393166105f60da84c10b6e05f42b840cf82c206f40678b2101be2ca425a85b709c63a7c29440cf82c206f4067817f096a16dc27185290caa2f4a067c161037a05bc06784b50b6e138c2948655174106f60de8b1b163a058c590406981ce01a208fc0c30709041e083811e837b06f40b78169173106f65d28165173506ee067817f978205cc5cd40cf82ea033a08fcbc102da2e92083c17502d22eb206fc17102ea2c6a067cb2902de2e7204dc0e701c60774052406983760222033c4c1037a04ca021c5b7096a15ba01bc4e50b2d00ce0da8de880530f542fd4001978a000418d8033169200ec06f803717622cb4067806716ca010c05b8069173e00a45c68b770136016a06fcbe900ce0e445b2403781ca039c0888057004100060348b9f17b612cc01b80b1165a0d7c0678b7700022f12067c06901be2e7a01bcbdb00ce2d940348b9f00662d240678199165a02dc1af8043006e037e0b78bc4806f12cc01b8dd1023d019e0348b9f00662d2407380e3017e033c0cc80df00aa019c0528bdb038207840ee8037096630245d884d5165a059402386ef023d037e0198b49017e038c06f81e10155037e5f4838f1811019e0198b4900760c6c05f80cf00d22e7c07280e701c6015405280211c2607840ee81f103d630245d8806717f2059c2d28848819f10d421180e7011e022401d838280d300cc5a4803901ce06cc0618088806700cc5b28069019e02bc5d8406980d22cb421a842300ea0e241a7835f1b122f6a067cb2d08fa01a459680b900662d9421a842300ea0e2407280e7019e2fe406f8d8f030236145ed40df808e04e402a86f4819f2cb405c8025008e017c366873b00d210d4211807507121e745ed8d89018b100c19e4069965a009405c8033161a037c5cf806917f20d8c0b984ab019e2ec402380c5020e017a067c03316ca02be0ee80ae80d32e7c0348bdb019e12e418d8b2d086a108c03a838908560ac4218834f06b20fb419c8d9f17d21d54004800f09c21c741ea878c819f2cb405c803316ca0dac060887880d32cb401280b900662d941af84af0e7e1ae43688bb1008e059402f4033965a00cc1c98c0880672f14034807507da1aec0b0817b02fe033c5cf8bf90d9a361c0198b768d77077c739839117d101a65d8806908fb05a45e2406980ea0e4c60483ed019e374c03443ed886a108c1c4834f06b20d8c1af8be917f22f6c25c8e751b3e002469785b107da3832034c06900862ec45c68109004a033c3668eb11c5a11f435d80c716ed3ac61298bc49d5f101c1f983449d5b118c0774d63894a05b428340af81ce038c02980ae8a07140c6b1879c9ce7015c7394eab834a2cf63838730961f2cf405a80b7161d2cf658980b916793aa607181049a9b36dc69d8d4c8deb2ec45c68be9178a136c1ac86f49d4f02644e8461b8c3609a2752c6910ce53a8e2ed85ca82fb0a8c15884e302fa14a406a85e704911bbe37781449d4313742ca4e9f8caa2ce274ec4970ae516ae2d5856c9d3714dc3464e1381ca039c709405d891e15ca024c0490172017274cc37d06c20c9a74bc4590dc53a561f282689d270b74182473788960b4439b4e918aaa157425047178e2e1cba747c31b063e0e0a746c55b0aa61282745c5e10bde1282744c457033e3a1e6d184709d07061c04c8e829d0b124424285fa9d070ba42c2876e833f0b940cf46e381de06ae3718470834f06ac14681a69d03115c22c89e29cff125c2fe4e7d898a04da73cc61508ce1a2a738c55f070539be0a4826a9cdb1a74735c58f1ccd39a631282688dbf09fc36f4e6785f61a32732c79f0cf935d62c281ce8f2b174c16485490cce) (q (ReplayFast.packedGroup 6 0x3b3e14480990e561c243cd82df1d9e04ec2c281d09d9f28e4766c6070cfb117c33e4e9b8aaa1b72655cb1d049514ee0598c5881a30344655801b136a0b442f38691095619cc20d844d1cce163c74d85e705a21a44339841b1cce164420e84ab0ace14ea765c2f70c2e09a2655c9b500360344058869109563b2c65581049d37092c12484c1054e3a6c2b74ecb803603442f382d10d2219cc20d841d0956156c2a9853b900e200c21886870cae390426e84a0824f17a4093824a832f14ec0cb4ec793a615f44f84ec5876e2baa719c13b030e072220bcca31c3e3382075cd3b012a03ac20b80ee996f02c465b4c0985e6038c25782bb03c60e02428ce3313fd1c3e2768bd281a303440c7c3ab135d0346428870f10a20344113818f0036197416889b50162041417b80e301220aec1c085871811006e00d89b2831f2144068822701620b3c0c7865d0ac219c410185e10bde2e820c7c2cf0036034411380b1031e2c2a656c149095d2e8608280e3095e0bd415d826909da06440be815a81a30344428870f936a02c4387485180363b1a423c55f0ce903464d8895f1ac6006c058827901a20a2439587091d8e3aa408289b517aa024417e85770b0e162c2d6884705a219c46af88071d15211e5468a5f030e2e82068c279003602c47628ea9020a0b3c144872b040626d45ea8d6305fa11ac04884b31abe161c2c580d10b5a18046708ec90ce23a2c4288cad108d3b2651d813b15193b1600d8d7d04063b12763c9b30d2626d2762c27905121cac6b189b50e121a4c51d8a8d027602640e881a91d8715dc3008bd29d7f29a41a4c45f069105de16e8bfc82870b0c6aa401b80360b0c0bb82df1d7e089c0a183069d8334dc07640d781ae2c320a1c72b0f36050a75fc17708be0b7c16183070e561e6c4af81d3134a06dc1fc89b09d7b12bc082474d84521d3275dc6150d1539d62c780909c1b089c0a1c2f304d2117c0a14c6f883631ba65bcea91aad006e0bb801b05862b9669a89ae82ef39d44da401b9272006c73a817695bb198c0c882ba8cf70b3c09585e9048d05de16d82c3060e1cac69d879b136a19ec66581768cf7089c17a82690c02161433d40eb81c234ec38480eb0e3d006e00d89388993118c264401b803639d44da832f965a24820bbcead11e1006e49c80991272365439886ff0e5a3504395879b1cea0b0c00d8203065e3834125811715ca0fe44af81d3146a04ec56e8a3504ee05da572cac115ca28f413b813b02ef01640bb432f9cea0cbc4da401b9cea199411880b10036080c205832f9b2a1cac38a87091ac60b0c33286af089e328c70f8cb319c23aec0e18cb712be181c1974ebb8e5a3504395879b0cfe341433d840f0b62096c3348cff0c6a2af275cc5491d6f061c0d24eb58e1a0742759cdcf1271396672c8a8896ef02c410d485785b607445bb8d94908f215c0d488469d631a646f54e7581621994118867900360e944c04e538602393669e80ec83531c54384813b04ee06a2719c9c50d0a28d26e7c8f10d0a26926ddc2e701dd039607282291aa536160518e4c95fb04a41254a55803625c2342c09505ce2f020c7c10505ee197c07184af05760e040c780530151006e4a58afd0d0a38cc00d840b14a901c603889b094ab358c1618dce889f113c73a8a38889f0a0c13b8abc865f257c484813b03531b5414c81c880e309e44af401b80360412036c2db1b2a061c729872a8037089c25782f704d2188c1c0805302b6080c30f811108d6038c598840b01520d3400d801f00de01c4036832f1362113c0d4898f1d220e1c36e8eb0889f29046ca872d1a82361423e8a531b762952197c5230cbe161c6ea81270b5a0cbc1b683cd065a113c21b4eb1865a2f1274fc5f504913a0e04c8b8c9c6738cc20582c312be0b646e7c3070e5a35046e74e7584f22832719cafd129638cc0824e6981de396e69d82369c67089c25781dd0701378e69e80ee8e1f163c6f1468592962bf4387840b0d6a1a146f14be985b60b744e946859c66396c10c865f0d0a3aa41678be909ca08ac1fb862c9cb738cc342865f0432089c75482cf17d32fa415d4e59812a27c20afc15f00a60e02068c0d101e50ad615782a1056a36a2726c0a10041052e051814b03d11c3e3878afc9c671ad47194e418456172a719c4b30209389616c83069c4715245294e13845617746d24e0d8b9a17ac3348441133537d63358ba5974a1e62387c70f1bc637d435a4e0b8886263a6facde31bbe04126f1c0910209378630a8e329bbf192c5e94ddb845200826e9c4b704951c3e0f0870f020937462f486568e1f0bec6fa42599b6e0b9c38740eb839209640754dcf8806363a5e2c6231789363e6c789b09b53357c72082ba9b470b7416c89d89b3f00e472f4d8f88fa266a6c3c0391bc1358e16d8d6282bb014c0ae4d859a821d0c4904d6385b229a26a8c22b0575132604a80ee865f0cbc2f984c89a5f2a2c04a89f29a571224242862c9997026404b89d2996f2a2c51c8abd05b635da656c09910a132ae2598e0b01213026037819697fb025c5fcc46101dd2fa627281910b2d2f6e2bb8bd388d60bf43474bc98b2612825e2c61f09412f0622e80ee9763164436e4afd95fa2aaa0d4c2c30e8606a43cc8293174b1b241834b09832214fa57ecb0b15a6102c5848afd0e5a2e9257ecad30586) (ReplayFast.packedGroup 6 0x18b2733ce670d12119c72cc4ed0c5930b62878c2c9ca31cd433f438d9c220bac231838c9c13091462581329aff13042b64d758cc638226a8c4fb130135164da8d29815a26ba657c6611aa1329601c824a98230b442f38ea480df01bc608419b83360f7a64fc2c1060d170e1248c4b0b8617d230dc2f50c350476625811d0489035e3cd80d699130bdc6bf4c4b848a1314124429b8536132260ac45115751a7e0c3845085371bac14d40eb88be351a000ceb5127200044908c1501d61a5c62540eb982a03ac1688673089a263c34f83b7135d056e384815a8d3f03ac60a82d10ce6106c338869f182a03ac168867100022484339844d131e01ec058808f127226d410685b712120924113895f0276327c32b89b10c0e09ec6444c9f85d218046a24c9b889a157c33b4c91951202b44e9469f8b5a1a7a60acc151d69321609c826698972cb44da4c15859626cc32c800112420b2449c818701d603dc4788db701c20b9c37286b7043e092231ec2df060d0d2617483488bf3061c0d140eb81d63ad20adc2e9013235d2075c0f701d60b2c0ad89390bf21a5c31e88f1030e0254428c9af08a315f412c41cf85ce34ec38480ef039e114475f463d908e18f22fcc15b127217bc165800110a230f40c3865d01621aa4423808f061a08344da88f11996263c48484c900f61ba436c870d017607240b4816518f2321460a85f88283083448440eb81ee05040ad88f11272214407589b2988f089c59840eb8b9a03ac1138b31188d03ae2e680ea8d7b1af4030485190a223c2623c2c9135e3acc2a486e51a82199a075c18705ce257c16480eb135e1e3c2a48666828308340a0415b800224820a0c0f702820b2c722815a987b0b9c17489f682b702c4055815a985f311c61e81711895056e0a08ccb1272257c484815b02b2138c1888ca482b704ec0ad8c2e9867162c3444c318b0e3a6a0adc13b193205bc648414181ee0504262800102660024186824102b638320a0c0b1000213140998039001600240528b1d0162055c10b859f186216dc49c8ccb12be32bc64d81410276328463c8b5d193d30c649c8ccb186631e405c8c309937242409d8c9b02ea30ba619c157070e332c657890902d204ec6128c3306f22ada657cc77017230ba61ac46b1ab102be26e80ae985b13b432b4c0f8c120efc35dc45d0d752dde2cc84f096a7124c24c859490a326d41738d29135d1e1e271852880330a9c1244001800225c41868eb503da006233dc2e91a89056e0ad84ed04d117e63c380a483ff372c29480af89be1a3a029cb77189d00660ff8eb5040e32bc0888c0f044e17e4768831104d213b40ad801900a602ba095cc2d186205c461a40af844e0b3c057867b0a5204ac25b82468cf702bc11382cf0cf6191c56e8247036606b65a98b68815f089c16780af15ba19ec4288ca50576396469781ad09fa31b467f816f19a919ee113867a815f02bc0d98ca516a72ce40598b5290a32f546038175167517e61138139040e0b3c4ff8a371ca217e44e282e71dae28f432f83111b722144374870d03a207242bb81851d5236aa728c1390622394451e809108f20e02728c2e91d99303e0ff8caf1d6a081c0ac8c0f1ca2387c2718ed11db63b7c771cccb19493b6e76a83110d11329661b8ca502ea328a657ce0d195d354e09d8ce0995f3b6c6578ed11dbe257c6a989389dc314a46e584df0d11354e09d80b119c209ec6978d529dbf0c4475a4ed99db229a276ec3cd086d32be7688eb5040e0c4476d8caf19db0eac5444caf816233b465789d9012a354a676c13b07562aea657ccaf19c2095c6768c4f02ea19346724b5996b62d6415d4edb83fe2422760c45d05d6074c0698ec09db32aec4ec8ac11daf0b9c6944ed593fe28dc50689c5147a0b846944ed385d21bca768c0f71d693b3e6708c4f02de32fa6a2c58508be2b946a286809d9b2b946a283489d9309ec2808ce10b76337233dc67b0c313afe2bb868c83ff07fc75ac00112e12c0604a84c90af63ad437440f1812a0b8c0788b0716023aee374870d0afa0742580c0950d0a03bc58084511d75193e0558c9881e30b8c13d80f11602119c345868d0c0215dc32786d49d5310ac15d4e0d844e09926abcc0f1ca21a226a9c0ab1939000617f80009a5315ec2648d371c21340630b84b2849b087c1264cb785f2354a572c58515c92dde622816718d92b9604c81d082bf11ac17e815e8e0311e4133432f9d922afa068c2c30cd100ce312868e80371c1c374400181a2000400d812315c9006e068801b000200cc197863d873e263a197c12305a20b7c42386a1060e1cac3cd8e0d0c7900ce000803301a1048e160892080670cbc49c4001824607ac091801b00662e842f382d10cba034438082271aae091c2118d0100011c0616f895f121226bc309872b0f361c02091c01b0066179c5bb812304952dde00d803316ee2e862b086a1095518f64d88ecd12bd00ce00d865d006632dc00d82d10066089c1228123049217bc2f0865d01622e82019cd2903d634a400d865d01a219e4058844f1d520a2439786c503e21acc08282f91aa600cc12585cd135e257c4d8863d121100ce1688129006609043384d2981a23afc101895f00e20b7c144872b0f3624e44d889af0c0e34a275fc0d1089e0a24395879b05be3afc144872b0f360b7c7678ecd1515)))) (q (q (ReplayFast.packedGroup 6 0x74437a8699127202440c382db03cb15dc741875483a324840e7c9b5165a07360fb89388397088455641b185b61d52036c0f7045e24844b889af0a9201b44d8827f0ba60a246a78dc480db242407b806d045e25c44af827114a901b64b889af124208bc16381b10d62185c1c08e6f04d6024c49c813900d906c64b88d01035f34d44da40b585b21d52037c1e500dd020630b860e801b03dc006406b807212ec09a400d862226cc0d8806b001a0bb400081ed016a020411789af03961e544d8408194b629140e581af010229720e5c6171bd6077c13540b591e208bc4d78921136a15243ca81191362072c0d380b51d5a1c4c37241cb8e0e1e5c0e541b99a763ab20d8c1fb00d506be522828114b9062e22d868080d701ac0c7415f83a20a4c0e640818ba613f46848cff096e3b82035c9b3040e0c4400682ed01ee19640068001129624e440288011242332c47882c70232061c07082e7010226d46dc81cf1b9e1c0c37286e904b2068c0d286b70e1a15fc2c1807900ee1534112822300d60722040c2e701c2061c08c82c70cb2132437286e90e0a1adc38681a3034a0894111836b039201e403b854d0a8a1604035c13d19cd00be0b78c94802b252c14089b0801b24244d9895f0cb20034000801505aa0664078815f03820a9415182bd053a0a7c0f881af037206c4117822112e226bc16c83050e561cb46a08a9b1736266c3278bd11916340c664871f005e01ac04085350dae062a0afc00d057a00040588015020a03c40af8aa9151a2afc1978ad105c20884180872b0e121c5436a860101322b940e88bdb1615057e0068001002a0b5407880b1020a0a9415182bd053a0a7c4a5893912be25c4170813b04420c04395872d0e2a350436a821b035e18040af85b31536096a0afc15f1915105e2d8809082bf14ec20b4015861e003648489b312be000400a80f10162057c0068a81043a252c4b88921058e088433381190e5a1c446a0823f1536174c4cd89b10d3212c2540c00101e207c435a894b12e2295616386670e5a1c4e6a081cb9536072a327c4050d6912c620286ae85630b8c5cf415f936600540588105001a257c058821b0b660004078815f058e088449c82e112e20c14395872d0e2a350436a8a9b0c02096e5e986af039710144cd415f8162086c0008a9714c6358c09d81cb0cf21a640af8a55154e3b2454e41cb9d9a2aaa00ac311001b2424000800d01e202c408281cb160225c44af82f905b2184c395879b136a074c4d28dbd19660774670825b0cf900364d981cb05de07ec006801501ee257c1178d451a1223c42e989b11cf226940698cb28397257c49c813b039600040788ce101e205640ab84e3090a002409a8cc918b205cc67f403d807a39720e5c9b312be072c006801501ee02c410b822f1a12174c158813b082e1c4c67042b18ba6175c54041cb92be12c407b81cb0562175c2e9830d040e02c45518d57150204ec665864e95032a042028a8a84bf034c22e825f182603b2551caa3027633840ac8e1f1dc52a8e6488a8e8e2734bc61681588563081c18680f70002298c09d80b113ae02541588d570c9d12c60068d0903970004139827b01ee298c4eb8aa705c204ec04a8207061a2a941588e7915463aec342400d9212257c000800d0242072c389800101e212c41174713845e09cc389839714bd1c4e2e681fb045e09cc11082c71d7e2c0449088f102320b8c5fe823f0e261b9a258c921072f046466441cb92120054000895f0396354c49c422f8002252a00ac00116b2257a006c0b1002a041425889091366000407882f9031a038c0f88b0112962f5416382bb0b8a08bc0068cb31cc633241cb8ce117462b0455d8d3515590e5e6b481dd03be33e465183971a092e8e12d81671a1633fc32384b70bed2c0617c8d7093eb078407944b19212000400a81cb0961276603a83868963000407889391aa6257a0e5c159092212144fa40f181e22a5413e8aac81e309cc13b8a96802b07b407b830d002a24240c282070962355c0e580f11519072e0c282071272072c4ec80951829072e0c282071c5204ec170865916020b1c1398ba31932072c04a8ec6960304ec00089d7012a3272258cb011db224e461e813b11e219640708095056207241638221096100561868207002927d62fb84050bf90ac60008aab1dae2a9200ac9090562005467640f180022aa455f832f13ea2c1411080f0802b00546ab895f02763b3a00aced51db224e400a813b1c3e3b3a00ac0011db224e409d801502ae3bb404a8c9916b309cc4a540159db2000400a822f16b20564771c4e31dc50ac600080b10366398c005800d0012029411782b096b304ec776809516b13bb64eb827319c10ac60ab8eed0cbe0ac415d4eed9dda3b52580ca8d16160ba45804eed9db224e409d8ccb16b12c06546832f161627d45808b0481170074007808a9dd7109c1c24ee98bce3b42773c6931ce93b9616081a4979316445e44edf89d2165276dc2d90c0e117c72a82889da30b441244aef87560e7c5774ebf81ee351275ac01f00220222694c0f71a5223c2759c2d10be2112c33b4ead85d63ab2754c449071610b41eb4c4f82d6313a752c54f15dd199e16c8300833b06743334e9b9dc2374e25d8dd280033ad400081fb031d35166a288f0836f0b7c22f8305061206da24bc497091e) (q (ReplayFast.packedGroup 6 0xbe40a5421785a6085a5d8c1951761351621f8e0a96270b1458943e38c120f8a697c2e514c92c3e58787428f13115c3c484709a53259474489c09a0b0b243344d01887e206267bc227049233c614e826899db102c1fc834a99cf115c22c845313dd33761ea82488f0b02543c2488f88ae11644474ccb812a36ea661c0130012022265dc4ef0941314e01d833898a331441a98c52997333c41aa8cf68cef0b4433b4ca388ae1c7416f87898f121d5a650c45719ad3266153829d048d32166d7828892f710fc44348d1887e261a466c3b5077625ea465c43d10f50f2646588d1190a0f22465c8cb119a3a2445b4a7b887a10ec53d4c95858618f21e4c8d3075a2332064c3c9019132466c483350986092a642c3ad1d1222e2620c4b70976091a468c8d1119530f625c833a985f34f464f4c2d8582249260ac43d0876262a4aec60712b92f461688e8b0ced135622b84d48b872f442e14c13889a0e0a5e8c22917a12f6e2448e9c97a30acc1158edc91a30eb44684ba5824a00fa042c08500412e8e11382f704c927f617389fc80bb121402e4995887e10f44ca49a1887e10ec4d04b9f897e0cd25acc2c10586249a582c0d3035711640d580ec960301ec4754ae585ba378a0b3c45308e101b60368aef15ca059c0b98c2e95df01b40ba816b185d2b9661f816d197101b6572806d02c605bc6174ae5998632ec0b48c40819308a40644aa38982092a550cd5f1bb60aea54acd4f0511283624884850be9270e1618ba501a1228e23e82c31ab51e161738e968dab0b8436a46e388b20b743714735849217046258e9e8e270b0416188a287bf114c1ef4681893a124c31645c585be1cd4379436b88960daa2c1c2df05ba27da2b3cb1d1b1a05064e183868087108c0a08042896b059462c4267896a12f432b425f84fe08be14487850e5d073e1618d3e82fb05f42c18aa882fb174c550401f8e26007c250412b8942004409b40f181e2283450282711429002e00581ce814b09f41408ace80db33740b28c54803f05f400f80a4805f04ac0ba802e802b324c65081730255003634080b100da0584006821b16020412006c00d00da058400a8aa2842f159c2f18670802b10d4577400d952a248434080b100da058410b82f1001a0b3432f80150d121a2c0ec841b085638ac3398d5f0b8a0aea00ac06d01ee005434080b102c2085c1178119000200341668aa505e2180412f868d03c223c44af82731609097e3408467002a01b407b88f1134a257c17182730442097a00ac681016201b40b08217001a0b34178865f002a366c3458ded03be10ac715867304ce357c2e2c4bd0b8a201c5e4401592421a04058806d02c2085c00082f115ca1a340f0894b0d02185c000800d059a01b40b08aa501ee04644788015160b025c6494ae58d02185c000800d059a01b40b08aa505e2106c7158673097a3b844d7894b1362005408c8e4e801b003454ac0b1152a0872560c2e304bd0036036816100192afe07088f0957b353c3c84abb8bd60922340c9b50002252c4d78d290d0225c2264c2e909912a862e88aa0954b04846c6867095470034036417f859a05fa54ac16100d92a062a48b2894b70afc1608a4494ab298c1388a6890af0afc1834851858619aa3cac4eb1b991c860c382c50d6d08d638286b7046a0692119c1870592196438286b704663ae238bc6e50dd21adc386821f190a07222a5c71715e6297c2a58b048e2f1c5c2a38e228e2f3a9452d443585a610d212ec22105b2199c38b825c831f34f4333406d921201b4101818e8e2b13042b54713803a005c05247038c1218fa36bc6170d1d183e09c88568b07175457d427584ea2a5c3078a9484eb09d4307858284eb2b3c13a8aac81bb088411f40d985be3942002c0dd000a0362340c2bf1a69193e1f7899a82ff112c0bf40a9815203ca0dcc1b90e550cbe13f8304816b157c337406d924202c41978105065e01b4000894b016a2424162864f1dce063a327c971136a34d40fb89ae8c1f09c413c8aa68b0709fc55e458185b20b7c560453b9a761e6c7568e11012614ea0e8cd3b03a115fe6f9872085471134151453b8aee07a229ac5410b9a19da197c0b503e624220a0c5411c5502d649080b50162050408242a38aca07962f1866e80670bdc01941cd889a19d433985570aca39220a0c141016a07320adc4e1094102d649080f700da0004197894b127225c40c382db016a1a4c15181e5012102d60c38001129626d429a895f04e2056c05a453585b6061c000894b00da0bd429d827f13621a8404c845f073e351c29a898e8a770b6c0c3875502b7056c3954535908e1804258c29f04d10dae2f2866e865f03dc0588218854709fc13889b112be1a4468041cf801202a20a1c2f51b7901b64d9806d1212073c106814312e1074639587548287050c47841cf80da23c40e781d083b70ac44d241cf921201b40f981ce83a3050c4b841cf9242073647889391996061c428406d936603dc48480010cb201b44a5892112e20b1c0e789b104fe174c144872b0e5a1e6c3888d411b1e14c46e2841503a226d40e6895f04420b640ed823e839b25c4000894b136209fc144872b0e121cb41c08093039a061c16d81c90d6e04e410f84ae83a325c416f86f307de26920e7c971124200044a581d104e2257c0e7825b8d3234020e8c92112e2) (ReplayFast.packedGroup 6 0x18cc31b8c0107aa17d2002c181175e011c0b0865f040606cc0f58201168e009405e805b069e02cc5b18b77015601540748d8107b20012011c003009a0acc15682650c72008c0278137028e2e0c5d98257094a16840318ac3069e0d845d484050c5d051e02781370c72133c0268161008e019437d859b04da1d9c0e3871b0462051c0dd8bdc828f04dc0b08b1b03662d2c1b180bc809f18e402681610b3e080c02783630a15013e31c87670ed61db42cd8d9104da01945c1804504ae0a140dd823116362ea2011c003009a0acc156826502c2008c101804f02572ed42d98bba809f013c31c84cf008e01943b2859b069e0d841ad87670a0a128c09582310e3504ae3318661021e051c58d812b09ce2f7a011c04f026e070c2528b8f00462eca0e1c639099e14143b3859b00c6019411d8bb480c718e403180470eb9018e5c182571586102c558404f8c72133c2cf813700c62ecc5c18bb5094a08ec28487670e82013c0e1423b86b6070e0e28baa80c7167c09b8639099e011c031859b0ece008c5c88b8f1bfe0d6c0e28b88826f198c32e81c28047011c031859b0ece1bec1368639099e1c6c118823b0eba018405e8dff0946008c09b81b503662d2a11dc6390e3608c402380630df609b40dd834f06b6051c0e28bdf0c5e0f545bd8df118310716331865f0679051e3008429085e0f9c5eb862f079e0f5411d404d83022cac58f8b1909a618e40a3804d050e2ccc2738b2707ba0712026c1611bf2166c3b3804d0c72134c3b28505069e12a42538b25166a0f5431742878cc619742cf85a1165e070e0da8d7e828f05846fc859b0ece134c33186610cbe043c6f98b250952376c2828b270b3e0c7425084c1165e16842ca8b328007060415982ad04ca0584330865f0006051c0138b36828f198432f81471772009e2758026828f011c0a384eb18062e5471b86fb04da06ec5f08287069e18bc1ea85ce83770d841944147808e0c7433186610cbe043c6f984a1094613140a381c3004e2e54610863b0375070e330865f0385051e330865f028e070e0138c02828f198432f836117c2009e1f286308007060415982ad04ca0584330865f004e37cc00187250dfa378c3188de707b20714028c35b06c22f5a001c0510cc2197c1a1800316562c7c59b8b2504a618a42548633028d000e1a1800303850d0e330865f17162e545c48b871bce18c431483d90c660d0c6fe8dda8007094c00187511c6e2f9a001c6610cbe1be437d86e104da000c03083d9005618c45f041c38cc2197c5d78bab17722ea431484a9005618cc367402780a2060415982ad04ca058432f84cb03862ebc58f8bab17720d6c01386cb04da1d043b683431c620f645db86490c55009e1ad8061004e2dba0e1c051030205840e184e518062cdc5ca8bf106b638dc37d826d050f01840138b7e838701440c082b3055a099427881c304a62e241c78b908387132c0c081611c5a1bec39381c307b20a1c5c4877d16e50a1e0b08343038a0d6c5c5877d16e907160b08b190efa2c5a0e1c161099638b42cd87670df2364424281810cc6197432f862b0c66382c0e181c103d607dc2b681c5050e2cac5998b2f038f12942d08504838b132c0b081c5165637fc59741c5890a132c3af81c70509070e32f862b02c2132c716859b0ece1bec13686f91b221b840c081c303890a1e0b0835b050a378c1188b1a838f08c40118136838b2c645c5835b1c622e5c3228b928387197c315840b0cbe18ac319865d14ce070c5998bff06b6000c1438ab31b9e2ad20e1c65f0c56071c0e181c501d61d4c55a4a678cbe18ac53387538c96301c1ad8b3a8e4b2cdc5f8835517c11bf658f8bab06aa2ea2306cba7170a2efc3a98bce8b9f2dfc6f88c208477379c2e78b8317562dbc5db825707ba08ec54945cf8c7209542e78b9316da2e24253823b0b7e1bf470345cf8c7238dc37c87250b9e0f745f78df116e5173e12a865d0efa2ae4549860d0b9e2df25eacbd50c72308a705c64b17ed37ce3318661021e0c6c26384a09bcf13442698baa9bc72f9c5ec83551655376e25483531bcd1436224850d07ad051626981449b5b0b7c21f8dac8d3f027434f4d1985a2111c68c466784f2199a0b1cecf02d2058c6224dd98366367a26dc4db1bb1373e16f845b1caa325266fc29d053e1e0c1324cbd997a23241d688ce997b0eec1da8ada989b32f46218c5702c6313265eccdf02de05a465e4cdf998a059466f48c787720ef44634ce99a0633640b18ce89b9b030c1c34dc5859a19c2590c2bf0a922c820dcc1b9051136b6161871d09aa1d643b08d410d92034431b830498730b0c2a48c39193d34c62f386769987157c6614c138abe1a4c337497b859a1aa4423417f8d4a05fa465c2fb0d11138627083448cdb0b7c72b442d887621f43d387ab12f6232c21c866d074e0e8444188790abe0cac6098d31085a36d41eb4cc38d420daa336c66d087621f446583a70742220c43c832b0a220db2336c43b10fa1e9c3d5897b119610e41d383a1110621e42af83eb06560e1c698866d09ce36d41a68d5d198519b62af8c13085a0e1c43f8dad05a6330c1a684e107ae19b42de4dad8abe3acc43988471b5a1a4c3548885111221dc6ddc2bf04fe17126c7c5570db935c617586f29aa70afc197402f813a114200ac02f0029351e17484d48297))) (q (ReplayFast.packedGroup 6 0x161c7803500b604245ff84bb00ce302c256804f00062eb45a68031000a1cfc36880491665042601a838f00b6019c6058377067e013c27985a7019f0db456d40678cc6197438a406180b6014201ac05b0cc6197401a8bd9097601845ee856b0b6a2f92030c03517b2198c32f80610b3e168c7508bde80c3019c01a8bd90976016c3318661021e13742508061168a0dec2d8886880c3000c01a8dd917b10146331865d00a100d60118bbd02ea2c92011c03500b6198c32e802317ba0146260817a804700d402d804f000619740118a21142e153c1bd89f903662d12011c023067e0db2011c03500b6013c00186630cc2197408784bb00a2033c0118be109be128442788410a8e212a028c6630cc220f425084dd00cd008e25d80350006198c330810f019e018402885a317be137401184a080c3043c00180350976016c030837b175a2d12067cbe50b5e019e1c78bde80a3019c4258051147d019e28f8511109a1282030c6330cc6198432e865f1082060425083f1026a2f9201ac05b062a013c00186630cc2197432f810f019e00d403084ad00ce12ec1bb8a17145e210441f8a31064e128439c84cb0a2a137426f8511145a28ac2d185431836180c3b1406780c2016c19f804f00060ddc1b68a1680c3033c02d804f000605840b58061036a051c1e88a191086019c0848bfa80cf000c33186610cba043c03384c1168e1284288856a836b000c1bc890480c3016c0b0816b019e000c26881b506f22d7451285a507a230640308c0c836b033c0b0816b09e60cfc0278003028e0f441b68a1882d7198432e84c50bea18cc3288653180e2d8460b800300ce2d5a0b0c0cf00b6013c0018421085e0f5c2628161036a05ac0dd8a17080228b20ddc003009e06d40b5839b0376287c1fe8a1c837710041fd8a38836b0fac1f48a17073628720b5c04f0006197c0b58181036a286c1fd839b146906d632f860514460fec1cd8a3c830328c43028a2682d71314331865d02d605ee0da857282d7197c5fd88d9008105861e786630cba197c2688dbf0b3e15ac60b865106221ab20a3c003181a019c5a741358a221aaa002c0310009042625d8003175a2d2a067c0cf028e016c0278003084210bc1eb84c5026a04245ba414780060ddc1bc8b7900ce2cfa09ac6530cbe285c5168a3107d6289c46c860516fd0426331865d09a2042459f8b5d0b3e169c2b58b788213000c5d640cf80b60424330865d019e17d43288b80819f0cfc02780030cc61984152865d0566043c5be8249019e04d400884a106da0e3c26e8b7a8213000c15284210cba0acc21784c1098a312c5bc8b7d07ae0ddc5128a2f0bae280a067ca211432175c50040b38cc6197c76f406b85660922032c16900c9014628a84a0809f0d3c0288d89009e0d641a88b24809f0d3c0288d89009e2c9c1af8bd680a30d3c028862f00b7000c2198421070a019c1c1405180a20d3c00182a5056602cc297805b00d633740288003069e02cc297805b00ce10cc210838280b7000c219842100b62c741c240b380a2000c210842f016600f466740b3854a0acc55d405b886610842b1838880a30144027834f00060a941598de300b600f2028c04f069e000c028803d0c5e033c028c051164e0d4c592404f81660d8c02740cf854a0acc66e40638c66198432f80cf00c62f82067c639177902ce0a3804d069e000c5958b25163a00f46c4862f016613e425284a709ea13dc5978b350ac617ac51f40b3828e2c946f984e7166610a418e810f0842198c21982b9098e1e5459b834f0c5e0f3c6c48375000600f41188b1d0332013459580b308fe12042d283d5166a18d42ec877b0ee2154406740b3821e051c59284c701662c7c6f984e7166610a418e84210cc610cc15c8795166e01345958109069e18bc1e78df30996000c01e823107aa2cd431a85bf0bb21de43b18533019f033c597415b82d62c8a0a3c35d009f01340278b2a809b043c25d804c809f0d3c5e180030cc20ab432e865f05662e2c0a38baf04ca05a41298a13004e300c26c804f02b618cc31b86051802282c26283ef0be9056e0b4865d00062844507871b080a08c45048e630bae3002013c6610cbe009a0a3cd691d2a1e0a09bc045037502f60158e3e8167198c330831d1975000e0bd8002811b198432f84ed0c4d018e27583e50c4d01862d68136809b198c330831d02b5009601c81b3017e0232011c65f16a5000e0b082ad056609940c0800316462e9c5e1804709a6008c5e7804d00c22ef403184a90cc2197c6ce85090b3e18cc09b8775004a2f1a031c76d04da06ea030cdf309ca2f2c214810f0636108433184330572131c3ca838f177d01361b0835b177a2efc2758df28047000c5918ba7008e2e140c08bc302c20a941598df90df609b4011804d069e0d845de8b1b00b73374317404d9c4e2dc2011c18100062f0c5d38161170a37e42cd87670dee1cec2698b23040606d40d98bc71686008c5de804d069e0d6c3178bbf07aa07145e68bcb0c6a071a026c4a5174e2e146fc859b0ece1804269860d0a0e0714012c5a11795008e01284a51d3100161be8326800706040b08003009a008c5d78b8b008e019437d826d000a2f64015835f00c1013e0048b75068e1df2002c16103022ebc03286fb04da1be437082550c02198432e84c71be6001458d82310e36) (q (ReplayFast.packedGroup 6 0x194c6e240318206201c08f8103100e0844018404786ae0d8c62d402b80561ecc04b88248057027404c87ae80230044034802b100e16b4023406980d200ac080880680d300ac4038069007a101c3db4069873e1fca015c02b026a05ac034857701f605840ad8ca282d701a4015857702d60bac0ad878882d70e6c41641358056047e1d4839b0f7101a6008804f103d0136630825518c900ae008831f063604d4015838302d610e4008804f103e115c40c8577009a1fa43c482eb01f61f1a026c2df0cfe0c2464a402b8022158c2a08135009e207c40c87d108ae10fc16486c30cd500460088061100d00465a9804d00220c7c18d8445008e00ac1c2811f00d10136080804d10d20e7c3de426d85ba327a12cc25904da349431b8cfe84db18d431d8d0a84b3342469686391a4509561a98c6c823f0c7c18d811e84a70b4468a41c788ae116441a41c58932122c18f831b1d6a0e141c3844d0ad9019e03387bd076a21a2033c3b300cd070e1618b9a83770b0c6d8418f84e20afc0c782b08303102c1d3804f0742218a0bdc43b0ff1041e6ef809081a332f41d988c6809f013c20583a10fd901466d78304809f204c0bd80510ffe07143ac87611a821b240e1810710320b0c23e853101a2199c3fc87dd0b9a1f8c6478181059e013c3f94107826a0e6c3f94051902605ec08387e3038e206434981bb0e661ca411d843900a2056a11dc45508e1071e16186670e5a35040e3410788ce0c741908106838f11f41f787f8838b059c0e1c43902b6014468041bb9b721f8c0dac2790511051e071814683670bf473c41999a760ac20bdc17b02d5060618d832108920f5a0bdc0ff0fd105ae1d487aa82c30e6c42d415b887a1fca0a3c65f1869051616985610ce104de169852a826b113402840c5818a32e462a412b830e027412c410d84fe0a22085c6a90e6d04266a78e9281b70b2c64740cf844e3b2a062cc5106b60d8467740bd86360c842f8844b07ad02de2e880b385863122035c2c71ab62a6a033c3bd0f710196174878880c70b7c26a4061874e203202fc7e3103e074c3ff405b8eb2350454d405784fa0a22028c31f063639c2027c7430fa101361d5839d0f710126433882b07220e3c1c64047888a3a3a01ec03d063a0c7c190847708e611d41a88bf317ee10da01ec31b08ee11cc23a8be517c6356201ac10b021a1ada018c39b074e21a2015c65f08ca3562013c485091e15ba012c5f1191d008e1648549087e19aa002c00514722c0c27f8ae0800b001451b84fb1439001627e850115bd000e012840b000a00940118003007a10cc15c82a50852108432e80270656170a013c005018a009615280050c5e0f54001806b0079008e00283f707de18ba002c0050046015c2778ca701b5008e0118005009a00d4027802717b22ebc01584ad06ee011c193873f0da2009402f816917850096002804d006a016c05b80b916c600945a34027804600d402d804f0006198c32f85a7094a01245d484d302da011c5b280310ece07042cd8e2d004e0dec5a28bad004a12145af88930b3a2f7a013c251000a016c02780030cbe285c518802700c62f84516860b07ea289a024c0230b4e00d402780bd0e761da45b2804902ea2e9a024c04f006a008c2d380bd0e761da45b2837700b6000c5158d9d099a04aa011c005009a0c7401a805b009e198c330810f004601845ee8bfb00560de45a580491816139c25084c5181a01445d9816d008e00945b380b700be1b3439d8a0716f1014603080050092302c00180ce809301845ee800500922ecc02b80031ad213bc739802306f22d2c01c81b3025e0d341f28e60809301840118bdd06f22d2c002804d17f600d4015805b009e05b473d802516cd008e02d8109000a013402d80b3006a00ac6e0873f0da2018402480230069012601a805b02ea01445e3400580b60014024805117d501260028bd700922f9c01a836d00b6013c0018377142e05d45df4049806a00145eb802b00b6013c001810f097601245f584ad06ee0c9c39e877100ca066409a8bed00ce167c6e5865517ed04d62d18e1480cb00145eb804917d60ddc01a802b009e12b419387390b3612ec00186630cc2043c72f80110942137c2718bf1175601945df40678cc6198426e84a110d216bc5fb4049800a013402d80670b6a2fda01ac049000a00d2024c005164e016c0248051165d04260288bdc816701445fd404980920c7402780030cc619840878b2b16662c9427384a1098a2cd405981091c761da439d8a07162d042659584d3163e033e02b878a816718ec59140498006168c5958b25099a01245888b5d07262c540ad8b1f03ba39ca024c05b004a0e4c58a4035809a2c9a018c16d008e0512011c137171d0016331865f000a008c26e85b10b29008e002803500620ddc011805b0cc6197c028810900922fea018c005006202cc32f80cf03c21662067c39116c502ce018805b067e013c0678005006202cc02d80670046169c024cbb302da2cba018c0050b6600c4002802300b6198c32f8109180e0e440248025168205b4588404996b605b458a40318b3e00142d98c070cbe198c0028109006a013c3ce80310e721d04024410983be13a42ce40498c66013c330865f1776136c1ec836917a900c626884a90a050016002838f004600c42dd8c1e80632ccc5ff81751795) (ReplayFast.packedGroup 6 0xfa613f847e872b1a4c42342d7887e243a028c05108e1099616e89fc814f1a541ca408b8226045432f82f1057500a616087cc803b026404b8822801f003c1d48802802f0c340218d5e801f126405884ad001e005c385801d1916022c42382d10812111c246849f0abe0e1c014866e803b102413280a7003909962568111022a0b5c14e826485af029c2048447091a127c33985fb07d21242053c2d109510076232885904e2215200bc0f905ae02c42568481002e0074053865d022604543e1809717fa2da469d872b060e0a3415e82bb10120bec22887d2895b1a9c34a80f90901129e27d84b689031f0c404881b090234e2251c09508fd12763f28809008215a41ce87ee892709dc18242d78222045416b8265098d119613f827910a5091e324824a80c31194736404180c20104326849280c30104202881500c2206c02084090376200a030c8150fea110402080610fbe0b6408a810f093a17342eb87d9048e326416787cd09461a6461c8808894712cc73c87c308121fec5828802893b20543fa844100c21f7c40a82c30cd21e643648e24808301843ef880f04f2205416c804111461fd2020c3ef00c21f7c4078279092a127c3fd862d0c12010425687c2808301843ef880f04f2125424f862d0ff6182468584a7021e045412282cf00820bfc0748bd3093a1aba020c4bb0082128c2d98808894f123424f85f70fb2129c6834061902a134440784db0f86134c3fd84f30fb2139c4018111022a2cc46a4881b0fa6018426544f3822204540878e0d053a0912273c43f02130b0c13f81090a61136e0888115095d13666b3816689a70f6424884d1902a044470e87fb02220454132826b05ee18046e7881a899f034c60744cd889a304a265c1010f4d131e16e82d91051131621f84708977126c24685aa896f0c143a28640895b034c65844a9822a043c12244a7902a174c40744a584e63322251c8150a921f32250c2710511127607c87c281171f3403d87ee801f003c00e8089086a022a24cc1030fc9124e088810f00da060c3e44491892a044424f811504ca09ac17b862689171cac2078db28903025c3e1447f95ca0a2223ec55308fa1a3420d84271ad60a8429f447d853a0aa46b5841f0a7d11d61a38d9a87b718841ed44738b1e1a3a222c3a1074e232221bc0d310e910ce16e8e5b199510c60ca8d8e885f34f46db4429896e35b2210c1810d150ff6229814687f7188430e817a87eb0b0c6fa43f188ae10ec3618a9a87b7119c34343d19a7636da1cac465088e1a2c0c0868c871b137c2e4817a870700343dd437d8ce6106c211868b1abe0d0a159c48f044e1244242833e830313946b5853703010a96159865d054a000c12285fc802300445e8437980222a820e6c01103990da60088bc886af00446c24353802236a215ac01105690d1e0088bc486870044218433f80222e6219ec0110b110cae0088618864f0044746432180223a4218ec0111d150ae60088772838f00446ea41a7802236d20c0c0111b4d05ee00884a080430044010415788ce185434340bd9c8609a40ab40859b920c0a041c7210e5901866ca8d3d0991017e15782a10489013e08c81a680570044041808480230044403802b009e0182024c3491a6e36da015c05f07de00ac0bd8327103e0b7c00888070092217c21d82b90f1100ae0bd8011100e00ac1d0882a80bf05ec02f881f0022201c0158327030220c44178dbb1b5a209c41980bd08190606193881f05be0044403802b038e060466b85250f3e1d2c3ff84d508220e441ef41818ffe017c40f8605102505ee193881f05be004440383f7080605ec26a878903020ae61c986e2850f0a0c144418180be207c01588310c0a20ba02fc40b00be1d5c0248011100e00ac0e3840510be051e21d847080bf102c1938011100e207c3cd8ca11a76017c69983f905be00ac0e380ef01c219fc024865b10c20f6c202885f0876047e1ca8e4680bf0124015840b10550126008811e807b10d43288d5c80230124008803c8093102423b8286807b101c01e886680231024249849d07e6189c02f84070056004418e803d10562184302852500920e4c68e405f8812101c01e8864805700ac02f83ff100d019e16f8db080bf00ac23782b901c60c9c40f805f102636b440c865d0896356423487ff1b7602f43ee405f880a00ae19380f90056019c40f82df100e05ec38e84d50eae1d84300879b0d92017c17a8e7710ae1f72033c02b01f2201c0bd8327063a0c8423483e70c0208ec3ab879b1942207a015c0f9100e03d40158011009e02440a381810d6a113403343298c0a335a143c3f300221194143432780561fa218fc6a1108d06ee16f8457087e06ea18dc6b308690ae6403802b0022013c04881470302112c35a42ad858617fa14dc4650d0d0a1e346868705ee1a02142c2f70d1900ae07f802a84ab0bb473b403188ae2d22015c03103da1264249848b093a03dc00f87d70622095401580110afa32a212ac80d04aa03fc0818807009e03dc3e387ab103e1f5c26486eb0f460d2212ac1ed0061071634b8daa82d710fc682416180a605940b98ce482b705d40b88c44826b038432d82eb053503ee1788688806303fc01881c50206201c18d80311d6a11541c38541063e0e1421c897b08e21d6440c8d4101f5047e1d0880681f719ac16487d080d3))))) (q (q (q (ReplayFast.packedGroup 6 0xbc414a8297102e1a5c3458e4707ca2fd214bc81d021a1ff423382910fce0a54246880504ae1f1422c84f2852b12344028439087e003c40b4291891a201440e82570f8a04343fe84670522202c14a88170d2639ac3ea848d100a04343fe809d0dc60e8421d87eb07d61fda14ac45909b50a4624683a71009095e246880507520a520cdc2fd1b79053e07b87c4821b04343f3848d100a0ea4197410d891a2014229819b08ea1f840868257103a0bdc279881706320c5420c847105221d5c3a383df0c0239dc13587db04fe09f440887cb0d22053c0a88ced17e9095e32d84188337043424688050f8a095c40e819b0e661ca438e429581ea1ea212bc10d091a201414a881705fa114c18c8315052211c43ab874707be0f84300825709661f843488e77102209fc3ed419b8f8a04342468805103a196c16f8357033618043f082f51cee215c3ed410d821a1ea4246880506320c5415083df0e9e1b2424d845b052e1f9a150c45b0fce0a8424c449b81ea1f1224cc48d100a0e9c405445b821a0cbe07f87a8821b1234402843f102e04343f3843d0fe225ec197410d891a201418a8319021a1d1c1ef82a1065f0ef440542a18c021234402843f102e10ec3fb843d0fe20f646618811093618241ca84cd0d261f8414f829d054217b42ef868904de30c40e3410d891a201421f881708761fdc21e87f10e560ef4405855f19863acc408810d0fb50a5e246880508761fdc21e87f1087e205c14b845308ea0b743f080250fb60cbc40885e51aba126214ac4530cb20c6418b82948337116c18c83150c16066c0e944f38cb2106214ac2c31c8e0a546d844db81c20c5c18c8659087e1c8c3ac84c488330c6418b80e11c8d0d5e2298319062a0f7c1ab874b052a399214bc2bf05821f6c25a87ce85230c6418b8471052e1d5c148828f0831136621f84d90a610a5e18c831700a20a5414b8e4689a71ac400644d18cb60c6418b8e4686af0c6418a8356899f0dc4089449b903a126c3fe448d880e1fac1d2848c896b17c46ae44a98bb60ae219cc0090671127e34e834506ce127a1abc3570e91127e2c5829a893b174c13f84430165126e16f8319062a116c302819b0de5126664f87ce892b30bc5fe448d82021ea223ac319062a034c1f0874f0dda0ac2223c60905c6034c35d442185ee029a20bc2cb1bad07a617d829f054209bc34181e88287050c6fd4361864203ca042c2df0cb6061c160808486b733fc636816919c90d561ad8d1306aa345a1adc36106b6343a1fdc66b0886110457443838952238a1bdc2271da10da61708d7686af0c5c18c872282fb05f45538af90bae2c1a1a3c2a71ac1071634d80fa80a7151c029400f801e07121a1c00f08410cfe0078446867b003c23a432b801e0fea0c0c00f0301029e00780a68567003c159402b801e00aa008c00f0021073600781cc864f003c1b44321801e0d5a18ec00f068d0c3e0078342861b003c19f42b9801e0cf2146c00f065508de0078326837f003c19041bd801e0c720d3c00f057105ee00781a68227003c0bd4021801e0082088c2fb05ee0562087c119162503f62c2812a816b113405a40298c2a2f4a00bc2e90edd003e007830d01ea003c00b820f0052211422a8211107607f441c82db041220dc1608821013a39a2020c5bb082d00a6089800f0182005c088810f003a16c402080fd072600a2089c0170222043c2dd806c81fb043c1c98c96805330dc0b28c9c802f003c24d8495091a00a40fc82050b2e202408981bd002e01042b685a301f906f6089880909361254007802903f2165c10588390afa307460f81bc82270c44014401780520b3400b402980522022045c42f1b2900a63f284d10226044408780290f92022c3488160811712542468111021e1f24294806c8053003c07a820103ea00a43e9808b060e1cac69d8db70f85044e3f2881b001e030c69a8113021e0af4014849d037d00be6db802f1a760a3411b430d8202003a155c2ab08561a320dec30d061e357a0b1cc8b06f6340a0b0c16319c212d466440fd8222043c674408b85b60b74411405388860fd2020c111021e33ac66d816518e1007e16487430a9e149a00ec16100a632fc0b68cd4801f003c020801d003e07ec3f2401f89b6007c00e81110226133c04580fd101206f43da87bf0f5a0c340f6853b0f621e3c01141bd803e0ef4404408b8f4e133c04583bd003d022e00e8111021e217418781f3011606f4424401f89a60e0c0078041093100763d380fd093e123424d8495003e13cc188830d061e00745b48b6b1abd13ce00784d180821f9207ec4cf09a21f9407e880289b7003c40a44d1899e0ea426844d3899e0c443f244d181ee1ed2267c00f0081132e2e989c2898f33cc1ae8cfc802f19741888016801f003c3d3404b8d4638f2003c0c70096001a25dc611045a09a2256c2c9152a19aa245c2dd193e122c61c44a991ee2a6c476449188ce185434882fb0d15097615f825c83530b840d442a58cc20a92240c2e3099d0ca622b832888fb038c65b438d8d2611f208ac115071911ce17d8472856b0bb46cb402585a20092154c2a9056908d61628234867f0bcc19f425d84e2097223fc2fb1ccd119632f8c0888a309e476d42b785923ae2075c2e901d50ad615b82b4888f119c6d0843107f5108623381c5859a0bc434b84210389) (q (ReplayFast.packedGroup 6 0x15940084661830e16ac59e8ee48cab060434546338412120a217c42f0c65190624182090b2f120c0fe85968613089c730878d0c0224241848b0c8b2f165c49c43098612187a038c9b100e2181c0d8872b0f362c342df46378232083c484408581c202144af45c381ea275a2cbc5970b7f03d447845978906165c49080fd1369165e49c89210b7e1a4c07a859712960a9c39b829111e2257c4d8899b090226922cbc0f511e2257c13885968b7f248449c85a703ca03d4478894b0b5326c413f85978b2e36da148c6930522170a2d3c2a10d2616fc6f686230b4d120e31b898e827f13f41c985a8827b04f409f848284cf1a44133463b85ee1b5a31cc0a504fe28e230cc1870c3116461fb8d510c850df617b8e7680330b4c1be85e70031099e64486171bd6109420d85930b2208b408985e304ce19ba31bc39d135d18d60fa8908851723c44d289b112be117413c80d30c122b0414585ce8c673a4c18282db13a518a61418a048c4b31740b78ccc825304a401045c58506171230fc2830605005e23180168c33007c702878e802f161404e80168c232cf40d840a785a2029a0d4c1a90e56124e16d84928bef0a0c451408385b609c41108083036102161388221010916fe34982a10b7e12142fb45a78c3e0c7411b85a68bef162c19e45979a7a06c22acc1191d6d13a6169822715ba17da01bc0370b2e13a415a437d859e197c34885e70956085c2ac837c8c1b03041c045f7844e0bdc37881bd0c4605446cb4299832617da11ec2bf02323b9414c823c8c07074c4e68ed313b5067e0cf86668bfb0b0448d45fb8d4a094a25fc4bf098637122fbc2f31bad166e349859a8beb0b0446f45df8bbe26522f6c4550bcb0b2420c45df82fe30522ecc87100f6244a2d2c3a90b4911161d484448ba30ea426d441785da105a0e8c53b03a10a9e34882a6845b184411641e58d260792214c64708510ace17982b286fb1a441be45cf85ba394a2e5c2db05ba273a0cfc309033d172604e8e968b871a4c15082d10b7e06f420e86710ab608dc1958e4080e701cc010457d875215f22dfc2d1037a19ca2dac3a712e516be21e89328b570b6c64f45a785a217bc338414f8586053a2d2c39b1185168e5ac85a314850a3e312828e8af715ec03244ad874e22aa1adc41b1c0100ce233803282db0d6c2568c5902da3382196c32d06d90e2e20d84270715168e16389768b430ea443b446988d20d522cecafd06a9166e2338e6a810f0b3c043459985b20b6c4534191832230c22cac3a907ee11122c4c8b7075a22e22bec39b11a515e6761815e8adb0e9c4dc4011889a00422b5c5d11385158e1848d948aa30e6c43d4547874e22c22a1c327067d14ee1fb8537875214161d0887889ff34f46a944f9887e25da27bc43b12d913d6350843483671a640d9425d82760972275c8730baa221226dc3a70736233a264c2dd1aa513161de83b5159512b627c835a893f179c6ae436185be0ba4697435585f20d82026c35500991256300806288e7163c6f041d183a2081c08641d188de11cc43f8507086a0742239c507021a21fc3548697134e26b407b80ad11dd074627a847315fd0436262850709d6125426484090e161a9c42382d110fe25bc24f810d03a1127e168870b00c212b40e8c91f0a0a074426d44958992127c43f8507098a13ac38584f7021a14dc1cf849513cd13de1cf8ac6893f21fc28384c509d61c2c27b808f00c2132427f80ab080e127c6128c7b06b20e7c56b4537873e2942275c4eb134d14c62ab828c89d725bc43f84c90a6204342758579135914c6264896f10fe14c426285070d2a10d448f850b11dd14ce2ea86428a6321fc1cf898c899303e4262401b80361322295c3b51319149e18788ca8a2b025c69f450b85823552284c0990afa3792131c2630b923962283c9ab098a040c262887f01f225bc1618d5511dd043e140810e8a0b252413f89a88103020430b8e6e898b26941d4887e890713142414503935225744d6450188b223ba27fc0971d4d13e60ba8c4e89ef263403d891e89eb0ef476244f388822142275c4db1a6e352c4d644db97fa23ba086c2df05ba27ba003c10d000d134608686bc8907043424144c5821a1b02256c2dd05b6274211acd410cb2214411a8dc689370b0c16d83010e5a196461c8549030e2c8411ac4150469126616d8187171a1d52246c31d17a511d611086d488e70ef41da8aec86170b7c1858b4888b710d47178d5c88970b7c160830b069110661898d67028d0f9e21f85fe87bf1d5c26243db84f201421e3c2dd185e36da1e0c1fb02090e363498136863313ac18c43578bce0dea197c50f046d05ee225817b0cdd0c661a6805580aa0e020f2c617191210941168ded1bd6162c2c3823703ca044a116c22d1d450a9e32e8c1109560b442f3841d0836156c2a9837d061e0a9c2e586870b1608da18bc2f70c3e1a3a18ac3c71c810a862c3838c852f15f41738e1a83031a0c0c042958a9212b2148c58b07b50a3e23383c105fa2f4c07983e707d61dda12bc4730d69053e55e8742821b1234402814f08761fdc08687fd07d60e843f5414f84ae053c3f34257891a201412b84570cb60c6418b82df1c8e0a3c6d8414f852203840a74291891a201412b845709a1095e08687fd091a201418c8315062e207423382570f8a038422c82910fce) (ReplayFast.packedGroup 6 0xb1c08c81870c22069200fc1fd0b5a3ac453481fd0b5a055c0c78a848027120c07a81fd041e0844104802f010616ec2db80d5002628ec4fd8a05145227144ff82650186196416387430a9e03840c3878f1c0a3362009c209041e020c06a85b10b6e16ec0fe8211002600bc042801f02de058463886b9072630da042c1af1a06332408881190b06294c090816306ee147c28c8c5319e9020e0fe820f04220824009802f01d6020c51d89fb140a28a44e289ff04ca1964163874301c21862041c01f022e05c40b78aef18da39cc35785b9010a05bc0b88c6318da045c205808306a21894328840518d20cdc11c8c290342291200fc10904fa2aa45228a9f003e298a075c0130412083c0fe802f042206bc06181110b06291c181872b0f3603ac0958b1b026204bc03e848502da1abc017800907f2102c1a580c5010503ae08c80ea8257083c0fe806d1ce6332466085b3071e331a090ca5f14a6127452e4111949a0464084ca4d04c22b22075ca4106922982061ca3b13f62854514814f13fd004e30680ff0025021604280c302de05c463340c398ae05cc67d4085998a334c0ba8c428027030c009405d80da0054739805d02320212009c013090503060e689ca81072b8c5278a7915b22c3c5624013802600bc104820f03fa03042dd80d5010603ac08880a51992058c08c8a52810703042d88209041e03542dd81fd002600bc28f850f1d62055c078808302b20d140848399145104266268109024206846438165184d04861cc8a52821330fc1ac8cc0818307f41078209005e030458d8131024204bc2428009025603ac088802f014a1dfc1b680c515c627945708ad9158a110c084412b8d32195c30a8617069a03c41b680c50105044654b8179035d0306088820f03fa00bc10480eb00da39cc0608015010a05f4052811900b904460fe820f0412004c34c85bd0b0e162c2bb80c1032e04ac00a806d010a39cc0ac81110232185c25d8657038e0174261827d0f260db4562426194e62b4400fc187003d03ae4fd80eb145106be5548a45153e298c0a78a9682572914531812b13ad03ae51d854f01d5065e4fd89c5025627fa041c9e501c2020a0becaa914c62a5c04589d682472a2421789f081072b8c5278a9d155e29e456286590105004e3198012810b272c04e8a4080bb0e446604013810a10140178571041e36342dc85b703fa16b402e854101d6004c088806c80270aac0094085805e15c40fe85ad041e01740428eb101e2056409184bd1cfe15ca091c02f0ae2083c6c685b708162e7c0368a3b140a28cc50e85d7098d02160178571041e16e42ba812305ee0212091c02f0a8215c410781fd01d616e42d682ab0b6e004e3448d8d0cbe01b46ab8e4304c2004c16a8197057503ae51d8a15140a27fc51c82db16510216078817d1a1101c6211842b0caa0aaa017c071041201c4017803d090500be07f802f0cf201c418d8482805f00bc07f8970805f03d43208071086a26d4478869303de0b744d7802f127101c649080f5024609d44bd897101d602140918275089a157c69881af00e209ba0d7c0eb05be0b04091808504ea11342af8d3111e226c41848049127103ae04282d1024609d41ca89b4810b248409181af010a03ac0fe828b14c62aac07e85c281d703fc2cb8a96810b03d41628123035e1a8407f82a10cb609d4226855f03fa2afc33785cd01d60d8410780f1010a2ab45398a150442061c08c857e810b23c4042893881d706bc13a81230d42157c423829d053e07f415080ff041e25c40a088f1127218dc484818704fa02742c280eb1926331c30087008543048c0d78275136a0a2e22686a10abe19bc2ed8847053a0a8c150830f1866044a13ac0ff0b2e25c20d7c1af124105ee2af869305420e540bd829d0b161a2426f85bc82832c6c0a041af81fe06ba038c07112bd06be4a581af024609be0fe8938835f03d40d7897083d31a4c15084b3012213940bd402b81fa2712010c02b0041076e1138c410a521e1c26f82b4824703fc4b889af024624820e6c119138906be2d488f083470c0c3c882df151d06061138ed105a207a209fc6011cc1048e09185be80430e1c1c4833306e60082091c13f024606ba09fc13f0906123c0c08185830a155c2b285430656178418a4185889a19dc5d880110bde164c19f418182460bfc0c2849104ea26c44a5864f05ba0c0439786c50301061616e8c9f0e5e1b1424889b1188e0fbc4a5899b04fe06062ea8590827f03a4241844d024604fc14582ff0906076c29a81cd04e904fe2418123027e0b447228117044e312c17b82dd089a39dc0c0867f063a0dc46c78185193e1cb438281a300ea0e220f4ce610bde149a09fc483091e073409f81f502f30bfc314413f85ba123c09183010e5634ec5fc872f0d8a1cc437f813f1296120c31c8093053e120c17b844d0c6a13f408c864302f2173409c81e904de19fc337413f85ba048c180872f0d8a1cc4363872b1a76120c2478639134a0b7409f8bc08c7307344d84527889a0604218831c827f11340fa813f1211123e34f8938839b0bec34882a3091e073414f8527064e10c408945278d22176c6d241db85ba0c043958d3b03b6257a247c48f0b26149a145cc11051514d634f8a54827f13f409f85350c8518a631c8629154d19fe2ab8565063901fe369807e8cc7))) (q (ReplayFast.packedGroup 6 0x11bc14880a5037306e421d8049134506e604e86e2835f0b042ff40ed80ca05c409881af03720fbc07641b985ce11bc05281b9087617220dcc049159906be0b883ef035d06ce17385c8835f0a44076c1a301d901960b8803500ca04c20d1c20903a1019647783ef00c9067621f88f680cb0194473853b04120b6c22a802c80cb01942af8eb3031214ec22a8209032f0b6c0c7c5f51b61062621d88ec80cb157c759829113ba278c21d8065052216144f1417d91be008c47b4175887e10ec4f64121824226aa0b8c13102e205d41d3845913720f441ef417582e204c42da83a702e905e621d899c82eb05d404e8991087a1b8a0bacdb7013a34ec371872b087616ac4ce84b5124505c601a815682c70ecc4754157874e23ca0a0c3a9074e2232098c05d125501fe07f81d080bb017403f8131024224ba098c03511c101fe08f807f127e2e84098407f823e101401a811f11c224bc1fc807f126d047e02e803511c224bc0908035023e238449f8163021605040ab893c8283042c2d38291126e050449e416381fe24ec1de887080bb03fc02e4157825625041758e8909aa180412a892c823f04c401a815711c224fc237816302e22a1c08f843d087605d453f80a51505047e16e845901c21b8c0d580d314d6169c0128a911506196c3c483bf023d05c6237817102ea16bc052812a82eb0b4407e839514f505c60b182dd02e224dc042894082e3169c07e8141126d058e2378a7514e2058c3ab816707fa10f45378a6d02df03f405241639a761e6c1588d7114ca169c53b4159872a02920abc131006a2384497853b04120b741f7812b08b211c43b086c9193e244a095c43b126901fe095807f1269050649a8481125904c61d3893a825f0b0421d85fe825709b4489412385a2211a090c43f0559044622685fa81ab058406a816c82130c6471c8bd281fb1a4c39b40ed92ee24644ba85ed12d903761d38882806f00dc29e8416806b03d401a40cd874225a201ac03501ee1682063c60512c5030e4418887004621ba018c2e900621bcc4db403581ea00d2052c2d1014903061d3899c817f112c493407f80fe1cca052c5f10e6e326c3594035875221c401a804f875221ca01ac3a9009e00d405f82db08aa029205fc2ff0a760434229842d08e21d843648885050e0bfc29d810d08a610b423887570f360ca43b086c901c60a24444886d04f20bf42748874814b10b46d882c110dd021630284d4810710ec4cf404f806a0ea444382c3085a0bfc16d83070e661ca4442856b02ce04341f7887c806b0ea4027803510e62e8424f84da809f0bfc027859f0431013e01a82ff0752013c45588a506ae0a9c1fc842d0b32229c456810d0c161352027c3a905fe10b443783f90582043416d804e80ff1ca41fe4035874e00d402ec3a910e100d61d48035110e10b416d82c3009e074201ac3a9006a220a027c4531b6100d616d803505b61c4c18388890e561e6c1a44035836610142838453005b2d644d08db080570b04185401f8d420076226825280270884162872d00261c4406e40138cb21cac396871f1a820672003c0ff12e2252c003802f1365001e07a801d000e08040fa82bf17d20c1c3968abf0026248449c8233135d004e00f8921093624e2003c00703de2fa400381ef057e0c1c3958d3b127236dc4784007802600741ba80b1005a00ac0bc89af000e272c54089f2800f0afc183872f0d8a1cac69d872d0cb203842308bf9006a03b400389fb14ba174c70140078e221c142a48a81046a28e40c48006805b0afc14982dd139627144f880c100ae1524755402b803a0afc183872d1a822a6c015802d04fa2422016c2bf060e1cb46a08a9b00ba27ac20083a313c9001e11e804f005a001c03f405d92420afc32c83070e5a038401a8d4115361c44382872b1a760a542458549081e242411a823d009e03bc0c4802d000e031c36d80cc8057101457b401f857e048a00ec01d003e03a42e1401f803e007607a802b13be00745698209149a07f407e8a72805700740fe820f041201744fd89ff005628f202ec02f0412291c00e81fd04fa068c395879b00ba2c2c1a48a8c80bb09f400e81fd005e082452381a30e561e6c02e808b069227da02ec27d003a07f40178209148e068c3958a8f13a61e6c708827d072606e200ec60d003a007e0fe802f02f90076107890903fa004c1078209005e183400f8a4d14e62b444ef8119030e196407082e700ba050400e86990b760294095401d8026083c10481410c1a277c0fe8a7301060bdc04e8c97017e31bc34685b108f20072041c20f01e2020a02ec2c50a8216b42dc855d0aaa377419e81ca803f09f40178209148e07f4009820f003e05040618a5f151a04640d8872d0e5e1c1436285f900ea31bc04286990b660174583831705ee1a3c30086230dbe03ac57d4085803e00bc0618209010a297a061c209003e030c2dd89210026083c104814104fa046409540eb870e366419884ce80bb16ec0fe820f041201b470f805c8187007c0fe8209010a290404589ca810b004c1078209028209f41cb40838026083c10481411991007e13e802f0412291c0fe80130a8216b42dc855d0aaa0cf46b183030e5a1c1400f8a5f0ab22a3200fc27d041207f4009855d0b7216b42aa833d1ac61504594801f0106248200fc5b903fa2a2c00f89d28107) (q (ReplayFast.packedGroup 6 0x31414185a480bf1d84364828712d1013623582570965009e008865f01ee038c1688ee7004e01cc02682450496017c11585ef064e2f4c1318497043a04540c1404d80220e0432f806f009901ce113846480df0b4405180a105f2038c09281d706f1013607b80111dce087201fc8ff04f22402013cee7030a023c01f821c802300440138227195a01bc20289a11a92186c6b7845505f212ec2c6860101ee102c32482470c9a192c2388c8f163a1d6415e804d1a82111403984c103be16f2039c9a1037e0ae44b485bd00c615041fd89c080df004407b8027044e35240aa858d0c0232b4037824b163a01cc22a8627091204cc65280890a52037c20189a108e21d5c3cd85b7070e15f465085a48113009c00880f708de1abc0378227195a092c6a481550b1a2c740398627091204cc2e382f9011203ec13a83d717b6106c4fa85bc81f735bc23780ed86da1032044c02701ee089c656821c80e7089c6a482f903ba36f2037c2271a9205542c685c103ba050a01fc3ef07ee03246488ba4804f009c01f83f908aa03dc0868011132a102c23887570f3615f446681d30b1100fe00880f7004e265412083f70806072a013c03f00de009a01fc027007e0fe4044824b026603ec72f8dd11bd22c7400880f705f201cc1ad8d8701e502260138405007e004407b8009194a092c58e8455134211c40c98073024e195c1f6816c80e711bc35885b9070d00fe013803f00df102c076403f81ee004401385eb13420fe40868455007e17a409986510ca61924238819302c235a4132815b1a1632cc1ee8cf8807f009c2f485eb054a00241fc845501ee043400889a105f2038c20586510ca619242388d8104ca01cc026814d007e090c6b982550576022403781e309e1022617c808901e505363b086c9007205344b4815b05110226213841b070901ce58e819302b631640b98cc8804f009c00880f700e6093c0648089080603b60fb8444811318ac23786af021a268422a84710eae1e6c0448259081a148c0d183a904020ca407640c9819211a20a5c43f1379048e3cd808880e701cc00884550b9a268411a8470804f048c013801101ee092c58e814b0e9a112428683d7194a10941aa414b963a1154315810d08de1abc4d084710eae1e6c04482591b3e049e70b8386824700441f783a9014b11540dc4089937e074c4b14027804e01ce2018536804f173400880f708de1abc4d08a0d004e043422a847104921d5c3ad87610f361b1436480a4804f0be46de815d07ee08cc6fb816c80230b4400882271a9205540de401180220224091808f03ee179c1278ee904520d5420d8d31004e35ec2f3824f1dd2049c15782290ade052c190853900e5048e00885e705a2326c20584448113004420280f707f204340448c15075215f42d282df081613543058588811303dc00885e705a2326c10e4011811207dc07b8123021a00442be85a508a60ea42168e870565072e0868453182a11c418683b503950c363ab879b10ee2224159c1d3065222fa052c0a5137e0a1c4aa827b0e0502960e989550652258a008c0f70246043404482d105f211bc64d8295014a157c2e685e1057210c4008824906120b94191840d0a220aca184c3a9085a235445d8e8911ad0b9621d83fd077e0f4a159c35b06da0e1c07984ef1b0e01b2124c4530326051c483412387de048c60a83f704830ea41e4412385a2022464d82f901c619746de81d7057609040ee81230b760fdc0ecc06d0465064e3b086c9029b23fc48088fb12220b9464f408981ee11bc359859505661744168844d0ce6178414a86750aae044c0a6862b0cba0be407184450492350c0c182410576064c0ec81d7011213c407983651dd50ace07b821c837f0ae411382b3061a06fc15486dc85fb163c22484671b42187431081bf17620cac2f983310f010566168897b02b10b565ce88fa856b3b044bc42ad93463b044ad42a188a61402060c43b01810a5624284870cc50a4e0ef847e852311241e28cab07ad09d6224833304ea0f5c1e181be84eb0ccc6528ea8844317a4110426f8d2212aa110c221064e024212ac5dd04860952132cd251a2e0f7465a4261874e0ea444b42218bd21774322822084ab35cc1a94235846a1d620b0c16d1cbe0582124c5170a3a044a11ec3fd018106f617c80e31aea06f41244239874e242a119c46f075208ca11acd41046a341448b89251d1224a211acd29137908ce44a889084430c9c5e941e783ce1c3c0ae41c5829a350a0d1c3a7137503ee24484850c6101fe1788e13038a161c2c585b11ba2044a038c6970e6d00de178865f0596113434b80711c5600dc33f80fa805b01fc0d1802d046603fc4bd852b10fd01fe016807f006a04c40d1822111dd08ce07f85068443269c34f891e8433245c744892484033a2446041cd9a82030a0e5c99713263a244ac41b9910e06e443e41c7809226ea0dcc86f0bca2212077c2e708b203bc74b86eb08761e8c4d18e191339068e01680ff0a7505c60b688dc82df0ef4435412182fa23ca032c57b11e500b61cd8065005a2632032c065026200b41f78c15036503b644e85e5118901961cd802d006a23aa016c17100ca00b4076896f003e0482076c02d00ca05c409880ed024211bc0b782d1072a06e2076c96f005b0fe4076806502e204c40e381a307de0b9c22c802c838f) (ReplayFast.packedGroup 6 0x8447688f511be179447b40218462007c4d08020803f08c4001802d08a600d402e801f006e06240cb88e680e7017423887610d92010e2d588e6806f08c4001802d006a007c02e88ed11ea237c1fe87570f361c2476988f901fe21ac02188f30a120b841cd88e5006e23aa021c0ff10d625ec1da88ea803f08c4001805d003e008c21d84f7078e247200fc0ff0462000c016805d003e008c60a842d12f600dc04a80ee804708c4010c0030366017200fc011082210ec041844712b5004617381ab0f0a10da001c01f080a008c00f80110086000c46f88f5058201cc0ce88f71b5a23e40ab839b11d6112417e88ef02ce1d643b08d410d9219a433586670b9a1504472822702a607d4010407391ea00941f788e511de0b6413c819f0c1223e425b80fd03ea23cc27e88dc80c732140b340438046004402180ff11cd010e011801111ce008c00880728047007c20280a103fa008a010c2910041008e00f80a300460b74021802516b23984201860100c610fc0a582d711a226e414184a680c7007c02180230146018c01281af010a249448f88fb050e36bc0b3404380460b740318043193e1cac3a383a712c2269c1f189b68087249448b891f04f2010a011c063003e028407f80c5004a13e4011816712dd008e00f80a101fe031401289190eb23504064802312e503261d38ad4818b018c05080ff018725d44aa802712dd028e0fa80a1803e1014001406387de007a001c01108de000a00fc01100c6237c22c80630146030c05083f906ae007c15380fb182a180423887571a761e6c5868a590562292a061c0630185028622c8063123a051c3b086c9124a031449480a112320a1c47d80c9123e009c5ce89168193311c0da8916818b018c48e843b05d6135409f821880c7028c00880630312031400881fb11ce032447a82a701f6125447c40c9802207ec47382c1019202be05788f8819307ec473859b0b4e0a8447282d907b5031600880630312028c06288e7002223cc05788f9019223d406b88ef02ce114c3b0818f0d920b6414388e5173a237206bc18502c50316031801111e603fc0b740638146031407380d707f20d5c00f82a701f63054300845908e2018c3ab89ad0332259a06bc0c501ce0b7416080a3020e267c06f89a3033e256c11382f3173a035c483872b0c3d037e2cd85a701bd041e062812f01cf028c0fd80e707f20d5c153896f056a2552073c1fb12da13dc07389750b36169c4b7848112a903ee16886a10bce19cc20e86710cae390419740c5818a03ec097899d1b26268a07dc3a712e603fc076c3a91105039e4bc897505d6135474486011cc22552062c0a301920314097899d133e0ecc4c581850302037e4cc802712b5031605180c9014225b405180c9002211bc06280b10007000c0f98104818b028c06480c501fe25cc4ba80df12de12044aa8181076625aa06fc0ff030a25ac1d783f712d1032617d86910bce30441378e1308361a345518326818b000c0f988768147028c1d480c503fa21ba062c0a301870e9c49140a387520044051886b03fa055a057c45705be063a051c0a303fa26841d480a3015e0b240fd85ff10ed02be44380ff035e25da051c9a108b211c43b086c90eb235041d480a3018603fc13689768147268422c84710eb235041d482c90046030c07f85ff12e5028607f81f30005026e1de89ba810b10fc493407383f60502037cd0511bd010e22982b101a61b9c2e7874b07c630b2013c2e301a6111c20881aa801f0ea42164003801e004423780031c961cda001c46f002204140078003004e01bc03980430a5e0fdc6738309034605041d4843b028e0bac43f8757010a048a021c027088a0fdc0138003001e11bc008810500de01cc168865d08da0c44021816d1b0635a42e8822904560f34168865d0cea0dfc1b6407385de0b4434b809b1d3605b2037c02704c1003e013800f08061112007c0270b2a0044013800f1342339c238875907520732007c06f05de11bc0088d8b0006009c0078e9b00e6026e0ef81d505260aac657400f88de00447254003804e0044237822700060b44722811d163a089c168865d06f6178462582f3020a39846a481db09da0d4c211842b0136003c1888e21035a2ce45f18c0500860fdc6e14003802211bc11382f31b1639846a48c8f1c8a312c39a85c109da000c1f78353020a38842158327062236aa044c0e7053101be23780110209017e1ea8caa804f004423783c0802303d40088027070101062ee8220804f004401381e1020d009e0088381004e089c0ee8d48804f11bc07b8011004e013423582f90702010402f806f049e170431680af038901be0268d2b07020c841e58327012207dc35a405f87de0324092824f085235e2020c46f01ee0044013804d070211ac17c81e70082092c2e0805f1a5618b46b680af0806076202fc38103ce11bc02683f70c4237dc0ec404188de03dc0088027009a11ac17c806f1a56017c02081fe80bf03dc03780110702028c0848b1d1b0e11bc01380891cea03b420185b9070e265411d87610d92017c4ba8b59060e0b644b1405f80be08ca044c46f01ee0044013838103ce1ad4039c16d047101be58e801108de03dc013804d07ee03241f7861d0c420f9409689a1064e044c154852d01221ad4618823304761d84364805f12ea184c4b1405f80be)))) (q (q (ReplayFast.packedGroup 6 0xb946408c8b190630ac723832501960a04022836f09a1020e010840b11e9010e00f843b0042000c02188730f0a020a051c3a90143016c06e407380b6008443540578816013e027802100ae01cc4c28def11d2116420c898680e70eec039409b800625442f2894e80e7015c027805b0149015e02d801f00ae21e4039897b119901ce43c83bd1305015e02d8057077601ca041c1fb026101ce00f897b075a21ea037c97b0d5212fc19a40578776007c027805b0042000c02b806f00e60d0a037c43b111e11c43ad86c510e6222444288830af613ec438853303e60a04436404f80de016c041804f07f2141a027c05b00de020c1fe87591a82007c21d805b0042000c1c1804f00a2221c042c78503f624fa041c43b003e25ec0fd8021010602140d98870810b1e1449983b11261020e47488eb076221aa03fc873076a2512039c44d01a101c6001802480df111402dc0ff003d015e237840c8063115c018405180b60ff2018c2df00a1007e010846f020a007c02b803080cb0e6c4b540578806033200fc05700de007c1cd891b078e24ca02bc01f00420e6c475401f80ae00c400f806f080601940bd83a11262022c4c3406582f60084001840511c623dc47a84d900c9007e038806f00ae00c422c800300e6101403f8083026224f46dd83eb003d01ce0398083074224c2041c00308b2012403fc94112a626fc04e83e880e7330c03980030b4601fc1f380be80ff06ec49f407387422622038c06f0042237c470844b11f101be0fe805680cb0fbc477405d887a264202bc031074e0e842018982806f00840ab40338042237a018c0310066305401088e708b211c43ab8d3b00ba07f42da8031806630540188057182a116423887610d920b740018c9f122900ce010803309ee00dc22a84710eae34ec4738db703fa24ba02ecdb7125d00de2da8033806e00cc018805d05ba01c43ab87590ec201bc69d8d410d9224746db84a11aa62a6c032407185ba116423889a10516020c6a9872b1a7636dc038406f8eb21d846a086c90942354c2d580651536267c4ad8d271269019603281fd127901961458699127e34844b24031806e00cc01080650312115423887610d92083c0184065804223b4479806507fa0ee447783f711d1019601088df0eb21d846a086c902fa12842d5828911ca238413f826711e9010e00188e2806f008401b84f71d0211c43ab8d3b0f3625e403288e6806f00dc019804300ae10ec4d1891d00de1cac2d5807183fa04aa037cd3b0f36019675683931c2100de01b85b5008601760608057857e17fa021c021031202ba01bc00300660e9c54c40338042000c4a38915025e238a018c05711b900ae226864b0c920a8c298866e8053136444240218752008407a84030a09009e2af81e8804b0ea42a3402181ea00b407b802101ea1682010c0f5004e00940cd809300560ea401a800310de21c416d85ab0e561c246f2857700522f4c01984eb110a1804010822e805703d401280270752115401581b9074e11cc441402b9dce0372013c3a901ea00ac07a887f07fa1d84364802701ea21fc1fe87610d921d646a08025000621cc02b8a9b094221b444388750292099c135888509d6180412f4025804a03d4016c3a910f900ae07b8876804f21bc2d58870804b03d407b85a1000603d421d804f057e1154033802387522222010c27104fe258a00fc96f126e26b4225891e80230b0430f400f8c16031a001c231000600d40078011003e10e40108c11080a05d2010c01f087610e4008800f0462000c0168453006a01740ce85fb04a61a8401088e711f200ac4794021880a272200fc231003e00840088003005a114c01a8072803f03fc1188003001e007c01a82f10d3600440a0820d00fe033c6ab864d02e1007e1188003005a114c23887591a821d5c3cd801f0042004401a805d11f2351c0e9860111ee05ac47285cd19ed007e0088231001e000c01a805d11f2019400f8d46804300441188026803f180407d40118022003c0118405134100460078231000600b4229805d0022008c21c843b04a63044350801f0042009427b89a3005605e2010c00f0462000c01684050559007e48e8929004a3b0448b401181fe003c08885df0bce0b44118800300ba00b46478010801f00c41188003006a007c007819d005a01740b387610d9216ac4738231000600b401a801f001e06740b387591a82008406d85cd00de23da010c0ff0462000c016805d006a007c007819d02ce1d5c3ac8d410e1200c40c3812111ca21ac10688dd01320da200fc021087a007c0078231000600d423788eb0806056447483b911e500860188231001e000c0168453006a017423887610d92008402140318462003c013c003006a237a010c231000600d4007801f004a00b422984710eae1e6c301807111f1003e011800f004208c4001805d09f20f1c042400f804603fc0074021806208c400f80211d66150401285f105a2000c02e82e701c200b41ec84130186009c0c385ab05821984395871f022e0932013c917004e2492018c231003e0084012800300ba0b9c016845308e206ac3b080d30d9200c42d589548063007c0128916804303fc118801f00e2042c012800300ba00b4010842d0d0a1bac3d180310135008617383d90f0a06ac45e80d30af6259a00fc231000600d40168453003e) (q (ReplayFast.packedGroup 6 0xb0c61d413181da09dc038412f81460a0c057412d805e03f2095cdb700c504a607a80dc8007000c5f4402f800600ba093c00309a500160018004801b000c00640f1800603c2092c003157d048e001854a8243000c2c0411f8006368a08ec003089d045600188a88223000c520410f8006274a085c0031519041e0018af281fb000c4d940fb80062bc2077c00314d103b60018ab681cf000c55640e580062b9a071c00314ad038600189a481bf000c57540dd800623c206dc00313d1035e00189de81a3000c4f940cd80062b22065c003159d0326001889e818f000c52440c58006297a061c003139503060018a52817f000c52640af80062972052c00313fd028e00189fa8143000c50a409b80062482046c00312e1022600189b4810f000c40040858006263a041c003133501fe00189b080e7000c4404071800628a2033c00314f90196001893880c7000c539405d80062a2a028c003135d013e0018ad28093000c57a404180062a3a01ec003006e182c4da40378006257a01ac003121100c6001898080530404003c003000d00966a284ca8047000c4a540218e5634ec0bb401f8006296a00cc4411871004e16c82c7060602cc20a801280030004001c0190042000c0f8808c803300dc0248025006e01c4011801f0032101401480311b7606ec4de403180e625da00fc021003e07b400f8019004200c40f8805c806300c400f80290046006401a8dbb080a00841de81f1136d00d61da896a8063008c22b842d10ee0afc0334019803200d44d08021003e00a4018801f004200f40f6896c807b007c01083f103da25da00cc0350032268c4e08051005100d601080350082007c0f8801f086a0064237803d0d6500c615f803104fa07ac4838051121d00d660a803508ae11c43b086c9009e0afc31e404f8136012600f81f1004101060f6801e806b00642be4029803e00dc0e84021806e0ea443880410752013c0108035003e00dc0e8804900a200a443e83a1080221e2024c021006a01240318037003e07446dd8457057e0c2c441888509ea221a031c0370aa1017600c846f08b5013e01b8876809300dc011c0190045010607b8021806e008201fc97b02090086010801f08de081c0824021875221ac1d484ad009200641d388da803300640278021000602140f88034804300640278021006a07c400f4021806e006400f81f1003e00840278131007e0ea40278131004222d4045888a807f013c03888af09f21e144ea40218032013c349843500fd0066038865f08de018c17d808300060394167818d006e14ec04480210032197c031808300060bec072808900e200dc0e8803f010e01040f587610d9225844b98613121500fe04180030032197c03182fb01ca0224038803703a207ac4b0803f01421742020c05d02cd00fe3b086c90eae34ec15889e10c26271a00cc65f00c6020c00182fb01ca022403880370a760634167846f0032008604280e308d632bc02040198042197c031808300060bec072808900e200dc0e8801903d600fc0324087831a0bec235865f01ca15a40438354807f1d843648289007e184c13c890c807f258c3b086c9050e00fa050c4b5047901960b383bd0859008632f80630106000c17d80e5011201c401b853b031a0b3c237808501c611ac657802100830194020859c80cb1ad402680911a56069a010c08300c6000c0c682cf05f602140718caf0cbe11f40728071006e14ec00c80650ad20a540438327064200845e94089859e02241138e4502a604a2041c037009e25341de804f10e5018e01b804f006a020a027c08500c6007c01b808d0d32096c37a84b30406013c30083a910e221d412e886c809f018c00f86f504b6080c34c84b30c0201c43778577006e21dc4978955009e2402046c037074e03b2031c03700c60ea44424063806e023400f83a903a209fc2168062811b0ea4046409b811a01c4262408d80e221da042c037010701c435f407389b225d2038c3a9006e0374103801e804300841a3405b851a09aa007c00f0a05015e28d832c809f013c09d87190e1a02640af404f84e611d2022c29f19e1003e00789bf0c12259a01bc0370412007a01bc0ff0b6a00dc1d380f511e601144dc84e7136e013c202899c809f01441d089a707ee260a022c3a701ea23cc01b801f008a07bc49d804f05ba10d434889b709fe36da022c1ef038e24ea01bc3a7008a0b7401b89b9003e07bc0458130806f253400f8037009f0e6c4c84037893e12d40f7803702f21722022c0f502ad0086046802080870b8471940378462047a019c13114c500b6220856a80430abc131401f803e100c02d8021075221e2010c05b0776141200fc02d006e007c02d8033004207ec21d886f0f0a244a01bc01f01fe00841d483a7114100ce0198021804200b602d802c8043013c1fb804300b6141c02b8037003e0084022807100a2114c04d40718876021447b404588a6000c0228051110d00de02d8043006e116402b80a100e20b142b683bd083226da022c8b50bca22ca021c0a3009e016c022807308b2010c00f897b087611c43c287590e0a1c4420580830baa07ec49985d9021e083447e4083803e07ec49e407380b6028c00f897b0aa1011602d804f0146010c00f897b011e1aa41a7843b004201cc5808b5116aa020c2ea83f711d61f044778453077e) (ReplayFast.packedGroup 6 0x31402f8dcc823b0354707852d19a2138c0b28ce280b70434002821100b603cc00380c508060fbc02f81fd1b9a16dc0158e7302370d9c135405b800e031462c840301ca017c67a400580b600cc201802f006a1ad4297800519fe023408ac28300fd03ce08e80f30141016e0e080ff00b5044e58e8e44821f0b24010410d880a020a07cc09b00e20334076806701b603e406f40e38136028c05f8111018e038c06180f988ba034c726849281e704740a140438e120274021405982ee0372018c059006103c61d1803081cb0d7c01840d986ba00c206ac359006102d61a8803081230d8c018408b8d3a0a6a006c0150d220032034c027023e356c034407b8882020a037c12b01ad01a602881c3024613cc072405d80ca022c06e405b842a031410d404b874a00c2023c3410061011604680d9011100ae1b680b48037006c2fc401f85b600b200ac59f0cca0054204800a802b102400f80150ab6154c14685b702fe157c1fc840b173e09ac3c180b4803f00bc08280150ac200bc2a9855b05ea016c25d823702a205541094015802a1a84023802b042e011409b841f1612007a023c0150d4200bc02586530b7900ae00a86a10b7a1a8402280150a32143c290811300561a8403440458bb608b420e866e8057084c17981950a7e107c3378d6b0c8e12c200ac5b10cca167c204800b06ae00bc35085ad06d601cc205802b05fe0b346e280f712f6081c0fd820d00de2a94324808f00f609ac23c8e73012e011c63f8c7b18f231cc63e801508f500ae332859f0812002c350805d108e00ac022405d8d4216b402e820303ee1024332859f00160fe4205836b03ca15dc04885e3066a38d405ac04700610246020802f07f2043433786710cae106c14f829d0c02041425780f30272024c04880b502be044205acde500c9024638687a10316022202ec6650b3e102400585ad0d4200bc048821300ba077c338829f1d790246332859f0812002c350802f028a04dc324841b020a0bd4135847901e501762f184a8806300c402e840913090176018805d130e03e4474809105a202d44c4869508421cdc4ab897d09020fcc4bf40b58062040443c810312d202d44c1809101f223a476b893101aa1e943648289050e09e44818b9d12ad035605a8983006203e4474810110f23b5c4988463020625a40488cd70c02181c7308956816b00c407c88e9020625a4080887900ba261c385850b00410246018810312d2250c07c88e902020244264405d80ba25a4081803080bb01741f980308153158c1a4405d92fe00c405a805d015102d60808030815303e447440918e5634ec0bb887880bb1174161851510f100fe1658e44807b15dc3074039806e04ec032402785860b2405f401d80460afc046400b8236014408a80fd001600744bd8d7c803b157c4bd80b1003a1a8427a82a3016a176c10982b90862007e089850f0b790076226801d1dce0e34013401d800225ec01e80f1003e07c400e401f824203c400f83010e561e6c01b80890cfa181c03f400b81fa0454028811b007e000400580391dce017401b807f0c0e022202ec97b001600e477381f1003e02c40a4803d02420c0c395879b0cfa022201ec97b0119007e00f808c807325ec005844d004e0e34046800100720afc01140398162052401b814b00fd009e4bd80b10292000401c8693004e024425984cd011a3a142bb85c10c5a066c04980650932008201cc0b10292035400ec08905121cac3cd805c801702c429086a103ee25ec14584f5063e0a7400e855f021e002c6de810d0072060c09c803c8073002458d80390151043e05885210d4207dc05a897b051613d400e8e7d030604e41fc810d007b00f4044867b00c902a66b2838b015100fe08a80b100a203f401f811a812f025c04c810e80f702c403d411b823604520a5c1b70111046e1cf8084822b03f4017807280f702b403d80c0817b0b2408d854d0349027e05e8ba2809b03dc0468081009a045407e80010046180404f814900fe174c1174115813e01ca06ac0bf00c62cb4027405d869203bc228805c8193100c041407b80e601ec04240418082018c174804e80830b7c16d8040815b01ec0104047815a0d7402340c5820203d40f7806501ba0814046802f011603f2056c0ad06be0d4463140ad98ba0d6468640a789ae38d414d409b823e018c17380d680c3031401780c88043008446f80f90135008604d80d5123200844928461029621bc04b81cf1a7e249c15f81148043008449480611246052c05640218042052c4378461014d052e080809a814f035448c809b0296244c17d80a7012e073c493414b81aa24640a5809a80c30184010c91501aa246404d810109920084437406181360fcc04d891f00c20404437406188ba035448c82dd00c224a430286f31d8214943d28917012a1b24489828705a9018606a891901360184489814b8866128c15e8b5904f2052a056c0ad10dd052e2108916822b346448a40d58206026a019c03303f6052c01981f900e500ce07f811502a602940ab8001062200cc03e80d48067055c088811502a6029407b810f012e0004019811901560c4464b415786220814103800d0229054e0f9820d0416040c0a58114829b392c006414b86220032054c373015105260468147004609fc03f4147800201ca0a1c0e704f6032a0a0c003027f))) (q (q (ReplayFast.packedGroup 6 0x23407e804d00ca0b6c035808300e6100c02540178032001404680730002008c008803700160084013825b00ca01fc16d801f0d2603f40128191002e16cc2464017802200dc039800100460014046802700ca0b6c01a827d003e1a4c07e806b01060a3c12d807f1652150401282890e621b641c080930912121400b80eb00ea02ec02b8030803f004401b825b00fe001404680730002008c01a827d05121cbc362846b05ee1a2c300804b0dbe0322008c01100ca002c01081f1003301cc009c3ab00a10046002808d00e6000401184a10e561c2469d809900b2004c008803480270014046807303820944000801d035200e42bc401180e6002c01083ab04060142005c00b0046000c0a3400b80220064028800b006e0014046801f00ca009c06e80130a1601ca013c3811dce013200fc005011a004c039801f0a16037200fc00b006e0044002808d05b6004c00c80510582096c1c0846b00fe0524049830509321cbc2bb86c5050a2f4c349860101fa174c31f4011846200a400880890032014400a80fd000a023464a872d1a822a6c0864011800a0234039808905be0064028800b006e0b0403f81491b760c0c070872d0e22006c17a801108be019433681f70c0200d41f781190106175411f821f04d1006e002810480330064009c2310051002e1288013001603f40178019875601ca009c005011a006403f801301ba0b04333872b1a760ac40708005011a006403f827905b20fbc041807b016d00661fc801301ba0384069845d080a020c15886e70e96102c1df804707c1004e00980f500e5004e0008023000a023413882d900d6020c2028005011a01fc2e98012800b03fc03980f7000a053200bc055021100260f88064800f002419d4005842200140818072800b040c0198005030e0062002c211041a07ec1038005000e005c1188027005603dc2b38033003e049417682c70cb2006404380dd05ce025400d8089015611846498ccb05021c5c30b807e8037025417382c7003604d4756807900ee089411186e50dd21c1438680bd034a07242a2813c8057009c00f801704620014103820d0ace0c442528036804f083401a401f841a00d400b81190033081c01040178422051c0114011965a0222003c00512f603f2002c0f7020608341038005000e00d40568211011e07ec055809718ea025c055808f028e01f463b8c2502d231e2003c007041a040c01a40078206081c00080210232008a002c1030109000e01780fd0092001c0088005005e031407a8019003e000c00b81230a9e083c03885f701f5005e00380f5002e007e00c800705fe004401780c503fa07d409185710d6a00d408a8d02803300640fe8051081603c200cc049002200642a780848033001c07a80178006001422083f4800f0044062805d00a2009c008802f00ba014400b80c5002200bc02e812300a2001c00c800508820b2433587970e0e00ac15b8117007e023200cc129000a007c016804100860234096805105ce0062021c02d0082007c008859f041e002c02780cd01ce02843a180430f1d013e2cf800b009e2c3c098404f8b3e002c164818705ce053c3c8807101da1cac09d8709013a0722020c02d01d2007c00880050082167c10781fd00160294031800300ce03bc22082770a9e04fa020c02d01d2007c002802f00a201040fa810b00c6000c00c4041803e023400f80c5002200bc0288005002e03a41e7802f00d200d413b8036805b03a400f8011000a0f3c01780c5016202fc03080c7005a04440fe81f5014609dc034402d818a007c05f82dd0162018400281c1005a014410780a30bee02bc1fc80b100c202fc16180e901c500b606280b100c202fc16e801100a6030200fc0f501ba0314008821100a2007c013c39d0181007e00280c5005e004410880510246005c019805108820b24335878f0e120a5a00bc39d020d004601780fd008201440fe8065018a01040288211000a03d400b801101ae007c0684011804e0b9c008802d00fd004606580110625005e003804100a20844024805b006e03d40c380cf00be035c00b804e80bf012407a83c701b9016e02480c500820144108820f000a001c02d804100a20176108808c80b70b840138441006a09dc09f80b3036215042e6872d04961c1408b8b1d13b217e2024c0c50041010606280410092152402d404980820314024805b81fe02fa024c049000a1104062810f0cd61e3c384804101fe03d414b80d6808301240028441018a0b6c020404982520314002844100560b74020cc39004100ae019808c80231e64364878f1a7607046ca806e800b00bc07e80050416023400280f503ea0172002c08301ea031408680050422001c017805b006a07f401580490082004405f8111025e030c5ac8d4c80830104623809a809303ec06685fd00ce036c2e582831a9900ae062810d000a084402d803503fa167c02f802b0082008400880fb019a012406f85fd0b89004601780fd0e861e64364808d002201fa02fc00b01e6009c6a280f90042153c0a0808c8057001c0628005006a017c647824b163a100c0368dd319be00aa036c0c5000e07f4099800905ee089c04f405f800e00140fe80c5080617cc113805f02263824004837d0c4614b41a5802a80bf17cc121837d19be188c296806d1c860ce4015405b821a016c00285b9000e) (ReplayFast.packedGroup 3 0x1468b862f187a040401d8c8d017233440488d17097221fc004800b0a5a080c01081a10b6e346a005c0911a2e12e428984df09ba047468f808b1132181444d400981e2220a001c1010005001600280b501aa3182002cc6501ca343a000c003001a022400080fd000a023403980a900ca002c01081f1024d00060068089000a01cc000801d001600840468d3508be014400a8149008a1614004400d80360034009808500e6002c010801704060edc028400d800a004401b8381012611ac039808d0292020400686170c7609ac032803d01f9004e005802100e600641698395002500660028011006e0e0403980010046)) (q (ReplayFast.packedGroup 2 0x3400780190c56001a007c0090f06046a006c00909c1001e007800c8003011c00040058012005400b8d81090a001a000c005000100660538000802f3abc000401587fe0002009c407000100462048000801b003407280d918d50036688809118bd002e23b800080130fcc000400598ca10241f983ff0122) (ReplayFast.packedGroup 0 0x980030096002c004887f0002004400480050016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23443 : (runProg 6 (evenMask 217) (s23443,get4 s23443 0) p23443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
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
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h64 h76 h78 h80 h88 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23443 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4169 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1239 88),Z5342,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u108 Z2282 108),Z6664,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z2999⟩,⟨⟨(R Z272 u14 14),(R (R Z4763 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1428,Z5567,Z1428,Z1428⟩,⟨(R u49 Z2502 49),(R (R Z6916 u64 64) u74 74),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3237⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5077 u14 14) u78 78),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5855,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2648,(R Z7725 u92 92),Z2648,Z2648⟩,Z3524⟩,⟨⟨(R u88 Z1028 88),(R (R Z5152 u14 14) u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1967,(R (R Z6232 u64 64) u74 74),Z1967,Z1967⟩,Z2805,Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4190,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1255 29),Z5380,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2316 109),Z6704,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3042⟩,⟨⟨Z340,Z4809,Z340,Z340⟩,⟨(R u93 Z1486 93),Z5633,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2521 113),(R Z7122 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3301⟩,⟨⟨Z907,(R (R Z5097 u14 14) u78 78),Z907,Z907⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5986 u68 68) u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2672,Z7835,Z2672,Z2672⟩,Z3591⟩,⟨⟨Z1114,(R (R Z5176 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u40 (R u39 Z2035 39) 40),(R Z6398 u64 64),(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,Z2841,Z3884⟩⟩,⟨⟨⟨Z88,Z4280,Z88,Z88⟩,⟨Z1342,Z5426,Z1342,Z1342⟩,⟨(R u45 Z2335 45),(R Z6800 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z4847,(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨(R u29 Z1502 29),Z5701,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2555 113),(R Z7513 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3325⟩,⟨⟨Z954,(R (R Z5114 u14 14) u78 78),Z954,Z954⟩,⟨(R u39 Z1770 39),Z6052,(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2734,Z3642⟩,⟨⟨Z1148,(R (R Z5192 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u109 Z2110 109),(R Z6510 u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2921 113),(R (R Z4121 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4568,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1401,Z5502,Z1401,Z1401⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6847 u64 64) u68 68),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5059 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),Z5780,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2604 113),(R (R Z7587 u64 64) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3427⟩,⟨⟨Z989,(R (R Z5134 u14 14) u78 78),Z989,Z989⟩,⟨Z1834,Z6146,Z1834,Z1834⟩,Z2775,Z3764⟩,⟨⟨(R u88 Z1184 88),Z5264,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z2211 u44 44),Z6564,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z2979,(R (R Z4143 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4174 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1243 88),Z5356,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6674,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3009⟩,⟨⟨(R Z294 u78 78),(R (R Z4767 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 Z1468 29),Z5577,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2508 113),(R Z6990 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3259⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5083 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5867,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2652,(R (R Z7731 u64 64) u92 92),Z2652,Z2652⟩,Z3536⟩,⟨⟨(R u29 Z1050 29),(R (R Z5156 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1974 u104 104),(R Z6260 u75 75),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2817,Z3864⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4206,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1286 93),Z5385,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2320 109),(R Z6725 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3047⟩,⟨⟨(R Z349 u103 103),Z4821,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1490 93),Z5645,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2525 49),(R Z7169 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3305⟩,⟨⟨Z926,(R (R Z5101 u14 14) u78 78),Z926,Z926⟩,⟨Z1736,(R Z6006 u68 68),Z1736,Z1736⟩,⟨Z2676,Z7846,Z2676,Z2676⟩,Z3613⟩,⟨⟨(R Z1119 u24 24),(R (R Z5180 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u40 (R u39 Z2039 39) 40),Z6412,(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,(R (R Z2862 u24 24) u64 64),(R (R Z3979 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4298,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1356 u74 74) u92 92),Z5449,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u109 Z2360 109),(R Z6809 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u108 Z3081 108)⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4864,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u29 Z1509 29),Z5720,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2574,(R (R Z7521 u64 64) u92 92),Z2574,Z2574⟩,Z3339⟩,⟨⟨Z967,(R (R Z5121 u14 14) u78 78),Z967,Z967⟩,⟨(R Z1814 u103 103),Z6082,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2749,Z3718⟩,⟨⟨(R Z1169 u24 24),Z5215,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2122 109),(R Z6518 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2934 113),(R (R Z4126 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4608,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1409 u75 75) u92 92),Z5527,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2421 109),(R Z6871 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z724,(R (R Z5063 u14 14) u78 78),Z724,Z724⟩,⟨(R u29 Z1568 29),Z5801,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2614 113),(R Z7626 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3464⟩,⟨⟨Z997,(R (R Z5138 u14 14) u78 78),Z997,Z997⟩,⟨(R u108 Z1852 108),(R Z6166 u64 64),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2780,Z3794⟩,⟨⟨Z1200,Z5280,Z1200,Z1200⟩,⟨(R u108 Z2269 108),Z6582,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z2987,(R (R Z4148 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4179 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1247 88),Z5361,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u45 Z2298 45),Z6682,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3029⟩,⟨⟨(R Z299 u78 78),Z4789,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u29 Z1472 29),Z5585,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2512 113),Z7082,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3291⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5087 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R Z5956 u68 68),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨Z2660,Z7757,Z2660,Z2660⟩,Z3564⟩,⟨⟨(R u93 Z1077 93),(R (R Z5161 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 (R u39 Z1984 39) 40),(R Z6280 u75 75),(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,Z2828,Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4244,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1307,Z5389,Z1307,Z1307⟩,⟨(R u109 Z2324 109),(R (R Z6737 u68 68) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3051⟩,⟨⟨Z353,Z4834,Z353,Z353⟩,⟨(R u93 Z1494 93),Z5668,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2531 49),(R (R Z7351 u75 75) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3314⟩,⟨⟨Z931,(R (R Z5105 u14 14) u78 78),Z931,Z931⟩,⟨Z1755,(R Z6014 u68 68),Z1755,Z1755⟩,Z2680,Z3617⟩,⟨⟨(R u88 Z1132 88),(R (R Z5184 u14 14) u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u40 Z2043 40),Z6430,(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R u88 Z2873 88),Z3990⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4404,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1360,Z5475,Z1360,Z1360⟩,⟨Z2382,(R (R Z6829 u68 68) u92 92),Z2382,Z2382⟩,(R u108 Z3090 108)⟩,⟨⟨Z525,Z4873,Z525,Z525⟩,⟨(R u93 Z1533 93),Z5745,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2578 49),(R Z7538 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3359⟩,⟨⟨Z971,(R (R Z5125 u14 14) u78 78),Z971,Z971⟩,⟨(R u40 Z1819 40),(R Z6097 u64 64),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2757,Z3733⟩,⟨⟨(R Z1173 u24 24),Z5229,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2156,(R (R Z6529 u64 64) u92 92),Z2156,Z2156⟩,Z2958,(R (R Z4132 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4754 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1414,Z5536,Z1414,Z1414⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6880 u64 64) u68 68),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3206⟩,⟨⟨Z750,(R (R Z5068 u14 14) u78 78),Z750,Z750⟩,⟨(R u93 Z1583 93),Z5808,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2626,(R Z7691 u92 92),Z2626,Z2626⟩,Z3489⟩,⟨⟨Z1004,(R (R Z5143 u14 14) u78 78),Z1004,Z1004⟩,⟨(R u109 Z1905 109),(R (R Z6192 u74 74) u92 92),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2784,Z3813⟩,⟨⟨(R u88 Z1231 88),Z5303,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u108 Z2273 108),Z6596,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z2991,(R (R Z4155 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4184 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1251 88),Z5375,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R u45 Z2312 45),Z6692,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3034⟩,⟨⟨(R u39 Z310 39),Z4796,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1477 29),Z5604,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2516 113),(R Z7096 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3295⟩,⟨⟨Z894,(R (R Z5091 u14 14) u78 78),Z894,Z894⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5968 u68 68) u75 75),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2665,Z7789,Z2665,Z2665⟩,Z3577⟩,⟨⟨Z1095,(R (R Z5172 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u40 (R u39 Z2031 39) 40),Z6350,(R u40 (R u39 Z2031 39) 40),(R u40 (R u39 Z2031 39) 40)⟩,(R Z2837 u103 103),Z3879⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4258,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1322,Z5409,Z1322,Z1322⟩,⟨Z2329,(R (R Z6766 u68 68) u75 75),Z2329,Z2329⟩,Z3061⟩,⟨⟨(R u40 Z366 40),Z4840,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u93 Z1498 93),Z5696,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2551 113),(R Z7490 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3318⟩,⟨⟨Z936,(R (R Z5110 u14 14) u78 78),Z936,Z936⟩,⟨Z1761,(R (R Z6026 u64 64) u68 68),Z1761,Z1761⟩,(R u113 Z2713 113),Z3632⟩,⟨⟨(R u88 Z1136 88),(R (R Z5188 u14 14) u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u40 Z2047 40),Z6444,(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u88 Z2881 88),Z4016⟩⟩,⟨⟨⟨Z160,Z4502,Z160,Z160⟩,⟨Z1374,Z5498,Z1374,Z1374⟩,⟨(R u45 Z2386 45),(R (R (R Z6838 u64 64) u68 68) u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z535 u12 12),Z4890,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1554 29),Z5756,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2590 49),(R Z7560 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3395⟩,⟨⟨Z984,(R (R Z5129 u14 14) u78 78),Z984,Z984⟩,⟨(R u40 Z1825 40),Z6118,(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2769,Z3759⟩,⟨⟨(R u88 Z1178 88),Z5253,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2189,Z6548,Z2189,Z2189⟩,Z2970,(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨⟨Z259,(R (R Z4758 u14 14) u78 78),Z259,Z259⟩,⟨Z1420,Z5546,Z1420,Z1420⟩,⟨(R u49 Z2490 49),(R Z6890 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3211⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5072 u14 14) u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1593 93),Z5844,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2644,(R (R Z7704 u64 64) u92 92),Z2644,Z2644⟩,Z3503⟩,⟨⟨(R Z1011 u24 24),(R (R Z5147 u14 14) u78 78),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u40 Z1937 40),(R Z6216 u74 74),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u39 Z2795 39),Z3842⟩,⟨⟨(R u88 Z1235 88),Z5317,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6654,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z2995,(R (R Z4164 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4170 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1240 88),Z5343,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6668,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z3000⟩,⟨⟨Z277,(R (R Z4764 u14 14) u78 78),Z277,Z277⟩,⟨Z1431,Z5569,Z1431,Z1431⟩,⟨(R u49 Z2505 49),(R (R Z6931 u64 64) u75 75),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3242⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5078 u14 14) u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5863,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2649,(R (R Z7726 u64 64) u92 92),Z2649,Z2649⟩,Z3527⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R (R Z5153 u14 14) u78 78),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R Z1971 u104 104),(R Z6244 u75 75),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u39 Z2806 39),Z3855⟩⟩,⟨⟨⟨Z35,Z4198,Z35,Z35⟩,⟨(R u29 Z1260 29),Z5381,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2317 109),(R Z6712 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3043⟩,⟨⟨Z343,Z4811,Z343,Z343⟩,⟨(R u93 Z1487 93),Z5638,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2522,(R (R Z7127 u64 64) u92 92),Z2522,Z2522⟩,Z3302⟩,⟨⟨Z920,(R (R Z5098 u14 14) u78 78),Z920,Z920⟩,⟨Z1712,(R (R Z5988 u68 68) u92 92),Z1712,Z1712⟩,⟨Z2673,(R Z7841 u64 64),Z2673,Z2673⟩,Z3593⟩,⟨⟨(R Z1116 u24 24),(R (R Z5177 u14 14) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u40 (R u39 Z2036 39) 40),(R Z6405 u92 92),(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,(R u40 Z2843 40),Z3885⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4288,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1351,Z5432,Z1351,Z1351⟩,⟨(R u45 Z2337 45),(R Z6801 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z4850,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨(R u29 Z1504 29),Z5702,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2556 113),(R Z7516 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3331⟩,⟨⟨Z957,(R (R Z5117 u14 14) u78 78),Z957,Z957⟩,⟨Z1789,(R Z6060 u92 92),Z1789,Z1789⟩,Z2736,Z3649⟩,⟨⟨Z1161,Z5194,Z1161,Z1161⟩,⟨(R u109 Z2115 109),(R Z6512 u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2927 113),(R (R Z4122 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4576,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1404,Z5516,Z1404,Z1404⟩,⟨(R u45 Z2398 45),(R Z6850 u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5060 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),Z5781,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2605 113),(R Z7604 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3460⟩,⟨⟨Z991,(R (R Z5135 u14 14) u78 78),Z991,Z991⟩,⟨(R u40 Z1837 40),Z6148,(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2776,Z3765⟩,⟨⟨Z1186,Z5267,Z1186,Z1186⟩,⟨(R Z2212 u44 44),(R Z6566 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z2983,(R (R Z4144 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4175 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1244 88),Z5357,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6676,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z3018⟩,⟨⟨(R Z295 u78 78),Z4771,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1469 29),Z5578,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2509 113),(R (R Z6991 u64 64) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3260⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5084 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5868,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2653,(R (R Z7732 u64 64) u92 92),Z2653,Z2653⟩,Z3538⟩,⟨⟨Z1065,(R (R Z5158 u14 14) u78 78),Z1065,Z1065⟩,⟨Z1975,(R Z6272 u75 75),Z1975,Z1975⟩,Z2818,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4216,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1287 93),Z5386,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2321 109),(R (R Z6730 u64 64) u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3048⟩,⟨⟨(R Z350 u103 103),Z4822,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1491 93),Z5646,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2526 49),(R Z7285 u74 74),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3311⟩,⟨⟨Z927,(R (R Z5102 u14 14) u78 78),Z927,Z927⟩,⟨Z1749,(R Z6008 u68 68),Z1749,Z1749⟩,⟨Z2677,(R Z7848 u64 64),Z2677,Z2677⟩,Z3614⟩,⟨⟨(R Z1121 u24 24),(R (R Z5181 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u40 (R u39 Z2040 39) 40),Z6416,(R u40 (R u39 Z2040 39) 40),(R u40 (R u39 Z2040 39) 40)⟩,Z2868,(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4300,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1357 u74 74) u92 92),Z5453,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 Z2361 109),(R Z6812 u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u108 Z3084 108)⟩,⟨⟨Z469,Z4865,Z469,Z469⟩,⟨(R u93 Z1527 93),Z5721,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2575,Z7522,Z2575,Z2575⟩,Z3351⟩,⟨⟨Z968,(R (R Z5122 u14 14) u78 78),Z968,Z968⟩,⟨Z1815,Z6084,Z1815,Z1815⟩,Z2750,Z3719⟩,⟨⟨(R Z1170 u24 24),Z5217,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2128 109),(R Z6520 u92 92),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2942,(R (R Z4127 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4751 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1410 u75 75) u92 92),Z5529,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2424 109),(R Z6872 u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z745 u16 16),(R (R Z5064 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1569 29),Z5802,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2615 113),(R Z7629 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3465⟩,⟨⟨Z998,(R (R Z5139 u14 14) u78 78),Z998,Z998⟩,⟨(R u108 Z1858 108),(R Z6168 u64 64),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2781,Z3797⟩,⟨⟨(R u88 Z1228 88),Z5293,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 Z2270 108),Z6584,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z2988,(R (R Z4151 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4180 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1248 88),Z5362,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R u45 Z2300 45),Z6683,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3030⟩,⟨⟨Z300,Z4790,Z300,Z300⟩,⟨(R u29 Z1474 29),Z5592,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2513 113),(R Z7084 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3292⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5088 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5958 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2661,(R Z7758 u64 64),Z2661,Z2661⟩,Z3566⟩,⟨⟨(R u93 Z1082 93),(R (R Z5162 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 (R u39 Z1987 39) 40),(R Z6284 u75 75),(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,Z2831,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4248,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1309,Z5398,Z1309,Z1309⟩,⟨(R u109 Z2325 109),(R Z6738 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3052⟩,⟨⟨Z354,Z4835,Z354,Z354⟩,⟨(R u93 Z1495 93),Z5670,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2532 49),(R (R (R Z7352 u64 64) u75 75) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3315⟩,⟨⟨Z932,(R (R Z5106 u14 14) u78 78),Z932,Z932⟩,⟨Z1756,(R Z6016 u68 68),Z1756,Z1756⟩,(R u49 Z2682 49),Z3618⟩,⟨⟨(R u88 Z1133 88),(R (R Z5185 u14 14) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u40 Z2044 40),Z6432,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u88 Z2875 88),Z3996⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4422,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1368,Z5476,Z1368,Z1368⟩,⟨(R u45 Z2383 45),(R (R Z6830 u68 68) u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u108 Z3092 108)⟩,⟨⟨Z531,Z4875,Z531,Z531⟩,⟨(R u93 Z1535 93),Z5746,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2579 49),Z7552,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3372⟩,⟨⟨Z979,(R (R Z5126 u14 14) u78 78),Z979,Z979⟩,⟨Z1821,(R Z6098 u64 64),Z1821,Z1821⟩,Z2762,Z3735⟩,⟨⟨Z1174,Z5230,Z1174,Z1174⟩,⟨(R Z2157 u44 44),(R (R Z6530 u64 64) u92 92),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2959,(R (R Z4134 u14 14) u78 78)⟩⟩,⟨⟨⟨Z244,(R (R Z4755 u14 14) u78 78),Z244,Z244⟩,⟨Z1415,Z5537,Z1415,Z1415⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z6885 u75 75),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3207⟩,⟨⟨(R Z776 u75 75),(R (R Z5069 u14 14) u78 78),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u93 Z1590 93),Z5809,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2628,(R Z7694 u92 92),Z2628,Z2628⟩,Z3495⟩,⟨⟨Z1005,(R (R Z5144 u14 14) u78 78),Z1005,Z1005⟩,⟨(R u109 Z1906 109),(R Z6200 u74 74),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2785,Z3823⟩,⟨⟨(R u88 Z1232 88),Z5304,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6598 u64 64),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z2992,(R (R Z4156 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4186 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1252 88),Z5376,(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R u109 Z2313 109),Z6696,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3035⟩,⟨⟨Z314,Z4798,Z314,Z314⟩,⟨(R u29 Z1483 29),Z5606,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2517 113),Z7101,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3297⟩,⟨⟨Z896,(R (R Z5093 u14 14) u78 78),Z896,Z896⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5974 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2666,(R Z7790 u64 64),Z2666,Z2666⟩,Z3581⟩,⟨⟨Z1101,(R (R Z5173 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u40 (R u39 Z2032 39) 40),(R Z6358 u92 92),(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,(R Z2838 u103 103),Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4270,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1323,Z5410,Z1323,Z1323⟩,⟨(R u45 Z2330 45),(R (R Z6770 u68 68) u75 75),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3067⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4842,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1499 93),Z5698,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2552 113),Z7495,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3319⟩,⟨⟨Z941,(R (R Z5111 u14 14) u78 78),Z941,Z941⟩,⟨Z1762,(R (R Z6028 u64 64) u68 68),Z1762,Z1762⟩,(R u113 Z2714 113),Z3633⟩,⟨⟨(R u88 Z1137 88),(R (R Z5189 u14 14) u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u40 Z2048 40),(R Z6448 u64 64),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u88 Z2884 88),Z4030⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4520,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1380,Z5499,Z1380,Z1380⟩,⟨(R u45 Z2394 45),(R Z6839 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z536 u12 12),Z4900,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1555 29),Z5757,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2591 49),(R Z7563 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3412⟩,⟨⟨Z985,(R (R Z5131 u14 14) u78 78),Z985,Z985⟩,⟨Z1828,Z6120,Z1828,Z1828⟩,Z2771,Z3760⟩,⟨⟨(R u88 Z1179 88),Z5255,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2205,Z6550,Z2205,Z2205⟩,Z2973,(R (R Z4139 u14 14) u78 78)⟩⟩,⟨⟨⟨Z263,(R (R Z4759 u14 14) u78 78),Z263,Z263⟩,⟨Z1422,Z5552,Z1422,Z1422⟩,⟨(R u49 Z2492 49),Z6892,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u80 Z811 80),(R (R Z5073 u14 14) u78 78),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1594 93),Z5845,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2645,(R Z7718 u92 92),Z2645,Z2645⟩,Z3505⟩,⟨⟨(R u88 Z1016 88),(R (R Z5148 u14 14) u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u40 Z1940 40),(R Z6220 u74 74),(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2796,Z3845⟩,⟨⟨(R u88 Z1236 88),Z5322,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u108 Z2279 108),Z6656,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z2996,(R (R Z4166 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4171 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1241 88),Z5347,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6670 u64 64),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3005⟩,⟨⟨Z286,(R (R Z4765 u14 14) u78 78),Z286,Z286⟩,⟨(R Z1437 u12 12),Z5572,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u113 Z2506 113),(R Z6948 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3255⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5079 u14 14) u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5864,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2650,(R (R Z7729 u64 64) u92 92),Z2650,Z2650⟩,Z3528⟩,⟨⟨Z1042,(R (R Z5154 u14 14) u78 78),Z1042,Z1042⟩,⟨(R Z1972 u104 104),(R (R Z6252 u75 75) u92 92),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u39 Z2807 39),Z3860⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4200,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1261 29),Z5383,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2318 109),(R Z6713 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3044⟩,⟨⟨Z347,Z4813,Z347,Z347⟩,⟨(R u93 Z1488 93),Z5643,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2523 49),(R Z7162 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3303⟩,⟨⟨Z923,(R (R Z5099 u14 14) u78 78),Z923,Z923⟩,⟨Z1730,(R Z5992 u68 68),Z1730,Z1730⟩,⟨Z2674,(R Z7842 u64 64),Z2674,Z2674⟩,Z3594⟩,⟨⟨(R Z1117 u24 24),(R (R Z5178 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u40 (R u39 Z2037 39) 40),(R Z6406 u92 92),(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,(R u40 Z2846 40),Z3886⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4294,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1354 u74 74) u92 92),Z5438,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u109 Z2357 109),(R (R Z6805 u64 64) u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3079⟩,⟨⟨Z406,Z4852,Z406,Z406⟩,⟨(R u29 Z1505 29),Z5712,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2557 113),(R Z7517 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3333⟩,⟨⟨Z959,(R (R Z5118 u14 14) u78 78),Z959,Z959⟩,⟨(R Z1812 u103 103),Z6064,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2743,Z3708⟩,⟨⟨Z1166,Z5203,Z1166,Z1166⟩,⟨(R u109 Z2116 109),(R Z6514 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2928 113),(R (R Z4123 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4580,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R (R Z1407 u75 75) u92 92),Z5521,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2411 109),(R (R Z6855 u64 64) u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3158⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5061 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),Z5782,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2612 113),(R Z7622 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3462⟩,⟨⟨Z992,(R (R Z5136 u14 14) u78 78),Z992,Z992⟩,⟨(R u108 Z1846 108),Z6150,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2777,Z3773⟩,⟨⟨Z1190,Z5272,Z1190,Z1190⟩,⟨(R u108 Z2223 108),(R Z6568 u64 64),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z2984,(R (R Z4146 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4176 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1245 88),Z5358,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u108 Z2289 108),Z6680,(R u108 Z2289 108),(R u108 Z2289 108)⟩,Z3023⟩,⟨⟨Z296,Z4780,Z296,Z296⟩,⟨(R u29 Z1470 29),Z5579,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2510 113),(R Z7008 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3261⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5085 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5935,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2654,Z7735,Z2654,Z2654⟩,Z3540⟩,⟨⟨(R u93 Z1070 93),(R (R Z5159 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1976 u104 104),(R Z6274 u75 75),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2820,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4220,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1293 93),Z5387,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2322 109),(R Z6734 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3049⟩,⟨⟨(R Z351 u103 103),Z4825,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1492 93),Z5658,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2528 49),(R Z7323 u75 75),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3312⟩,⟨⟨Z929,(R (R Z5103 u14 14) u78 78),Z929,Z929⟩,⟨Z1750,(R Z6010 u68 68),Z1750,Z1750⟩,⟨Z2678,(R Z7852 u64 64),Z2678,Z2678⟩,Z3615⟩,⟨⟨(R u88 Z1122 88),(R (R Z5182 u14 14) u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u40 Z2041 40),Z6426,(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u88 Z2870 88),Z3982⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4304,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1358 u74 74),Z5459,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2363 109),(R Z6813 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u108 Z3086 108)⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4867,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1530 93),Z5737,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2576 49),Z7525,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3352⟩,⟨⟨Z969,(R (R Z5123 u14 14) u78 78),Z969,Z969⟩,⟨(R Z1817 u103 103),Z6088,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2752,Z3722⟩,⟨⟨(R Z1171 u24 24),Z5223,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2133,(R Z6524 u92 92),Z2133,Z2133⟩,Z2946,(R (R Z4130 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4752 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1411 u75 75) u92 92),Z5533,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R Z2433 u103 103),(R (R Z6873 u64 64) u68 68),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3197⟩,⟨⟨(R Z747 u16 16),(R (R Z5066 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1580 93),Z5803,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2616 113),(R Z7632 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3467⟩,⟨⟨Z999,(R (R Z5141 u14 14) u78 78),Z999,Z999⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z6172 u74 74) u75 75),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,Z2782,Z3799⟩,⟨⟨(R u88 Z1229 88),Z5296,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u108 Z2271 108),Z6588,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z2989,(R (R Z4152 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4182 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1249 88),Z5368,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u45 Z2301 45),Z6684,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3031⟩,⟨⟨Z308,Z4794,Z308,Z308⟩,⟨(R u29 Z1475 29),Z5593,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2514 113),Z7089,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3293⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5089 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5960 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2662,Z7761,Z2662,Z2662⟩,Z3572⟩,⟨⟨(R u93 Z1083 93),(R (R Z5163 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1993 39),(R Z6288 u75 75),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R Z2834 u103 103),Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4252,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1316,Z5403,Z1316,Z1316⟩,⟨(R u109 Z2326 109),(R Z6742 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3054⟩,⟨⟨(R u40 Z357 40),Z4836,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u93 Z1496 93),Z5671,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2549 113),(R (R Z7387 u64 64) u75 75),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3316⟩,⟨⟨Z933,(R (R Z5108 u14 14) u78 78),Z933,Z933⟩,⟨Z1759,(R Z6020 u68 68),Z1759,Z1759⟩,(R u49 Z2688 49),Z3619⟩,⟨⟨(R u88 Z1134 88),(R (R Z5186 u14 14) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u40 Z2045 40),Z6436,(R u40 Z2045 40),(R u40 Z2045 40)⟩,Z2877,Z4006⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4458,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,Z5489,Z1369,Z1369⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6833 u68 68) u92 92),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,(R u108 Z3095 108)⟩,⟨⟨(R Z533 u12 12),Z4886,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R Z1552 u78 78),Z5748,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2588 49),(R Z7556 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3373⟩,⟨⟨Z980,(R (R Z5127 u14 14) u78 78),Z980,Z980⟩,⟨Z1822,(R Z6099 u64 64),Z1822,Z1822⟩,Z2763,Z3756⟩,⟨⟨(R u88 Z1175 88),Z5236,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u108 Z2176 108),(R (R Z6532 u64 64) u92 92),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z2962,(R (R Z4135 u14 14) u78 78)⟩⟩,⟨⟨⟨Z247,(R (R Z4756 u14 14) u78 78),Z247,Z247⟩,⟨Z1417,Z5539,Z1417,Z1417⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6887,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3208⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z5070 u14 14) u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1591 93),Z5810,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2640,(R (R Z7696 u64 64) u92 92),Z2640,Z2640⟩,Z3498⟩,⟨⟨Z1009,(R (R Z5145 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1924,(R Z6212 u74 74),Z1924,Z1924⟩,Z2786,Z3829⟩,⟨⟨(R u88 Z1233 88),Z5305,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u108 Z2276 108),(R Z6599 u64 64),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z2993,(R (R Z4162 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4187 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1253 88),Z5377,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R u109 Z2314 109),(R Z6698 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3037⟩,⟨⟨(R u39 Z320 39),Z4802,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1484 93),Z5612,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2518 113),(R Z7106 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3298⟩,⟨⟨Z904,(R (R Z5095 u14 14) u78 78),Z904,Z904⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5978 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2670,Z7792,Z2670,Z2670⟩,Z3585⟩,⟨⟨Z1102,(R (R Z5174 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u40 (R u39 Z2033 39) 40),Z6378,(R u40 (R u39 Z2033 39) 40),(R u40 (R u39 Z2033 39) 40)⟩,(R Z2839 u103 103),Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4276,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1328,Z5411,Z1328,Z1328⟩,⟨(R u45 Z2331 45),(R Z6793 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u80 Z381 80),Z4845,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1500,Z5699,Z1500,Z1500⟩,⟨(R u113 Z2553 113),Z7496,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3320⟩,⟨⟨Z942,(R (R Z5112 u14 14) u78 78),Z942,Z942⟩,⟨Z1763,Z6030,Z1763,Z1763⟩,(R u113 Z2720 113),Z3635⟩,⟨⟨Z1140,(R (R Z5190 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u40 Z2050 40),(R Z6496 u92 92),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R Z2887 u104 104),Z4036⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4538,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1382,Z5500,Z1382,Z1382⟩,⟨(R u45 Z2395 45),(R Z6842 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z537 u12 12),(R (R Z5057 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1556 29),Z5774,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2602 113),(R Z7582 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3417⟩,⟨⟨Z986,(R (R Z5132 u14 14) u78 78),Z986,Z986⟩,⟨(R u40 Z1830 40),(R Z6126 u92 92),(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2772,Z3762⟩,⟨⟨(R u88 Z1180 88),Z5261,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2209,Z6552,Z2209,Z2209⟩,Z2976,(R (R Z4140 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z4761 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1424,Z5554,Z1424,Z1424⟩,⟨(R u49 Z2497 49),Z6895,(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 Z813 80),(R (R Z5074 u14 14) u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1595 93),Z5846,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2646,(R Z7720 u92 92),Z2646,Z2646⟩,Z3506⟩,⟨⟨Z1019,(R (R Z5150 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1943,(R Z6224 u74 74),Z1943,Z1943⟩,(R u39 Z2797 39),Z3849⟩,⟨⟨(R u88 Z1237 88),Z5329,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u108 Z2280 108),Z6658,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z2997,(R (R Z4167 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4172 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1242 88),Z5353,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6672 u64 64),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3006⟩,⟨⟨Z292,(R (R Z4766 u14 14) u78 78),Z292,Z292⟩,⟨(R Z1438 u12 12),Z5574,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u113 Z2507 113),(R Z6960 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3258⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5081 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5866,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2651,(R Z7730 u92 92),Z2651,Z2651⟩,Z3531⟩,⟨⟨(R u29 Z1044 29),(R (R Z5155 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1973 u104 104),(R Z6256 u75 75),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2815,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4204,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1281 93),Z5384,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2319 109),(R (R Z6720 u68 68) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3046⟩,⟨⟨(R Z348 u103 103),Z4814,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1489 93),Z5644,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2524 49),Z7165,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3304⟩,⟨⟨Z924,(R (R Z5100 u14 14) u78 78),Z924,Z924⟩,⟨Z1735,(R Z5996 u68 68),Z1735,Z1735⟩,⟨Z2675,Z7844,Z2675,Z2675⟩,Z3595⟩,⟨⟨(R Z1118 u24 24),(R (R Z5179 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u40 (R u39 Z2038 39) 40),(R Z6408 u92 92),(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,(R u40 Z2852 40),(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4296,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1355 u92 92),Z5441,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2358 109),(R (R Z6807 u68 68) u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3080⟩,⟨⟨(R u1 Z408 1),Z4859,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1507 29),Z5719,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2558 113),(R Z7518 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3335⟩,⟨⟨Z960,(R (R Z5120 u14 14) u78 78),Z960,Z960⟩,⟨(R Z1813 u103 103),Z6080,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2748,Z3716⟩,⟨⟨Z1167,Z5204,Z1167,Z1167⟩,⟨(R u109 Z2121 109),(R Z6516 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2933 113),(R (R Z4124 u14 14) u78 78)⟩⟩,⟨⟨⟨Z194,Z4588,Z194,Z194⟩,⟨(R Z1408 u92 92),Z5522,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2420 109),(R Z6869 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5062 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),Z5797,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2613 113),Z7625,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3463⟩,⟨⟨Z993,(R (R Z5137 u14 14) u78 78),Z993,Z993⟩,⟨Z1847,Z6152,Z1847,Z1847⟩,Z2778,Z3793⟩,⟨⟨Z1193,Z5279,Z1193,Z1193⟩,⟨(R Z2241 u75 75),Z6580,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z2985,(R (R Z4147 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4178 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1246 88),Z5360,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u45 Z2297 45),Z6681,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3026⟩,⟨⟨(R Z297 u78 78),Z4783,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 Z1471 29),Z5580,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2511 113),Z7029,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3263⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5086 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z5954 u68 68),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨Z2659,(R Z7740 u64 64),Z2659,Z2659⟩,Z3542⟩,⟨⟨(R u93 Z1076 93),(R (R Z5160 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 (R u39 Z1983 39) 40),(R Z6276 u75 75),(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,Z2822,Z3873⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4232,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1304,Z5388,Z1304,Z1304⟩,⟨(R u109 Z2323 109),(R Z6735 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3050⟩,⟨⟨(R Z352 u103 103),Z4827,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1493 93),Z5667,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2530 49),(R (R Z7331 u64 64) u75 75),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3313⟩,⟨⟨Z930,(R (R Z5104 u14 14) u78 78),Z930,Z930⟩,⟨Z1752,(R Z6012 u68 68),Z1752,Z1752⟩,Z2679,Z3616⟩,⟨⟨(R u88 Z1124 88),(R (R Z5183 u14 14) u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u40 Z2042 40),Z6428,(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z2871,Z3984⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4308,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5468,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R Z2381 u78 78),(R (R Z6817 u64 64) u68 68),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3089⟩,⟨⟨(R Z483 u12 12),Z4872,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1531 93),Z5744,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2577 49),Z7533,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3357⟩,⟨⟨Z970,(R (R Z5124 u14 14) u78 78),Z970,Z970⟩,⟨Z1818,Z6092,Z1818,Z1818⟩,Z2754,Z3724⟩,⟨⟨(R Z1172 u24 24),Z5226,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2136,(R Z6528 u92 92),Z2136,Z2136⟩,Z2953,(R (R Z4131 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4753 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1412 u75 75),Z5535,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2435,(R Z6876 u68 68),Z2435,Z2435⟩,Z3205⟩,⟨⟨(R Z748 u16 16),(R (R Z5067 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1581 93),Z5807,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2617 113),(R Z7688 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3488⟩,⟨⟨Z1003,(R (R Z5142 u14 14) u78 78),Z1003,Z1003⟩,⟨(R u45 Z1880 45),(R Z6184 u74 74),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2783,Z3800⟩,⟨⟨(R u88 Z1230 88),Z5302,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6592,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z2990,(R (R Z4154 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4183 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1250 88),Z5373,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R u45 Z2304 45),(R Z6688 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3032⟩,⟨⟨(R u39 Z309 39),Z4795,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u29 Z1476 29),Z5603,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2515 113),(R Z7094 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3294⟩,⟨⟨Z883,(R (R Z5090 u14 14) u78 78),Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5964 u68 68) u74 74),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2664,(R Z7786 u64 64),Z2664,Z2664⟩,Z3575⟩,⟨⟨Z1091,(R (R Z5164 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u39 Z1996 39),(R (R Z6292 u64 64) u75 75),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z2836 u103 103),Z3877⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4254,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1321,Z5408,Z1321,Z1321⟩,⟨(R u109 Z2328 109),(R (R Z6747 u64 64) u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3056⟩,⟨⟨(R u40 Z360 40),Z4839,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u93 Z1497 93),Z5675,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2550 113),(R Z7390 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3317⟩,⟨⟨Z934,(R (R Z5109 u14 14) u78 78),Z934,Z934⟩,⟨Z1760,(R Z6024 u68 68),Z1760,Z1760⟩,(R u113 Z2708 113),Z3620⟩,⟨⟨(R u88 Z1135 88),(R (R Z5187 u14 14) u78 78),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u40 Z2046 40),Z6440,(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u88 Z2879 88),Z4012⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4496,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1370,Z5494,Z1370,Z1370⟩,⟨(R u45 Z2385 45),(R (R Z6834 u68 68) u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3100 u92 92)⟩,⟨⟨(R Z534 u12 12),Z4888,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1553,Z5755,Z1553,Z1553⟩,⟨(R u49 Z2589 49),Z7559,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3378⟩,⟨⟨Z983,(R (R Z5128 u14 14) u78 78),Z983,Z983⟩,⟨(R u40 Z1824 40),(R Z6100 u64 64),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2768,Z3758⟩,⟨⟨(R u88 Z1177 88),Z5242,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z2187 u74 74),Z6536,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z2965,(R (R Z4136 u14 14) u78 78)⟩⟩,⟨⟨⟨Z250,(R (R Z4757 u14 14) u78 78),Z250,Z250⟩,⟨Z1418,Z5541,Z1418,Z1418⟩,⟨(R u108 (R u80 Z2480 80) 108),Z6888,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3209⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5071 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1592 93),Z5843,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2642,(R Z7699 u92 92),Z2642,Z2642⟩,Z3500⟩,⟨⟨(R Z1010 u24 24),(R (R Z5146 u14 14) u78 78),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u40 Z1936 40),(R Z6214 u74 74),(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z2787,Z3830⟩,⟨⟨(R u88 Z1234 88),Z5306,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z6600 u64 64),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z2994,(R (R Z4163 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4188 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1254,Z5379,Z1254,Z1254⟩,⟨(R u109 Z2315 109),(R Z6700 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3038⟩,⟨⟨Z334,Z4808,Z334,Z334⟩,⟨(R u93 Z1485 93),Z5620,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2519 113),(R Z7118 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3299⟩,⟨⟨Z906,(R (R Z5096 u14 14) u78 78),Z906,Z906⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5980 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2671,(R Z7796 u64 64),Z2671,Z2671⟩,Z3589⟩,⟨⟨Z1112,(R (R Z5175 u14 14) u78 78),Z1112,Z1112⟩,⟨(R u40 (R u39 Z2034 39) 40),Z6382,(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,Z2840,Z3883⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4277,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1329,Z5412,Z1329,Z1329⟩,⟨(R u45 Z2332 45),(R (R Z6795 u68 68) u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u88 Z382 88),Z4846,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u29 Z1501 29),Z5700,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2554 113),(R Z7500 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3324⟩,⟨⟨Z943,(R (R Z5113 u14 14) u78 78),Z943,Z943⟩,⟨Z1765,(R Z6036 u74 74),Z1765,Z1765⟩,Z2731,Z3641⟩,⟨⟨Z1146,(R (R Z5191 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u45 Z2084 45),(R Z6500 u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u49 Z2895 49),Z4046⟩⟩,⟨⟨⟨Z164,Z4564,Z164,Z164⟩,⟨Z1383,Z5501,Z1383,Z1383⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6846 u68 68),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z618,(R (R Z5058 u14 14) u78 78),Z618,Z618⟩,⟨(R u29 Z1557 29),Z5779,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2603 113),(R Z7583 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3422⟩,⟨⟨Z988,(R (R Z5133 u14 14) u78 78),Z988,Z988⟩,⟨(R u40 Z1831 40),Z6132,(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2774,Z3763⟩,⟨⟨(R u88 Z1181 88),Z5263,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z2210 u44 44),Z6556,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z2978,(R (R Z4142 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z4762 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1426,Z5556,Z1426,Z1426⟩,⟨(R u49 Z2500 49),Z6899,(R u49 Z2500 49),(R u49 Z2500 49)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z5076 u14 14) u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1606,Z5853,Z1606,Z1606⟩,⟨Z2647,(R (R Z7722 u64 64) u92 92),Z2647,Z2647⟩,Z3512⟩,⟨⟨(R u88 Z1022 88),(R (R Z5151 u14 14) u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1956,(R Z6228 u74 74),Z1956,Z1956⟩,(R u39 Z2803 39),Z3850⟩,⟨⟨(R u88 Z1238 88),Z5335,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6660,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z2998,(R (R Z4168 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23443 ok23443)
