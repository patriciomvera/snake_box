import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s31918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 122606218043535) (lf 8855392004271011168284) (lf 122606218043535) (lf 122606218043535)) (node (lf 11806492703664705601584) (lf 1130511268005314572) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1990891) (lf 90169349013516) (lf 1990891) (lf 1990891))) (node (node (lf 110511187435657) (lf 3309941) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915728511141) (lf 7822284272944942678060) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012101) (lf 16845766704) (lf 15638012101) (lf 15638012101)) (node (lf 62129722712141) (lf 91270471270436) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 44531361882121) (lf 105562780467216) (lf 44531361882121) (lf 44531361882121)) (node (lf 1482805) (lf 7896107283534492270646) (lf 1482805) (lf 1482805)) (node (lf 1080987069898653896) (lf 138000521494576) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1085498367919390896) (lf 8707655926492527198244) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 87421443301523) (lf 116558433779736) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526455) (lf 1736788) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 8781316786604770230280) (lf 1827037) (lf 1827037)) (node (lf 70927023611969) (lf 1071964472044535876) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 2483134469) (lf 2483134469)) (node (lf 125356406513796) (lf 7084369466302363254814) (lf 125356406513796) (lf 125356406513796)) (node (lf 11953940565910847266820) (lf 828747553117241358) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16443613413) (lf 8707908115977032499214) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143965709) (lf 6346364587667236257808) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040468651) (lf 1409068) (lf 16040468651) (lf 16040468651)) (node (lf 44535388921925) (lf 16846340214) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080994218401956012) (lf 108863462883376) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 792713258540826760) (lf 8855391997673941401616) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 134702591025317) (lf 139650191573046) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879364) (lf 1130512371275055172) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443662549) (lf 8707908129171172032550) (lf 16443662549) (lf 16443662549))) (node (node (lf 7895918115861830975622) (lf 8855148809891132719132) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548443) (lf 139653010145376) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 127552476479496) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 1062977063999078504) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 7046897703) (lf 8855355976573503766558) (lf 7046897703) (lf 7046897703)) (node (lf 12027736550504451858438) (lf 882790749048438804) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 6912794663) (lf 8707655917696434176020) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479126669) (lf 8855139796094808195088) (lf 112710479126669) (lf 112710479126669)) (node (lf 1071961176328683662) (lf 8265006135112823734324) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 130306960629957) (lf 1130500274633703462) (lf 130306960629957) (lf 130306960629957)) (node (lf 70926084202605) (lf 114362363281476) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 29139004497941) (lf 7084261376612771282968) (lf 29139004497941) (lf 29139004497941)) (node (lf 93694038668630720082395158) (lf 8855401031261475225664) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16577650899) (lf 1130533262130511942) (lf 16577650899) (lf 16577650899)) (node (lf 16577880247) (lf 8707908134668730171440) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893333) (lf 7896017197248293535772) (lf 10268893333) (lf 10268893333)) (node (lf 4362575901) (lf 1130504670667014152) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 7305703361494888349704) (lf 6510338079) (lf 6510338079)) (lf 3277077))) (node (node (node (lf 13355835527) (lf 3178861) (lf 13355835527) (lf 13355835527)) (node (lf 11611234443) (lf 7527082324569524437036) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 1130500273559961622) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145191) (lf 130851950936086) (lf 16175145191) (lf 16175145191))) (node (node (lf 87420906365067) (lf 94567664025616) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174817457) (lf 139650057355316) (lf 16174817457) (lf 16174817457)) (node (lf 53331750363153) (lf 828759098861748272) (lf 53331750363153) (lf 53331750363153)) (node (lf 70926084153393) (lf 13959692368) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 99516339626117) (lf 98966247473176) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 8855401035659521736776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843413) (lf 138004548026476) (lf 1843413) (lf 1843413)) (node (lf 1908921) (lf 936849886153408568) (lf 1908921) (lf 1908921))) (node (node (lf 10478020865789331144716) (lf 7527172387765978988572) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341855) (lf 85221279006728) (lf 8523341855) (lf 8523341855)) (node (lf 1585337444088905808) (lf 882780302345797640) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3162407)))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 1138821) (lf 1138821)) (node (lf 999903581552459918) (lf 131951865233436) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 869299194305118384) (lf 1044920335097200652) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852597349) (lf 135249326424076) (lf 7852597349) (lf 7852597349))) (node (node (lf 900803497552822404) (lf 3449251) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304007577741) (lf 7527172396562072010796) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399305) (lf 16845930564) (lf 14027399305) (lf 14027399305)) (node (lf 13429734148749316948012) (lf 114360215797796) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 10035389090457605750792) (lf 8855337954478412857360) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64325255864341) (lf 112162400469046) (lf 64325255864341) (lf 64325255864341)) (node (lf 1080987069898621072) (lf 1130512370469748792) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7986913395) (lf 8560181053094384680996) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985504407) (lf 8855392002071987912728) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622745) (lf 139652339056726) (lf 12416622745) (lf 12416622745)) (node (lf 1810587) (lf 7231799291609604079624) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 9076734941847163109446) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 4630814725) (lf 4630814725)) (node (lf 12282290311) (lf 8855256897381701435422) (lf 12282290311) (lf 12282290311)) (node (lf 125908377247941) (lf 936833944174329870) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 90169885884436) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000833945388945089052676) (lf 7526956208386795044880) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468623) (lf 9371900847131911159852) (lf 16040468623) (lf 16040468623)) (node (lf 59928820162573) (lf 792723704772952100) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503584177088541573222) (lf 130853695766576) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 936845489248256136) (lf 9372026932528314974224) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702322458773) (lf 112163071557696) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916693) (lf 1130531062973005892) (lf 14295916693) (lf 14295916693)) (node (lf 16443547829) (lf 7305793455477668479024) (lf 16443547829) (lf 16443547829))) (node (node (lf 7896026205551422750854) (lf 6715389547731715719196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 698136016694919176) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 135249057988616) (lf 6241820701) (lf 6241820701)) (lf 3244301))) (node (node (node (lf 4764803079) (lf 3473761) (lf 4764803079) (lf 4764803079)) (node (lf 7046832165) (lf 131951999451166) (lf 7046832165) (lf 7046832165)) (node (lf 1035945575462789254) (lf 936833944576983060) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638257831) (lf 7305793440084505690132) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835717) (lf 6715326490739862650896) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703085) (lf 7527172400960118521908) (lf 7583703085) (lf 7583703085)) (node (lf 8117504253868195217548) (lf 1130511269750145062) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913489) (lf 135253084520516) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801187861) (lf 86871619387416) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091751) (lf 131954281152576) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577650887) (lf 138001997889606) (lf 16577650887) (lf 16577650887)) (node (lf 16577781975) (lf 8781713125362212110384) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094446217) (lf 7084369465202851627036) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559221) (lf 1130512367248523272) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 792708309798223880) (lf 15101321431) (lf 15101321431)) (lf 3473689))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417261) (lf 8855247897879028072492) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 1130511268676403222) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388489) (lf 6789140491931134230550) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671497359) (lf 98965710602256) (lf 10671497359) (lf 10671497359)) (node (lf 132503030833297) (lf 117659824472116) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396644407632368042000) (lf 1130512369932877872) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507192107217) (lf 15570305128) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6641530511650192507012) (lf 100065759117336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 139651399532616) (lf 31339772813337) (lf 31339772813337)) (node (lf 1745049) (lf 138005084897396) (lf 1745049) (lf 1745049)) (node (lf 2056435) (lf 8560181070686570725444) (lf 2056435) (lf 2056435))) (node (node (lf 85837127663780156267462668) (lf 9371846795140289593372) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114341567) (lf 1130484879725854732) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 9076689871766028861448) (lf 843877) (lf 843877)) (lf 3195179)))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 55528894275589) (lf 7084324430306089467934) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115490054320) (lf 1071941932861472780) (lf 106115490054320) (lf 106115490054320)) (node (lf 7315693637) (lf 8560226075896518934540) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 7822338316140471222316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 16846028880) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 11006902308) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697059469) (lf 112159850332176) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716973740197) (lf 1490998) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309199059) (lf 1130531062167699512) (lf 16309199059) (lf 16309199059)) (node (lf 16309182643) (lf 6789194543922755797030) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985488019) (lf 9372026936926361485336) (lf 100615985488019) (lf 100615985488019)) (node (lf 499763) (lf 2080894) (lf 499763) (lf 499763)) (node (lf 1826971) (lf 9076473698983914684424) (lf 1826971) (lf 1826971)) (node (lf 3318163) (lf 1044943973791891526) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (node (lf 3288653861) (lf 105563719991326) (lf 3288653861) (lf 3288653861)) (node (lf 1026932878649892996) (lf 137998239793166) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449944167) (lf 108861583835156) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743115) (lf 83572547584016) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819161231) (lf 139649520484396) (lf 12819161231) (lf 12819161231)) (node (lf 114912724082829) (lf 1130512369127571492) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735783) (lf 108863999754296) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 7084252369413516525592) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 9371864829330008408128) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295802005) (lf 1098986071620747332) (lf 14295802005) (lf 14295802005)) (node (lf 2023543) (lf 8781532981377116962864) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 8855211860285916020764) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056371) (lf 10402988040) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 738665114269679624) (lf 15101304989) (lf 15101304989)) (lf 3326223))) (node (node (node (lf 4764917767) (lf 3162467) (lf 4764917767) (lf 4764917767)) (node (lf 3825606665) (lf 8855401012569777553438) (lf 3825606665) (lf 3825606665)) (node (lf 57729259987013) (lf 1071941933398343700) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 8560226080294565445652) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046280383705464964) (lf 86871082516496) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477585) (lf 7822338320538517733428) (lf 4362477585) (lf 4362477585)) (node (lf 8707854109071898083468) (lf 1044926383417786406) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856716849) (lf 129755660517446) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516339626131) (lf 7822194189957278826520) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 7822338331533634011208) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 1130533264412213352) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372058511608756486326) (lf 7305793459875714990136) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 828746454143238280) (lf 9371765730346996776988) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058205) (lf 1130531058946473992) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 8560117987306438590472) (lf 14967038111) (lf 14967038111)) (lf 3473693))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416781) (lf 100067101294636) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035271) (lf 1130533258909286422) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 7674674279463350894614) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 9371756716550672252944) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 139650057355316) (lf 3691421747) (lf 3691421747)) (node (lf 114912724066449) (lf 1130533260654116912) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507191877809) (lf 135255903092846) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7822230220957683957892) (lf 8855301930079440338968) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543157) (lf 139651667968076) (lf 4362543157) (lf 4362543157)) (node (lf 1646745) (lf 5460875831733246869512) (lf 1646745) (lf 1646745)) (node (lf 115457138711704186097745982) (lf 8560226106682844512324) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 990878240020267148) (lf 8855355975473992138780) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564831) (lf 738675560435449868) (lf 1564831) (lf 1564831)) (node (lf 942183) (lf 8781587002582412951560) (lf 942183) (lf 942183)) (lf 3506477)))) (node (node (node (node (lf 1409359877) (lf 3162439) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 6715425577628246376478) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412128261) (lf 1130538755796418572) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 96766553096206) (lf 15906709733) (lf 15906709733))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 116559775957036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 16846258284) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 135251071254566) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 97316510998665) (lf 123154966773776) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702322573477) (lf 8855401025763917086774) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309182611) (lf 1107986673805738040) (lf 16309182611) (lf 16309182611)) (node (lf 1675403390463279156) (lf 8560118003799113007142) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 118208171532423) (lf 7084261378811794538524) (lf 118208171532423) (lf 118208171532423)) (node (lf 94905178124558540946620442) (lf 131955757547606) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056395) (lf 101164197019656) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 1044949471350030416) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 3825606695) (lf 7896107270340352737310) (lf 3825606695) (lf 3825606695)) (node (lf 56630687899719) (lf 747682760227078164) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986864231) (lf 135249863294996) (lf 7986864231) (lf 7986864231))) (node (node (lf 86321394720901) (lf 6641530507245635469328) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176731369638) (lf 9371765743541136310324) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 130306155323589) (lf 1107975678689460260) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 130854232637496) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 9371648634557661675544) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 1572928) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003799) (lf 138001863671876) (lf 65426781003799) (lf 65426781003799)) (node (lf 13798732086116386390102) (lf 8781541988576371720240) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1261038683667218452) (lf 7084360458003596869660) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9224227824150015983770) (lf 1130494775062216712) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1008927826794610844) (lf 8707610875103090622472) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3457297))) (node (node (node (lf 11208302727) (lf 3178857) (lf 11208302727) (lf 11208302727)) (node (lf 10920940896786848186376) (lf 9372026940224896368670) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 57729259986953) (lf 738675561106538518) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 108861718052886) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 6641602564839673528336) (lf 1171471) (lf 1171471)) (node (lf 12953460909) (lf 117659824472116) (lf 12953460909) (lf 12953460909)) (node (lf 44535388905489) (lf 1098969578946330662) (lf 44535388905489) (lf 44535388905489)) (node (lf 70926084186193) (lf 127557308317776) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 99516339658901) (lf 7084360455804573614104) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925158) (lf 131954818023496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843415) (lf 1130538761970434152) (lf 1843415) (lf 1843415)) (node (lf 2023609) (lf 882806690624864312) (lf 2023609) (lf 2023609))) (node (node (lf 1302683) (lf 7896071240443822080028) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 1098963530357309448) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348688) (lf 7674728314962298044424) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440927))) (node (node (node (lf 84122371432583) (lf 3178869) (lf 84122371432583) (lf 84122371432583)) (node (lf 90673421238059478307602444) (lf 9371765739143089799212) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128106595147913) (lf 11007123492) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 7674737329858134196246) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854089) (lf 100065222246416) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282388627) (lf 7896071254737473241142) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353737) (lf 1130537658700693552) (lf 132506252353737) (lf 132506252353737)) (node (lf 132506789224625) (lf 16509829238) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 47830836387863) (lf 109961363914776) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288719541) (lf 9371909871923351961676) (lf 106115288719541) (lf 106115288719541)) (node (lf 761931) (lf 7231790284410349322248) (lf 761931) (lf 761931)) (node (lf 1148555359906676926) (lf 936856483223175236) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1302559) (lf 131951865233436) (lf 1302559) (lf 1302559)) (node (lf 70922862534705) (lf 1130500272888872972) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925349) (lf 9076842994153359736840) (lf 1925349) (lf 1925349)) (lf 3359031))))) (node (node (node (node (node (lf 90119) (lf 3375425) (lf 90119) (lf 90119)) (node (lf 855771350710796430) (lf 116558702215196) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806492703664705568816) (lf 891797947766325260) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 133056612319460) (lf 96766418878476) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 684626317392527492) (lf 3162487) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390243469) (lf 7896071249239915102252) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490495625) (lf 12349300792) (lf 13490495625) (lf 13490495625)) (node (lf 62129722466349) (lf 96768029491236) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44533509398541) (lf 9371810759746200797200) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339638579221) (lf 109963377180726) (lf 31339638579221) (lf 31339638579221)) (node (lf 1008921229187940496) (lf 882806692436803640) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1085498367650955440) (lf 792723702961012772) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 100615582834835) (lf 131951596797976) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639129) (lf 139652204838996) (lf 12416639129) (lf 12416639129)) (node (lf 1810643) (lf 9076464691784659927048) (lf 1810643) (lf 1810643)) (node (lf 70926084087873) (lf 8560226107782356140102) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682631049348) (lf 7379517371482252951582) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953940565911115702276) (lf 882790748645785614) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15906676933) (lf 82473304375316) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217707533) (lf 6641512492847125954576) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819243175) (lf 139649520484396) (lf 12819243175) (lf 12819243175)) (node (lf 42336231399437) (lf 1269888) (lf 42336231399437) (lf 42336231399437)) (node (lf 1067481769849749676) (lf 114361021104176) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 936828446616682632) (lf 116557896908816) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025301) (lf 109964048269376) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544200348022960848916) (lf 936856485035114564) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16443662517) (lf 1044926381605847078) (lf 16443662517) (lf 16443662517))) (node (node (lf 7896026205551489900690) (lf 86871887822876) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056381) (lf 139654083887216) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 129751499767816) (lf 6510321741) (lf 6510321741)) (node (lf 3326217) (lf 1071984263253835880) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 1006706695) (lf 1006706695)) (node (lf 7046750217) (lf 112160789856286) (lf 7046750217) (lf 7046750217)) (node (lf 126458200129735) (lf 1130511268542185492) (lf 126458200129735) (lf 126458200129735)) (node (lf 16040927463) (lf 7231952420594004721684) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552868493) (lf 85771570872336) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 8855301945472603127860) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 828753601303609382) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946257) (lf 127556503011396) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46731190542357) (lf 7526983234382605828120) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 117660629778496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134423) (lf 1130534361642156102) (lf 14430134423) (lf 14430134423)) (node (lf 17114783975) (lf 8781695110963702595632) (lf 17114783975) (lf 17114783975))) (node (node (lf 101715094462601) (lf 8855247889082935050268) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074925) (lf 882790748243132424) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 7674638242969750470664) (lf 8523604055) (lf 8523604055)) (lf 3375385))) (node (node (node (lf 11208417415) (lf 3195245) (lf 11208417415) (lf 11208417415)) (node (lf 15772000427) (lf 98967589650476) (lf 15772000427) (lf 15772000427)) (node (lf 12101532526851584983048) (lf 828747553654112278) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 132506789404873) (lf 135249997512726) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956875) (lf 9371720687753653223440) (lf 9731956875) (lf 9731956875)) (node (lf 16174686353) (lf 7896161325630509187124) (lf 16174686353) (lf 16174686353)) (node (lf 62127843385361) (lf 1130504673351368752) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129454063665) (lf 129757942218856) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117108525670533) (lf 7084369463003828371480) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 117661166649416) (lf 1515577) (lf 1515577)) (node (lf 15101239449) (lf 1099009161364930670) (lf 15101239449) (lf 15101239449)) (node (lf 135256306679992) (lf 8707908139066776682552) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10478164980977407000588) (lf 109961632350236) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575607) (lf 137997837139976) (lf 12953575607) (lf 12953575607)) (node (lf 15101321425) (lf 7674737322161552801800) (lf 15101321425) (lf 15101321425)) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 8191210140077751713934) (lf 9372026939125384740892) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115624304824) (lf 1130531059214909452) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258181) (lf 9396289548) (lf 7047258181) (lf 7047258181))) (node (node (lf 900803498022609030) (lf 3187075) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 103915460010125) (lf 109962706092076) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035209) (lf 13288824902) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429734148748914294828) (lf 127554355527716) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 10035389090457605734408) (lf 109960827043856) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64325524299797) (lf 9371864823832450269238) (lf 64325524299797) (lf 64325524299797)) (node (lf 8855446076609772716176) (lf 936849887965347896) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16443662547) (lf 8707908128071660404772) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171548823) (lf 116558433779736) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526425) (lf 1835104) (lf 12953526425) (lf 12953526425)) (node (lf 1827027) (lf 7305586267904576503816) (lf 1827027) (lf 1827027)) (node (lf 3219847) (lf 936857582734803014) (lf 3219847) (lf 3219847)))) (node (node (node (lf 78582687194285503361908741) (lf 3211601) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 15503646887) (lf 100066161770526) (lf 15503646887) (lf 15503646887)) (node (lf 117111747289221) (lf 1044920335231418382) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 96766955749396) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017446539126980612) (lf 83572547584016) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11476983951) (lf 117659287601196) (lf 11476983951) (lf 11476983951)) (node (lf 59928551661581) (lf 828752501791981604) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648379043718709350) (lf 135251742343216) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 936845489248239752) (lf 139647641436176) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 6936804533563976614036) (lf 7822338327135587500096) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 1130533261996294212) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443416757) (lf 7674728336952530599984) (lf 16443416757) (lf 16443416757))) (node (node (lf 1253401) (lf 7527046286976412385308) (lf 1253401) (lf 1253401)) (node (lf 2056383) (lf 1130484879457419272) (lf 2056383) (lf 2056383)) (node (lf 6241755165) (lf 9127854088) (lf 6241755165) (lf 6241755165)) (lf 3293453))) (node (node (node (lf 1543626759) (lf 3490145) (lf 1543626759) (lf 1543626759)) (node (lf 3825508361) (lf 1294366) (lf 3825508361) (lf 3825508361)) (node (lf 126458200121478) (lf 1044920335634071572) (lf 126458200121478) (lf 126458200121478)) (node (lf 16577847527) (lf 9076680871163843870740) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552966797) (lf 7084261372214724771856) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605713) (lf 7822320306140008218676) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707800064226900869260) (lf 891803996086911014) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856913457) (lf 13154385988) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 83418980840614172431630340) (lf 9371657641756916432920) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 9372026958916594040896) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430036119) (lf 1044949473161969744) (lf 14430036119) (lf 14430036119)) (node (lf 16577781943) (lf 9003074054247129382960) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876937) (lf 100066027552796) (lf 10268876937) (lf 10268876937)) (node (lf 12953559213) (lf 936833943771676680) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 7231952413996934955016) (lf 17114603743) (lf 17114603743)) (lf 3375389))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 98967589650476) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147973) (lf 891797948437413910) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 8560027923010472411158) (lf 15638241481) (lf 15638241481))) (node (node (lf 10671480971) (lf 7822230214356251344912) (lf 10671480971) (lf 10671480971)) (node (lf 132504104607889) (lf 9371909858729212428340) (lf 132504104607889) (lf 132504104607889)) (node (lf 12396716465226405969936) (lf 1130517867491098672) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507192107185) (lf 130857722298476) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7822122132367603810436) (lf 100065759117336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543159) (lf 116561923440716) (lf 4362543159) (lf 4362543159)) (node (lf 1843401) (lf 138005219115126) (lf 1843401) (lf 1843401)) (node (lf 2056427) (lf 8707755023276515573828) (lf 2056427) (lf 2056427))) (node (node (lf 103914386137229) (lf 112160655638556) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564855) (lf 698140415009931276) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 891787501600555016) (lf 876645) (lf 876645)) (lf 3309867)))) (node (node (node (node (lf 80273610948740) (lf 3227973) (lf 80273610948740) (lf 80273610948740)) (node (lf 10773348927599370608644) (lf 8855211861385427648542) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1613893) (lf 1130534357749841932) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 8707800028486463782924) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 7896125292435443646508) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7181279307) (lf 15570526312) (lf 7181279307) (lf 7181279307)) (node (lf 132507057823949) (lf 96768163708966) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 97316511015049) (lf 9371864802941729341456) (lf 97316511015049) (lf 97316511015049)) (node (lf 101716973740181) (lf 139650191573046) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916691) (lf 1130533261190987832) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056519836713138) (lf 7674638259462424887334) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171532435) (lf 139648178307096) (lf 118208171532435) (lf 118208171532435)) (node (lf 499755) (lf 117661971955796) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 90169080578056) (lf 1728715) (lf 1728715)) (node (lf 3350935) (lf 1071965571556163654) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3473749) (lf 13221568645) (lf 13221568645)) (node (lf 3825524773) (lf 7896071241543333707806) (lf 3825524773) (lf 3825524773)) (node (lf 1026937276696404100) (lf 10403086356) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7986815079) (lf 114359142055956) (lf 7986815079) (lf 7986815079))) (node (node (lf 112709673787531) (lf 9371630615761105649680) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040583335) (lf 7084369478396991160372) (lf 16040583335) (lf 16040583335)) (node (lf 130305886871749) (lf 1044925283906158628) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194343) (lf 114361557975096) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 7379400274593406222360) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 116561118134336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 1130537660042870852) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975260759) (lf 882802292578353200) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 31337759285257) (lf 94568469331996) (lf 31337759285257) (lf 31337759285257)) (node (lf 1400987) (lf 16845438984) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 6494001586253917896712) (lf 14832804045) (lf 14832804045)) (lf 3375377))) (node (node (node (lf 4765048839) (lf 3195235) (lf 4765048839) (lf 4765048839)) (node (lf 7046897713) (lf 117658348077086) (lf 7046897713) (lf 7046897713)) (node (lf 40136939708425) (lf 137998642446356) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 8707908119275567382548) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046286980976582794) (lf 8855148803294062952464) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7583834161) (lf 7896125296833490157620) (lf 7583834161) (lf 7583834161)) (node (lf 1712209) (lf 1130531060959739942) (lf 1712209) (lf 1712209)) (node (lf 70926084186217) (lf 130855172161606) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 117108525670547) (lf 8855211858086892765208) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642742935) (lf 8855355999663247949896) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 1071984265065775208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023669) (lf 7674728341350577111096) (lf 2023669) (lf 2023669))) (node (node (lf 237595) (lf 7527136358968959959068) (lf 237595) (lf 237595)) (node (lf 12684992669) (lf 1130533257969762312) (lf 12684992669) (lf 12684992669)) (node (lf 17114587295) (lf 8707691939896383438856) (lf 17114587295) (lf 17114587295)) (lf 3522845))) (node (node (node (lf 4899086345) (lf 3309935) (lf 4899086345) (lf 4899086345)) (node (lf 59926403915789) (lf 7822239236948668891180) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 1071941933532561430) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 7305793441184017317910) (lf 7449976939) (lf 7449976939))) (node (node (lf 9346855575561) (lf 7084369458605781860368) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282405043) (lf 7379562420672666271798) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353741) (lf 1071953478740197424) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 15972958318) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7822230220957885309060) (lf 105563317338136) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953542169) (lf 8855392030659290234956) (lf 35737953542169) (lf 35737953542169)) (node (lf 1008923978503880856) (lf 78074452492296) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 115457101795695841518534718) (lf 8707800059272789360708) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 990895282651873428) (lf 112160655638556) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2089151) (lf 747682759690207244) (lf 2089151) (lf 2089151)) (node (lf 942187) (lf 9076734907762302648328) (lf 942187) (lf 942187)) (lf 3391797)))) (node (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (node (lf 98967590576260) (lf 98966650126366) (lf 98967590576260) (lf 98967590576260)) (node (lf 55530505150469) (lf 137998105575436) (lf 55530505150469) (lf 55530505150469)) (node (lf 16443580645) (lf 114358739402766) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 117659287601196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 16846274670) (lf 13758980235) (lf 13758980235)) (node (lf 1080994218402152652) (lf 11141120038) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 114908697043081) (lf 131951059927056) (lf 114908697043081) (lf 114908697043081)) (node (lf 103916265447589) (lf 117659958689846) (lf 103916265447589) (lf 103916265447589)) (node (lf 1089988771796639890) (lf 101165472677944) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1675403390463148084) (lf 8707691956389057855526) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 118209782210711) (lf 7379409283991684235292) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 9372026971011221946454) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 107761266884616) (lf 1663131) (lf 1663131)) (node (lf 3547567) (lf 1062963869859545168) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (node (lf 3288653833) (lf 109961766567966) (lf 3288653833) (lf 3288653833)) (node (lf 47833655336967) (lf 1130494775867523092) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449927751) (lf 9933160468) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743109) (lf 7084252365015470014480) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071953479747289230) (lf 105565196386356) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912724033677) (lf 90170356400164) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788374758) (lf 135252279214136) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1220629) (lf 6346391613663047041048) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 139650862661696) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 1130517868967493702) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798700558169410289718) (lf 891809491833110576) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1261038683667218440) (lf 7379508363183486566428) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1548349) (lf 792718755695558664) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 747672313524437000) (lf 1826911) (lf 1826911)) (lf 3490065))) (node (node (node (lf 13355786375) (lf 3211625) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 139648580960286) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 747682760361295894) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258185) (lf 114359276273686) (lf 7047258185) (lf 7047258185))) (node (node (lf 17043571204107) (lf 7527046280379342618640) (lf 17043571204107) (lf 17043571204107)) (node (lf 11879686289) (lf 123157382692916) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192781) (lf 1130537658029604902) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084186161) (lf 129756331606096) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 117108525703317) (lf 7379508360984463310872) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925142) (lf 1638472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101255833) (lf 138004279591016) (lf 15101255833) (lf 15101255833)) (node (lf 2007273) (lf 7674737348549831868472) (lf 2007273) (lf 2007273))) (node (node (lf 1269907) (lf 8855301932278463594524) (lf 1269907) (lf 1269907)) (node (lf 8523358271) (lf 1130537656016338952) (lf 8523358271) (lf 8523358271)) (node (lf 1585337444088922204) (lf 8560172030501967134728) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3490079))) (node (node (node (lf 110510650499207) (lf 3195253) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318390292621) (lf 7379562415175108132908) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399365) (lf 11141341222) (lf 14027399365) (lf 14027399365)) (node (lf 15772246187) (lf 8560181045397803286550) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361898505) (lf 9371765723749927010320) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308953267) (lf 8855301946572114755638) (lf 16308953267) (lf 16308953267)) (node (lf 123709085524113) (lf 1107982275759226928) (lf 123709085524113) (lf 123709085524113)) (node (lf 1085498367919587536) (lf 6494001601647080685604) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 47832447000599) (lf 9371846792941266337816) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107974297) (lf 131955086458956) (lf 101717107974297) (lf 101717107974297)) (node (lf 778315) (lf 7305577260705321746440) (lf 778315) (lf 778315)) (node (lf 9408965512754617893054) (lf 8707908145663846449220) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960965571011592206) (lf 1277980) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11806208975238779568176) (lf 828747552983023628) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 1044909888931430408) (lf 1990885) (lf 1990885)) (lf 3424567))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3408193) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 999886538786652302) (lf 117658213859356) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806492703664571351088) (lf 1130512367516958732) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1876069) (lf 114358605185036) (lf 1876069) (lf 1876069))) (node (node (lf 7379382255801213173892) (lf 3211639) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304007577765) (lf 105564659515436) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 16845832248) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429734148749317144652) (lf 101166076067876) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 44533509398537) (lf 109960827043856) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638464533) (lf 112162400469046) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080978823225868432) (lf 1130511270958104632) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1085497268139327664) (lf 7305793448880598712356) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 118207768879251) (lf 1245208) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288703129) (lf 131955757547606) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 82472499068936) (lf 1810635) (lf 1810635)) (node (lf 3162371) (lf 8707800060372300988486) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483200005) (lf 3293515) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 7527091324072197799966) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 1130511268139532302) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 7305586274501646270484) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957888517) (lf 6715299469142098378768) (lf 24740957888517) (lf 24740957888517)) (node (lf 11879637135) (lf 8855392013067104190508) (lf 11879637135) (lf 11879637135)) (node (lf 59928820162629) (lf 2056320) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994217999302828) (lf 127555160834096) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7674638247921714299016) (lf 9371900831738748370960) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 103915996881045) (lf 109964048269376) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509879316) (lf 1130517868833275972) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 134706483601589) (lf 7305739412282139934768) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7896026202252887867526) (lf 9371657643955939688476) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564851) (lf 698134917183275016) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 130851011411976) (lf 6510321693) (lf 6510321693)) (node (lf 3178765) (lf 1071986462277091436) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 1543577607) (lf 1543577607)) (node (lf 3825606693) (lf 116558836432926) (lf 3825606693) (lf 3825606693)) (node (lf 117661167575174) (lf 891797948303196180) (lf 117661167575174) (lf 117661167575174)) (node (lf 16577798375) (lf 7305739396888977145876) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049477) (lf 9371648630159615164432) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477613) (lf 105565196386356) (lf 4362477613) (lf 4362477613)) (node (lf 130305886822541) (lf 1130504672680280102) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946225) (lf 129755526299716) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46732801155093) (lf 86871619387416) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957927) (lf 9371909865326282195008) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967038151) (lf 1130537660177088582) (lf 14967038151) (lf 14967038151)) (node (lf 17114783959) (lf 9076843016143592292400) (lf 17114783959) (lf 17114783959))) (node (node (lf 10268893321) (lf 98966515908636) (lf 10268893321) (lf 10268893321)) (node (lf 4094074909) (lf 1130511267736879112) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 8560081958509419560968) (lf 6376054815) (lf 6376054815)) (lf 3408153))) (node (node (node (lf 13355901063) (lf 3244397) (lf 13355901063) (lf 13355901063)) (node (lf 1400971) (lf 7822230229749414133804) (lf 1400971) (lf 1400971)) (node (lf 12101532530700077023240) (lf 1130504671606538262) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15638257865) (lf 10067378198) (lf 15638257865) (lf 15638257865))) (node (node (lf 87420906365063) (lf 6715425569931664982032) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751766673) (lf 116560312827956) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192721) (lf 1130511270421233712) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926083956785) (lf 130857453863016) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 117110136348821) (lf 7379517368183718068248) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558581) (lf 131954818023496) (lf 35737953558581) (lf 35737953558581)) (node (lf 1745097) (lf 1130537662861443182) (lf 1745097) (lf 1745097)) (node (lf 1040507) (lf 1044936277210497080) (lf 1040507) (lf 1040507))) (node (node (lf 10478164998020038606868) (lf 7822320292945868685340) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581247) (lf 698136016963354636) (lf 1581247) (lf 1581247)) (node (lf 15101305041) (lf 8560181037701221892104) (lf 15101305041) (lf 15101305041)) (lf 3326247)))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 139648446742556) (lf 1351717) (lf 1351717)) (node (lf 106115624304816) (lf 1062934733606715404) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047258149) (lf 792710508821479436) (lf 7047258149) (lf 7047258149))) (node (node (lf 900803498022609028) (lf 3219847) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130304812884133) (lf 109962706092076) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012041) (lf 16845946950) (lf 15638012041) (lf 15638012041)) (node (lf 132507057873101) (lf 129753378816036) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 79724190736521) (lf 9371846788543219826704) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 117659958689846) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 1130517868027969592) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 1044925282094219300) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615582834823) (lf 117657945423896) (lf 100615582834823) (lf 100615582834823)) (node (lf 864792845495992472) (lf 1966192) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827019) (lf 7674521149379438624776) (lf 1827019) (lf 1827019)) (node (lf 3227907) (lf 8707908146763358076998) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3244369) (lf 9463472261) (lf 9463472261)) (node (lf 15503515783) (lf 9371765731446508404766) (lf 15503515783) (lf 15503515783)) (node (lf 1026937276964864197) (lf 1130531059349127182) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9003074085041038983332) (lf 101165002326036) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81000834017453136398098436) (lf 7822104113566684741648) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16040419495) (lf 9371909854331165917228) (lf 16040419495) (lf 16040419495)) (node (lf 100344827939109294114947084) (lf 882795697320525860) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735787) (lf 11812208688) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1204243) (lf 5829873772398985314328) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 8855355995265201438784) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832803989) (lf 1071964473856475204) (lf 14832803989) (lf 14832803989)) (node (lf 134705544077493) (lf 8560172052492199690288) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 13745439023113) (lf 94568469331996) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466539) (lf 698140414741495816) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 6493992579054663139336) (lf 15101305045) (lf 15101305045)) (lf 3162383))) (node (node (node (lf 4764852231) (lf 3514795) (lf 4764852231) (lf 4764852231)) (node (lf 7046897701) (lf 139648580960286) (lf 7046897701) (lf 7046897701)) (node (lf 1646665) (lf 1130531059751780372) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 7674737328758622568468) (lf 16040911047) (lf 16040911047))) (node (node (lf 6346382602072256233604) (lf 7379409277394614468624) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 109963242962996) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854109071898132620) (lf 1130512369261789222) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 70926084202577) (lf 114362497499206) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 86321931657363) (lf 6715389545532692463640) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669479) (lf 139650862661696) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 1130531063778312272) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577650871) (lf 1062946277673500720) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393365) (lf 7896026204447548293148) (lf 12416393365) (lf 12416393365)) (node (lf 12953559197) (lf 1130517864806744072) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 7305739390291907379208) (lf 15101321375) (lf 15101321375)) (lf 3391773))) (node (node (node (lf 4899020805) (lf 3211631) (lf 4899020805) (lf 4899020805)) (node (lf 26941055082509) (lf 9371756731943835041836) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 1130512368188047382) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145161) (lf 7674638250666331865110) (lf 16175145161) (lf 16175145161))) (node (node (lf 10671480967) (lf 8855247882485865283600) (lf 10671480967) (lf 10671480967)) (node (lf 1080969475564863632) (lf 131953475846196) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709085556937) (lf 1044931880975925296) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 135255768875116) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7822230220957885309074) (lf 105563317338136) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953558553) (lf 131955086458956) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101141145) (lf 5460866824533992112136) (lf 15101141145) (lf 15101141145)) (node (lf 70927023792239) (lf 9076689904751377694788) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 121506572181645) (lf 7822338307344378200092) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292319) (lf 10403020812) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 8560226073697495678984) (lf 942181) (lf 942181)) (lf 3391789)))) (node (node (node (node (lf 1089541) (lf 3260741) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 94568603549726) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 1098963530625744908) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 8707908114877520871436) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 3408255) (lf 13624270987) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 8855355984270085161004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5167996939) (lf 16846225512) (lf 5167996939) (lf 5167996939)) (node (lf 132507057823917) (lf 101166210285606) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114908697059465) (lf 116557896908816) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702591025331) (lf 8855392018564662329398) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309215443) (lf 1071957876786708536) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 8560081975002093977638) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145171) (lf 6346391615862070296604) (lf 118209782145171) (lf 118209782145171)) (node (lf 516147) (lf 131955623329876) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 91268592222216) (lf 2056403) (lf 2056403)) (node (lf 3391749) (lf 8707908152260916215888) (lf 3391749) (lf 3391749)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 10000375941) (lf 10000375941)) (node (lf 2617548809) (lf 8855301933377975222302) (lf 2617548809) (lf 2617548809)) (node (lf 1026937276964839556) (lf 16845537300) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047274567) (lf 127553281785876) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049483) (lf 5829873768000938803216) (lf 95118293049483) (lf 95118293049483)) (node (lf 16040386703) (lf 100067638165556) (lf 16040386703) (lf 16040386703)) (node (lf 112713566560397) (lf 1062939682415673380) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734831) (lf 127555697705016) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013723795) (lf 85772107743256) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 117660629778496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 1130538759554515012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975162455) (lf 7674737344151785357360) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10330428896601853558792) (lf 9371720694350722990108) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2056363) (lf 738675560167014408) (lf 2056363) (lf 2056363)) (node (lf 14832803997) (lf 6789149491433807593480) (lf 14832803997) (lf 14832803997)) (lf 3408145))) (node (node (node (lf 9597689991) (lf 3309923) (lf 9597689991) (lf 9597689991)) (node (lf 7046832137) (lf 9371909846634584522782) (lf 7046832137) (lf 7046832137)) (node (lf 57729796874311) (lf 10403102742) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 101165136543766) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980775231620) (lf 86871082516496) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7583703057) (lf 8855355988668131672116) (lf 7583703057) (lf 7583703057)) (node (lf 53331750395977) (lf 1130533259983028262) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695761) (lf 135253218738246) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117110136283283) (lf 94568200896536) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968320663) (lf 112163608428616) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101255893) (lf 1130534363923857512) (lf 15101255893) (lf 15101255893)) (node (lf 2023657) (lf 8560172056890246201400) (lf 2023657) (lf 2023657))) (node (node (lf 253979) (lf 105563585773596) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 1071941932593037320) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 828737106817253384) (lf 1843297) (lf 1843297)) (lf 3359007))) (node (node (node (lf 4899151881) (lf 3342703) (lf 4899151881) (lf 4899151881)) (node (lf 90673421184014633310388236) (lf 7896026213243641315372) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15638012103) (lf 1130534358420930582) (lf 15638012103) (lf 15638012103)) (node (lf 7449960523) (lf 7674728322658879438870) (lf 7449960523) (lf 7449960523))) (node (node (lf 26939175854093) (lf 100065222246416) (lf 26939175854093) (lf 26939175854093)) (node (lf 12148170899) (lf 7527136373262611120182) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 1130534360165761072) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057856689) (lf 135256305746036) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1237015) (lf 9371810764144247308312) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 116561923440716) (lf 3825639449) (lf 3825639449)) (node (lf 778333) (lf 5534689829625983565832) (lf 778333) (lf 778333)) (node (lf 1148555360443678910) (lf 8781587035567761784900) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 990895282651873420) (lf 116558702215196) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325151) (lf 1130494775330652172) (lf 17114325151) (lf 17114325151)) (node (lf 1594336947366314084) (lf 936823497874341896) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3424565)))) (node (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (node (lf 125356406571173) (lf 98966650126366) (lf 125356406571173) (lf 125356406571173)) (node (lf 11953868503918762827780) (lf 10403037198) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15638241477) (lf 135249460641806) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957888523) (lf 5756068777307456864272) (lf 24740957888523) (lf 24740957888523)) (node (lf 11879669927) (lf 123156845821996) (lf 11879669927) (lf 11879669927)) (node (lf 128656552321162) (lf 16375832692) (lf 128656552321162) (lf 128656552321162)) (node (lf 1080994218402152620) (lf 101166881374256) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 114910844559501) (lf 1179664) (lf 114910844559501) (lf 114910844559501)) (node (lf 103916265447573) (lf 9371909859828724056118) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 138001058365496) (lf 1744981) (lf 1744981)) (node (lf 13724904574675183108148) (lf 828753599491670054) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118209782145159) (lf 7526983236581629083676) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548467) (lf 139652339056726) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 108860778528776) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178761) (lf 1071971069114302544) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 7046832167) (lf 112160789856286) (lf 7046832167) (lf 7046832167)) (node (lf 1468229559387750471) (lf 792718756500865044) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 7449927719) (lf 6493992585651732906004) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787525) (lf 85771570872336) (lf 112709673787525) (lf 112709673787525)) (node (lf 1071961176731369614) (lf 7822284277342989189172) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 121510062301325) (lf 137999716188196) (lf 121510062301325) (lf 121510062301325)) (node (lf 1974385) (lf 12349079608) (lf 1974385) (lf 1974385))) (node (node (lf 15944596496403) (lf 6641539518842936737816) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424633258007) (lf 8855392024062220468288) (lf 65424633258007) (lf 65424633258007)) (node (lf 12618104422856248672278) (lf 1044943975603830854) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114783987) (lf 8560226095687728234544) (lf 17114783987) (lf 17114783987))) (node (node (lf 1261038683667202056) (lf 7527082315773431414812) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 4362575925) (lf 1130500272620437512) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 6789194527430081380360) (lf 6510338135) (lf 6510338135)) (lf 3522833))) (node (node (node (lf 10134610055) (lf 3228009) (lf 10134610055) (lf 10134610055)) (node (lf 1342130966025822218) (lf 6715425585324827770924) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 44535120437257) (lf 1130494776001740822) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584161865) (lf 127553416003606) (lf 7584161865) (lf 7584161865))) (node (node (lf 17043571204103) (lf 94567664025616) (lf 17043571204103) (lf 17043571204103)) (node (lf 16174686381) (lf 131953475846196) (lf 16174686381) (lf 16174686381)) (node (lf 53331750395921) (lf 1130538757541249062) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722499121) (lf 130855843250256) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 99516071190661) (lf 98966247473176) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076626847213796245654) (lf 139651399532616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761481) (lf 1130534364192292972) (lf 1761481) (lf 1761481)) (node (lf 16443580601) (lf 8560181064089500958776) (lf 16443580601) (lf 16443580601))) (node (node (lf 1269899) (lf 105563585773596) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 1107970729612066824) (lf 4228309023) (lf 4228309023)) (node (lf 12987084341976450695248) (lf 8707745983091911983112) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3309861))) (node (node (node (lf 84122371432581) (lf 3228021) (lf 84122371432581) (lf 84122371432581)) (node (lf 95119232770189) (lf 7527136367765052981292) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 16845684774) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 8560226081394077073430) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44533509398543) (lf 105562780467216) (lf 44533509398543) (lf 44533509398543)) (node (lf 16308920467) (lf 105565330604086) (lf 16308920467) (lf 16308920467)) (node (lf 132505178546321) (lf 1130538758212337712) (lf 132505178546321) (lf 132505178546321)) (node (lf 1085498367919587504) (lf 8707610890496253411364) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 47830836371475) (lf 8855355973274968883224) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416639157) (lf 139651667968076) (lf 12416639157) (lf 12416639157)) (node (lf 680011) (lf 7674512142180183867400) (lf 680011) (lf 680011)) (node (lf 70927023743073) (lf 1044942874280263748) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 10551960982613777399830) (lf 139648446742556) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 96718788228421268288241712) (lf 1130504670935449612) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925351) (lf 78074720927756) (lf 1925351) (lf 1925351)) (lf 3359035))))) (node (node (node (node (node (lf 1106053) (lf 3473729) (lf 1106053) (lf 1106053)) (node (lf 999903581552459926) (lf 9371909845535072895004) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 869299194305118384) (lf 936833944040112140) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315726437) (lf 129751768203276) (lf 7315726437) (lf 7315726437))) (node (node (lf 900799099506311300) (lf 3252619) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915728511117) (lf 9371810775139363586092) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638077641) (lf 13154607172) (lf 15638077641) (lf 15638077641)) (node (lf 110016382146554406048989228) (lf 108862657576996) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10035244958226898321416) (lf 7822320286348798918672) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64325255864357) (lf 7896125297933001785398) (lf 64325255864357) (lf 64325255864357)) (node (lf 1080987069898653840) (lf 891813891691561016) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1990771) (lf 8560172045895129923620) (lf 1990771) (lf 1990771))) (node (node (lf 87421443301511) (lf 139648178307096) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526453) (lf 1753174) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 6789077433839769534472) (lf 2056413) (lf 2056413)) (node (lf 3187075) (lf 8781587036667273412678) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 4630683653) (lf 4630683653)) (node (lf 1324114369164140550) (lf 100066161770526) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 112713432342661) (lf 1130512367651176462) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 7674521155976508391444) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217805837) (lf 7084234350616960499728) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468647) (lf 116559775957036) (lf 16040468647) (lf 16040468647)) (node (lf 44535388872717) (lf 747687708499165220) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 129754184122416) (lf 1957999) (lf 1957999))) (node (node (lf 936845489248256140) (lf 131951059927056) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 134702859460773) (lf 9371846814931498893376) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295916741) (lf 1044942876092203076) (lf 14295916741) (lf 14295916741)) (node (lf 16443547861) (lf 8560118009296671146032) (lf 16443547861) (lf 16443547861))) (node (node (lf 7896026205551489900678) (lf 6641602571436743295004) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564843) (lf 1130480481410842632) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 134149546344456) (lf 6241820749) (lf 6241820749)) (lf 3195149))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 3288637449) (lf 117658348077086) (lf 3288637449) (lf 3288637449)) (node (lf 126457260597382) (lf 1130512368053829652) (lf 126457260597382) (lf 126457260597382)) (node (lf 15638257863) (lf 7674674278363839266836) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479093893) (lf 6346391609265000529936) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288702993) (lf 9371810779537410097204) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132676) (lf 882796796832153638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 70926084202601) (lf 130855037943876) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 46731190509573) (lf 8855148807692109463576) (lf 46731190509573) (lf 46731190509573)) (node (lf 101717107957911) (lf 123158187999296) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967038103) (lf 1130538759688732742) (lf 14967038103) (lf 14967038103)) (node (lf 17114783927) (lf 1044931879163985968) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416393367) (lf 9371756723147742019612) (lf 12416393367) (lf 12416393367)) (node (lf 4094009373) (lf 891797947497889800) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 8781442887394336833544) (lf 8523603999) (lf 8523603999)) (lf 3424537))) (node (node (node (lf 13356032135) (lf 3260781) (lf 13356032135) (lf 13356032135)) (node (lf 1925291) (lf 7896017206044386557996) (lf 1925291) (lf 1925291)) (node (lf 114912455614661) (lf 882790749182656534) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145189) (lf 6493992586751244533782) (lf 16175145189) (lf 16175145189))) (node (node (lf 9731956871) (lf 7084360451406527102992) (lf 9731956871) (lf 9731956871)) (node (lf 132504104607917) (lf 9371900851529957670964) (lf 132504104607917) (lf 132504104607917)) (node (lf 12396716473473078755400) (lf 891809493645049904) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192107241) (lf 135255500439656) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136283269) (lf 7527091320773662916632) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655861) (lf 9372026963314640552008) (lf 3825655861) (lf 3825655861)) (node (lf 14295834777) (lf 138004682244206) (lf 14295834777) (lf 14295834777)) (node (lf 2089211) (lf 7674737355146901635140) (lf 2089211) (lf 2089211))) (node (node (lf 10478164998020038606860) (lf 109961632350236) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575583) (lf 698139315498287116) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095056) (lf 8707754990291166740488) (lf 123709958095056) (lf 123709958095056)) (lf 3424553)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 3557138469) (lf 6641602572536254922782) (lf 3557138469) (lf 3557138469)) (node (lf 106115624272048) (lf 1130533258238197772) (lf 106115624272048) (lf 106115624272048)) (node (lf 7852630117) (lf 828739305840508940) (lf 7852630117) (lf 7852630117))) (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 112161729380396) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560226109437932765320) (lf 13959913552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057873069) (lf 135250937036836) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 97316511015053) (lf 112159850332176) (lf 97316511015053) (lf 97316511015053)) (node (lf 93089501971846011145191444) (lf 131953610063926) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 1044936279022436408) (lf 14430150867) (lf 14430150867)) (node (lf 16577880243) (lf 1062939680603734052) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782161559) (lf 131951596797976) (lf 118209782161559) (lf 118209782161559)) (node (lf 516157) (lf 139654083887216) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 8559964864919107715080) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 9076843028238220197958) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (node (lf 126456052375686) (lf 7379562407478526738462) (lf 126456052375686) (lf 126456052375686)) (node (lf 954875284611965060) (lf 1130533258372415502) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1892455) (lf 107762072190996) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720907) (lf 8855121781696298680336) (lf 86321394720907) (lf 86321394720907)) (node (lf 16040419471) (lf 131952938975276) (lf 16040419471) (lf 16040419471)) (node (lf 114912724082885) (lf 891802896575283236) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194347) (lf 107764488110136) (lf 16175194347) (lf 16175194347))) (node (node (lf 1543675923) (lf 6715317487938654404632) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 112163071557696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416773) (lf 1130534361507938372) (lf 16443416773) (lf 16443416773)) (node (lf 1103514964915290292) (lf 8707746005082144538672) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759301653) (lf 7895981168451274506268) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466523) (lf 1130485978969063432) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 8707601867903835865096) (lf 15101305037) (lf 15101305037)) (lf 3244303))) (node (node (node (lf 2617434119) (lf 3539297) (lf 2617434119) (lf 2617434119)) (node (lf 7046733833) (lf 116558836432926) (lf 7046733833) (lf 7046733833)) (node (lf 44535120453701) (lf 1130533258775068692) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 8560181044298291658772) (lf 16040911015) (lf 16040911015))) (node (node (lf 7526974222789667537028) (lf 7526983229984559317008) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62125695672337) (lf 112162266251316) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707854107422429315212) (lf 1130517866820010022) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 70926084202545) (lf 127556637229126) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 99516071190675) (lf 7527046284777389129752) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669463) (lf 112163608428616) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 1130537660848177232) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310192311) (lf 1071953476928258096) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12416393353) (lf 100066027552796) (lf 12416393353) (lf 12416393353)) (node (lf 12685058221) (lf 1044920334828765192) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 7674674271766769500168) (lf 17114587351) (lf 17114587351)) (lf 3440925))) (node (node (node (lf 1677860873) (lf 3244399) (lf 1677860873) (lf 1677860873)) (node (lf 59926672416805) (lf 7084369473998944649260) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399367) (lf 1044920335768289302) (lf 14027399367) (lf 14027399367)) (node (lf 1080992019110461640) (lf 7305739397988488773654) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 711647915559436422) (lf 98965710602256) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1466419) (lf 9372026952319524274228) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 1130531061630828592) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074417) (lf 15838740588) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7822230218758660702340) (lf 7822284261949826400280) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825655833) (lf 1671244) (lf 3825655833) (lf 3825655833)) (node (lf 1843353) (lf 76974940848136) (lf 1843353) (lf 1843353)) (node (lf 115457138711704186634616894) (lf 891820486949388356) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 846763051944411276) (lf 7896125283639350624284) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114325175) (lf 16845471756) (lf 17114325175) (lf 17114325175)) (node (lf 876647) (lf 8707800026287440527368) (lf 876647) (lf 876647)) (lf 3440941)))) (node (node (node (node (lf 872488965) (lf 3293509) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 9371720695450234617886) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 1130537656284774412) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 1062926486464200716) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3441023) (lf 13624500363) (lf 13624500363)) (node (lf 8707709976289488486540) (lf 112161729380396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1486246156249423882) (lf 15838961772) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 132507057627309) (lf 127554489745446) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114910844559503) (lf 117657408552976) (lf 114910844559503) (lf 114910844559503)) (node (lf 99517816152213) (lf 116560447045686) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 1130534360702631992) (lf 14430134419) (lf 14430134419)) (node (lf 1675403390463279188) (lf 792724802472640550) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 100615985488007) (lf 6641539521041959993372) (lf 100615985488007) (lf 100615985488007)) (node (lf 516139) (lf 139652204838996) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 96766150443016) (lf 1728667) (lf 1728667)) (node (lf 3449251) (lf 9076843033735778336848) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 11074117765) (lf 11074117765)) (node (lf 7046750245) (lf 105563719991326) (lf 7046750245) (lf 7046750245)) (node (lf 1630279) (lf 738675560972320788) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 129752305074196) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093899) (lf 6346382602065745772560) (lf 112710479093899) (lf 112710479093899)) (node (lf 855780697633505422) (lf 100067638165556) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 121510062301381) (lf 1071946881670430756) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718443) (lf 129754720993336) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161207443) (lf 85772107743256) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 131954281152576) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 107762542444612) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 8560181059691454447664) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1261021641035644936) (lf 6715425576528734748700) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 2056347) (lf 747682759421771784) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 8560036922513145774088) (lf 14832738461) (lf 14832738461)) (lf 3440913))) (node (node (node (lf 10134560903) (lf 3342691) (lf 10134560903) (lf 10134560903)) (node (lf 7046897673) (lf 131951999451166) (lf 7046897673) (lf 7046897673)) (node (lf 44535120453641) (lf 16845553686) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 107762206408726) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046286980976582788) (lf 9371657637358869921808) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 62126769446929) (lf 112162266251316) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843418185) (lf 1130534359494672422) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695729) (lf 13288603718) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 86321931657349) (lf 6715425574329711493144) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010591510958326464662) (lf 9371864833728054919240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761493) (lf 1130537662458789992) (lf 1761493) (lf 1761493)) (node (lf 16577798329) (lf 9076680890955053170744) (lf 16577798329) (lf 16577798329))) (node (node (lf 1286299) (lf 7822284264148849655836) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 1130534357481406472) (lf 4362592311) (lf 4362592311)) (node (lf 12987084341976450695248) (lf 7305793433487435923464) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3408159))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90673421238059478307651596) (lf 100067101294636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490512009) (lf 137998776664086) (lf 13490512009) (lf 13490512009)) (node (lf 16040960235) (lf 8560172038198548529174) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898509) (lf 7822239221555506102288) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308936883) (lf 105565330604086) (lf 16308936883) (lf 16308936883)) (node (lf 132505178579089) (lf 1098975076504469552) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057660081) (lf 16375611508) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 30238650343447) (lf 7822320290746845429784) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543129) (lf 117661435084876) (lf 4362543129) (lf 4362543129)) (node (lf 761939) (lf 81372987424776) (lf 761939) (lf 761939)) (node (lf 1148555360443547838) (lf 9076734940747651481668) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8117414155484147122316) (lf 117658213859356) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 792718755963994124) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 8707908112678497615880) (lf 1892581) (lf 1892581)) (lf 3522869)))) (node (node (node (node (lf 1409392645) (lf 3293511) (lf 1409392645) (lf 1409392645)) (node (lf 125355869642884) (lf 9371756724247253647390) (lf 125355869642884) (lf 125355869642884)) (node (lf 11953940561512800755716) (lf 16845488142) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638241445) (lf 9530507278) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957921293) (lf 5829855753602429288464) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879669903) (lf 131952938975276) (lf 11879669903) (lf 11879669903)) (node (lf 1679437) (lf 16510050422) (lf 1679437) (lf 1679437)) (node (lf 8855504637150434525356) (lf 107763951239216) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 114910844559497) (lf 139647641436176) (lf 114910844559497) (lf 114910844559497)) (node (lf 101716973625493) (lf 131953610063926) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 891820488761327684) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675403389523623988) (lf 8560226090190170095654) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 6715326495144419672198) (lf 86871887822876) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548459) (lf 131956428636256) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 114358336749576) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 8781713156148537688168) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 3825524745) (lf 7896125284738862252062) (lf 3825524745) (lf 3825524745)) (node (lf 1468229558448218118) (lf 828747553519894548) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7986798663) (lf 6789140490831622602772) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293082253) (lf 7822122127965194256400) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071961176731336846) (lf 7896071253637961613364) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 130306155323533) (lf 792724804284579878) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856946281) (lf 108864805060676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46731190509587) (lf 6715326495137909162008) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424633159703) (lf 116561118134336) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134471) (lf 1130531063107223622) (lf 14430134471) (lf 14430134471)) (node (lf 16577880279) (lf 8707800048277673082928) (lf 16577880279) (lf 16577880279))) (node (node (lf 84122774184073) (lf 98966515908636) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575917) (lf 828747552714588168) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 7231916385199915925512) (lf 8523620447) (lf 8523620447)) (lf 3227925))) (node (node (node (lf 11208351879) (lf 3309929) (lf 11208351879) (lf 11208351879)) (node (lf 1417387) (lf 7084360466799689891884) (lf 1417387) (lf 1417387)) (node (lf 57729259970569) (lf 792718756635082774) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 129752439291926) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1215980696489771014) (lf 7822194185559232315408) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12953460881) (lf 1474612) (lf 12953460881) (lf 12953460881)) (node (lf 62128917192777) (lf 137999850405926) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084153425) (lf 135253889826896) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 117110136316053) (lf 7896017195049270280216) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651826838) (lf 116561655005256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761433) (lf 1130537662727225452) (lf 1761433) (lf 1761433)) (node (lf 2007225) (lf 8560226100085774745656) (lf 2007225) (lf 2007225))) (node (node (lf 1286173) (lf 9371810766343270563868) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 1130538755527983112) (lf 8523341879) (lf 8523341879)) (node (lf 1585337444088922192) (lf 9076680864566774104072) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3326245))) (node (node (node (lf 110510650499205) (lf 3277173) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739125925) (lf 105564659515436) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 11812429872) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 8707908120375079010326) (lf 1941613) (lf 1941613))) (node (node (lf 26939175837705) (lf 7822284257551779889168) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089971177462849682) (lf 9371810780636921724982) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 132506252353681) (lf 96767426166832) (lf 132506252353681) (lf 132506252353681)) (node (lf 8892402629997261095088) (lf 8560081973902582349860) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 47832447049751) (lf 112160387203096) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719513) (lf 131955623329876) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608356753915930) (lf 8559955857719852957704) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70927023743041) (lf 1062957272789778500) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10551960982613777399822) (lf 7896161312436369653788) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806492703664705601592) (lf 882790748511567884) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990887) (lf 81373255860236) (lf 1990887) (lf 1990887)) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p31918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f261f58fc88567016432782ad056643c287bc05906991f9640087e4a1eb072c01790eaa1e7126c26650f1845e0d161a283b8a1df00cc241909aa1db173c81250eb80b202227ffc3551ffd43a6117834520151a962db86a4a11b194484650e78a422114417c88f105d439681f859d026f04dc28d50e38c6a10fa870c34b1fe1437e049859c869b194c1a650c583924312294c5290b39154603285510891437632390db80b6111a815c5bf20554366377866e90c7223443150d780661874828856901114356309851f0e391eb63d280df11161eb2437c88710dd434e138861109561312868c1cb218942be30e90aea19f172c2f350af8a6242ba3fec8930ffa0e62866c3e90819430686090be8d3f186433b86e70d3d432e0e5802f010943263238479088d431e3a6835ca18b00bc04450c3887e430606f87af1039130e2da81f0863b00e42614313863a0c4c1dc44c58ce61a1a1a3c3470771130e2628430896b130c25a859ca17f18ec21f50bd8d7642ee39e860290a7223442985f4902f1c5c3c8c791102d220e4458882a1731db435450b7903e1aac4208872869b0d3411750b5803a1082859c7bb0fad416613383b89023416440850af807a42ba858c649203d42be2408432a15b073c04550ab87ea174c10350a9800e189c2978432a14f14c40b550a59fe6206a851c81f2146197a2a3c58d098d150e2a385430b39428e420885ea14311b4827500180ce400284fc6270a5e414284ec63f0a76110284dc1c500ae02221afc65100b611221aec35d074a0d7a84cc02d021a41c23d7c8870f5d425e0058007033d425600381a0a1271234045509180c2111a19ac7450e8e068a198c335073a0cc2847c1d50eca16fc1f0876f1f6a07f27f8c0671fe142362a484428e7317d439c8853111a2212845cac521130ef41df8a6a834f00b4041800d01a1068e0d3800f034540763a3901ca10f421c8448e8b04963ad2844c24f04ae3a12843cda11b3209346c950859dee3a441868e3aa10700dc10d508187b21704819507f86ea0d9c1b88962a0fb04c40b446a5802202dc7e046a18d4a17e4350507b8c56088a104c3a107361734104507987d60d5a83bc1310341206642c888b103210fa83ac13102dd41ce0b2832ea0e3024406842ff8e1e0bfa7e6c1d91f9a16725d0c3e51741225e1a188970ff722243fd41f583ae07d2837c091019d41b62888712a0d7216c43dc88d10f541a604880eea0cf0984009506587ca101a831c641087d21fe029844090e321c443f506185e60ee282fc03d02d541763278602a0b704dc2a1851aa0b322343cf5057a09220a282ac81911161e72829c25f056d20c64448830a0a3120c827c0330865413630187690e1a16727f4cfe90425412e1e083fea093222c40c5047a08e412474b82311d154126124823d1d01411e7418ea5046e3a4a822c5890b361322821c057010940fe3b4903ea083182c22d841ea07f1c2c2ce503da07a040c07a8e1aa07b37f407e8e04a07704c40b540d78ba60fd43bc40d381a6002406b4fbf87da3efa819d0330bb51d3e3b385cf0e9e1dda81cc1d507ba05dc0fe50378cda13bc38250358bba40ce200903190962134404420783b2081a5a3c5cb168d2e8612f82d905792e7e2d085d6968f1d9c1f487788f2f14f43cb87d882e72d1c5cf877f174105b60b6800b02e51046018840f8c520c84110408d88220e6c207408b811a001c045478b807a10ba3c4c0050f161e22817c679093940b63b3873d0eee162c389502b8bba1dc4814c89110853f6e16c8fdaa04f211c3e3c8890f8d40961f9877aa047187421650218c3e19ba80fc34b045d40761f78774a0370bec1dc501985e60d6280bc03d02dd1dee3b3877aa02b00fc00950138c461304216446b88d61f7a435c88b10d51e463c88880a02318ac01f8430a01f210440b500d8a9611bc22247df8c8e111a3c9c7930fbd02660ee8098a0170a8c14e83b8a013193432a82b89ffb1df455747d59ffa1f52803c6a70579401642185dca00719dc35d50018caa111a7ffc653045d10162d884049ffb224c4214ffb82c6054c0094fed83ae3fb27fcc3cd08193fde28785349feb204c3d4c8870f513fae0eb8fea8f83052c40a88710f81219644388648fef16bc264479b8f361fda7f9c88d10213fc632a822e9fdf21944438812906f224c41b483b8f7621123f6c88f0fd920e6426883a8f2f1e5c41c4fed8b6e3fae1e681f49fd3205c42087dc9f5b16dc7d647758ece1dd27f3c811111a216a7f2c1d903ba03ba7f1c6770d393f8612f82b89fbf17fc30086ba9fbb17dc2fc86ba9fb70f2c2034fd9870a3eca7ebc361075a0b027eac0c703e93f4e12f82969fa308dc74747cd900a1eee44787cc8f331e643dd4fcf81da08227e6c137040d1fce44787f29f97143429e4fc985e63f1e12f83cf07713f1609d81b89f870f440ac81f29f8307d40f883d102dd3efe0ec8189040d214631384328fc3222c3f0480b8f36202a3c3c78710a217d27dec13100253eee0ec82089f73200c7dbc8930fa93ed644c87db909a1f6a448c89311213ece1e484069f630f3c1494faf9122224c4014fad83ae032c202c3d303e907ce0eb81f2880710141c784029f57074c2d283c103c917860ea85c107b207f22efc499098d15d62f085750bbd3ea61b683d708053e9e33e83b30b39) (ReplayFast.packedGroup 6 0x8a483c47e98f1e1fa2907c6950d1e180a906c3db0edd452e1f1914a8a7b20e429e520b85ce4332058c0bb0161482612f82db07e60af2903c37105a60ff2058c0b100254816179832ea40716342665201899247fe3118432a3fb1fec3ec51fb8b6207ca8fcc6b507e60ae48fbc05f057947d6429881aa3df0f4c8f751f391221dc28f8c513027120d611a8f148fa71f4c41a51ef8b62470a8f6c38b080d47a605f81ef23d20a5a8f5c3e907960e2c20551e98522055c8f3c625044147461e582d923a1479627f8b8ca3c70e2c04651e1863e00ec1104fdf8d2e030c14b464b8c963f7a8efc3e30702101a8eec3e30702102a8e4c3f12391476e3288442a3b305040f251d782ca07ca8eac3870119474e16f91d187ca10328e7c5b12241473639b876ea3970f0c2d380a703d305240f451c981d2223a8e3c0e90579468e7ee91a2a38b089415c483990722262411c49d0b3912b641184aca38702fc0fa51c18f761f127d9c3e306f23eca8dfc03b043546f61c0808ca37705d4398835aa373187c10e4feb8b623faa8dbca9f16da029c4fc51b58b6207d28d9c065088946c60df9076a35f187c884c031043d07b623c910882e300d40b881d703da16727dec05d1f7946b62e58776a357018487c4a398a3e28e28d4c62b08f6444a8d3c6ed0cdd469601b821ea347190c33751918c5646428c4c03b231146862e88fbaa33f18ac01f9162a33b001c10f519b807618a41948220a33300e421744358c5600fc21a51978b3a4656099851aa32704c418f816ea32300fc21945458a8a14fc2ce518f8a621e2a8c6c61d08fa444a8c5c03f22c914ce01e8532a22700e488951898c3e461e18f822088d7019c23544718c8e11c2869c61721a5461637c847d0cdd460e24c867ca3030bcc1ad50e980ce43a2848c11d0df20bb2238c471212145fe14090e90bee0884805c31120150a06140831b0435415631d8049002e040482a843ea2fb010c85f9055a0aa01da145c31b051545560e79154a2f707148215179891a00c484d51778c52088289ed13d010d45d617983eb06b545ce2fb8446a2e317dc10f516f879e3f4a0c2c185027145b602b81c3011145ae018805922c945a630f821ea2cf06fc041428b8516086a8b2c6490c3e458e11782211f92087a8b0c62b0441457e245915d8df219ba8adc62b043d4566141821ea2af015c0e18082a2ab11dc044515380b2020a8a8c033090a021a8a7c055010545360ac84d187a216dc0f944cb89961614268481987da0d6a296c635103114a62968528a2970dfc20351478046129c8a351498bb61e54422514789d620ac4148ff320923c22860c04d21814516179832aa287099c301514190b6197a89fd0a3087d429685290bea27b15c4041513b8bfa1a6a7f3cfe70cbd44e61f3840ca22f445c7e04ff58c22023c011827101563fd420f5137894a410289ad041222e13aa7efcfdf0ea144ce3dd8faaa2630e7c0fa512f8c0e1b5432f512d8f0a203c20e512b87ea174c7dd51298b5e131a893c15502713f060118fc09473184c2104a23944628e40bb8b00944705ec0bc8a22800b001406f51258066187421851238b1a179a890c3cd03e5447e1f38202a23b0bd409c511b80b2021a88cc2f902712d462db81f08f5f147c5a840058f5e001288bc7eb102544562e682048a6714cc428510b80b61112884c05b10ed440e2e9820aa1af126c04c4cb1995e32c42ce4fd787d63f5a869c4a7083d3c2620f85e9087d3c1e373866e9e0b3c1c784845b1e093f5640183fe9f9f19342244fc1894e4102783c455089e3c1a7d3c0af0025224e1f6888f8b9a3eea446c6432005222e2d883d103e922262d881f0910f195422448778c8e112242bc055088d21560eb8fc0909b120486b484b8ed63e9a420c05f221520fe0169108907b0154881482d8c864362413c6c521a507960e981e483ff07540ff48258b6e3f520f3c1d303cd07a60e981e883c3074c0f041e383a6078a0fec1d503f907ee0ea81fa901b0fc47e747738eca1dca3b7c7650edd1dc63b287708fa720343e947bd901a1ef2400c84d10951ec640087b08f4720043d144979082125a3c7c8410f1d207e420881e8f5721043d5482390ee209a3ffc87710451ee643b87b88feb22243fa47e791121f9a3cac88f0f290e6644783988057223c015457f912615fa3fcc8930ff11fae443882c8f1b22343c647a7911a1e9a3c2c88b0f0917d642b85f48fd321542fa457f907a15fa3cac83f0afd125e412849687331ffc1cc425d8fd609723c6c7e904b900ae3ca802a800b1e3400247858f0a00123c7c78f00091806300869c8987075c26150bf809a42fa849c1cf212541b63b4906ca0c7014c8314fdb87ca3f6a806c0652019407e031901ea0431924810440583ae101209cc1db02711c4e3b487128eef1d9c3bb47798ece1de20f7c1d703dd07c60eb81f083ef075c0fb467d8ed619f2102c1d90409082e0ec820a840707641014fff80c63ffa2a8c6510aa142c603190b08e9f0fbc3a740d78ece035a889c4bb086144461d683a706b1443e07481a2a21b0604009510b8226021a884c1190105441e0708012853717ac3554295852a0e7c14d510588ee111a881c1130105440635f865ea1ff044c85650fd8022033287dc05b21f31934223435f88ee15241af50f18cee1a6a18ec6230639)) (q (ReplayFast.packedGroup 6 0x76c0ee84a71a4e40546985291a30e324c23a87dea51f1d845df47578c320ebc2cb86770c061d743ab8712a51b31fc11d82510ec2330a85ed187217a324a945c2511a1d425e84b8c6ea50b005c00e8bfea17b0e841d99285052211c437990bd07660ea415c848720414a261d983a905794a1e123825119554a1685e84710c321bcc350869d0bfa0ecc1d482bd0cde13c47f2528387660ea415c51b987420ebc8dc926b00760cba93ec37d065d42f623886770dd242f493e92748037006c00b8bf0a4ff486c35d527d8c321a7293ad187192542f68c390bd192549c68248537088142f685e84710dd219dc2c883a90eee49a632186baa4bf023c86150bd88e219dc37483a107660a4431286432179348e92f845f08c2348a92fcbcb08b62f0a8c3cc7f04aa2ec2870c10501fe301a7fac08f01ea4302220c049088133660ed81d7007605aa624c67720b9308e0ed81d90a96068260ac215052130360248047008a339c65f90e118bd2a5e12b824f19c2461c6544a958c4611ec548c4b9086129863b68b5693570ecc1d488db8c86192415c484b8de619ba238cc7f08e2325a383c08f01ea02aa238c3a107660a5c93584710e0e2ec454b8033190e16242cd8033099e00bc0188271095626ac4258c490dba040c54a88db00fe2a24227925f1889212e25585890b36133c1d083af091243e45448c4508a2312c3ad83330ec2212a4d5c94f091243e45448c1519161144649494f982a00cc018802f181a075c4d5926d056a308c4a78141028629843958a90984701f481e88da982b00cc018802f0eb630360eb89ab074216241d78597066614d4530814915212a5e5d28033006200bc6068bf1049230243ad8be717e22ffc1d08589075e165c60a83330a6a49f2383cbed08e249ac1d083b3052e1c1c54b8c2319b2095461582b50476334266cc25519b2349c01f8d31848e32ca66cc0ff08a6354a611cc2304aa34f261cc4ab08be107a611c0ff04e2166c2c4864d088e113423384cf1872308c7f284fd24d212ac54a86d71925308e1388c23185612ac36b88db09fa2a5261cc0ff1aa649a254bc707152e12a412a8d4a952f166c2c484cd01fe09c403583a107660a5c09588da8e0f091c383484b8b12166c2678a970956340c6988c41061229aa383c70700d649bc138926b07420ecc14b859b03b616242cb81dd202a00ec30f84cf04a2212c93185350476331c61c8cd90956147c548484b8476330a383c25108e2190c07f926b07420ecc14b81db03ba0ad4117884b202a46e438386af20420df42268c211a06354e2558ff490971d84655470787420ebc01d861f237241743838723065d1c1e1d78597069a4a0a238c3a107660a5c2cd8591075216241d7859710960ae493a824704aa09449388471196e354c3838d14a4e30ebc2cb8bf118122fec383c61f0c920d3494244718b12166c93585910b2e212c1d983a9057249d4123825504a249fc26782bd002a0e8414b870719264a1c255927108e2347a943c271151d1c1e3838d270c22209c2558453250321a4807841e8e0f18ec13886730c924a046558d030c3e1844413860310c21c1c3c352818c920ebc2cb90b1069a4a0430f92858c064a0e9318712a503164421b85970aa632b462c8cb9095614ec549527f875e165c01f8cb3250232aa93ac3b307520ae42c485910b36165c425926b075e49fc93a841324f609241228bcf177e4a06324861d069a180c3ae8712a4eb49fc5d2827107420ecc14b859b0b12133c93a8bc2a4ff0e841d9829724d60ea415e859b0b1200cc01884cf181a49fc08a9271151d49fe0ee81d907660ea407782bca4fb147c1868a64a4f749ec01f8033176949ee5e180311959425e1a59096a4f3076c0ec81ab036606b46558c590696067a93bc5c1072530de01e8c36a4eb12ac547526984aa349a65ac54906b5303665a9269181932d61368271196949ce1ec83fea4e349c425484a517fd49c660384ab1a4549be9378231048e2eda937cca704762ed2936d26d049208f4653526d996608c4668526b83b60774009526984de2fc20fdc17903f5499e32a8067233d49960b2815b0719498e190821ca4c3029c0f3525f8d66111a346c68d0d26180a92ec5b5012a02442ce83a303e9496e2d291d88333064c0cc80128f2b16fc3b281d30b4a1e5292cc2650579495e163806f021549561f685d10336081a929c5a5248149461f681890405062e2e8818b040d493e1f68197040549362d29241249720ec2ed52498b4a4904923c83b0bb91ef63de884ea48b0b1c039810aa487031c0fb439383fe09e63ea85da84eb09e41c98274a4830f1c04f81e69bdb3dc46f684531f0548fe227845d1b993c2e04d80d9024d3bf62a0859c9b5f1434292457d9b5e3c2c1218efc844718a411144a18afa1284291523d87e60afe3a285cf0eed0aee15f83a7057548ee0ad84c2a4530f4491452398d6a0fcc3bc52378b623f0a91ac0c103e148ce1c59216a4630f241c2840aa45f15444438358a45b0f842e38770a4570fa4205440787ca0b7c203522982b207ba913c625043d3f661f28fd8a44b04cc911c70d0a35401e06c9006a4430f9490fc38708150e461c88340a43b189410e521b8e8e1dda90cc3cd23b9485e1e6840aa42b03047f6521387ca0b842064fd985be3f62908c6b5203917262e485e6a0f3) (ReplayFast.packedGroup 6 0x204637386eb013a49d402c87a198fe324c11e8c7a8d3f076c0eb90a689d313a465f825519a113a611d824319d911fe30c86431e0d11c630c866e8537027463f8bed01ea03fc60e8055176104f62288ff4815b188c019847f1521027604e926b006202b43d08c7e815b324c056809d08e20ecc1d486190de6122c46d866e815b11c414d80ad0c9e13a409e8d4b0d3e08ba09ec09d03b6077409e84e918fe092474444e998fe13a404e81db03ba004c01887a1849231e2274c4710536166c2c4809d0bd21324056864f045e1a7c63f84e90766076c1d081dd1a4e129c0098031005e0a446598c4b04da253a34fc64f0cee16441d4869e89d30a6c056864f08e219dc2c883a9045e13a4604869f8dce49fa274cc7f013a076c0ee813d04922fc2056cc8f013a076c0ee813d18fe027434f80ad0bd20ecc1d082910b3616242648a8f09d2129c41444e99a4e092465640ad815a1e842f484e91022116c604826d196520462f484e9102220a65f8824918112046081826d094e32cc65b911715911e86603826d1d1113a62748bfe8d3f0ecc1d4809d057a076c0ee81d901de1a7c03f80128007129c001469f87660ea414d8649013a0af42c8822f0d3e16242f485e70f4220423cec1db03ba004c018879c90230ea42c483af0b2e1d543ad90d10ec214d41ad81c50ae51e8604e8c7f0b22165c3a685530ec245e43cecc79048a320a34fc47910ad17a60ed81dd0066004a14dc29b18fe4a0c936847107420ecc14d8291013a18644d5869f0dce4114242866e89d309b4656429b83ba076c04e813d8062004a056c03124d5027685e809d179631fc8c39291102209443b08d0a813b04f404e801b83b6077400d90152509027609e9291015a300c22b8c7f217a438404e849f08e2461c4088619053618ec6088677083b1b9c34d429b809210fc11d824704a220845f98bf117f61e8c8c490b100ee2f9c0d68bea815b04f404e849f18fe461c85e9291102211c425380ad1a3e115c14d869f0476091c1288cc7083a32b214dcc7f230e42f49488811013a129c056829b027a347c22b847107660e8414884e90dce08ec1288cc7083b340c8c490b1083913a61d083b30522076c0eb81dd13f22d64009803b042a310456e85710282260a14dcc7f0dca34da056c13d18fe42f404e849f230e4a4440884710766076c1d081d703ba4054148869f015a46dc3688247196d02b60ee81db202a166c2c885890b2e02b424f869f075216443bc81dd03b640540eb8457053609b40538cb7197627f43b6926f250e0d3465c429b8cda2a2a09ec09d093e31fc8c390bd2522204423883b303b60e842c883a903ba2e942538bc3202a0a445da869f04da2f545f0877915460ae43b68bdd048a0d345df409d88e231fc8c390bd252220442cd81db0b12077404e8ba5027a2ed480a84c9178613a414d4003889e008c27591471056000c3d380aa89d31b9c5b686e517c10a6e5e3844f0046040c5ea86d10c762b2441588291fe621ac14d841e827b31fc04e8ba525222f1c8c390bd10220ecc1d085910b2e08341368291048a49bc5df90b1069a2eb42a98bdd0a762a6a04ecc7f2522166c0ed85910b12165c0ee809d08ae117468f9015015b091c658409d98fe42f48c3929110220274128876117f5027663f8247013a005c63f90bd21c2461c94888110b360ecc0ed83a10b2216242cb81dd015a0a44658804904a249bc94389d321620d344108c590aa632e43d1853b00ee2a4c93c8013186e4112056cc7f217a461c9488811015a09443b08d06815b166c85e858903ba076c80a84c9013a005c63f90e1009204f440d881d10421e9c3f587a30e0e02b403b81dd03b6076427584e90dca16945478a3d0b82004c2ed821507262114567838f0f76476209ed0bd013a31fc8709187252220441288761027910766968c4118ce06b482a413d809207740ed9015002e340c11d8cc3027a1e7c4158077083a204c3d4870718420ad45648d14883b06ac0ee81db202a340c0ec841f083a17a428e844119b214dc61f81a1035a318a09ecff31e11027600b8c7f217a438423891872522204430c859b03b616240ee826904da02743cf879d0f423fcc82487eb13c2274c80a84c90d3e07740ed9015027a2b2636884ea827b34b409e8d151472498c6b149d38b3616442c48597196232ac02489d321620d3462c909d197127861288c7e93a7418c653409d98fe42f48c39291102202740248047008a332c63590b104a2341a04ecc7f04da005c85e90e1230e4a4440880770476094404e8ccb195e341c858918918d606b4622409d98fe0b24162825104da42f487091872522204423881db03ba13ac4149049087e18bc31d809d202a32dc3ab8caa813b31fc1368269230e42f4948881108e2166c2c484c90d3e34b404e813d996e34548c48c50813b005c1d983a103ae0ea40d6809d13a627c43738409057242c4639409d813a050c09e912c9023166c0ed81d70b1207740ec8c09179e352c69e801721c2115c0249293102209b465990150992123c69389e1013a004c01d8c4b15121e7c03b823b04a206ac0d68cd1212e343a544cff30f1204fc20e481198122f3c6a58d3d21c24a4c0248457002e166c0ed81d70b1207741238cb3202a13242478d2713c22a24009803b042a312c5648141029201dc408841ca527))) (q (q (ReplayFast.packedGroup 6 0x16d48eb428b806e0a2a615c051213930a61f3888e98431b1460ec63b182319cc355482583ae2092406c1d91019303601f915a98131214892488780ce221a603c03f20f5300e1f3818a97ff168c26d85dc97f716ac9304bf783e607d40488ffa97e7058c0fb4bf185e6059493e476f87c21dba5f6c5c323992fae3a0874b0d192f9e2e583ef0eed2f861df82cb07f52f762d492408677171c7db889103fa0cec3b748a38b56228a5ecc78117ab16fc2ed4bcf817e48a25e5c0c124752efe3a3835a977716f42d285da976f1ad406b47978f2e07f25dac36b08052e962e2817903f92e86172840c95c317043b2877d0bba40ac42186a71f6e2e8406c81fe952f176c4a7d0290edd236e2e983f50eed22e62db81f4914702840f3489d87e61ad43ba48578e8642ea260c3f5220512ce25984c10b391aa633986a8909b11cc547484b8c4a0a3410f48218c0e4402408c48521b91e8e02c884c8f3b192488d84f70cdd06fe02b8131037e06923bcc1db03ba119a3abc4b90d351ce630c884a8ce316441d4877889d313a44518143117113a60a481451139119e01b80128537182c20f419f88ce12e4808401b992e006c0cf8c1109d219c42cd809d00ce067c60886710b360274274805f07660ea414d82bc8ce319c4676824f195119c612a8d308537067c274864f0ce2407c14d8255048e34f46158c6f1966012407c86250b3602746048007002e023c110831f189604bc002429b833e19c44a78c5f19ce33b4606824f0c6a32a421f86250b36208404e829b17ee1e8c003801700ee2a5c0d68c3c8ce319c412b825519c119c69458cec833f1d540cf447586fa0e240d1419f88ea067c5d88649251911d623a859b013a001c8b4861904421d8430c83a1075e165c3ad8713065e180c34784710aca15c466c459b806e1e7223ac19f08ea2eec5da819f048a4a3a23ac19f0b3611d46548761250d11d6125824719c21ce423a83b3075247dc1a644758e7233fc67990b118be192430c83af0b2e33ec23a875d0c721db46738cf70e2614ec38486150ce11ce632487568ce31ce433886028b3749bc65f8ca9046a2eea2c4c03f1785006e00d8c96860f21c438e420d841a2f9c5f9420d977e2fac5e7401b833e0e841d78811060e18945e1828500760874197875b041a0a9400d420d97da2f3c5db8241177d006e2cd801b0b120c1c5e1803f006e132400a803b050a0834408819f054e2b845d288571a16095c6a5485790ae30ac12b8c2090af215c2cd85890992075c02188db1a1e30246938c4b011e129c22e81b313d601dc544879e91b7215c2cd85890992075c12b8bfb0246236a5d2c857002a2f2c93d8ba517aa129c5e786c91a4644d2570c2850dea1a82183c811033e0e842c883a9075e2fc45ff8bb5177e2fac5e787550eb60a9c3bd8bdd065a2f645f08bd50eda0c1c5704bff8036067c4088bf10b220ea46018bf31a161bd43aa82a71a321dec68d8bff1a29300e00d819f10222fc42c883a904962f9c74486f50eaa0a9c3bd8cb9197632dc5ffc76d0d9a2e3a5f8cc03176a2edc1198bbe9023006c0cf88110ec22fc2408c59b0b122f0c1428037007e132440886a08d3f00f434f4bf197fe2ec200dcbf105b6006c5f884f10dee1a8200dcc1d18222fc408e8c070c4a2f0c142803b00361d843ad91b88037087418081dd03b6405400d8c87192630cc121825708be31ec641834d24c6327c64e870914721e463c890d4980f301c6084c1d9822001c5e18c1d180f2ffc3b08c06983b30440038bc3090e2ffa608c19f17612fc60cf8bb10dee30443128bc3050a00ec10e82ed070e0e841d7832f0eb6320c12b8c9297db2fb45f84c1197fe1d842438c078f42300e601824b047e329a601ccc3046a32aa5ffcc79049e324a5f9cd0f049e32aa5f3c25717cd2fc6687824319852fb612b823f19a12fae126825717692f9e5e7824b19651e8637a864908e11e76312828f043d067e0cf8be70dea1e74324848d08e11e763d08c7a833f1e8463d8059033e1e7463f47a1833e320c11c82330f412f9e0cf8c831926093412987a198f22f1c63f419f839e1e840cf8be700b2015c62d8c5f047a1d846374be7833e0274016926a833f2f1c3d081db03b2315402b819f06962f9a5e3c03117851e863d0802d17da20442cd80330b1200b4003809d17d6047c5e34bed8f422fc4045844d000e00b45f68477091a12246458c931fca323c0288635183a03dc92f4bf18f42001c01682db01391e863d0926a97d7132435047a180b21e845f3c76118f231ec11b8c928f4318945e1821f051e1e825f2c5fd0d391e8604e80590ec21e825e3c48901152f0e1429226975b1d841974ba98c3e4572567c3b30742075c0ee80cf01a600dc1494a9188a610fa547c11b005a021a4e9c1db03ba019c00944758c92019c23a84469053171c0ff481190522044152881110521bd44e98113151d274e41488110dea274c547cbb11926090c63d49d380aa3f92408c8291022274a4f0cfb907fd274e1d983a9013a017c15c494f99da11646734829902220a437b92889053323c4a788291022166c1d983a90b120b7417182c100b217a426481d7183a2fb407b88da93570134861494f8246215c48e48db917a2374053890e90af215c46d80f301ee2f2a46dcba501f6301a42bcba917ca04046144829a512) (ReplayFast.packedGroup 6 0x4c2e2848e888e4f1c9c3908cb6a6130f142d4814903c94c1e1eb83fea00f0f848034ca987ba32a2982c03f22c11fd63e787f5061d47f60bf85c5068647f40fe530385c24192980c7f50fb14bfe005800f01054bf63938602a2ef00dc8bb52fb806e00d419550b38b1a3eea38fd0b317f51c6e07d8d968bdb1c7c2f6871a996f1adc65b5203a5e2480c06852f9800e05aa97bd03b25954bd6197803b06594bce15e82b900be41a2978c00d000e0342977c5c707c207f219dc3e106754bb6016911a90530f8441452e9a2560fc4974840ca5cb0fc497252eb8b66133c2c98534a5d30aa406b52e787a24b82972d27f01da015c10152e3a59600c419552e182b2469491452df87fe3ee48db52dd97c61b4c5e952db8b16082a6ddc2411b754b6613280b721ad4b5e30f861b06614b5631086a2a5a71f1c3ec4197832e41e2968c161043308641984cb180c60aea3b8ccb10ee14b3e1e88cb902ca4692966d1fd06814b2e19592b1043d1a76312869ca5931cdc3b952c785e61ca43918c8ea0b31dac82c52c5832e064400952c3a57a4b0603182b6867b0f7c2e3876f067a07f2670c76919c14afe01a803706614af615e82b70c9e08ba95dcda11b2a08dc6c952b9a4f600b400680cca0e716dc1e89072a56f0efc20052b58fb24ace3e381b8a3770fb48dd4fe58e563f928d2d2b1234a0caa886c5c707c23edc448910ca4370fbc90d52b1865618a419752af8d423a9a956c6a70e054aae19686251a6d06d63ec87c7036945668ac8762a55313bc37d52a7805e05aa952c5b3098d4a8e271810a833717440cd820aa4c349846cc8e9504863ad294fc1d10abe06a294cc7cd07fd470628687978b8a1e5a77fd1c103793bee2d4929e906b3bec77f88351b893bee94c8243049e3bea42ec86510b94a862d483c1253f050c0f2529d845a0b0294dc05500b20ada194c18d20f10a3e1e78329051e07da943c3cf06224a1a94ccdad046e36ca8e1c3cf042a470a94bc3e708154a5605081e2a527163405a80989e33094412a823b1e314a4628a873f0e4634f26c8c73702f6364288bc3e10b8e445c9164db19bf609246d8528fa03e33fc101528d88a2378a7dac3e11f694a2e6dd8dc9047a37ea944c2f306ad4a1e13f83b8a50b081c02e8fbaa5070f3c0b080c503dd49fe041927b005e07ba93ec58b040d49ee0168082a4f349d45e0825317a149d65de8ce304ae33ba65ecd1d1ab6093465e526f9a3a356c12b8be2a4db17141f08bed02fe445a931d263049608fc74052639b2a08cc6c95261a4c2090411f8da0a4c33a5c12b8d94a4bf0c5c1dc525d8ff21f2a921c2f30e8e0d6291dc05703493ed612f82b71fc203643538fb51051480e00581a4a3ef0af415b864f23b3016411751d7805e0cc27dacfb52459451e1f99146a39b1d1c46d4c6f87e23f1a34ac69518dd470e0628290a3771d340cd835aa37305dc1a1486190d6218265cc5b5197146de2e39038a30b0bcc85e8fc90ed246128d8c3d706da0ffa8c3c2f502620caa345c2f506591a260458daa8bd71a2c2f58688a30b0bcc7e483eb0ed6323a8aecc0d0661456e395815f0661456639886a70ee5451e35c86b71a3144d634b8294a25b0f044514cb19962226a892c4bf0df9445e7da81fca21b1dbc8dd81fca2071eec1659101900a1002803d22d200e20a2874cca3194a3f22870c3f30ba6035c1548fbaa1bb05d41ad50d38b02480a784c2dd1e11430e2cf8fc284c71dac13183b8a17b0f3c10b8729065942ee0c3910ca14f01540434d158196345284ec2170e520cc284bc1db05ea3f1a6b1c0ed1ac541ee10a815d066141ce0b09242a0ab085483750458e121e4281ec3cf0d2a085c14c502d8ba63efa7f7cfef0d0d40ae0a8816100253ffe1f782f30cda34c480e87471a361ab482e83589fcb0f448394fdf9f7207fa784c89d0e861ad480e83f304be343a783c3ad073e0cb26b1c0eb0025354e0a780129a97081c7e681a49a7b0bdc38947918f2228e269bc32d065e00ec10f4d3185ee1c8c8164d2d9ffe0b02693c74521d9348e17a8012994f1a6410b866b0e52329a68fcee9049a3a4268dc7290ec534667e382f70c0534562db81f69a1f0ae467f82bc99f707cc67d81f49a17450c1dc4d07806e45a2681c05f069933fe02f822e99f700d40684cf783ea07cc01a907099e71f342014ceda07a380c75180f71c31339e336870299c30bdc1dc4c7b98f60cca65fc3cf197d336610b829499a3278481c4ccb9f720fea663c0110349330e2838ee0997f0a4c65dc31107711dee2e983f50ef532e60b281f6996f1ae43014bf78b6a2fda659c263230532c640583fe995f0f4c0658296995b1adc8c14cab806e456261bc3d1186d32a60bf85c503f9329e212862c993b0ddc2014c8f8c061d2c115835898f70eb414c474b8e821d2c301481985e62062639c3d103e531be1e782dd042e097c1494c6b8146495a633c6af0d66180a631c44f228d317e3b2902a8f3b122c3ce457983ae4972250c5790941316e32a90e88d4b00243524bf18e562fc25d0c3e7174131662de8fca904318c44104a9180922a420fdc5c503f5314607a8d5298970f148ec4c4585d23f7a620c61d2309008601090d297f70f1c5fd476f8b8e1dba5f6c3df17d9213602d884c984701946114a39804e28e261fc057236130f61e991c2986f)) (q (ReplayFast.packedGroup 6 0x10329f0c3d90b8240d28a3c767228d1dde1f487769fd317341f382068c2b05dc81c83692569084e30b8fe8804b009430a8212a7bf12245475177864245da9eec26f153d4f6e1d783a906ad153e2a791daa7b3319c380473f8e7e180a940c2831819341e1418d0690ff190443f52638956008c94088269d2b498c7428e95046a36629aac8710bd948362df9355241940a62e0877d0bba40a43b75345879a4d12164c1490591253e2df894e9fd33fa421152f9801e4be29ebc83b0bb142e631c90b8a7ab05dc1ee935e912f0bc444b53d3859a4ada9e8c3f10ba644ac10381811ac54f3e16683fc8eeb0fcc3ba53cd841e3a229e5c64708854bb62d288bca52b0f140f24f379e6e117c22c8f28a4870df492145ab8b564a527ffc37d1ffd1a960eb86a4a52f0464976525b879a4a5a656c26719592fc61e88bf097430f2c5d04519878a496a17ec2fd0a314f261d9801b0cfe0e8414b4ae187c22b828f4c3d323d148be032922ea78f0f448158d2306654efe1e093be9e3f09241188f1ea3e716fc8f985daa78b0f1c0f353c387360d6a224c5710abe11228adc38922b54f06006800701a929be5fd8a6ea77f4a640f34185829e06129dec5bf0b8216f452a53bb8a624a929dcc52f065d4ede2df85c111ad4ed61ec8ba4a6eb018c83b504b87b2412a9b3c00d000e03329a1d3610bb9386e32a86029bfb17043e587bb1f6e21140ff80fd0bb935ce9a193671ae603fc6fe471b8e364dd46b981051c353cde79684531e6d4ece39493b298f731ec21753b3842e18b29d8c5bf20694ebe1e09034a75b37146df84511b8128465088534a75717dc22453a9878e07929aad3551131253e4a785dca3e747cc42153a7874a0e6c19653a58aea40c420153a38022002c06853a1826605aa82ac3cf0526415414b539f906a32ec6778bbd273b090c660527987b6317a93ad27924e94e6e95f906ea0cb0f2483253998b4a279a9cbc00b05ea05549654cb987a232e2893c513224d4e566cb8ea504863a4a392c2f70e4949e693c825104aa34429c9d02b03e536ce6da8db2a723026c9c7c3c103cd2cae2d185a116554e3631286a29227244c26a890ca7174afc83841858a2e061253dca7b082a2a029c4c61b0c3e0cb26dbcdb7085d4e1e30e8432a70b168459f4f198b4a168c2d089ec98f700fc63d4a978b7e2a5a6dbc3d102c200e40f74db59e3236dc11e82531b6936de78c8db7047237429c1c3d11a4640ac197538182ea4d7a508d011066126560508994933328445fd8998a6ff02f4009512785ea449a9bec1550a6944263129108830b0bd40c2537b87b210029bcc3ad073e4b8a9bbcc0d0a694dd638d80f901fa367a836c5a50b4627ca392c72520d94dce2d285a11405354e01a8d52a6e31eec5fd536f8c4610b29b6c3a507360cca9b5c02f1aa602229b4c02f06654d9e07c80f51add38661e083bf1365381670c93671c0a03cc6cf536781ee03ec6b7536580b64d8e0188086a6c31f540fe4e199c3637f40808d728e37386438d8ea2a6bf170413c81fc9e4f0f647ef4f158062429a65dc31b197531ee1e78039007a31ea788c3ad073e0cca6d9cdbd1e223c5412b8db29b7b3c9c6e282411b793c9e121823f1e4d4d762ff851aa513017402f9288a6b7168c52153598b462cba9abcd2307714d5640085dc9173030445c53538b820f649a8c5dd0faa07fa980c9e103fd2dd62d185a116e90e4e2e083d907254bf64008574a3cf0efc4704cc7801a331a803c8911f6e097c16d83eb200d30f62da8c3c8e431c8497e4e3d852e00ec8f342c9841e0b2471e52cd981a487484184ca836b0bc40a09301259a08d40da534f82921fd4984530185e20f140a091b726020c3a966c3e102ee4b348db534d831a08a41ae534ba10646fc0f746218c3218843b1534982b607da8dcc3dd23714d1e30c8fe2a68b16d40fa434f818a055c0f742ff87ea473415f81a4855f236c1e6929707ea174c103834f2256035c0eb876705fe0abc1dc53439c06365c0798e18a683002400380eea67f4bfc91d53138062020a335c66b0c0547f61ee836705e247f217fc13505fd4c3e87091e29e2f0bc468ac3dd23f907a61e285a903d12fce2db8157267d1fc601681d08fdf0f4c68a4259841e0b54037837504b11f9e1218f168f3316d41e980c517e5170e1ef85c28b8f0fac9874275841e3a420dac3df0b8e05dc0da81fc84b34c4c13a87ef0fe21f9c3cc82590dbe495a989c6d30db209649899256a67f031c0f8532d807241c23f9c1f70fe64cb2826c651209946e63ec87fb23714cf61e69138995f1a5c65751b985e20da48dc533b8912432a99cc009002205ba7ebc0d91fad33ce1b98cf318954cde3638ea4a66b189434d5333879647721a1c36906854cc61e281410fea312a997c0c905214cb609d830ea5bf0f8496f477187b61dc228cc5190e254cae2848ee0819f004406752c99f6e224480345c38b864b228f6c3e723d9225e0bd8896a6530be41ad532782f206e2992cfb7112220a491680d926493f5e0ba87310d4e3f5a992c6a705814c8e3238602a6430e741ad419b87da066a98fcfb919514ace95987ce912f0f7c39b889717d94c763129310a63708a415b53198c3e088298bc2fb262b1c848365111853a4442989c7e70f6d4c460188220a61f3edc448910d075a401a986c61f0529) (q (ReplayFast.packedGroup 6 0xec0e0813100ba004c0488c0f0046108428e81f520752d860cf8b610aba2d925b0c6290c0a045c0cf8b61183e1db46ad4c1f8ece2e8a5b0c6730c7e197c42c904910d61e1c3848b610e661aa25f7c24319b52d865b0844109122f6a4d5cfe7083d045ea07811713562fba4bdc90d00de25ea5f7c61f196a0ed41d58bef20420ae25f7c6610c3e2eb63b587690c0526ae37c8bad0a09045e30f8cb5193618ec0cf8d3b009210fc40d88631356044408b8c8919022fbc11d882718fa32643799020935703c40cf91a7175204743178c1f13562fba8d3c61f196a0eac1da82bc9357023c4d54d3b8c3e067c9fb859b187234ec2458cb5234e045464d8c1f19023fd45f751a79a76122c9fb86f3234e022aa07c61f0ed61da43328602a7ef34ec30f876b0ed2122c8d788790116469c3308602a34f15bc2844879876a0e8c43c4d3b8c3e1dac3b48d3b17be19143014d3b8c3e067c3b38be3090e2da465a88178eda2f5a3f2ca390a3e205a207c76b0de61a6a0cfc7e5033e4c142269191215e22120cfc40f033e32345d98453191132d632191a6975b131c2cc85871872341c26744c78b32161c264859b098d22161d183b10e562eb23f2cc95033e103c64684591765103e0cf844d076a0e8c018840f196a4c6410d9305044218943f28d3f27ee505c04588798236047c14b47e5996a4c140189319081e01640cf844d10f234ec3f2811b011632242288cef039e221269dc19f196a4c14018931910f2103c02c811f1a76114464a4d3b889a34a466490ad0482341265ac3ab081e015402c819f089a0ed465a940f1a7642e4a088878a1731c748084879a7ee21e269dccb5033e34ec30f862b27ee34fa69dc19f281e2f1c6a0840f00aa309c65a8d3b006211342cc8587043e09a414184cd180a404425480f7011e4fdc6908d3f00461d5441680ab1a8e350c6a487a50d8619cc43590b8a82b1d6c1975413a352303265ac40f00aa0164a09844d0116047c1d58cb4a8270eac207805500b2067c1da9415283234fca0982b6a833103c0cf941780b2333412081cf1a1150562078059282a1144a0c836304820e8c1d88cc90396505aa0cc3a30762073c0e58d05282f427c1975415a81e3254a09c40f00b2015422683b50756504630f882d0581503e20783ab00aa016465ac3b5056d221666982391a2121e6694844f1a99103e2268031010e103c008808907460ec486881cf10f202c48d2821a90f300c42268599076a021c20780e30131103e018844d0762165420780128fcb0ed41d1821b0442189414b440fa136434409c419f8fca3224226819f110a00c402d808907460ec4982909f1969067e3f29323089a103c694862b260a404470d8cd3281a162438e8d51033e183c43c8d56a81b4c8c31593ff9c364136669823b19dd1c762cc85870b124a04266419f881e4c8c3f28d2927ea19346aa858f0b0e1dac2cc83b70c5641346ac8e1b19a618bc2269191260a067c6a8867310f21c746ab4879864221e238ec51d06021c7243cc23f1a211c76384865b8e3a1e1c43c440f8fca1134230865b0cba095c121830720023322183c4370ed616641db858f0b0e00fc606862b260a4fd4808919104d2386c82683010c9a127c28e93ff198a337466b840f098a336c4338709060d502e33986bf0d0d34366958c3919c922163f29323089a2f445e2930523222214304872b17b522163f28bc50c56386c5dc93f50c9a2f5c2c785870ed616641db904d17be4c8c5e8844d232214749fa862f260a0c042978bdb0e121c7443c87870ce62f4c11e858917791f963b583b50ed20eac3f28e1b0c061934442806105812216a05845f0fca386c226845b1a1a2ee43b4876b0c0619345eb858f0b0e16641db904d17be2f34317860b201a11145d78537067e45cc1208bc10ebe2f6c384873b110a214c3398c3917a54ff63b68be2a2e72ee411e8bbc9a1b386c1da8599076216540189365043e426c8688139002602c404c8113022a33ae675823d199d32d686881cf065d1f96a05845b08be11341d583b10ca22f34018805b0112426c0e78cb51a1a090466746518c52189430583ab076245cc020806500ce016c5d78bb917a62f6c31b93fd17ae19cc3f28bdf0eb20d5c32847e58e120cfc2fa87e5044d06161da859907464d944268089023e026414b8013030a086aa05d32319294dae1da85990762165408a811b0132004c9b5909b02714c8e30f9322a7fb1dac3b3864d27fa4fee37886ba8ca31da43b3865127f532d67f88cb5110d502600e91369c371dac3b48e1aa80f218c34253b9a32214c49dc54058dc61b2467a51938076464aa01c45114711d5e3b586bd0dc61b5c5e6875717a546a601f83b5074646a26a7c6070c12357c6a7819f1a8933e667e870919f14ff61da83ab23560ada8d4d1a9152a0a5a991c76b0ed24c8a087c0370506043c8384c398dee4ff200bc0170c0e30e2a00c4ab083d4ffe6678cc9199a067c66a53fd8ed60a1434e53fb8a921d429fcc54b23654fde9fb845508b634829fbcd3b08a234929fac76b0ed218ac30153f38c6a18dc6664d338c16182469953f1809a438a9b1c05926c54fbe1c39302a7db249c3418910a7d70f340f74001889e1294308843f0002107a9f4c3090f214f9e361867304e61a1a9f2c31f21053a0695d824f04863a029f1c3cb05ce) (ReplayFast.packedGroup 6 0x302c6778103000518ee3f286250b36009c0118be90d522fe48f0825317f90106018863b033e206c415843f09d60104078913c903f005c26380510df620563b587690c3e180c30f819f0ed61924330869b087a12a46558c0f094e19945a744a9876a0eac15c443d894a1b0c5b64051802e131c0cf876b0ed21d9c21e8d290c3e0144695869b0dce34bc69c86030c8a198c69a80ef8eda2d72028c43d1a52005c692876b0ece014435e86c324d234ba028c8711a5e18ec00b8815087a34a430f8d25098e067c3b58769102e217c25488731802207c0489063087e3324020804900a2192467f8bc518d20434989818901dd21c621e8d290c3e1dac3b4871690bf10f4694861f175a18bc3218c111a5d205e5b68b4f0cc6180a40ac43d1a52187c00b8d25033e309442f881d0fd6205c40a8ce51956300242fc76b0ed2418c85f8cc920ba34ba40bc76b0ed221bc6108d2f0e2f190c301443d802e3494263819f0c6a10f461293f1103e217c38b8ce50fca44bc6954815895203dc27547e58ed6189414286a28e2f067c12982550dc634145e284111a66197a21ec635002e34940cf871719ca094c12a823d0dc634145e28cc900620154208834d1a6634d432f8859209210f4615853718d207148ab834b221d1c5e38b8d0504821f9238bc717178a090c3f2c2a519911c5e01881cf10791aa63b587690b36189460586030cc61a6a34ec2830232069a31fc0171921181601194008003216c42c8ff320920002296c4a5094e313c2cd8be888832f4c12a8cf0802f34ec00b8c8504ae09041298bb318fa07362449363023e320200bc0170eb232820e3c6d31ad5045e69986352145014e24488790115005e0e38053002e1af431f8117033e1d7c24484410a5a2f445ed860b0cbe216c42c8ff32092500c6158bab175e47840e691930a3a1c5a296c01700a6071c220863f022e067c29691e1039a181464a89ab10b621647f99049216a30ac28e919318ad14b600b8053038e11043af8117033e14b46ab8c4d0c261c243f2452d809218fc0cf860b0a5a26aa220c4890ebe1af431f8117033e34a45e28d330cbe2164824886b185631a469c824304aa3324672901f0c9e30e46978d2b0eda1aa20e3c053002e32243af86bd0c7e045c0cf84411836071c34e860b102a14748c9881717b626ac42c904910e126ae35e8907833e197a438c63f1521205e30586bd0c7e147c32f885920922a445d548158d3a182c08b86bd0882071c60d875f0c7e067c2c385950e2e478429a881517b62eac7f38a38902b42d44839271101d1c5e0cf85f7203e1c5c5f78bda8e2f182c384865f10b621ec38b469d822e1af422081c718361d7c6ab8bd10c261c2434e881510e2205c38b490792ee15cc03784ff120d205e28e851f2326313234ec613033e28e485a8c4d0a3a464a220cc95033e18fc305865f10b241246158c568843498c60540539a76014c00b86bd0c7e045c0cf860b0882108432f8859209221ac6158c65183649d461c86f11a261aa468b44218d7a18fc0cf82570cbe21648248c2b08422eca220c60b0d7a18fc0cf844104ae197c42c90491856108493a86f1102e2f8a220c60b0d7a18fc0cf8d1d0eda197c68b88590de2412493a8c2b18363192210cc1b18ad014e08b8d291a0a095c1208253178a33246728489023e4d8a00bcd3b0d3a108431f819f0ed6014c697860b002e35742cd862518721a6c6098cf5093e008c37089aa802f182c31f819f07561b4c32f885b10b23fcc8248c2b18ea306c5eb8441003a005c12a8537083e304c67a849f006e0474141850705da1414068908301a615b490b8379198d1f866178d2b009a182c89f40538c7e067c3b587671fba1aec327805310b21f84664860b0cbe1b4c3708cd5187233023f0c63f033e0ed41d5823d0fc2197c12086d3048621fc62982b70912045478a4c539872047c6898489215921fe5e98c3917791f8630586071a19014e08b819f209230ac029860b0c0e34cc6648c691a561d7c11e8c1b187236f2029c19f209230ac3f0863f18a6014c11e82410486089c43f873718ba122460d8c651862318262ec5990b0e1d9c5e28bbd187232ac5e984cf174e12ac5be4c53833e332462e8c1b177209546608c39195633545fa86d31fce005a60dc0310912426a34ec421022e1dac3b38d5b1ace34e434e8d010d76193c629469d8d3a35843b38fdd183530c60e78b609837067c6188cab183612ac14d880f209230ac63b926f27be0a9c66f53df8482090c68e8be3023e455a937c76b0ed200c482e8be30486337a618c0150046087c1418c1a8d3b182c0cf876b0b36189461c869b0d3a306c680849f04d2008c20f88130f521c1c61882b518a708f466f44219a76108436586bf0d8e340461c8d608843045c21085f71a7618fc398819f0ece49bc69987630cbe216c7f991e1234e35a469c940318a549be21b8117084217dc69d87310d4e195c31f819f0ed6466c3af93f71a72314c30580270cbe216c42c8ff32092107c615849f18ee1a6c0318d610956306c9ef926ea7ef1d9c8d3c76d174534ee08b8c9496970fe45a544218ed61da42108602983f30e464c4421822e18942108c990d7e32525b0c11f0115108608b86290c4a181431f819f0746161c5b08d511a56357c32f885b10b23fcc8249403185642fc6278c71185e))))) (q (q (q (ReplayFast.packedGroup 6 0x134c26386bd0dba18ec6a040418046005c9918bc9235e09a4690861f00a6134c263819f0ed61d9c3f28cab1a82301430884a50c0a204c43280410d7a1b0c35440418ed61da426287171a85008e0e48023030a010219bc23d177106160c283371931045e08b852c866f014c26984c70ed61da431287e51c36180c3268336830b014c26984c7030a34ac31287e51c360d7e672823d199106160cf863100a61b24305865f10b63fcc7e084d3098e32642cd86250fca386c34e40418046014c26984c70ed60ed43b483ab1aa218943f28e1b0c06193415c40238082061464a8c8900620eac1d880231fe2016c23b835f0112426c0e7835a8047014c252803109a6131c0cf876b0ed2008c19b864d0c0618a42108cdb00b6161c2ca847721a230ec29a87ae8843016c11e824122aa338a1a6c1cf01110cde66b823d19e9008e02984a50daa181c63e863700a6067c0118fe72081008e013802300b611dc868936502322fa20c2c04100a6067c3b5876917a22f5c5e286070daa193425286030c522f6c0c28ba7069a44bc42d885910f6220ca0385f3066e2ee411e8bbd0506420c1808718866f19347f88067066e112c29b85490e762f7a1a6cbd10c6e18cc5dc8bdf00ce0a9c1a69274830b129436a86071f82204c7f9886510b6197c2f786370d0e2ee413882a717790106029819f00822f445e2863108422ef42208ba7030a3f02220c053178a129435384d3098e067c1da83ab1956043c2fb8b4f0aba112c03382c08843014c0208bc5094a1b0c353867f09a6131c16186ff16f5010664480410842014a0c2cff30309108625286070d8619cc0cf8821280e216a207c82110ba502a0c2c85b225d010601880530d8619cc33f819f1a521844252818519de103c10f8cab04d20104605440f80b617dc88241858d4e014c26984c7033e0b0c37f847716a5014e00b819f1922103c33f8053030a12a469f8d2917a21844220884d08421f82254c61f26462f2424591af196a21e43c88d42830b014c648840f002e067c3b58769030a348469f86110c3e12a48c4875f188e351451c880f0c0618bc32186451a86351c33987090f0d12a600b861f0ed61da43018d090c9208fc6664185a6463254029c1851922103c3ce80530dae07243f08bd70ca22ef2237c05722cd014e32c801700a632343f08bd70ca249d2029c0530fc22f5c3288bbd08de12a23f0c47321f6326a029c40f0c0e005c0cf8bc900a63fcc42d865f0c664fcc87b8d468f3b061400b879d1a8609541218ce9054e33323cec1851922326c328846f04aa4e72328c76b0ece19349fd4185992219640c2879d0fc249d4648840f030a07243f086bf0c621e743288257190919462078607033e45045e2840f0c0e067c7f98605174e194465547e183921e74318840f0d7e181c0cf87e110b63fcc640875f08de20ac5e28bdb0c0a28e45d3881f175520ae3af8ff3081e181c0cf82431992336c3028a3917ea30ec40fc28327c91f862078607120d1e7600b844119d2047c244879180621a9c1da83ab26c6429c16044418be232020c2cc91081e19fc0e484410062016c2399365022a21e40c293ab043d11062208255178911be32a806708de111a220cc91039218c420786bf0c0e067c931844104aa2e9c8bb8bdb1fce067c51c8bab23c21946237865088830b0c32c92748393005c6464053802e3484207867f033e10446a28a39188e072418f8053237d103e00b819f088234846a08625187233a42078d3f0f222f24018822106021e746a186cb04a63424208831f1a8a045c623479d8f222f2488482690b363014011840f1a7e30e4674819f0dd218ec24f829b10261ea43838c27056a08f46664791881e34fc61c863f84aa33a2207cc3919d218943b58769081e18fc5e4823b199a192430146a9a4d2350a31fc3b5075600c4245879d196a0ae2220d323088235443128c391c3633bc669823b17a200c402d847326ca4dac1104441983e11022f8c473023e4d92220c5f11c3618948008473088117c664084a9847a31f220ec76b2719045e3058a390f223fcc2f8914080833fbc30240178c7e1dac3b48041002e187c38b40518ed6107200bc0510952129425380171aa2166c6054017802e010402884a9094e1dac3b481170b36189482e869c822f010400b80510952129c3548635094a207c35e819f0fc1005e020805109521294253881f0d7a005c263819f0fca35446078cab021e18a4617811727e1207e00b84c70ece18ec6a88c0f103e3f74655481f8d5220563b583b507561d9c35d864f056d1aa615a869d102a330412a825317721aa46624815848608f41208bbd19c61aa602a810d039e4c4a34ecbf9047a2fd2254c017098e2dba21ec04d01ee318a020cc9b002e01442638815008210f431d8d510d922db400b84c700a210dc40a8041033e10f431d8d510d922d642478587094e303c01b84a905061a7408c821b1f86034a254c3b5075633c4254825300b2344c0e782bd0d47043493d463b8ed64cd2020c017098e014440a876b0ed21af440f86250d46483c028859b002e131c3f2876b0c4a1a8c13486a9033e01042538bf904a6095411e8bfd174e2fd48f084110062194c2968c17044230641809044808301442cd8017098e1f943b586250d4609a4354860b086e067c5a7848f0c76107c7f980408d53) (ReplayFast.packedGroup 6 0x40440618c0c8093135426f8b6c80831b0c60e4023807e005c4e99266802f005c98283a307620104011847b27710106020802380463242020c049002e4fd4020876b0ed218ac82e9305064218bc180803f033e2a5423d91910a3a01446ae8d671aca181c369865f20d617b2028c01708f6404424f803f152a01249fa80410ca618bc6068269033e014477681c70c0e502c42e865e80a3067c00b930506421dac3b4862b008241749fa8653007e2a5423d9413058607340289011093e46440248c0d04d21d9c0298d691ac2182420740538d8e1db45b3856909ee25ea028c76717c62f7c0778bd68093005c9fa80410c923252020c023002e303402091a900921d846a640498046005c6068041235233aa020c017058616243b08c95009211ec808849f008230c400b93f50c5e3034134819f10fe4b74303865f10ba17aa020c017260a0c843ac8761192a012423d858906c6008c9fa84130082195c21b8d4f0486335466b8cdf0d820c1a020c0170ec232542c48041002e1d8464a80490de211ec0cf805119be1b4c5b240518ec2090c64a4049802e008c66790b90906090c5e64023802e4c14606803f07460ec426980230092120c84f8531202242e419781cf0112022c02a80c3024d012600b862b20a2008e0118017009201440298101264650342c48d508203005c9fa8d411a7e16243248ce904763332029c051002e012401180531a82162431f405389a6005c1af8017260a01443158e1b0cb20722028c0170092008c3158bd31792162499180528093107402884d30ed6005c3b4862b009241749fa86530c921d9c381810104aa35546ac8d5b0da2469a080c4d30e061d9c6778cf519fa3404a0291a680a3134c3b580170ed218ac024905d27ea19240118c0d17a62ef45e8859b280a2e9c08181170256246a024c01727ea18ac0248051177a1d5c3688bd10c862f5a028c04902021b8c3688185002e01449fa41018092005c9fa93050202072467741018c8633d43668d008093005c9fa819f021e0cdc080804919de3304831881d0fd610842754049802e4fd40878337009201463218050822f1a5c08b901080930404024801727ea18bc0cf823b19a6335c21f881d0fd62b24210c49f0902404219bc3b507562f4432182b88203008c082810119e2166c5fc410f8cb2005c98281c922e5014e5de8bd11c360cda011c41d0046014c0878bd1177a0cdc0298023021e2f4436a80170cfe107426993f50c561dac3b4876720ba194c37f8bd717be4ff45c7410f802e043c606867f076a0e8c20e829700a6134c21087051029043e33f841d00a6134c08786ff002e067c2418b588843005c982803f0762165402a810d012241a404190152176354c09c4053802e303433f83b50746107414b802327ea18bc982819f0cb24c8c321864900a610842428c092322030c045815f110910865e48bd7177219cc85b9062883b005c269871d086a159485c435f88d242e20c2ccf50476335a029c6dd0d8633bc3218cf48047134c00b8023030a0d7c00b93f5260a008c24080530c9e07221afc01727ea014c3278023090241320e4c06b076a0edc1d5927504aa4e7a029c0170046134c02981858e3a045e2b28434821f1b543618d5480a7005c0118469090201ac33f93f50c5e30340cf83b507460a5c02982550476334c329927522ee34fc6ab8d551ab2012430786730e1247d421f4053802e008c240867f181a0ed41d1829708d201ac9fa862f260a067c1db83ab19d233d467780490ce6181c21f9275273e206c8bb865319f2214a011c0170b3219fc2699011181a161c26680c321724fd40cf802300a6192437f810f19ea1b0c5ac410f820a1b74484405398fa08ec6404023802e4fd4327864300a6325200bc1c9002e195403390010aba112a00bc01703924c8c011904d00a7090c63e402380460724991801700a6134c263819f022e34a4669801d0c22129420f880f021e08fc688875f1aae10746aa835f0c7a061220ec76b0ed21d9c32686031fba0b8c488435f876a0eac16041859a5218441548d550ce61e1c38487591ab1043e0e49323002e014c26984c701f60404616810f1815045e00b81170486332208bc0530046005c0cf94091fe6216c1218257198a44bc319875919b9008e0e49323002e06146a880230083090c66a4023830a01046ae82a70045010601181851a56014c0e493231aa21b241af8cd51c3618a46af80671fe2195402084a7181e00dc0cf82830436112c180854b0a9245d418f811686bf06140e493231aa2090c00b418580820724991805309a6131c2cd86250fca386c0c284a70d3a302a0c2c1c90c4a386c02984d3098e1f94991835f1a51010602984d3098e010469587e5004501060e49323002e014c26984c70082354431287e527fd014611d8cd28083005c00e80530c1641047f9885b002e014c26984c7033e008c12b82430fca344c66a8759054e3bb46ae86330d92197a011c02303924c8c00b8cef19e2090c3128e1b1981008e0e49323002e014c26984c70ed2095411d8d5119a618ec20e8655241d005e02984d3098e005c0cf876b0ed2008c30f93231a4201040288d41094a205a028c0172646348430f805309a6131c0cf876b0ed21d9c2cd863b00a230146a184a71a92180c322866314c2351a020c01700464c8c0208ce900a6)) (q (ReplayFast.packedGroup 6 0x2a260138a889e4f331c9014f1787d64b1a63dd36f18f53c161e893929dff005c9434efb86fa461274bd3f5233d3a3600b917e9b6f30dc6db4cbb802e32ea389c2fb0e253a2e2e3880282b7056c3f74e8187b2304272ac3e9057d32be12f8cae9c5b0d2c16047578eae176a713c0c32269386e1f983b897730f4c5dc4e019fa23a626fec3c107b217043e9840101ee3f7a6dec3db1b79375e1e288a29b7b1e049d844ad8d0612b2411c51b10453656293905a9ad71eec4228bba9ad30ccc3af832a9acf1d643a983309acb17341034d4f8f761462138cd4f1c0e09be1388e0104de380a6b0c5c12071357e2e085a507fe4efc401880901363edc40081ff0bba036426981249abb1d6446d45258a1a14926adc3a303e535661f882069aaf3a0495d8e97046a3a2a68ac7371a29355639b83429aa717140bc8ce6836b0dd40da4d519e4e100a6a7c2711d1a09b4753427184e609c4741434385e20d0a6a6c3651e2d35261f5825f057a075c1e983b905f20bec5a98d47816a03140094d45877a0b4c1b883fa9a87358c8954d41920a34fe27084df123534ee05180a1136934e69f688e09a6b0b540854d339a66363473881b31c4d34ce6998d7d0362391a699c1af035a373a624c2bd18920ada697c4e5149134ae6b182bc93c327840fe4d298b821bfa692c2f306f60cba690c5cd198134761f8888e9a2f13842ba4d138b4613749f04d1182f24d7a686c3f101d2080a680c7430d721dd267fc3f119d130a61e685b1236a30a40f94cfd9f764a145fb4cf98b7a3322008c011001e4e0a614cfe919ba30a267ac3c1013e440c9e24cf18f022f8a671c78119c52d4e12f82b71fa62d4c1484cef8b961dda06fc0df0d5518161e08605066d33ae0ba8fb70bc133a62e6888f1f7a081a673c3d919cb4ad40fe4ce387b62a5a292c5a902921492146c179238109fe13f828d077124f6182893c8c6b18d430584510cbd139e22a84e720ae438a66fc2710155337604880351f79336e7dd8cd7873607d2647c5fd06fa0bcc2ff85f7191d335660691090995334e60692ea97cf1d1c5f34ccf80c21112666cedf1c3a03ec6d44ccb8996301c7444cc98b42176a662c76707ea3f32660c5af09ea179a64dc5c126c2176264cc37d2031324601d9164991b47fc266842e990b00cc2174c818d92072263ec365260d31de16d808692bf2b5c535868315d9255e1b692de927b06bc4ab893d02fe257a63ac119215931961cd81f298c70f641e085a503ce1eec6fe910098c30dcc3f241e38286078a62ec2d709ca40d2629c3eb04be0bcc7e4909703ba4f2497d801325124c6a627c03f181a45bc8b04c3b811e430261ccf051d1130c6059937e985f02e47d34c2d9caa36640d68e2c96a7189462447798ef20272029c00b21290126024805316a530ae24f84d500a62d62613d395184a368411d8e96984b095411e8d94983f0dc41628402983b16047e14c1b86f645d260cc2d10805305e1698bb48053185c01487e898270ef49034c1185964ada607c3ed03120dec8c04c0b84be2f6a602c0e924a1300627282d727492ff62d28bd920620cda5fcc4e50ae92fd6899884497df097c16d82bc97c70ef45f14be985860af25f1c37307fd2f7e1be910c97b70fc48e34bd78ba210825e9c5cb20490cde1e08336979b161c2c785e6952b0f8c54a4bbf86f240625dcc0bf05212e9e27e8ce696cf05dc21144c78b7e131a564c3c71df52a561bc918095230f845d245498a923a42530d2c92009274e3678ee093570f348a5497b8b7e4932484c61124c5207e1da881e920f11542308dd6910b030c264488387da081a43fc017052121ee3aa870490f33a9c1fc8eb6833703a40cd437f86fe3f6a43ac78124f121c666593b490bf152c28c485da7ae2fea415cde1105637aa210c0e9084121661ec93d2909b093c748482b88a237ea410c2d92199207e00b8292902f0e7c2034815879a474a254c2d909511fae074912a8dff169437f47e5a76a3ee493947e182f239923cbc5770f2d1f4e2d283c127c11f369eb93088f8305fc8e047b187d248ca3d7c4591bb11e763aa88da8f23486c2c88fc88f0f3bec0a18efe8dc71b8c9da463f87e618fa3abd03107fd1cee9b888448e3b0b8c09447198b0214d238bc3f5057d18560a286148dff176441d85188dc71f542ec43ef87de0e043a3932123bd1aa600b91628d3b0fb40c4918082d305a429a4525a6121f4c2924651899e1bdc26446458a0e3b6a31fc6b5057917ce1e485f28c7b0fd40c5463b8b6e48d2319c2f307de2efa304ceb11b32116475a460788a63682302c7cd03c917ce1798379065d17be179837907c60d5a2ccc3e7243d164e33687048a9720ec2ba45499b5608d474d452d87920e1c91544eb87de490a263c4dd0bb912fe1f391a0870b0e1483244a987ca414a234c2eb23c5037e43a87b101bd112e1fc8ea088833abc1fc8e9e887f0fc40c544378b0207ca144c3cb2415084e014821281a312fc14480d0884717041ee934288430fc47dd441d88be4a32207c2dd22dd0d7e1e493ee86430f6419043498f9e20c429143458792103219bc3db07fd0c861bb83fe860f164c95241cd8a3e108a0e4cfc108b63f9a0e3c3490689067e02c90c4830b147c51c83090f81045e0e1923a821f0f3490941019e6e4eb2077c6110c09014e26d8b4e80a3) (ReplayFast.packedGroup 6 0x341c70e8e090086023c25380770f3e1e9c54480a881573b7c6d48105199a0a947554045800636a48588e63008a0064764845d0042008c71c802700ee1e7c7f98a3901f500860018da9004638e40d981ad1d7642c4731400380323b240118e39004e192464f8fa723b23a3c0898e0900063874047815f1dbe129c07b82131d560a9c7788021015609cc77687a1089a11e461d8ed48043129c30b87ab0f5221a440993e700423bb422687a084270b0c093824521263aea0afc0191d92122c39c8eed095609cc109815f1d55084e24580191d922d848af83830c363aec77a83050a3e084a0afc27300323b2425580270e0e1eac3ee875b004a3bd2001c1131c1200647648c9f1f4e3a3c30b80590c92008c71c82a5056a3aac77880031dbe122c39c8eed0956209c434900f0eb6073477a400384da006476481030da2000c0af411380b200b41188113021a123488d423189162a3a089ce1d005a016476f811302bf432476a411380b212341a68c9f1f4e3a3c0118e391d76429c00c8ec9089e28e4407824520923aac85f81128047057c1518edf00323b2464f806b003a11740118e63008a08c474791891922466c75d805f1dea06c4666861300ee1e7c7f9841f094a129c776859b1c11008e85880231d750a8e2438fcd1b5219241188e8f23122ea40cf8eba8463092c85a415f9f9a36a207dc75d1de9008e64f8ca1049609447478eab007645a498c82a3062e3f1a00cc01902be008c07d84831b51067e1288eaa81f7006407d815fa15e3b9a07dc0fb0032093c29884351d1d03ee0118019084a093c74791e101f503ce12a8041854e3aaa011c01900463aec01f8e8f049e08dc6d4819f1d3100fe31591e08047006401e8257049a09046d48e8f1d32418c315919102be088200cc0411dce008c75580191d7600fc12b824d048236a47478e99006618ac10f805918ed00fe00c8ebb00823b9c24190a28033008c75580411dce38e464f82311d3211ac6d4847d00323a3c01f862b202a3a346558ed500be018c70484591c3a398c15380f3035a1efa23ec2311d3211ac6d48041049e3b9a235c03309060ba60e790ea846301047738fd100463aac0208ee7007e08c417482431b510ba622681cf01122d8402d8edf08aa3b52118c03f00463aac5e18eed0c56087c0208ee7048636a424190ad039e2d841748edf0daa2d620a5c6370c623a64089c2a71de103ee12b8eba80a33b7c7e08e1c809b400474c402380823b9c0268e8f007e01440118e1d00aa120c056c25310cd014607d8da8809b01041248ee680470104773802304923a3a011c62b007e036416180411dce327c07d8da90226016401186a91daa193c0268ef100a211348718ff5103a3824437859b18423bb2028d36300a2049c0568c4e82270104773823d1d3103ee02082551dcd01060208eab01f63b544088da908d6436207dc0411d56044c70e8e3901f63b7c8c6847d1c12007c0a58c09202236a41238e8e82974634704808f01ea11f430e849f09723bb466f87a510d632d46108ef081f70104755861d01f6190c240814b00663024219849f0a3a1e8c74c82311d1e46bc79b866f08fe09a4180872b0d7a3bb477a85ed0bd6219443e414b80823aac07ecda90ec2094475d40fb8902044c02082bb0f46387475580fd09a636a409484571209010630e848102963b7c07d8da9102230243d1882d213e3b5424f8e991de23bd477c80411dda1624307ce8f0ec208cc75d40418d9a19cc307804110c21a1207dce390226052c76f84811c3a006407d8ef90d0e3b5422b8c410c863bc4366890505c62d62620c4810c3a1d843378ebb0dde42dc3dfd17d1de11a1e64f86470ec23aec11f824b1d323a3c0338e9682971d8475d814b1b523104324852f847e3a620a5c4810c3a41442b48b60822738e4297805d00aa017c7318da91d3206b4097801902263a3c11d8eab000e4c64180916904d22f0c77684812152464480890571dea3be428e849f1de2183c360814b098a21943df452fa1723a3c01f8481232240442978ef50d0e3aac64f8fef1d321d8411c8eba90cf0d3475d4687893e14745e1905722d24c647768ef104d23be4180860f0ce61b04343935510cd436611d8e98a173044c85c8e98a18b0ad477850b9854a3aac3d182471b51044e1188eab022608d46d450b7836642bc71c411380aa044c8a850b58ec23aea853c75b1de9428e12b8da8a12b0a9c77886311d7609347478bc71dda1afc241847709123b2476a8edf0003000431a47418e820bec1ad506b800e1112817c093096240ba66bc2dd1fa512de10282030b02335a218c431086612dc25785270b3941a600580070349418e01890eaa0af190c30f90d8a0a70f2c8e9504d83b602c49e450458f0225ca820cd6b0a3140c698284caa03f0f645f15019878240ca78bc3650c0933161be8f16979f2f3c8f4427f802e09fa630c5d3198930ae1de8c60809330ac0245015802e499a0f1c5a903c5324600b8c908b330f242cc4c6f83b231ba0e6c0270399107622d841c912f0da444b4cbd802e32f27f7c01723153f7e00b91649c4f0ba471346e78dce4d1a237c02f08dd00460058010977f0f8c5df4fcd891a43d2319c37d0c653f0622a93f0804b0c340124fa7802e45aa79bc61f2621207e1d1881e99671a44659447388e643ea6a5d2851a95))) (q (q (ReplayFast.packedGroup 6 0x17440cc820a898b1cc43bb44c3816e031c00944258c7603042db8bf3029a109225cc5d10a1e16d40eb82051f76336c0cc83ab21bd12de7f68cdd2241129666e8206891b0b9c99e447f8a2e064c0a8911c88fb1ac469344798f062fe20c6c183031a30ba235c0e5096d10960fa839b01ca080c66d8187084a42ea072c0e5220d119e1f88d630405112621e83ed0b6a080c7dd81910b1a30bc0a58434887b03949274437868644aa21acffb098510962c6814a868703941a1441f80b64eac85044118f020ffa157c599055d0d4e1be918086a30bac7fc434d82ea4c821a4c5e30b6244847f581d70ece2d1c8178528868703847fd863a86730f4c20280b503e6031467f431ba0d610ba18bc7150a410ace2d4814306924a82158c2f323750a8e2e685b10bcd0a6e405885885171eec950428580de0dd40de42818792418213ecd63041509ce65c816507a24b3c13e832a847b15d43de925684733d946fd823f1e4508c612f839d05f20a4c2338cd68427084c7be84531f21084e22f84591edd078607e883b1bad073e625925d0685072694c81e0833f0f4c05f8cd6830b3abc75a84511d61057e0308876829730bc8988098819f00d4067816a823f17349628206822712e49b74105877e4f3a07ec5a3098d03ee1df8dbc81ef41a48b640f38232099404c40ef87a607d2056c0e9057502ae2729248815302a40558933029225da055c141028a2792054c9bb12b6050c565407784fe087a033c3bd1b7901462be80511e4208d46fb4051849e08dc6dc404f8ec2355a026c3d1117101163a9832c8087416c2ce40419d5a36ac11d8e9a804f1e0449540238e0619dc3824021842a348a00cc35306a20ee2002c12f00961e12001c04b011e0012000c0191d92000c7738001089a114422d845f1daa3b7c6d480211d5640042f88e008043000c77380191d92000422f8da908a23b5402d844d0085007621b8206800300740018ee700023bb40108ef1004e36a402086c90045009e0138e9900063b9c64f8ca104aa095c1278eab1d760134747404180023bb40138e99003a000c77380191d9201640208e8f049209347558ebb08ee12240e78ed51dbe20fc704843d054a3872020c0011dda009c74c805900423bc40018ee7193e2f1c2cd8625006244247558e0904421aa412986551d763b5477f8ff505623872013c0031dce090c11b823d1b523a3c5e38eaa8043000c77380211d56009c74c8243046e36a45e38e8e804f0104010c0031dce327c6508255047a09241298da91d323a3c75d803110960aca000c0031dce006476480211d56095411e824904a61b5c6d48e991d1e3aec0008e0918a224248628e1c8003007464f8ca105160acc778800108ee3b52000c01d0002008e2448ede8003000c7738631003200047644021803a006476480031dce182c0108e99048608dc1208da91d1e3aec0188411039e11dc244883d1dea3b5476f8e1d0daa12947e0843d103638247f982832106073418f8e388043007400c8ec900063b9c30580230042009c747824f1b52016415381cf107e12247788e091dbe1afc0e44021803a008c00c8ec900063b9c3058c9f00420a9c77886310d7e3a3401b8e091fce03ba011c0031dce3aec84a90a28043000c77380191d92327c650800700be01640338e1d1b523b5412b8ebb00420a0c70482a7004603ba010c2812016086a00ec0191d92000c773860b193e32840108da9003a095412b8243049e3aac75d8e991d1e009c0228edf009a3bb4027865f10b63fcc14d80ef093e382401b8283023a4bc4746404f9942327c0018ee704aa3aac12b8ebb04863a641278e8f009a3bb43698ef8809b1894142821d0636402a022c0031dce090c74c80450d9203cc7784045809a3b540018ee704aa3aac01380191d92007430581c90c6a382442d80451fe644dc776404d80063b9c12b8ebb04aa3aac013824f1d1e090c74c80191d92182c64f8ca118b603cc1458ef119023822022c0031dce093c2cd8e8e804f000c0a58ee68043009c76a80211d32000c77380191d9201347478249049a3aac75d82a7252e3bc470481cf21fe2d84022404d804e3b540108e9900b2000c7738031009a02b4755404da6c600c40018ee700323b2415392971082047c7788e09008b387476f86c90879010e12480ad00623a3a013c04d0043000c77380211d1e00c41208ebb004e3b5402d834c804f006476480211d1e000c773823d1d562f1c77680271c1203bc407904904823aec85690ff023e0142013c0031dce090475d823d18ea3aaa010c003046e3b9a001c0031d32183c3b08020804742947784021804236a48bc8e63008638e409780191d92009c0118ebb035e06148534043804236a48bc8e63091a46bc01180031d3246240e58ebb06ba022c19c896506ee08e457982e51d55008e22680211b52008c747803100863b5402d864708920222021c0031d321d8475d80211b52008c74791791cc60ce402791af04d2187c22680191d92113c3208edf196a3bc411387e310c608e47558d07178e382477c8eed0956184436084c480471d8475d800304663a62010d0b50a5e000e01080031b52192401187611d76092c74784871751008e755800301f900860018da91dbe02ac0228ebb033e008c71c80191d92000c6d48edf08ba02ac0228ebb04963a3c0108027054a) (ReplayFast.packedGroup 6 0xb743df82bd20aa03ac347849d0ba232942a18206926b0b5c6de4479915a0f042d280c90e2e2e0423c8845109e1eec40592a1126a139416b855f1b7a261a49ac2b112692a3e1eb8b12926b2bcc587490989ca2e3223cc47917b22e3a475c2f30e9a0fac1be90dc8193157406448bf8e2e2e42456c0ef13f51a1681689ca8193032448e45038b7e247a25ec5a50d0d03262ab80c8852b16944ee40ff85a2019a064c68901de032445f855f0aea21143dd84bd1dc203fc59989d526122aea07fc575109e202c42287bb26e622b41ed887511d61a9c07f8685271e24d45f189be81ff0b0c2ea85030d2e4dcc4d1938f013603fc14a8cd707363f849b18daa915b15d442287bb119912f6077855f02da175465285cf0e8a0afc65188ad204a38ec1cd83a70a061bc437486ed01520a4c14b8ee9232212c425e8ecb0a8a233e2288ed68193155c06448cd95e22e5c9848a0c81930324344c4e116b5032646688cf01de0324592855f0d1225b2064d2550abe175428186970e2e174412f83f105ba2a3c7dd80c91656022c14a91911212160c33086ed1a1d24260b6937301522da471b8e2b1c5e37fc484887491d736f403383c11389233e077855f1159233645d88bf8baa4caa45dcd3f09ca2d62456c16d1dc238ec27080a88c133e6435f8f9a8c0f22ec98488e68b07160c30484510c0d1826767845f1b39160e75f8ec308b2366a0c2c60900660612274c4e9117e22b40a088ea8a2f246c26d890e8a2b1d9c12f8e1a81df157c2ab8c41119a2d3c28b85cf07a61d143a7847d1a4e1ab47d688cf0b06145407781f3241e180c33393b30aba1e2a467ce650002154c2ae90011d360cfc47a48cd969e145c60481750e2e0afc1ea8fad0baa4d7c2ae88cd119e140c26a8ee0988317547d68507169e15746a08ee0987717049a84b4f8aba17547d68b4f0a063b8233cc17719cd025633c809509392cb627284dd16590cee1ed8843109e0cec405841085630df415845178a2e24721b0c2f306c1308634c86910c0530262d0892297f30f6c678482d905a08e25eac4e509ba2db25e3c01724bd1ebe6f6841d0f5e3d9a5aec4e116b92d5e27084dd16ad19ae332866a84fb0fc413e482b86da0dcc55c4213842620aa397c5f70e5d2f0e2d08b80969f138426e8b4e976b161404c4b2ba00246ac7f04af385a22ed20c7c18f18352b8e1de8c7c95ab139456a45179722155c28b4acb8b462dba28bcaf31596157c7d681d716ea145c4c293d51df62c4228bcfad15c503be1e985830a2e03bc0f980c502dd2b8e4c28ae316ea0f842e085dd109e202c6788ade95e7155c2af8acb1f5a2cac5ea88431f6e4bbc5798b2b17aa211c3e38abb12e62cfc5d4c14505092bce2af8acb03ae32944b681771f922bda571c4dd16dd2b2e2af8a4b1f5a175456586bd09ca330a565cb3924aa0f4c54780c5250607bc01d8acb15262b72565c3d315262c3c1b2838d1d792a4e12f82dd05212a3e2e883f11f76081c0c98d62951313745944a4789ba28f24f7c4d5173d279635a8d26939b296c3be8a56937724ac3be892692ef264c3be898e804f009c4804965801e001c0b7495b8c860aea499d027050921f63dc8c6a90df215c3ba409f81a6027c705470d828a06e213bc0a30d0609da09bc70d026d21ae1be917490d301bc1ba81ba90cf018c3c2462b84be1d9c1f9862b07710d3e1f8825f07a60d3c00e84671ac642ec9498fba803b06040a6801c8cef19dc7f646018bf61802432c4670b16053488c434f87a60d3a431c2e123c521861c59302870b0b641c2485b87163f6a425c6b507e60b7412f92f3081d21062e08a46907f27341b389c0905b095c6dd409f813e028c05089ae813f2a4c04f89ee904f0694793813111111da63b4901a8d1301c434443398b620ce240ed0e11d59098613092c490370f4c08f4813a1fa068232fc2e70cbd0d1e1f283cb04be0d1c7ed45f1879617c2408d0391619203e0a0814315c51efe1f881d90d2e0f3c12f82dd0d2a103c670881f0192319c84b8d2a8f7b01c495147aba3321e2c44447a987a2047a3d3c2dd195d1e7e16e825f07a60fc40ec869519c2470c63382bd1a5603b4075879f212d004683983d105e60df49028197002240ac3d1cd6325b103ee16580fa8f3f161c7824785a12e3f240d2474987b633d239fc2e126791cee54d820f15b11c8617383448e1f169450246d186da3342343cc631bfa1a1607a810326a519de448876f0e623edc977817506ba08a488682f9098519a61f286b505c21dd4866808d073e18fc68182b884ff3f4c1488b5305f609fa32fc697206d19561e691de8693473c7f585b103ae1d9c2e58b4719de433c8178349244a1672329c731152a4dd45df411f8b6246d40f9803501230fb408f8091111d08c690782308c8346e481c46378712427209ac13500c6069231ac6670df518ae12f83f30d6a0b7444e8fe125e61c3c329920f19ad0cf61f0876503aa3edc448833d0ff9186e1f28ff88c2f097c1f58fc91f6a338440f822b241d184639d8bfe8c1f0b648ea460b8fae22543b792ef0e6205d454a45f185ce477a2f6c6690e0917ae39585f28b530b948f1459b85be478a2c4c7630cce1c4c301457d8e421d8c33393170c0514be3a4873e8a4303947dd44bf878205fc2e289e0894b0f9c2e884a5097d143e9628202898f)) (q (ReplayFast.packedGroup 6 0xd3616f85c107ca0d1472a834d17462bc426d86fe869b17041a2877d15da14643e58fb720724bbc1a68b1e83fb292c72a8e97141a17041f282df068a39542d18af10a321f2c7db9039164217c455881fd072a0dd410793309d2f0f8474b8ef88c2b170430a4ef987ca0b7c2d18f03139e05dc77c4f038b461d341c091df073a0d6c0ba8ef99bda15744f34ee7908621147db87bb2072312c5fd8a5c9dbf40e45884e978b460f9416f83451d2e3b7a74cc843108a3edc3dd903918962ada74bc5f10e9a0e048ef839d06b605d497787d71d1f1eec6a7cc4b17f629aa557ce5505be3b9c5578a4d05be2abc4d185bf1a9d3a363dd8a0e933f1eec4cf4d4f94ae3a645ff860f108a353c50e4aaf9caa2abc50685c10b462e8c3088bff1562211430787bb18962bc2557c3e5155e3a3c1d685c114122ffc4218fb71d1a40e44e74aaf8b820f945578fb7259240e41d6825f1d1a3a5a557c5c10b461f2c4218c4b17f62ffc576860f155d3b9e5258e551dce28341af85a30b82395477acaf124961462778c8450bb53b9e4fd835f05be3b541cf91df1dbf2c440da8ade943721149b88a1a9dab0b7c1f285a325921f2c6258ade9d93210c7db8ebba0722c3a755c843108a3edc3dd903914f13a6652b861114293a5e53b8611163d283e6258bfb141d3a3e2e092c910862ffc4fc4e8d87024432742cc4b17f629b2731c843108a3edc3dd903918962ae250dc843108a3edc3dd9039189629b450d8a5c9c7b341c2d185da997f0de465f4c75813631d271cc4db149138760938129005a035270dc0b1165538263418a089c032fec5584dff89b627e24f4c351074e47545dc41fd8b820bac72a83e30e9a0e048ef8351073a0d6c0ba81fd1bda1f5c3dd8bfb0aba27a2694c4d51a5137f63dd8ac89bdb135464d4dd5952a05b26dec8d5236e23e26ddc87d12392ee61e680bf177238f49f54da989aa13744854d5589aa2d6a6a4ccc910762b226a3c3cb05ca477a1a6c38123be1d341a64d4189ba24724cac9951c1507be83a81ee9a7f15d442287bb1a772fec461499581462652695c5dd1a0f16fc5264a1f8b462c449ea898494370f8c1c091df073a44324cfca1b133e14644a2494b943e252a681c35b073a102a678cbfb134524e64c993d516411cb64e893d5127119ee33d849c84331cb40b3821890bf287442f89a299cf1a0c50a4c018a023b8250fc9a510be287a53cc9d117f629e2331c6630e0523766008e0a917b22f45fd88dc9803028405189ac97eb34ec46280a711c519ee33d83b897ab136c26e88ae96af06bc5fa4a89951223f2065c3d30195244e5ab89129267419c4994bc78f02483213bc2cf04ed10461ed8410897f1e0c60041c387ba12fa07bc1c301ed01de3128076917722ec6a0451797aa145a192c325178d09ce1d6827285030f8c1404c5387be314a5fec78117f905ce347817286670f64199446d81922e1a20fc46d083d1a8e02a86a2997f0b648324c8f87d6323a0e6c613039931d67ed825f07ca0b649e483cb18e927861ec89e0903f207c65f4c5382f63552371c3cf18a517162e286e299bf16942ec4cd989b62e3266bca4919a34f545874ccd878227ca591cb2909aa2c8a65aca37195f4f5457e4cab97f629fa650cb3709b62ca264fcbfb150d32461698c9c99030f3c3dd833725423eac1b1836d027628ac902872b149d1fa61e08fab035e49ca20cc419082e1fa263ec5c126b217744218fb712e62ed681c8afc94df2fec6258a5e939329bc4e448bf8f0222fa55ec3bf236125a60a18abc8b2713f42c9446b92d20d944ae42058b6a174425c80b919b506662e8847f08d602e405780e503320812235c5d108fe31f4235819901ca2ed263ec3d102c207ba5dacfbb074e2ed466d4c079d0a301c757423184be08c217dc01b05f64f222dcc5b91165316e9db88d511de248c458861511f1309e62d8c2698f7093c781472f8e5e1d8a11bc2371d1131de12a823b1e452d3e12a82471e19032e3f780cb169d08de78f8f13046e3cf23c7c3dd19351de606e80db0f1d08c611482310ef20ee2567c2d9095208a46a442fb8cfe2b3a118c2fb045608c263accbb0521316e9899046905b186498645478b02151a064d1d1019108e611c882d1baa090c78e4c51836235da627c5f7227531062fd8b598bfe19ba4bfc5a312fd2d3e14891e116570a5c3128290833b08a40ce90c69267004c6a38098921b2ca455d8dd713a903260648b38915b051449985d881930324456879b8f022e42187c30f0f36213a456c9e5115924164808783124d1a3e34787830f022e8a467c783171922b606488ad247a1a3a456c0c90f021e0c91e8b8e8d1f2d343be8b488d0f233c77444798baa330a145cdab039308fc74d40c981922ce20c7c4e5166d03be179874d07d60df40c79181065e4bd481d40c98d0e03bc0648479039215742af85570516022c459890d00ea36aa343c4790aba1a1a145d2ed17b2211445889230516230a343c5d51a824caa313c8ab00ea24122dcc8f527aa235a0e4c1c9117911f6216862718f511e62ab847886670f6c1eb8a2c83934a441e083cf0e8a0afc876847d074a0e9c1ea86ad0c06085c394903d217a0ccc04d83630276072223cc8ad0b4a1a1c23c8a4a8a87308466c4479819203bc2ea84790f7e16e41f8825f079e0764670869518ce) (q (ReplayFast.packedGroup 6 0xcb43e8c26506491ed61e085a50b820f642ed875716ae4d7a2bdcef91e1912b61ec83bf0da1067e037836f0375028e5b7819f014617442108d40814712b40cf87b5014615ec38b87d10f061df44ba47d193221e044b8457b895a1ed40518e5512ed028e2ea819f095a1ed4051871702e5028e72a87b50baa067c2e884210a0e12b44dd857b1caa174421089bb0192243405186a101a6384c7048bfb10fa1f423dac985117a1ed406484ad13ca067c2d180270f6626542ec88bf100d265643e88488f671ecc55848bd93861ed40cf82e1267a27ec5fd8dbb0fa11c361b4870c895b12b44c2464590162bca256c4ad0e2e067a256c7b51a822e4432284ad0b4603ec4e14645895a1ed406491e70b46247c2df85dd109e202c55744ad8f6a265428b84ac8a071eec45e428185020aac2f744ad932a1ed4064819f0baa1a842568503138615ec5a486830a0e3e6a2bdc3cd0a0e4b940378d9e8a07032435085d51a721912256c9950f6a032435085a301a6140c4e180a3139249245fd857b0b7e1f442568ba29393028c7048e0693871ed40648aa08a07238428189270c22230a4cac7b51a82067c4ca873f167126563da80c901a6168c59c82e11386272442289950bb927263dd8bfb1186028c1638e0c93871ed45c8835f0192168c2df85dd108a1eec6a789b2916f22dc62588d8932b16fc5c848078b7e2cea3dacbd7033d11e63dd8a7883fb01cc6d641b585960efc689419f930a48f40da81fd14de06d40fe89cd036a067c1af88d514b616fc50e84dd0b4622b42ab8a4e836b48f40fe85d5036a05cc0cf81b508f207f43da899509ba31ac3dc880713860f641bb8be0932b1e0459c47b581922ac406487b38f022a120dac1b508f213740fe819f019224343da8c6b0b821ecc7db9039161e1df459047b5833e03240fe890d09ba31ac3da87bb17f648641ca490d9ffa2ac20dac19f05c211e4064810f03691fa655b88ad162d06d68de83e5068a034c0da8bf51c060b1c55841b5836a028c1638e02836b26cc53581b514ed11e60cf891c83fb48f40fe441187b64f4a0fec1fd033e145c0cf847903fb067c2d181fd08222434695441183fa067c06488490f72235426e832198d628520fec19f0b4617043f485c103fa067c06488431092213c7db87b9101640e44ca841109ba0c8463e8333182229da190c32115623a045a643218e9a1374977817510d60c846358a7e88233edc49583e11202479c208840106c60b0c2e38dbc932b0b841e691df143d243626e88d0918f0fac83041fd833e032406981fd014f265470588b5014e231a0fec19f0b4617040fe87e99a8217720fec19f019207f4421884f101621143dd87e917ea24ac5a68c6314191fa62e08fb72072224406483e10ede4bbc398890d1c321fa4939840106c60b0c2e388f9059626a2486d2ef02ea170481c80c913922404435890c83fb17044218fb72072168c170835f143602341c089ce833f48f40cf81fd132d198e3598662976b08b415d419f833e292a557c37708210d4e07180e70025067e2d185c1033e0d4c5578bff19ad2abe1a9819f0b82210c4278fb7101640e45878c9106a607f42e08bb510850d4e0cf85c106a62ffc5c64353955e0f640cf85c106a6210c4278fb7101617840ff8be302ea036413f874d10d632046488a6899030b1495b4321a1120c8213fc3eb03ae0f4c12f80bf05b609fc5f74aaf83fa2ce20cfc35303fa2ce40cf85c1155e210c7db85c11dbd067e2e0874d033e2abe6648557170108c600b8230833f0f642e08843109e3edc40585e103fe2f8c0ba80d910d6067c84583209387279459d419f87d60b8c0eb83d304be02fc0cf8769165631221a9c35303fa270a537ca370f02296a50cca6f13a9270e91e89978f362ce21a9c1fd06a6292c2d185c1132e2abc2ed83d90b82210c422884f1f6e1eec40590390bc22f8c0ba87e9138628647648859135128663a68a1922e92abe2e08aaf17fe2cda557c5c1108621147db87bb207227241f589d5108a1eec4218e8517f60bcc1be910d0e9e2a1a4cbc5c10b46176c4f282e30b82168c4218845109e3edc3dd880b2072265c2f081750fd23ab455782c513512abe1ec8be30e9a28642e39175155d28661b1837d24e60efc4d349978b82210c7db9039108a1eec4f282e3193e27242e3837d1d0a27521a9ce9706a6265c91e8d0717fe29224cbd23d06a63c744cb884f10160ccc5f18a5b1346213c405884519020cdc1b68a18932f3c741a982db109e202c4228a5b1e0632945fc8f13132d3c761a981fd14613c4e1be86e286a707f491e85c10b46176c2e08843108a213c7db87bb101640e478985e10fd20d4c4e54f138b82210c7db903915ee0d4e3a683529e1b213c51b880b06663c341ff83c113453c361b68a2a9d2f07f44f28e9714953c0e3dd85a318964e3c04d93c91df6287274bce9716720ccc4fd85c107821b445884bb59f6e2ed277cc5c1108621144278fb70f76202c81c8afd0bc21fa44e74e978b82168c3a685db06a70fac4218845109e3edc80387bb10162d341ec85e117c605d43f48353138d270e1ec8be3134e21644e14e85909e202c42287bb10863edc2d18a6f0fd2178264fcc9f13bd2abe74289df203e271a0fec3e505be3fe40fe434d84ce1aea0fece55155e07f44e68e55069a0e56506877d1411) (ReplayFast.packedGroup 6 0x3272112c10b00d6028c0f38b890b4616f42ed88450f76042c70041e78b46079c5ce85bd0bb6210c4278fb70ff2202c9da85ab118a26944e8825f07e203a416d836d07ae05ec15b9307044a0e422d5c3c1151e176c427880b07fe0db459041e78b562e2450683c10b4616f42ed88450f76079c04d88431f6e4ed4427880b05e60ddc20182c314b618c61e7825f10fe31ba2d5cb8913fa168c2de8ef4821701ac2d5891d00d6168c4c88bd9109e202c1ed810b0c6232042d18ce30e6e29c2318c06b0b462f64427880b07b63204035810b132218c42d189bb0b462f64427880b06ee100c1618817142918c62d18bd9109e202c70c8aae821701ac2d180a3021618c45c38ce30e6e23e2318c3db0b4618c44dd8ce317b247cc39b884f0d4e202c2fa8c0b145518c62d18631101220045ec463187b6168c58d93d51f5247cc52982c30d4e302a085d0e9021518366518fc884c3098440c45f5858632722d5c0fd0943213c40583771831042e03585a317b2213c4058bf915bd027e41884a080d72ce4035809f021514f626e85a318d608f64568aa88217028c0858b87125648642d185bd0bb6211c3e38b1303c305ec0cf410b814624ac26e810b17ea078411e89b483c32e1c5dd88450f763802085c92b09ba168c23685bd0bb2078430788490f7221143dd84dd00de042c50640a1814234d2085c0a11bae042c16a8aee83c3168c495846d09ba16f42ec88470f8e21143dd82e703c20f9c2f88721011a0d8c03781bb02f627446eb8ab883c30b9c495846d0b7a13742f891d50e5a252a04fc06b03c2027a281c84311222fb447c43218e6e14f20f0c0a3170e17540f084dd23a20c8466184dd0b4616fc2ed88470f8e21243dc83cd0b324cf492d8ee126961d841b1875f0de21bdc3ac8e911dd23bdc7798eef0002183431886730e6617d43c98c6b00de00940de43218b46028c5c389bb0b7e176c0f084dd23a221243dc832089fb2a545df805300c641dc96541e385b219520f0c0a3170e168c2df85db108622445f6921911e9029e41787bb0b4614340a181e30f2a128c291409f80d6029c2df85a30bb6211404f84dd0a05027e035809f014e07844fd85a30b7e176c421889117da21143dd80a11a9e16ac92481e3027629dc2f58aa683c334fc47040a7814e078426d84dd124d078604f85bf0b46175c421889117da4ccc47c89cf0c1e078455b40a785ce0f2c89c80a6813f028c04f40a78b46028c04f89bb09fa034c05344fd8146027c2d185bf0bb6210c4488bed13764ccc515409f922e11b404f406b80d62e42203c5d7108622442bd42e994662d9c57c406b967201ac1e685bf05d2028c40884fd17fe211c3e384211a1a101c2c0817506c63f1489044fda43213f240bc0e90c3520462df85a30146486427e8bff10863edc448881113762fb451548118146294c2df881089fb168c58783df17321cdc54b43479272296a172d2c10f0901ae27e82e516720f9c2de85a30146176c42387c7068e0b7c0748d0d10be05d48348cc701aa048403581bb121a0d8c40b434793f6168c2de85db108a1eec0ec82df084234347d9858f068e353a27ec0a317120b940ec82e90b46028c2df84fd1682276426d86110bba2a0c42282db0f760fc407484211a1a097c625858f056e219c55f44fd85ca0ba405185bf09fa2e145ff88450f76217c54d8bfb13ed217e16f83e704be243227ec5bf170a27dc5ff88450f7607642d1861118960b7c2108d0d1f66163c1a38a6685cb0ba405184fd05ca2d349de885f03461cb4516899982f63992396c5a30bb621143dd8d110e5a3aac731838f18ea079a42fd3bd0b46176c42287bb10be28342d1861118962bc465f8ab090bf282c16f8c4b1f662bba172d3bd0b462e6c5a28a0714aa2ffc3088843108a2ab47db87bb05ca40e46258b1d1f662baa27ec0a305d2168c27e899101464ef42d189bb1c72168c2eb884311222fb44dd8a2b05be3ecc42f499181462e1a30dc3ed1f76080c2c0861a921b03a49618d0c8c3710f42248191185e2154090802f03e10e9e171861a85d30ba41d38b388af72fb457b44fd966a26ec51844a980f604921d3c2eb23aa0f347fc83a717724d2c748808d1d5a1d841248ee885d3028c2bd89d505c6028c1f2890d01d212a44ca911f242602346639069073e387406a82b709fa0ba4090490d93ee270c4fe457b921a15ec59a8bbb108a25d63dd8caa8af715ec07483f103b2168c12f8bef166a2eec42287bb18962c0455d457b8af62d0c5dd8843108a3edc3dd89991522327a2bdc5a316862eec42188450af626448038b4c921b0b8c1f2890d01d226546869213073e4b0a486c35f05c6168c9de899f121a2eec4228a1b16ae1eec4ba490d973a4ef41af82e30b462c2c5ab85dd09aa3a3c4868e3c96af21147738e8c96170d7c17191df073e2c2a4cfd3bd06be168c12f85f116162eec4228e99133d2c2e5ce8ed514a52c0634a83cf14f3338463344a99a1a10842c780e907e207642548bef068e018c359822e941f27f4421889113932fb44e749c38b46268c4ddc3e11a21265617591bc93231eec51b897585d617c47d98a0e921b22543eb922d20721a9c5d38b00917f16f45c448bd9df60edc789487d87b60f5c585419d8e9a0fac0eb83d106fa323c179929110d6067482c8603032a331495892d10026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47c20dcc0a307ce496c1e683510b3247741b18b87074e123417385bd0b46176442488470f721f1c11e853d0b2605140dc817b1641164e63588f08a7b2b9c29e8924847b29b411e88e2891b168c6a085bd0bb2210c3fc88370b2612343f488f88b272b946298b16874f0f341f385b5268a33dc793820286670f845a642e9814e008c59c835f01462e1c1e693bd05d2164c1d3833309ba244c2b28c5a8667168c2ec833306c64c0a2c9c3cd09430e0498142e9970e4ef417484a109ba36a446a88ef02f20f841ba8ce5028a159449144a18b46176442188491f6e1ee45488a1518d62352174c3cd05d6477c046863f06c61f0c174813b224216d425087370eb20002250cab7028a2c5a174d3270b7206e2011c0a700460ba459c448d8e6e05ec62c42e98146073c5c385bd0b3227ec2d18d4f0f76211425041cf87ce2654175840d073e2432011c0a71672028c5c893bd0b46008c5c3848d0bb2137446a88c311c21c7c5484023a77a0bac0e780231f66186a011c5a3091a176426a84d305d617c42e182e90fae2a4451d866d0b26008c96a45f18c7e1f2c6a789a3138a273c39b86408b87168c24685d909aa0bac1c08a4b07c22a443eb87db0f7622646a789e70cda45645d3448d908621147db87bb152209fe6788a14839f0bac5558a53140a2fec1f087cb1f6e22449778d6102ea2c6c1c091df07c63ecc1ce835b15d21cc43b986a7174e34a45b1409f8f961f3c04f857e814f028c05381cf167109861e781d907da0df4179920525ea0cb413190bd064a1d2c13041cf8b462e8424685f107ce2e1c39085bd039e09fc461865513a109fe13f82e789ba24aa13fc5a3017d073e2d1827f09ba230c47788f907be1cdc0bd81ce84ff16f42ec80bf108e273c2e188c2817f16f42ec86ff108e23bc2e18ab6814f028c9de80a7170e2ce42f8827f017e168c52d8b21125605e41ee84dd193502fe2f882e70b4602fc51588d50cab13742ec88470b871f1c0f040bf8b4605e41f08a9119361f6c26984dd1b52226447c866d255a170a053c0a300d6168c5c3865513ba29bc5a68a9102f20f843eb8ded014e02fc592465581464ef417385f10c362e4231fcfb70ff22a445158c531439186e2d1861b108617646a08d5514962c445d38a910d4e1f6c44c85c28c373edc308ca91149512866a085d88667211c3e38333145a078446a4333908e1f1c4218fb702f240e40dd806f11f509fe17389e8817f159459f406b8b46028c25080a300d602fc13f8333176e168c25085a30c220e444218fb7276a292a308c6b5155640741df91b1163517d628385171dc116e60bd8a2a894320244008b87072316f42ed434789b60b349f0427f817e028c5c3827f0b4616f42ed884f10160cce6488b8c84ff3c2403540d38162212a05fc06b01a602fc26e80f10baa2edc66140d3817e2ce413f80d30d4203c40518b8709ba1754283833314ae339c76d43338b4613742de85d9108a1fb46888397071e2e3413b8aa081a709fc03580d3079a22743ac930281a703c406988dc84ff03c403584dd0baa0a2466140bf817e2ce20f7c84512ea2772085c17b02f2232205fc10b017e2ce440a891c817f02fc2d180a303de245c2de85db108a1eec69d88b683df02fc2d180a303de09fc03585d307ea028c855928506661a848e6877705fe3bbc834821b02621d4c842895e86670bac6ae808c83df02fc05181ef0b4609fe5a185bd0bb621143dd8a1883df02fc05181ef04fe16f42d185db108a0ba63dd81e285cb203c4e0814513fd09fe4208a9b170a18444fb41ef932a287c52541e39a9e27ea05fc1e3017e042c03587670b46028c0f788f327aa232c0ec83f50ba642ac942878483df01ac05181ef044b42ac16d83f503b21d9c12f80e905c907be03580a3034602c40f789990fc22882058c2db0ece0fcc84b825f079e18fc8fc80e3209a02c460a935683df168c17484db1681042e296806a817f078c03585a30146474408583d3166a16f42ed88470f8e02fc47988e702f64f5438688cb11fe0fd42e98cfc817f168c65a80bf07a642ac61e906903dd078e03581e3197e24043b382db1e25078e2d1822503c60ccc2de85db10863edc480827f01b203a40fd8a368667028c5a1422581464ccc085cb350b4616f42ed88450f762b1428c89dc80d701ac08584dd094215d20f3c265118d042e0f3810b00d6168c051822506660d1c5c485bd0bb6210c423884f1f6e1f1c40593b50b720e444718abd11f50e461f880e904063eec0ba858118e604ec1c845b9942e2af45164347868e20ac2d18b890b7a16ae5478756868f0efc1de8a6c8667168c1998347170e16f42ed85b9109e1e7c40585aa868f097c16d834707ab0fc4486439186ee06e2199c33310560e42199c3d507ae0ccc47d825f05b624321c8c5a3173a16f43ab83bd15e108960f3810b00d6168c05182250bea2e242de85db1086213c7db880b276a186c1c888e28c37296c0748421087a34342c0858d0322052c78245f5814601ac08581e7044a168c5c485bd0bb6210c4278fb710164ed42fa88f1183e238a2faca5b01d217d430d42259712168c2de85db10863edc9da8225125516ae6488928844b09fc0748a5a83cf042c03581e709ba15d442287bb225a27f20f3c0a300d6042c0f385a3171216f42ed884f101608944da8391858a) (ReplayFast.packedGroup 6 0xe7c97a4487a71234da240c6430dce468c35d84870902177a140c37d05e60fc40ec83c920b233142f992f5065a40ec00b8281040528ce041931323ad287e6168a1f145b06bc6284a1f9cba095c6c24a1ba5ea4bda332c6652346192416048a18a6e22844614a19a57a01ac1d692f4942f151c1054a0787e2076412f8695079e29e4605466389de198c34685ed27b101ae03592bc91531acc5da48a1914223820f2c3c70b4a0792415cbd5105622a24f1c3ad05ee32dc15c497b89c22d74545897b13c527fe07483f103b20b6c12f83cf1816030c6708b5293db0b6c12f83cf1829132601984c8898f099486b447f87e211fc8398d6325b2131a4f5c5fb0bee1d424f4c5a5126d279e9bb833093b7162c0b3842b0a6927665cb926d162d00661e487670031270e51581b914b527064d18a4f159228524decb1f09ca23e24dac5a1051b2e943ec87c70fae20bc14689a98e6214dc2ea93271b5e0d8c38a89a58ec619b42b9486790ce25ca4cfca570f0628da451cb97114628324ccc5c126e6176c42287bb27aa2c5c53b8ac9139d1bbe33086ef0dea460c30149918e021c0c4c6c6610d1925f64aa87b5136525d62d289a292df04ac09380550111257e5c6895d8f062ce24a5c5a1172924e669c92ae92631684527483b950a25cc59f8d4913b91c8669788d088470f241c4815924664fac1d291a483df139421140198c66486c27581ef0b2200620e1c36b0385063617983d102b248a40c68720828f16941ec85c1108621147db87bb0bc207fc7d5938f028e04fc00140a78e9e029a211c17f08450d0e41d925282a703841a18153040648ec091492989ba2b52492d24d14d5244e2728adc8efb2bb43be8af091c71d5498a857291bb348c96545ed89de17b2464c1e1162123168b48e94916f16f49268a9e894b028c2db9121094a07d2451cac91561152e4958ba30d3a13942a548a1970e16f45dd924d108a248c6fe88b0913302844ae487f9bfe27aa438c5bf13f9219e3c1898e90bf0644893484b8142264a2a1c5430c0520e605089849057139426e897c902f38ec28f8eca90231cdc5f6883918b1203e38b8b868e9316943c087488ff326d45f689a88fdb0f5c3a5c7830b4a0f0462e469d941a2ac4929892a84c70f3c1c481d907da0bcc34e90bd04c61d2a3f4c5a520311f6e5818565162d0c1627b80c30d2e40c471342239c820c141848f0104463d2a310c6211fc51f0e1ec88708f3f47340b9479b8252048427b80d48f2b13dc06081268f272fac3b147918d6a1c0a3c2c4f725991dde744921d1995060e0c19328840b0d0c1024773873a04e2120c7730eee090412b8db88eef3c8411f8df68ee73d8c6e982431e35019603281a08ea717dc7ee8d0e8e434b8c0e8443d89ee0fb421e82030e42049a396c4f1084e1322287c3ed0a1d1c860c88c308e3f0b7c8ea46b98bfa1ae443746f7875a0bdc62446b19d160ffa356c2db04be2f3a1eac2db04be0f5234dc15703e119e616d825f1fa60a4498e812087ab30141ea465580f2004a0aec2f325cd053e0a7815d002518fe3a383f305b6097c3a0835b196e0e7417c8e1a8c374c7c42c4617925a05fc49745f1842a004a2e1c6b5113a1d0c687459380e625e22bec3cf0c2d15de1cf826519f510d621a84428a7b0bc468a44a787a231cc0a88c2f03e9123624686cf266d123675486e11dc911c616682d7114110d66678434889324c44b7814912b110d6326900105750e9e7ac8e0f094e3d821cbc6190d3617f4238434999de172c5a3876703ae16c47f58349219e40bc77e438f9326263c3bf897286f326344c9926d12d50c8696981e085d30da413b427f86ea09de1d38c4a83f705ec0bc8a2483df0de43a3911123bd078e0f189bd028a27b20f1c14102862b420dcc5bf07be1cdc0dc8577152d008e0118b2883732fb40bd83208143008c5b7406b84ca004a011c0230142233c03540bf86da19e2050c0a1176e028c01180a1017e35040dc8d54817f2e1c2d185c514950286035879b00472ce40f7802300d6028415782e6814307bc2d180a305d207ec26d80a1170e16f42ec88450f76168c2cc81e28143136c2d18ba1170e16f42ec8849108e1ee43e391cd017e07844e7806f014102fe461860f017d07ee0118b8c83df07bc17480231672292c2d180a30b822e3426d8b8702f2176464d8843108a0e5c1c783dd1f6e1fb40fd921914ee09dc40a88f883f72c440fd80d90ece2b3a0f7c2e90046168c051827f168616f451b8435166e136c0f785d8886b028c01182e904fe2d0c3b385a30b8205e421a84db193627741ee86ff15fa1e4456244358146008c174827f168605e42d189db194217043b38c9b0dfe0f74561879115f509fe21a80a3170e16f42d18449091a09fa224cb8719b205e42de83e90b46176464d8845071e1eec4fd88a317f6353c47082df068910d60518b870b7a168c999852d086a1124246c7bb108a38e42ec4449943a14644d144358b7a168c0bc84350b7a136c75d87d70f76136c2d18dff18962b7221acc9b0bb20f744e7860f1d310ba601182e8874f0504959435187924772174c06b05cf2e343be8b90847b32ac4ea4023967219a401141b98d6a0b8c5d340a78e8e40747ff837d0d5a1ac42be85728047008c17480a703722ce2070c43d089203845fb84351ff60e7405c8c2f258a)) (q (ReplayFast.packedGroup 6 0x7641f8872b06fa03a42ab843d09ee0bdc61b92c3198e3c440df879a80ef082c1be80110b6602b439583f103b201dc03d8d63224e144c0aa8565040214d43b08ca5085210c4259870480f716cc21581671fee14d4834927c80ef0fc410180110e5602b4105837d00f6455c1f892c304ca0eb40ec87610432059478880770dfa0ab43f34219819a3ab4774844d04923a4203dc5b30856059c7fb807a841702b42ea801104e603a41f8872b04320bf414f912700d622a410584f70aae15941588693244e1a3437b8f0711c647dc54142b18b1a151c9dd915c853f0044056827307e21cac074821905fa155c961839f14ce4e5c189806a84e71cac1f88273191e217c1298d631f76162c23383f1258a099492c82b70d5e0d542c442538b6610ac0b382530a6a144434642738b661cac1f8829f02ca41cc13988dd06624b0c6068426853f16cc39583f10aae0a7c893820713b6119a14fc5b307e241a4663829f019a0eb41cf8f0725964aac6068fbd2166133a056c83905620b0405680110aae0fc439580e906fa10f43b085651a1a426c0e442c185621fac1604307981a14c419842c187e2004439582b101d20c442b2830714ce468c33282c1045e018c68643118b660bf421581670a6a162c210430780221594158855701d21cac1f8843d060e426c686430787e2004439582b101d2155c21e876313d6087c84340ad85621fac05642f78b660c4418f8077181a0c1c29a40ad85620bdc1be80ac889b0c4418f807719a510f62d9842b02ce41a4213d2db0a690c562df88be85ef0044158855701d21cac1f8821905fa0bdc26092c3073e299c9cb8a19062748ec0318db285ef0fc439580e904320bf42ab85b305ed0bf607482f310be065c538801285ef0bf45ed83ad073e0bda17ec48105f908662d9842b02ce086452a82530a6a144462442fd8c961d8a17bcd37090e27ac68d42b180220aae2b2828a853f2a146b1829d8a2605544f342538856059c95f92ea8023004441c42518e5232dc06b413584be2a1203dc3f120d2080a012c82b19850046008804d004a13dc17180e90f7e0fc409a807b04a20df411991f7075a0e7c53c916d1a190946171825101124be49bc929a84a313dc17180bd024d01ee09a8025002213dc17180e907e201fc03d825106fa08cc035875905fa198a128c025002204d402684f705c603a43df83f104a2020c21e91f684a31c8c33142338e521c8c3ae8c670e0504d60128011022f03a427b871c81070eb41cf8f0714364aac6068a1680831c8c6854011804a00441be80410466022c97f813508fe41cc08b9153010609f402d858b09de19b43af8759090634f42a386eb0cae1a3209ac08b0f7e157409a423384661754128804100220fc40ec8fbb04870a9414f8cbb0a9108ce0208011004a19b40e4c3f103b236ac7748243049e3a6c748829d19750106008837d004a1efc020808b0cc64a441198134808300942ea8dab03920104128c5d10ae5010600883f11f76081c15590b100810726756866d04aa3ba2008c0250f7e09440e483d125ca00943df8251039211fc2ea8573004a1efc12881c920e6237496c801108fe0f445db83f103b219b427782530e521c8c63386fb0d1a08e465e829d045a4d5a129c3d10ec64e0c4f5821f1a6e3c1c17b8c67253a1d420e4cebd0392022c95c866d09de335468f41c99d7a17546d581c90ae619b412b8ee8839336ac75e83f10ba23eec15281c884a3175412980250f7e09441e882818ae6198c81b872305ee4aaa128c02504a61efc1f88ebd1d5a09446d5808b257204d4277866319aa1d04391846f0661094e2ae808b1d7a2a3c756424d8baa15ca119c3d125c904d61f8808b25fe4ae499f84ef040e119c2c0858d0991009601285d30842009446d80d70eaa1c5c8e685d3103a44ac855880d1dd20ad48348083184900960ec85d5004a3bec17982b106fa065c0088281026a03a46868421032216042c68c31098e4b143968572826b0df475e82ed04a63ab2008c2f307e207641e8801101ef416466240258b3208cc1b18025084201344ff85bb26e602b416185db109e202c201883a815b2f5c2108d0d1d5a03dc77490b1015903de12a82491b563a4407b9109181a13c42a3402584661664145802505da093475683d10b6e4b946398dab063e091c7484025889a32941f881d904d2097c7e39097019232ec18983151d2238ec77b80250fba403c51c8ecb084e119c99f81350a910936119859907e20bb4756824d0ec20aae0768ead07e207647748c2704920aac65d8e908517175428488bb1dc109367dd82031c3e17446639069170e033470580f5114108ce2cc8643046601347d682ec8467190c75e8ca507e2076412689ff1f8e032414580eb01da0a940108e9b04663a42145c3f104064cfc09a828a849b190c75e85990baa0bb46868bd720d240ec2b984f1049a3ba48b48a8b8eb60cc2126c24d04ae3a446d5811919a9190e6528a8b0c852a3e1288daa95170fc40ec825f079e3f1c84b8a8501d603b46b18021265d2a161f892c30405190e7568ebd04a7094c12282511dd23a448d78daa869b097c06540ad81d20fc405682b70c860d32541ca83169e36c2541cf4718f6372253cc03126d11f9e9458c770fce3d1a538cc31098d23761e880eb01da40ac46e4a67875a0e7c2434a55875a) (ReplayFast.packedGroup 6 0x6472a88d5170e068c515872102f60dbc0378e711b0e12242844135930a04d403d81b909a2054461b824d20e60f440eb821f03ca08cc668421f80220fac179837d20b2331410f8265002608a483c8c99187e1d5411c423383ca4f5457e8249162d07962e085a1270a2a9c2568b1683732614126807b026a2e1c0dc9215124e07944a58bf10aca2c3c5b28d610faa345a0f2c9bb27aa2e8c00c8b0e837301ec09a8b87242a09340dc851d19722fc42b2809b03ca15d442188491f6e1ee46b087db14ee23e416787bc83cb139426f890a837305e40f285a1181213942ba8843108e3edc3e38d6125de06e400c8b9683cb05e41f283d103ae00444dd839127aa210c42388370f8e06e4179801920b22e5c6628c590ca617ca0dcc8c911f104d603d824d0aae06745e193d5162101ee03d895f0792488203dc135131e04d403d816514121ed45a441658022292209ac98503ca04d403d81b902ca2774502823313650596008807b039216943da883b169a1cac9ea8afd06fa13ac319806302ca06820dcc3e10372094c4ee82331409094e2d287b513762d0a0f2c07b026a004452989a3146e2eec427880b192104d612685c1026a07944be8e190f6a0f643688859141a273c4018ceb0c65079603d8557107504d612685c100f60f8409a89dd136638643688859139e200c1f582f317bd04d6126807b0f6a2ce203dc52d130a093403d813515620f840dccaab13661694688413580f6093409a81b9141a2e742d2839127aa211459087bb04fa17aa0dcca0d173a35ac451413580f609341c3801104e606e430585eb026a1eec09d873103ca423c0bc8a048373094c2d2870f0372273a129c3e104a509f609d81e484e70f849b982539a222e1a03dc24d00f62ac42e083e5070e0f2413982f304a6443469b88430e5633245534273936629dc2d293d480f74a44126827d04e6323c3a682530c061dac03d854a84fb4a442e083e5070e0f2413982f3191e1d34129860b221a180c69b87bb10861dac3958cc900f6280c929892284e7155c4cc425387921ca42ab80ee849b0044525424987b217042d08cc91a22213c14d8a7484872bdc11ac5c11ac23edc4218cc9166508ce9da8fb910b108964a1892d17f624ea071c3211ac102ce27884a881330994071849b0166026210cc0e70ded082e94d8088839316f4420419594ee4f544aa4155a7aa273a09ac2f3079213f208bc2b5055a47dc094407b85e60b7c1f283c9177e2a541158229032a342c618809c804b177c35d401180220094307807b176e1efc0cb407b804a004409a89ff07e2183c3478767212e076412f83cf19c2094477d80c9022e01ec6a14135804a183c0aa411787e2076412f83cf19c2183c34787670ba6035c8a388db212e1a6410b87550a364ecc25a8298815b2c943c08b68804b00440568011004a2edc1af899681070d0c66f4025804a438409a4025804a16cc008872b07e217541a2868f0f3e035c6988cb700f610a48958d630a264df2012c011004a1c7c0418117176e065e0508026822f1c7c05088668107004401281c917ae013427b82e301d20fc42ea808306fa065c8fb8116832f1754074804d03920b8c27b8bd701060df41058d0d20d240ec0cb8f108107082c1f88083043226945f5887a843f0bcc46380170659086695e800725f2065c198420b8e521c8c633899083931c7c3f5868e82ab02844338010804b00440128155132e2edc87081c8840328343c089dc83930044076868f01ae236c15a8755184d055601283f106be0f241c384090552035c09a40ad8b3202b2012c025002216641768bb7132d04d61738010815b02848228867176e212a012c01107e20d1401280a12256009e8228986804b00441f883450baa02b41be802507a211fc83992d9026a2edc3d98027058e05540cb93c711524b946cb8e83251e08d47494197843e18942f6857282ab16dc1e887290e460c8c119875d18ce44940fb402580220fc41a2912b04063eec34780270ba20092056c0110baa02b41e8847f05020fc41a28135a2561a3a056c01107e20d1489582031f761a3c01385d1004a0bcc0cb807714661c6c277824c80ef323c3948723198a450c3468c67230500968348cc7019a33b46b984ef208500462ea801100ee055405080ad05b60b7401240ad81460fc40ec83cf04be338405680e9044a281c60582b716a6193c05d81352006207a09ac1d91df60fc412f82b70c9e1cac95e92c32006003c13e8fb10b1616041928565142102b605181d91df60f3c12f872b07e204d407580ed015a32ec14881c90f324f1a0e4d06f02ce41a401c82070b161c62056c0ed01d602b43cc9382815b0f3c12f939b182a02b209ac1d91df604d20aac07700221efc4ff82aa815b0f3c12f83f103b204d407580ed1ac64d5c8938017230d01de41c8011015a1cac1f881d900ee05541be807b039220f412141c987e2080c00880ad07e21cac03b82e302aa0df403d91570ec207220aac72b07e205940aa82f3191e065c12980131ac6080c7dd826504020ac437a879284031be43788d2d0ec50556395816507e201ec2ab8d6302a905962d9829c82ab0fc4101872b060e331c1f882e300f616cc61b80cd1f7616343284077815a004439583f104160df403b80e90aae13dc21e8155224e01ac45487590ec21c14392868c82ab))) (q (q (ReplayFast.packedGroup 6 0x44013806b071210842c78d0d180a0fc407481d9038236ac065875b01da213477440cb9d7a032c12b80010eaa3ba2035cd0d030e0604210858d180a03a41f8807d217603cc03540ed9c3e03c41938319181a0ee48d281210246382c150875b201a023c779858321823b5a065ce3b1d7a3bdc1988709047e303474d8ecb1fe24fa42298ed6804f004401380cb004e03b489540ef8e460942076c02700220e243ce80d705520ad46d940cb838a42aa013c3f10022009c8a692291f8616047dd9071213200dc1c4938b0eb6421a013c011004e0bcc0c48c0f06f60ca47df92510b1603ac0a781d10272119c0188d66804f03bc00883f10316009c18a85710ad2071488593730406176c07688450f7600442b49373039615c41c4913d1e2a0cc4065875b1a3e0612077c01107e2062c0138389062a15a49b985710bb621143dd80cb01de3af46d5828b047e092c33086671d363a448ce822e81df421c9308c0d1fe2160a065c90b12f61a7454680fb164902fe58b8bed172d02c62d08cf90a1a439a013c01107e248c200cc8f9137a492453b4011803201ec05680110c1e219c05880268023006405682db117a02b400c80cb0162004412f83cf188a028c03d80be8197006405682db026a01ec75680cb00f625b2065c2d3131d02b6056807b003247444338f09004d02b600c90e900f600640568f09019203ba056c01908da16f403d8011015a20ac4bf85dd10863edc4a48ca912d502b600c860f08da16f403d80111f5a27a405680cb12c6229c0f78970819722c425e8936815b251c4a0889f127e1fb4496407b803201ec09a80a1019602b477d88bd0b220b7490d868e81970f3c12f8c4501961a3a056c0190142004406481a3026a004400c846d00f6055416e8f090d2e40dc53780ad011605e403a8d8482ab01ec00c8135002211b43478905133e1d9c1f98d3102f231540378d850116329c35c8cb71966346209ad1d1003101ee00c807b0ece183400c80a100f6032c7d6813481971d9c1f99097079e0b6c06180cb2792145209ac0110032183c23680c9034604d416187e112ea0e44423884f0f8e202c64e8a2103c2232a09ac011003203240d1846d0c1e01ec050813501361f844ba8391108a1eec51b938f134504d61f983cf04be4f2414b8b2b052214546708c211dfe1bdc4f18215064a453c1168fdf143d032e1e7825f05b6030c04c89ed052e2cac10c801280f7028400c83cf04be004403d82dd188a22f423680c903461f8400c825f01420f3c03d8c4508da0b7445e8011138501ee00c90e9002204d403d853702f2068c732407b826a0064236816500f630dc0aa85570e1d01ee0b2801901420b6c1e7825f01860a5c34882911656026409a85d5032a16dc3f780cb00f60a3c0b34195a6e605563da815482cb006409a860f02ca30dc1194165803204d43078242826b00444e1801908da059409a4167a05615cc07392910a5e150c3b1822d12b5059600c82db1d5a0b4c0b241358032183c0088a3081df004405fc3791291006600c88388167259c4978bfb1299029e8f98a9724ee3f5c9af40198032261203dc09909a2030481580e7016501de2d0898a8033006403d80110baa0d7c03b8c3709a204ec0538a6f017e03bc3c083d9172e26d45c340ef8baa00441af8c3709a204ec0538a6f017e2cfc5a1938506660a3205fc5c1033a03bc3c080bf164103be2e0835f15fa0f740bb836f19c9029e61b83f30d6a349c0ca4077803201dc053872b0b660fcc35a9239113a19c4698858b0b1a1d0c3468cad10ae199c21486fd0a6a133c31682e302ce1f4406640a780320d7c4cb807a80ef029c00c807b26e601dc07787811c320f645c385c5276a134c3eb8fb70f76200c45183f30d6a34c44c882c306ee0fea077c01900f6029c03b85d506be03bc09a83f30d6a065644e8d310e861a343aa92a90ae504d60bc93730b8208043d98b3f02862b243e587cf106e1f1c41889a91f9503be1af8b4280ef0d7c29b89e50f6601dc3c088a30f963edc6b085e111d608d203bc35f13ca080494893730b822cfc56487cb0f763edc4228d610bb2134c57e837d191e01dc3a6868d01de1d8c1cf86670dde4f62053c01100320d7c03d8a6f12ea0fcc35a8d272472227469881c90b1616043a1868d195a21bc33387290dfa1bec26984ef0a9e2d842ec88450f76270421485350b0604ec5178fab133501ee126821f0f6a170403d80190baa04d40ca8c3709a208e42d08b97014e079211cc5c10f6a06541ec93d5072634449af80d902ea4b64815823505e60df483c42359642279458d419587b2386436889cf2422283209ac21f049a01ec11a8c37026a16840f28aa7033a0efc5c983770fc904d6126821f046a13441ec85c10bb6338c1c9935f109e1cc406c817510164b6481581351902065211ac3d90f6a38644ab89cf07d60bcc1be910d06ee3f5210fc24d00f600642ea821f169a029c1198afd186e08d2119c295195d087e126807b046630dc9c293d5043d08ce03d8295049a0f8403d93d5152e4d7c398817510d62bf210fc4d102a241cc1f0935f24ee2a5c0ba80d90e624b640098af7026b0fac114836080f70d7c00cc839002201ec09a8019043e1a3c268923d0276219c4ae8b4917320ddc6a9421f80f60f4491041b989ca247200cc5d51292267c4e68387242a) (ReplayFast.packedGroup 6 0x62c501818d14e61fb4552418d8b4a33d405583d71629062e5db92ed11be23dc49083d70319059e0b387170209059e08283f50ba601ac0c5819d170e16f467c8843108a20dc3dd9309032a059a0cec10507ea174c0ce8207170e05d40d48cf8833b27540c5c18b0b4204145c385bd19f221143dd819d26120f049268003205a2edc52e8a6903970f5c62e419d970e33e4427880b033a2b8c3428104833b2e1c67c884f1016062c0828003134e30441eb902d136d062e08283f50ba601ac001891719f2210c42288370f76062c3038195840e05d40ce418b80d6245c67c884f101621143dd81050006230c98488d9031640b4472418b87ae4f4c5db88ec820b0744601818b020a06545c181cb166507460e8818b020a06545998315153202ac4318b7e83a3062c08281951706072e3a48a98832b04140358914831727d4082c06b13f6062c08293090f76211467c8b8718062ce2082c105000623a42df80031249059e00188e7249a297a082c10518062cea082c003020a059a0c5c9fb0b4201ac0c58195038b05241b88604832b000c0e2874914c5062e001816703961eec4028c1f1545059e98488f117ba29b2035c7eb00d504163dd884519f22e1a035c06b170102f65f68faf15c5027e1b883fe80d7168421f806b01d20c5405e809f032a074416f81e102524c242699246813f02f46868181030e10fc18a8c0501d201ac2d08003020a027c0c5816703a64c243dd880515c62c320b3ccf902ce21141ed83d708f1062e2d0887d02ce2de45698b0702923c5a0b3c3c10b4233e4819884505861eec9c88120820b0c542d080031862048c09084d3058617740c58845275e1eec1ed83d726122ae205ec1671a1a06040c3843f180a03a403585a1000602f408289be817b0c540018c310246048426984f7058602f42ee41e19806074e0018ad883a3300c18a81d11722074c5b784db08d22e320e9c765029214340e985d7108621142bf87bb105e07a429184a316dd07460018d0d180a05d40e588111569072e0018af0813f027c21f8b34813f072c0018abb02921d9428685bd03a607445948a7f013e472a0e8c5d7108a2ca453f87bb2395072e2de800316622a1c56391cb0f7621144f78571164d059e6868c0502ea059c6018a0482cf283440889ce820b27dc4388f19020a0b8c09484d3141e175a082c8711e3221fc2eb8843109e22444058167139227444ef8a0b06ca0f5c08241c5800623a20d4c843106e06762628c58832b01ac68680e905be061c0c08c310241062e18a8195200a22440c5419580062b1c57f8a8705e205241e1820f06ce0c3c5cf40bd93aa210c42788911016059c1df80bd07b60ff44e4883e817b282c4e889c707ae304a03fc0bd09e201fc091418b8af62cd20b3c7f9135d059626a8a3c82bb450c33e40f78372249a065c17f102101065a6926d15f9009e1ec93d31d02249a001c0110ad2009c00880030082032c4988fc30abe160407b9239277a176c421889102ab28ac52d8bed14a503de01380410022000c065855f02ba285449880f70392176a07bc84f1016295c9e980b987ae28aa020c011000605641e880411fb248a47e180af0172167c0b283890abe062c1ec80f700f2348c97140f7a7020742020c0030022430c0088003008206740d480110006032c0b38b8701ee05540ca41a98006004421180cb02ce062e0c58b86833b307491c4195877e17042ed90810596140c47d415d8022000c2118b3881ef000c008813f02ce2e1c06580f7000600442118a7e82ab0f640bf935e8083004400180cb02ce01045c3815d02aa16844a5861b162d06361df8c5d124505561df83d926be42040bf815482bb000c00880410196059c5c3813f01ef0f649af817f14ed032e0ac83d103ae0bcc1f580f71a49021e1668926808300440138003071205641e880412452157c0c680af01724b8417a8d2300f2032c0e840418022000c86180870f62157c5c3818b07e61d9c1c4815907a2075c1798c8f1a4a4ac402040878022000c01390c3071217040b38b87010e0bb40ae88431f6e32a45a685c715f9057667c85dd167a139447f4087871205649f5914d25e24e8c0ae929f005a15c4043418b8b82176c0c2c8431f6e32a457b416586f606320aac2cd161d04fe2d08aa6803301246004003954205540b2937300060062052c6b50e01006600888c31fb227741df801880074dcc1e3800300320612001d373078e000c0b2835f12020066162908080074dcc2e085db109e202c0b280110006230c5048fd910b22772001d3730b82176c427880b108a1eec4218fb702ca4f149d480a50316248c493813f10b22404001892b07ca0f242e08167081a245c654801909d60a9c80e418b8b82176c427880b00223f640c58b3f10b22e520c5c5c10bb621143dd93a9027e00447ec93c5014a0f1c427880b10863edc1c4818b032a420442c82c304d62e8c2e3833d163d06560018b4c831717042ed884f1016210c7db80110abe06142f0885902ea2e643198ca9163d06160088fd91671059e2af801082cb2a844fd815502ca0d7c2e089092491059625e8b3882ab009c5254003a5de000c414414f8ef2097209cc17f13c104d6179832901da053a065c1a90196018c46240fb80ba32c2079c5c11a0d03b60ee81e68197421c9308063035208bc0059170804f)) (q (ReplayFast.packedGroup 6 0x496055906d0b7a268c521885d1429018603081208047008c4b640ab824e1e0c5c68127024a02ac09e8153913a1cc40ce9211014225ac4a48d4d0022226209ec1252472160444e8731024e02ac7e18a4b15be48446a68b10824f205459c4125902a265a055c8150baa02ac3f581970fd62054059817281bf01ec56f40cb91720e6c31d80c102a5030e82089fa81670b8c074879480fb32a4059407982922602025c019130901260508982803f20e400cc01d0b52001659c82350b8208bc2d2801d0032012424f80c305b60014269823d04f20fcc12f82db07b217042f081ff02ea036400f9208809300747848049003a3c241f9825f05b6170411785a50baa4d4c2ee80d91086211442792091f6e1eec40585e1271e412c0ba809b06c615c4280801f824a01e431f91f6803308d400c80f103de08bc24f85c10b4a176c1ec83c10b8216944218845109e3edc3dd880b0bc207fc9c78fab0802012c047801f0f5a1c1a00cc5710ad208d42ea8019003a0b6c117807d019622f41e085a50b82355406f8b7d036a176a065c55f0b8208bc2d280cb0bb5037e6aa8b0880fb007416d85c1045e16949a985dd01b221143dd938f013601f409340cb908a1eec421822f0782077c00e88cd019607140da81a880fb08bc2e085a50bba21143dd938f01364d4c06c87d3003a0b6c06f807d085e157c21a81e9081e1bcc3748ecb1dae3ba409e8ef283d3170411785a50bba21143dd801d04be0b6c0ef8679119a0e6c11940df845e17042d285dd108a1eec9c7809b10861af400e82db01e2157c21a81e90196103c10f86f304262d545b48b6301be2d7a065caf1200e032a0f4c22f003a0b6c0f4423f96b6137c5c640498ae20122002c5c1045e16940f793530fa6177442188451f6e1eec2f0938f1f56023c00f8707000a1e9211ec3d9045e0f042e085a506c64c0478593be847335545b74235803a0f54525409f8782213c405809e83d30f641b881e8846716fc2d28a60845f007435689fa845b0dec371421f8ad211f209ac37b026908661e2934e842b0f342524201860a1e120f7c269003901ee0d5807a814306ac05041e98782357a0f2c5a1115906d63c0833a832b11ec218414f8f0631720a5c11523ed00762b4801c82473edc0ea83e11052053c3fe401d803a2a82053c2c71d0502061078ae4803b2e042b8808102960f34430855f036a052c04087b1079a168400e8003170e33e442188491f6e22443ff81e903ca32a40918b6916060f84977876f2696029c29d820f110e3a1a091c08107161ec42d0812303de33e442487b90006175427083cd2696065428593cc832b06547f641e5836a020400e80030baa295c51d84df03c907be67c88430102007446a890b12561054281891107ca19da0f4cb87143a23bc56684e115da2bc40f392ef0a7640a20f2c3cd2696074c985414b829606d40f280030b7a33e442287bb03d2493498488ee83d333e442287bb10863edc040838b036a00744d18ca9139e0b8490885c70d39079e039865d08c907960da828a81972b945748af101962ada0dac59b010106361ce82a706b1048e67c8845105e143400180b10a460c241868c0681032ce45508123031a06d448e81230006063456f85a3077e0d1c2e082c506e24f846a884d301b23554040812905c62e3209fc5bf027d048e0918b6e83c333e45b541a983522b9206fc76507b2075467c850d108615fc1c991f319c64d7c2498495009618e406f41d3841e2872091c1231671065604d9244829b19d4355849710e5048e550814b031a048c7408809100205342ba84e10ace2d6a0a6c18d02463a04404880119f22e02091c123123904fe1ed875682472ce40ca88b9073e0eec31d814d17e603045e5818d0b820f640e9813f06a6048a0e9c8b9073e0eec31d814d17e603045e581d28247435c091801309a601e481a82c30241074e001809906a6004c091807909a646fc09082c327c2168413a8ae483a309d450e4123a1ae195409141cb9f2a3dc42558e10833b13dc17186b5113a1cf44c84167908a1eec0b3416582ca28ea0cac569032906063a38180832b2ce40c689fb033a06540e541c58b4a07120e5c00314c506a617183d9162e0e0c1b886b0814b1ad43c880a50c3221ba0cec9fb07b2170416287e882730d9409c419595320f0498487bb100a0dc4939418d803a292a0c5c37117f906269848b3283030e0c9a683eb0306004a0b3c23d165104162148cb6810f4bf4404406b89ca16941e08934803b15a45c0806b020a18f43f58b870b7a168400e90ab02ea44ac81682af176e145c2eb8843106e3164398877b0552021c0ab8aa116222e3459c83c30395055e0018ade810f145c2ea85070d4223f469c8f3f010e2382082c1051701052e2af8b86820b059c5c8810500d610fc5c383f10b4224740c0814b02ae48cc2df81879512101a0abc5bf0b42000c1ed9089017a40cc1658a7682973efc0c48383029616040ab87f103e1060603583f12466000c8458ac50b7e0f6c168903282cf01ac00ecbf3003a06043d190ba803b0fc42338207029a00742c5877282973efc0c48864820b01ac055c4211a1a03a42c0858d030e0604617814b0d36004a035c18b02ce04149878a810e2e2e1c2de806b020a059c48a8bb7140602ac45b418b820a1c5c5c385bd02ce0414035902d176e) (q (ReplayFast.packedGroup 6 0x4f434480f303ca2e020a4c863009205243d388388293218c41c82e110c6012499e83cd23be043c05583010b6e07c40bf8b1101c6292a055c023036a06f446a861511f101261f293e313f602ac087937310c6077c3e787c7130a012414240ab821e4dcc43182e107ca008c46181b5037a0f14050837504fe1e1c0ba8075033a197c33180ab07021d02055d3730046230c0de88f902920bc41b380ab041e2382087c13d021e265a0d4c023011625544bc820f058e07f2087c10f035105fe29b81a312aa25244b5820f058e05fc73341e9a4aa2e1a0d4c13d035247444cb41a9827a265c0d481c98aae2e1a0d4c86313f606a42d281e90f7621140e4856516b5020e2de808283e3420c8df81f683d31694920851912a9077e9209309154d07262de84e10bb106f60118922836b008c458419d8046242a0b3c5b5269104f609e808112bd04f68e881bd039247341578e550102008c2ea8b870b7a04f40da84e5130a02840ce89cf02f6059c9b98a030bb2409c3864167855e26cc1808167013609620b3c1670eee159428441b5810206f41578e55170e07248e681b4827b008c461813d1161072698781bd9caa06f43d881c9034606a42ea81df09ca07a40118b8701023f6c16c834d0142141c4b5894902fe0b5473641e9839239540de8b870f620f340d4830103be07a45158949142a0bc4050817b06d20f0c0e9819f04b216dc3e2809b0fe507a63d88b1101c626120efc08114ae02040e481bd161e39543d88b870352038c4c141cf87ba05fc3cb8c9a839348640de41c5879620820dec1a91caa02045c381bd031a06d44fd84e5038906d60da8a08831b0fa41c0901d0e8e46f40c691dc838b06744c241bd9caa2e1c0d481c50ad24dcc4fd84e5037a2e020e2c0811719070602b81a0837b16f43e641a9804624720cec5bd0dfd065e27284dd148104f609e88f482e713745824081a42202041f482e1219a0e7c2e1416582f221a2040cbb72422020491e889d03921cc44c28a4b0c822c420aec2dd1fc1051e1de837105a20fea082c44323b617fc39740818abe48440408bb7020a2e1a040cbb70101041644e8731020a28c2040cb87113a1cc404041179a822dba082d1fd15ed02065888d4d149501f684191bf03e101e6680815d10dd01260a080788047012401182e6809301f4024846901460044082830514d601f4175804908d2028c0088201020a02341b19215138a16944b08081028e4ea2040c04900fa11a4051921500220804082811712c227140a185570101045e0088961138a05940a1855715c9041603e846900920bac08285a5022e1d341f1838123be0e741ad817504fe261208bc10500fa11a400880490146080490a82eb022e0dd428c8141028f1f3c3e38011028e38a471582470379059671481478aae05b208bc04900fa11a40518011060a25ac4aa82f106ce083c10c85571315041603e8469002201240518201060a485449b816706ea04141c0855702da38fc0a28a02820b012403e8469014613dc008820105d602340b2876107ca045c38140ab8fea4a5203ec9970047008c91e8b8680932e1c011c07d07ca0b7c1a2804900461df4055802300fa041416f91e3009225dc1ca8197139904161f282df23a602341cf83811219012608283f305be0d140248ade820b257402483f30046041416f834515b904160248023020a0044576410580920fcc0118105163e40743a383830d6e2bb427591751a62331482e876303824b5a082c7eb0046267c0a385a507ba05fc64d8571047d0126055802302e606740d480490fd60b7c1808537020a0e0480e921b0e8e351c8ef83ef0c42162c2c0839d02ea014c83e81c50e4e4c543b185350c3a32da0e2c301043616942de81c50dfe09dc36c86e5044507164c582c912a904160b9819d162204f44c240498fd60b7c1808537036a0e0480e921b0e8e477c1f786b70b1616041ce817500a641f402481c50e4e4c540828534838b14dc2ea81c50a4a1c5438987630cd615ca0e2c5a504fe26220dacb0f027a260a0d4c95d033a05cc01188670a32050409e87cf0f8e2c7c8e6899f06ea4c9a0cec59b00f905ce05589fa828f05cc3c18146832f05e42d2827e827b169409e4173804602ac4fc4127873a4f0a03ec95f0047008c1af802300fa0c140508469130902960bc85b880fb049c0528023039e01f456f85a518961f2c7db86110b4a29340bc827e824f008c17591bd014a02ac01181cf134605e423482eb0a6e068c4e78d610fb21f1c050820102ce399c1b78e6903761d8412a8e6a814b008c17591bd004611a403e81cf129225ac4b083670a7a264a03ec07d0512008a03ec1270b4a008c4ca83e908d20bac05585bd039e067405280a109a601f42ec41658ec2411a03ec843108a3edc3dd807d0449049e011899501560fa423482eb039e067405280a120da134c497892d0c2e1e3a052d211024e02920a9c449024a25a20a3c0ab13a9008e0118996824b05040a289d6804704940a381f902a606740114147824a2edc0ce80a1129104f60bd82e8824b0674055906d0b7a03c409282e3113a1ad49088ba70e6215a409e83d9047205942ec8147170104f635a82e3174e3c24055813c82cf26cc10789c482cb280c3e089ce827b41b42de8b2302ce1762092c2e3176e1ad47848ba702ca0492093c2670b85) (ReplayFast.packedGroup 6 0x106409180b10616148a09ec2dd04be0fac3b4815d045608c4907829282730b644d54049817222ac011801d069e235407c8023009249b40eb801d10b604e44778efb11f104e648080490ad230241de8023026b0dc409f40fd85ba15f207cc023003a006423640ad8aca02b207bc9372612262a07ac02301fa0782065c205019503be601821481db12fc5c740d3800a2cea061c5c100463bc2056cd1716b502ae0a989d481470f843b285c103aa008c2d0850d152e49dc8f991490e6a036c0a64081800a2e4203cc00513f90126002891e8057036c06e802301fa21142d183e10eca17040ea83bd206604fc01380f501f21aac436878910a61e3420d821107320c0c0154027877a053a00fcb7d000b009c5db8023003e000c0558011000a0f3c01380d305ba1a5c17d862a804f008c00f8003002201e40248767003e008c00183f3212e004401380ab000a11b42de8b0f0102028c7d68b37015a292401184bd141102b646081c311a5028e01185170bba168c5bd4081909e202c4218fb7195228d457988d28093007c0118003002201e4011801f000602ac008800508da16f405180490102139468b85dd2732159c9b9408180464bb407b85dc8093007c00880490ece008c00183f3212e009c05580050101028e00f801100921d9c011800307e6425c01380ab000a11b42de825f079e075c7d6815919c2145c31b8cb7010217742cf8b7503ee456c14192f28103008c427880b01022bcc5884081909e202c60b88f88093007c01180030022012403cc38901de01e2024c767003e008c00183f3212e004401380ab000a11b42de80c3010201245184081804617740c788fc8093008c002818508d9009e1e7837b01da04d41799145065217c200fcadf0102009c0518049004614643dd880515c61ed4820801f015a2e6452b819b163d02b60118049014614643dd88051922009e02480a30046410401380ab0e2e2cd2013c049014614643e58fb70046410402480ab14622cd46b0874f15ed007e0118049003e028c820880e803f05940248023003e16943da904119e611b40ab88d4803f01240b2801f015a2e1c2ab80ad08da009a056c373004630ac0a44049930a01245db804902ca2e34051902d0b4a008c0558005003a11b42de81b90bba211442787bb10164c245718569162d028e00f89fa8093008c02580a302ca007c09c89e51e1248445c380ad009104e60118f090039038e52388d08147028c05cc023009502b62de83bd004604e449784bd1149028e055801f02ca008c051801d015a16f423640ad9496008c05684bd13f502b697680e3124d028e056893680ef268c46a874b14ad007e0118077003e059405180b9086e155c09e40b9804601dc00f80190172174c1fa90ab0c764a1409882fe817305940518373077a2f0c52585c100460f643ab40a38046012c03bc077176e059448e80a306e602e20b3c023037215d205cc4bf1719028e03b818d130901de03b81650046028c00e80b9142a252446a82cb06e6100c2b288091476200468b40b98046007405c40a39e12028a0abc2cb05ae284a051c16500ee028c011801d02ae059401180b9930a02d661581c8814701dc1e980c9170e16f47d680a10f3205941de80a314ae4d6c4a488d5029e059c05c80b50301028e5c68acb01c501de180802300ee173c3a280c9014600742db8d27057e0e6c41281f312ca41d40b781330aa6157487c40279496008c2e08aa1004e06a6404880119922e0203bc165004601dc00e8023027a261203bcf0900ee2e1a071c1b9035101de0b2802301c6007403b8157929223541b984bf14ad01de011801d0b7a0ef461583d902ae01dc81940e39f5a038a0d4c0230bba213c40583d91a89038e2ea80e2833b0e7c86b418d80460d3c00e417f80463eb400e416581562ce20adc13302dd055e23888af0596254a0a4c8b5097e2682051c0230146032400e40b987b202e209eca4b18562e1a061d359270a056c14a40ad804625cc45884bd129102ae8e8802302ae02ac01180ad003e485406140ada3a202b40118156815b02b409e80a10292030e72a8b870046030a0a4d12b0b6e12dc855413d815a4c3c4c240ad87d202b41e582d9081902b601180ab01420c0409e83cd0b6e39545c381f1029202b42728575108e1f1c180816503a228520a4c0ab060204f41e68023014216dc0f8827511c104f605581ab004639540c68b870346410473281791345043e01191d10039038e01185f4815b19a45c640ab930a47ac05540838046020a055c023003a2612041d215003d0126011801d1289008e011804880f341ec9e8402380f2008c5db8a4a8047008c024c8cf00922ce203cc049132d008e024899700462274680873d0106134c03c868d022d01e691c858d113a1cf435a863500f1020e44e87312422008c08780ad0abe2e1c0e78b10809304f4173852d01060f2c071813d00921df49748a1c810702ac071813d00921df450e81491caa0abc0418b8681c704f4024877d038a04f405580490efa39545c3814902fe2584071818d00922ada0bfc13d015601243be8e55170e1ec4041c9c51226020a0a4c04914d504f61af810f80922b7a055c049004623ba024c049027a0b9a024c13d132e0b84087802310c601241e6933d23be02ac0a48b8708da028c2db855d06020f340f8933d0352))))) (q (q (q (ReplayFast.packedGroup 6 0x640258049005603e4002926d161e010403588f88097008c00e90e90005012600a89a30056008c00e80030022005407c926d21d2273a015c07900460074008801900060e14002892b14b612f45a6401d803a2b7a00fc3df0e6e13944a7401d8046007400f8023003a001403c85a5005614643dd88450bb616ec21080f2805702e400e401f8b7e01ec2d285db004621143dd851900950076011801f003a02042df807b0b4a176c42287bb0a3216fc01185a50bb6210c44888b112d649345f6846d12a9009e00a89ca803b0014011801d01f2032412f807b1776210c448802700920f940154049804603e403d8bbb108622440138bed15fa0f6c04f402780f6008c07c8bbb108622447db801d0192001402482d907962c846548026809301ec01180f91776213c405800500462d345718b20803f012400f807b0102169401185bf0bb621143dd8519070222c49268fdb12a9007e00f80498092019c03d818b0b4a16fc01185db108a1eec28c896c80f700544fd4049800a008c03c806700f601fc2368b870092495425e8a5a80ff00140119041132501ee00280231166240c03d904103d1019e2b4806680f7001401188b30f6a235a033c015000a008c9b9807b010216fc2ed8843108a22443dd807f00ce4c2405f407f802a020403d89cf140600549b980230b7e176c421889117da03e403f407b802a4dcc01180810b7e176c42287bb00f6146407b801526e6008c040807b078a007c09a8023002a4dcc04085bf0bb621143dd818900f700540408a0300f600549b980230b7e176c03fc8470f8e21143dd80f71752230a03dc01526e6008c03d83bd026901ee011801d002a0dfc4ee4079802a01e2033c46d01f2005401185a50bb621143dd8519252a4c24274924d12a1012600a80050046277c4818a87249a0014403402b87960b649648027a3da055200fc02306fe007200ac01f01be005200fc027002a02045fc88091002012401180ad002a0284015801f01662472024c0150046009c0338080803f009c00a802301420fdc1b9801f009201ec015c02b149501ee070863b24ca3af2024c015004e01245fc88091002059c5c6401f8056009c00a802300fe007c2df8bf910122004664807b17ae291203dc023004e007c2df801506e60ef43b886a700fe01ec05081ab01060fc40748203117218ec75e8131073e259471681a48107008c00a801f0b7e009c5fc8809100233240158a4e803f01fc0158005003e2f5c526401f800a2e5c002801500fe00ac01383bd06e6008c2d08b9d14b616f400f85aa80ff009c00a80230092019e2df81a917f101260138015000a24ac1b9800501d900ae0158015004602d4013402b804e008c00a85c106e60ef40d49272804f2ce401382e1002a02843d385b700f60124033802b01de01fa015c06716720054013808100462e1c44b802b0e7e28aa03fca15079a07c40e980a680cf012400a802b162235840bb87d90f8e067a024cb39004e020c024873f11a9012659c8015004e02843d3808311c20f0c17083e501021d9401181d507c200ac47c836905e235840bb87d70fb2445c1cc87fb0d4e096c8e2834080572ce41e684a1004f2e3401384e5004615d442387c71672005405085b7224204ec14240279672020c48e401f802a14dc05081ab0baa0264074850f00fe15ca00ac9850092005400f817f004e008c00e834f01f24d6c0158a4707b6008c4a78737145500ae0338023003a0d3c12f83d3143a075c0154067804e03e4011801d069e4d6c05e8067144a137407f406787b6097c1e980f103ae008c1f5806705ba038c62f86a702ba04f49798229045600245498b2b0d51019e0cb80fe805705641bd9145002e231a013c023003a0d3c0878a36803f001400a8023003a0d3c526401582fe03e40118049002a168c00f926d1612012400f83e1002a168c011801d04be075c1f5802700560b7407e92c91006051c56b402b802a008c00f801d07c2168c0eb8b7b09ca00ac0a38efb15ad00ae0118086804f008c00e813900924d6400a401f802a168c00f401583aa03e42de8023003a097c1e9800501021d9493680c3105e005435e82dd004e019c0518875178e4d4c2ee802b0d4e18e439980d901b6210c15e8fb7074a4bbc29c857f0cea0534355886d156e05641c48fe510a60cbc4ec8417062d028e01380f90102008c93681728057008c07c926d0eca07542de81ef10ea2f1c9a985dd0c721ccc4218fb716124bbc0be8539005619d42bf4067804e008c00e80f9000a216c02040278046007400a82dd010203e412f83eb2592210c2b480f4802b03e4040802324da16f400a8b0f09ca40a42ee884310923edc3ff92ef0a76079c2b88b02802b00540408023003a075c01380671df624a2033c0f90b7a008c5e385dd0e62210c7db92ef02ea306c56f4027810200541f5802307c203e42de801d04be009c2b4806709ba028c5b94067804621d49a980670d4e03645f4401581f20204011926d003a001400a8b0f09ca2b840204015810203e41f080230b7a007409c8b2d0bba253c42187311f6e4bbc0ba8c1b1576008c00e808107c204e45968c3b01b2097c1f580f90b7a17744219325045207543b2894f1f6e4bbc29c857f0922317c33a873102fa1ccc39a80db01ba030c41781ef0ad20e0c597910d03060bbc4998b3f002a) (ReplayFast.packedGroup 6 0x7c67588eb3030636620f7c7611b0d03de077907f01ed07a61688b3883cf377c0b98de883a33ddc7c4817f1be5024e04981d083cb3b640c78ec083a7074c59941e19b0a077e29d8d9c83ab0754761817f1d9d07560c2818f1d7d074e09a8b2883a312c424e41cf8aaa00120e5c55f063507260038432838b442c667812883873ae46d281b11cc106f63ad848683731dfc5c641b5973a2d0c3bf8b98835315842b591fe833f014c9b38812833b04d4522407380de01cc2b68984833701d43c3419788c62d6a0c7c45f16b501ce0398b5a80db01b45ad418d89b22d6a0c5c4e316b5062622e8b5a830f116c5ad418588b22d6a0c1c45716b5060622a8b5a82ff114c5ad417d88a22d6a0b9c44f16b505be21d8b5a82cf10e45ad416388c22d6a033c16300cd059612f8576820b1d9c08240d1823a0342056c023015905763bf841081972f2c06541378a9a04da03bc61d00ed056609c92e482af15842f285e3232d055633d859c82a701ec2ac9219034501c60388b5a829f015c91d88930341053676e89d31d450226005800f011103fe07f8b5a8207029c16981028297135c5ad414996b61a1c76541478c464142081c1ab020504fe0a0814314c903367dd82071a96033466e8d5a819b331c83480cc81ff03fc91f8dcb08ae3d4203ac07516b501e603c8432827b160c5ad4139a392001205fc48f017e2d6a09ac41516b5049609286db0da63a92092cead0dae3ba208bc11f071a3662080c33905d9003622185ff0bfa1114006800f1045027e6168a2d013d03de1b78ab280d70ddc1ba806a8033083c00c405da156017489540e1812e0ee2012c2df23c60092054d009088d00c672c81ad1c6100961f282df081a0e7c04681170ad6009401880a909ea13fc3ac856119de1d4c21640c38ac210ba054c3e505be10341cf808d0ad6045c3ac87610ac233bc0958039063a10cc3828752806300cc105402585be02342b580f707ca0d148298ff92392045c01284ff0ab200c43b08561034610d438186b3130a02a405f8c3923b208dc06180e108b6115473940c3814a1cea012c2df07ca10341cf9053022e030c2d784f51982151c86780a1004a343a061c2df011a0f94206839f022e030c3a987592359030e82983e505be1a844c2808d0ad603dc206839f068a3fe48e48117043a15643b08561034610d4054810123ee04340a581250cba030c07080dd81ba07ec583412584e22a7a080c213020204948f280be824b1b8436d8f8d1ef6114c6fb40a9834602a45118e2281ef0f9416f83451ff203da091c6cd0dca1b6436f8ea91d4e223475241178702043a018c21b210600c4095410f85be0232082cca5123624043bf892a8207054c09289b8814f2b740a080a6817b02f430486c30d923e8207fcf531eb6114c6e740fd8cc2199c5d640c38cba030a07cc24f1d11010627a804081ef15840b640f588ee442a079c55920d103be235907f12b103b600a898481d7014c84d40bf817e1ebc20e890681d3308c04040e39cba06b471a40e19cfa39ec2278e7681bf0ddc59c40dd83f605dc51f40db86ee0dbc57a40d3a322355a064c77f14b5030e26b81ca817f1ebc05f845d089e379205fcddb08ae3da205ecfa51f461b547ce40b981ca445205ac5ad000902ce2c29122816316bc66090d30b1a4802056c44323b619345e940a795ba051450040a38cba2d6a050c5f717c9027e6168d850366388a012d003004902665588ba30d062df2043c9b11c1227c2041c17902f628a2040cc33176206b462a407f9d6e368c0d98e3680f730a400240798c3a188c3824077890a413a001c00309cd01ae0018ac080cf1734447857919d1017e1bb836f11e5012e1f991ac809316c463940418b5e2212015c5b70986004c0ce81f4804f12ec8cc40238ab20012010c4430c8e041200fc00315b5007688a8207073633da00cc003153900562b780048023000c48c40059716000e0118015003a000c00883cf04be006407c85bd005607641f88ce1000a1a5416e87bf18ce3f8415e805f01d641b400f807b0042026c9c78117248d008612f83cf0c620084148401f8102005400e802b0046000c00287bf00220064836826301f216f41c28186800b001400f83db003a004407c8023004e16941e0804100922fb439b88951136253c3dd880b271e040c2004049804e001400f804100d600740118003002200ac1318b0e8083007c0138005003a008c00880f900822fb444d880b06d60cda020c01d0022008c00180190056098c47a4027803e0014011801d002203e4020802717da191444d4027803a008c00180110056098c0134041803a008c0088019002a230a00fc005003a008c00180110056098c07c8385008216940248b49003e2bf2024c01d0046000c0088019070a2402020c01d0046000c0088385002a2772002c01d002203e42de80230032001403c85a500820f0402583d70091012e00e8023000600440158263000a2c82024c92b029e2e8a020c01d0046000c008838501a500ae0158023003a000c008838501f201242d2804105ba012c0338a3714561cdc67140678046007445e80028097007400880f900460064001838524da012c57e84bd11f1012e16e80fd076e08b2020c02b004600740018011070a005400c80f90b7a012c0208a2b146e0f7c03b4041804600740018011070a)) (q (ReplayFast.packedGroup 6 0x1cc00240b98a1a0aca05bc14b04b2246a054c2310401026e01c812a81231d846cc407d9e7605f4799406f89fe0012035ce591cba05f472b405780ae0fe411640578416015c220817f1b2d015e792844b1e750156170808c809f221c10a401d81c2055200ccf7d02ba37ea008c005002a00442db801903e620948da80b719fd0066008801d1f5a17341cd9285040e006406382a28033004400e82a309e60064008801d07a22d441cd85cd040e04c402b82a309e613b42db8fad00fa0e7c02a85cd250a02a409e82630572192439c8271153e08bc00f8d9704a63a7a00fc6db04a9007602684f5018222e406584250c7604ac1cd86a5005e33a2008c015000a00441e885cd009205440b0801d00ca06648f780e501724a140a78063074a007c035831f009d01ae0de8db4803f004400e804902c20544072804d033202e40a785cd00ca4a141d2806307a247bc3d48267037a36ca00ec339002201240b083d102ca46d200cc07b020100464c280110212006412180f100aa173403d81e9013600741f6811f103602444478207073a07ac01c80d902ea041c3db87c703760d8c0fc401d871a03dc6cc401980f600440788109130a01ac00c838d00de36640d383d302b100664c2807b00d600440788109003200740378d98803b1a8c927927a80330fb400880f10212261400e806f00f607a40628019003d03163b081c68033420c00c8d92803b1a8c01691570405004609c81170212261403d80110b6201540db8009018a00e401a8cfb003a09ac1ce80f303aa15ac151900d0ec204f20eac01103aa07e692a85b118ca01ec2b5922f054604f48488d97036638aa0eac0111d3a07546cc40f381e600420dbc0110b62042404881b725e200748388827041212e483a81f2836f0ce40084117930a045c09c81f9002105968388d1c822f04e44c2807b002201540b283d31036045c07bc37701ed059600880550b62042484192f1003a364c68e83f102ca4cb42b58d9b058602a409e8d9d02e6367c13282b9216209146cc41098272001420285b100aa01f408481b7049a35bc6c9826d11c109364c281f98ad601d20dbc109000a22248da839b080a04e400e813100ae015403d81b704d6093444491b5073604c402b826903f23a7a135c2ed127107e61348ea303f205fc8068ea084d322248da839b0262015c0eac2a30df207e480681d4836f101403d8d9705da09346cf86f903f2403409e4109800a22242028139003a17342d88cdb01b205d409d898500f607a412181b70f921ee4084824d89a60a8a121c56b00e1064e2d883ab074633a40f940cd8486093200ec5b10b9a0072063c5b10b9a031c26184b1012204c40c98c650199019e6df8dc102fa371202bd0170a56019a02ac05500ae11bc93d888880ab173488a820700aa0e6c93f426780f60e3418f876110690996376850484bb001412e848b0dda098e8d1875500950976239825d04bf13ec002425d9d8a3b8c0be8ed084b701340954259831606345b642578d8a0942125c24b1d81021e0438df084a30944795420184023de212ac6c51de509361268f72810f021c7ba425382fe3a82128cdc302fe3cd2126cf8502fe37ba125cd9f02fe3b32124cd9b03063afa123c2430dba1b0c79881891b8d090e121817303063772121cf6b0312379a026c04d047b008c5c3423796de1a0c550421f96721dfc5c841fd9b36061c6d041b99afe06046bd41ab837206ac0c481871ba106e67a98dcf031e3d7a0d5cdcb02c63d520aec17f1f2104760c48ec2823339f40c48e76813304d4760408782fe06247c340658b62129a026c2e301da0b6c1618237023a0134032821f01324ed45508fb7077e200c0dc937a80cb021c002856b0ac20b6c11e804d0d4203b411b81790a6e04e403281ab1cbe014c23a903b00fd019607681ab027200140248db702a2397c032822e810f00142b582db047a013435080ed046e05e429b81ab02720464445808701d6397a043c04d023a08dc07682db043e026404393b515421f5c7db87bb10062fec0ae8b6c814315ac050404d847a013411b80ed05b60b0c10f8e1906ee1f0a050c4cb0fee02843008499088607f4301423f8ec22a2a08ec0050b96330410f82db047a1a8408e8537027203b40d5800517ce068c11a823702f20b0c11f8e5e823b00142d8888b023a433a11fd3b50fae1eec70c80870f864a841b68b16847b0b0c0768237000a0b6c16f8b3921124ed43e18fb706da0dcc4018ab715ba29ac5f3815d15e108e60bf8e78846f04e452542358ac200120ffc4f50c7603040ff42339cee39ec0bf8d8e846308c40b981831bc108c66f581891edd08be6d18ec502fe3b42116cdab1d9605fc76b40e181c216720cdc377033508ae0c28d9e844b3694769818502fe3b947638561270d088e0a58b28810f021c4d6868313e5087e16f8b3883cb07946cf4141940605040a1cae50286271209fc13f135908767658ee102e63b5a10cd199190a04aa10ac5ef0aa22efa102c205042a3b0c0b98ece842b061c0c08ebe84273ac4757817d1d6908467af8f5302fa3d6a107d03f0ec5082e7998f3b02fe3722102cecd1d8205f476c42019bea05fc7c541ff8b5e179c05990d30fee00f40d441fd8c3202fa0fdc08b0279071e0378bb31b2e2ec4141828704f6071c6ab41f989f200120fbc56b0009) (q (ReplayFast.packedGroup 6 0x1bc00e8fdd0036025c2fb825f01aa1b2c7a6811300c201f206ac04d020e01bc00e8fdd0036025c2fb825f1f4a044c030809d9f0205f47c94097812e027435f86d71e9d027604b8fa30d8a3d1a04bc6c10db61b4c7a1401b81ca013400d882d012e08dc0834097809a025c3b0808c812f186412f804d003620b430f861d003a041c072821f1e1e3dfc70b8f4d04da0b4c53d8a7c812305b404f404b8bf217ec00d80e504be0134025842f0016025c0484095a0b607a2025c755009601bc00e8fdd0139012e2fb8060803b0074025809504be1d5406b80e5002a0cd43ac8985013a32143c5809e813b041c12f804d091a052204ac25f21190076039804d012a039c072804b001e0fcc07b87670bf6006c090929b075a0e7c1d9801d012f150428d40958036013404e83f302721d9c2fc85fb01ca012c0aa8759002a0cd404a811501aa127404b92bc81ab17ec3b3801b009a027412f804b0eb204e400a8335012a008c03980f70b3a022428d4093812638d204ac015130a008c00d80e5009a048404f809502ad032e00d825f019502ee09a844080c3006c12f8060812738c40be8e2e8123040c0398009000e127404e81e8806f05fc048401b820601cc12f801b012617f401b8023088500de00d80930bfa17e408d81d500de097c337813c806b02ec7c88f6f031e37aa00dc02301aa006c037825f006a08d4620905a806b005412f811b01aa4f2c00d85970b2a04440378985046a1d843ad809f006e00d4099816b01e607ac3888c2f065a408403440d58036165c2ca81d50236097c09e854501a9006636d86d70031035622184450bfe003c11a851a8177071c0be81851bc100de11a80230b2e16540ab905b013d006e0f4801b0cfe01340f4801b00de035405d8037194631fc63c86db27b9035611a8169009a07a41d083b303ba075c07280d50526076c00a816b03de08843b083a1075e50520b4c04d03d20e841d981dd03ae039406a829303b60edc0ea861f042e18a40b48171002a07be12f81e903aa046c066813c82d304040b441d581ca097c02691132332404401c831d0bf202d404981030a4e07540f4c59d002f0e8c00b41d583ae0e841d9926b05264f020e3cdfb02fe3df20c8ce5b032239620dfc135144906460b98e5681d33b8c76d81811da103360748984810f091c04380cd048e095a017cc3f037e00bc1f681910a41057e6c68d89030e363a094c04d03da057c09441bd8f121f8c11341bb967a04d45b64005844a00120dbc2630009012e02580048143028400241a983fe00120d3c1a90009054e0a9800482af055c00241998fee00120c9d1290009030e0618004804b009400240ad815a0012058c0b1000902ce059800482eb3594002404980920012020c041000905963d5800482c30d24002415da19e00120adc2a3000905668d6800482ab2f9c002415199d200120a7cd21000904fe68e80048257473c002411f9fd2001208bc5c9000904268da8004820f4794002410591120012081c5e3000904062b1800481fb156c00240f78b960012078c5cd0009039627a800481a313cc00240af8bce0012039c5e50009019e2d8800480cb16bc002406384462cda022c65900ce06140c78f28804f06040c28df2802f001400b83b50b1e009c02281f70ade15840b6806300ca01cc045804d02360a4466086a1130a09c409f8c3480e700142b7856102da15640fb84f301fa13fc64280f509d23134621817d188d019600280630ade07dc078808a80c70014032856f03ee018c4c24065800a0114013856f0ac205b403284ff09d230d2032c005008a009c2b7856102da07dc03284e9130a01d45d5406582da0eac026840d130a01d45d58103177901160028027002e163c1d583b10ade15642b0856b243e35a497c80451982463c4c2844500ca434403a80f680cb005c1d887610eb60cb2022c0050ade158497c856b194a1d9c99d8045020a0e3c031c07117650116002933b0ad6156427980fd231e111409e4027800a0eac2c381f500e648dc61b856b004e261490f804501fa13fc0029237011632245d9818f1929011600292370b0e07cc0a8855901a215ac65281f5006a1d9c0da80af019201940bc8c57000a156400b83ab0762018c23a81a3008a3262068c0050b1e0eac08f8207250a0692057cca50ece04140648071015e45ec5d94073800a1584002856b00e502be0bc8c5680e700142c381f30ade25942ac8445000a161c0fa8027194a163c1d581f3006a02bc2b79075040e259499d9339170e03944c291dd081610343b080d100e60b84085891b04661b4c63840e5827a0eac1d887550ec20d6c06c80e481ef2f245e8817d178902be002858703ea07cc01a83ab0ece013445c80af023613ec27f8ff9231e064c6528559019215bc2b081b5130a259483a8179088a2ebc636817f18d103ce2ce852902b503be5e6800481cb34245e0817f1a0903868fd800481b303dc07740c9946e032452b40b784b202dc48740cb8c9a0186223804d00b60182063c04d1d59031602681c481474e1c04dc04d0066026a03dc1731b1501ce03980f1000a00544c281f700462e1c03d81790116054c6c2407b83ee001400a802305c226140788b87069201cc03d808b2432054c05180c50b7228ac1b781ee814716e451580a314b20dbc6c887591b0d03162dc8d8e80e7) (ReplayFast.packedGroup 6 0x10600a8153005207dc0118235016601540468117009a05b40368065015e03c40d191dd0796067c05080d5099900a600a898503ee08d400c8055011a02440a98041022e05b408d839d07360e84014813f054a1414089801503ee4fe400b80730206008c03a83591a9612bc047ce2f1c6205fc6bb407580e6040c0fb82350eaa04dc08a84af03d100a60118091002a068c029811b07420e6c1ce8153046a045c0b681f7008201cc081898500520d643aa813703d2045425780c28053046c1e58091022e008c00a8053043600640468153033e068c5c3823502da07dc02093f9130a0d541528229054e068409681110eb64e1c3d0801b022638a403a8d711b4e36046bd8d6d1b0635e438486390ce605bc0478028822302440118015046a07dc02093f90222046208dc0910046005420591dd07ce068a08cc1f70279045e01180150b320d440d14091802a26140fb823500320f9490b840b01160f240484115813e4fe409e411382860c040a2814080c3018400f411180a6068c1aa88510ec5039607281111eb6058c7ae4111830a060c7af406180c234cc0d681b3030639ba038c62700e2164a080cd8f03023632030c01f01ca34cc0d78d8f0302362a00fc061003e393c0c18e5081fb03f48778101022208d4069c34b01a5044607e90ef046a4644843406d930a02dc0368d9e81ab069c80980d4821b1674083d0e5026e1d8a00fc061003e058c7264027804e3e5c6fc81831f1d0406011810701660402083c0fd046a0194217801520d1040608080fd046a00548348c8c820303f411a8039233210cc2fd905b01de008c08384b501e20402083c1d9020300540d140fda7f2081207cc15f0232063c0b18e7480f701ec6c440f783ca058c08e40f38306061473e40e99b3e039e6d081811b390116074804501ce060c6fd40e99f323e2c0c28df481cf060402240e59b9e37340c08dd081ab014c065c0f1015d027604e821080df0064026806f04a1031e00c804d1d463a840b98e9e817709240b981891b39025e02d8096816b0064026896e813b02740b981871eb902c675781731d61028e1978331079e46ba04ecf5503023d4204bc019009a07b4043cfcf0e0501fe03280ae80df01bc0b981891b8101be6df81831e5101b671981b31d65014611f84e88037006c6d1805100d900fe00b80730206463c01e8531097612bc0ca81e90bf600fc09980fd0a3501b676881851dc50146028801b045d014685780150ec201fc4c24047846a074a004c073020610bc21680090bf617e46ca849d03d100fe01e813310aa4e8200dc01b007e368c0c78ee2807f008c9e5401b803601bc8008ec5010e3c84023823b00da01441208f41232200fc94081cf1ca6385422191b3199e476c3178e7f1c423bb419f812f011e06f2043cec50c3a4f2c3ef8007039e10ca00dc01b00df3774011808680373b1403a8163192e01bc00d8087039e464407c4087846a01f622284430bee0722037c9850202072a00dc073020612bc00d81e90a7e018e2228443001e4d72030c1b91af9012e02690ac804f009c6f481631f11010600c808a806b07440f3818903063db200ec01d006a00640268023038a08d410e82050ec20104025806300c21102025c019009a3b047518eb307f206ea020c019009a008c0e2801d040a1d540008761043a00d405980650352064c02086e702ba012c76e8ea31d661db45a5401d803208d4026801d043100d600c804d0046071411a80350136028c0d3812501d100d60118019009a071410e803500de1b9403180611d3d01be00c8205009a06dc0a640358032013401181c5040a02cc0c980410dce00d40a6404b966e00640268023038a00544c2823500962db4030801d043a08143b08440803b0064032815d009a008c0e282350136069c219801d0161018600c804d082605cc10e820508961d84758404b970a27e45bf8135017100d600c804d00460714032815d0246087200ec01d005a04347ee804d002a43ac15d401d803208d40598fdd009a007430e8761010e02a40c9808d16da2e5405d8b48803b3f74012801c803f06140c08d7c803b03b400c80bf003e045c026823504320304209801d006a2e12022cf9102c637aa01ac9f916fe02e459b401f816a01948cc4019846a006200ec04b012e007200dc0b50206149c0f4401980de097c00c81b7003601bc072825f072e006200dc01904be039400d842d009a007c01a8f4d1e5e1d84046887903a500d600f8107009a00d43608ea8806b031c00fc107003e041c77586cf1ddd0066083804d006a011400c80cb009701f404b8f408033011401a825f01ca006c2168107009a012c03e8061003237dc7bd817f1f1901f604b8fa10d9e3e7a030c25f01ca006c2168045020e0134092825c809700d40268ea4808b013400d8045020e1234774803584be039400d842d020e01bc02680350cfe313c02280f300c201f4365809c808b039403790f0806b041c12f804d0096035412e80cb008a1b8401a40d5820e097c02686d30dae032c03e404b820e013404b8107009a007600e8fa50d963d3200ec6e10d8e3d2200dc04d020e01bc00e8fdd0036025c02585f701ca097c06a80f301ce3b92079c6e10d8e3d240898f31031e05f46e390db1e71039e3678f451e821db40898f2d01af2dc409a8b8281ab006c774804d020e)))) (q (q (ReplayFast.packedGroup 6 0x32023c1570266488c107402f8022008c07a401183ee00bc0088003032200544c2802300ae016402f8047170e08d40bc8a450172268a023c05f00b2011c3aa8011002a26140018235047a0174030881902d9017e011805f03ee08d45c9813516ed017e00a898503ee08d40bc817b00be01840df8a4480c3011c0fb8029000600544c2802f0eaa015c03080ff015200d40d883f90a7601bc0158de280c3011c00a80590eaa1d6c008802903ee08d40448175254e00041d2853b01460364758405f802a26140bc805900ae004402f80f11105017e00a898503ee08d45228135133a33340cd4059805e00544c281f7004608d40ad8b8702f2291402c813514850166023802f02b600544c28023170e05e40088a4300061d540118b8702b608d40bc8a4502f607dc2d38059144d017602e853b1ea206bc724405d9eae06bc72540598a1a19641ae812700b2148c41987ff00ba3f34070405d81fe00d40d8853b032d016609d80e080af00a40118b35002a004402b8029130a05ec078888315f9015e00a89850052015c0bc8a3680af00a40118b42808f00bc001803b83ee0812017c00303ee00bc02a813c806f06bc035402f803207dc282802900462e1c0088015130a000c11a875504ca1be43ba808b038608b4000876d005e3ac42258b4c805f14ec06b8e568023000c0fb8023002a08d4017801900aa00dc098813d0eb6141413286f30df2006c07d81a1034a00440b6903b019e00ec1378261154100de01b801503ee000c4c2802f00aa04f43ad802900462e1c04781b31b4e36746cd816700b21be402b804680b31d54000870906124354440900f039a147c3098015130a07dc11a8377072e06ec00d86810cb500de0fb8003005e015409e8eaf006e3ac202ac01900d9010e00b80730206008c11a810703d100be00a81f700aa022c02a8023008630fc078802e8087013402a8015130a000c01481f7046a010c04e917900b208fc082805d0156078c75883a7088205cc759405d9c8e390c0b98e448087013402a805d1d46000c01481f7002a08d41028e3322f2016410e823f020a010a02ec055000600a40fb8015046a0814063917900b2087411f810507f202ac71881731c5d01660fb802d213501560fb8003017607dc001824a809f01bc1fc8b3880870fe4055402b81b6063402f400b8202362a004c0f31cf6058c73c4003809e07dc0118015046a000c01f80090056010c00580770065010e4c28c85013d002e001801700e6040c0278023046a12bc2ce80430016146c911870b0ec5010e0018017009e040c03984af0b3a08d400a802303ee0024015803f003210cc2fd851b001e0214019c09f130900ae00b80730206014c219842f0bf612bc02140098006005c0398103009e07dc011823500560fb41038033001212bc0864033802e01cc08181f7046a408c30e80d1095e16745ac905a8057000c08181f70046005411a802b00aa4e1a015c0150006040c0118055000601cc0fb8023002a08d42198851085e1d8c25789eb18c242ac02e82fe800700540118003005603c40198055a0d23562019c235002a008c0fb804f0006016401580f100660154020919100522144198880d010a0364072405981e203bc8c8803d0a661e2c21991ff0bf601648ca84b480b30194879815107364e9c084816c8057000c078803303ee00aa019c1f7046a01fc811402b81e20fb407e8206800707dc00a823500060594028802b018202d2015c23503ee000c028843310a24e1c033815d008200a4011801500661d8c4f5802b00b2022c0224059970e023402c402b80a247fc9c3816500f21bec15483eb054e0d5c04582f900d200aa028c039007a0412001c04103ee08d48c88029002a000c05980510eb61d5403b9387204642bc11f81f10072019406c80af099a162c389898c80a3015400a804103ee022c03880e88067008c00a80530101000e00a8055008207dc11a91910046000c01c8033007a014c9a08e0500c201447188d77030638ca030c1f7002a01844c24003802a00a40118b87008207dc11a9387086647fc217849f00ca05747ee808100b202347748ed71dc202f40b78002811b26140bc80c8810307dc11a938701f9016672c8e5d0302396a02ac02903ee08d4026809b00f20072027c04f002a1a7c0fb82352322008c0ec81a307420ebc1958c55186631e449e8c82809f076c0ec81f7046a46440118015009e014c0e093870419013e00a869f07520ebc0fb823527b60d6c3aa804f0bd202044c2404fa32201641064041804608d40fb807c805307dc011823500aa01f4046810f00da010401481f7009e03e2046c05500eb008c0fb93ca809f010408f8015004626145c380a503ee008c02a8235009e008202ac10f00da010408f8029002a008c4c281f7046a015405f8755006a2e1c03a807b014a48646ea407b80f639d411c8d8c80f701ec0c181891ce501d607f8d3300ea02840d9807a80eb06c403a4055811a0b84087806d0082047c0148015004626140fb8235232202443aa90af047e04ac6998b8700aa028405283e31a05028671281831ae902460fb82352322043c036804100520054011898500c200f429984330ec6024490c816113d502460b6905f07921a2a03ac53b035e35ea036c01503ee022a02ac0a7031613a2020c01503ee0104046804d0115) (ReplayFast.packedGroup 5 0x544c281f700061d8400a800127f208d401180f5088a001c22185f70866008400780730206005c0068063002207a4258885525f22e1c3af80d1015a356400980188043397472b818f1b0900660bc8061148a205c77b401383ee0004011800301ea111400384430bee221c3b083870442355a008c235000207dc0118445000e110c2fb843300061d84010400d888a001c00681dd03ae076c06692f90025000600c80030ec207dc00a800100da04f434f803e800300640fb801501160044001875900021d840fb8023002a2e1c0f089850062061407140118032000c3b081f70046005411a806d027a0044039810320d2068c219842f03b217ec25780948023006411a81f700061d8403680d30279000e0fb8015000600a400c802b03f6008c0fb8011002a08d407a93f9088a4be401940219926321c0be818f191603d45d84011805600a400881d700422d4401b84b100850086008802903ae00ac00c800303ee008c00a8235006a12c408483d1004200bc09e40378056000c0fb8023002a08d402480210426024c01b8984806b00a4081801100ca07a40158017004608d4023402b809a00ac01181f72796000c01a8ed31d8e05fc6d240358eaa000401a802b0eea1db45c8404d80aa00a201ac02303ee00a49e5801900060054045822c805b1b048d38000805707dc008802901a206da014c0ed004607dc01593cb0022000c0148015005a00d40a780eb01fe013c0544035804607dc001802b279601b407f802901bd00be4b290ca805b00bc0fb801501160044001802d01660662016c011005600bc01181f727961d543ad8065000600a400a802d21d602bc00e835d0b16151c4c68d3d01b202c4759402f83ee000c011802b279603fc03d81b10eaa00d40ef8b868057000c0fb802b017e4fe407c804d01d900ae00181f7004603d41024011800607dc0118015130a004402e8057005e01cc01580f5009b06ac0d881fd1b3d00be008802301ea00bc081805f00ba015c0088015130a07dc0118235001a320c0d88bb0805f00440fb802323b6013402c805f00ba015c0fb80230022221c00a8985000608d4017806703b203c40064067835606c41ae80dd00ce052c5c38dd902f20672033c083163205dc528404d8196016402e805703ee008c0088015130a000c11a91db110e0d7406e8067012e01346d94067970e05e40858a45031a0262030c08d0369017e00b80ee80bb07dc9fc8010805707dc0118011110e1d541ae887703da00544c28029046a019c03992f9025230b40158d3280af008c02b81f72796004202cc0750021015e008800303ee008c11a802f01f2040c039801718aa)) (q (ReplayFast.packedGroup 3 0x3405f91ff2026014405780f1000207dc0018761017e00f400f8235232201143af875900460054029800900160e1c1c080a505c9002e089806126da0562004c00900150036002800100061d840fb8235028e0812003c00100750016002806d03ee009400e4005800200340018761017e07dc11a80052332096c05b8ecd04563b62002c001000602cc0fb800d00361d8405f80070eb208d403284cd02ba00e42198fdd005a0012006c00100061d840fb8023046a03d403e80b303ca064c06280b6800f0004001876103ee008c11a80071dc23ba40c381631d96107c6d540078002000c3b081f71dc23ba40c08ed68003) (q (ReplayFast.packedGroup 2 0xc3b081f7046a002c004804101ce060c0b18ece801308d40fb80030ec20004002800b23221d640118e890082009c5c380fd001214ec6f1824f1f05002e02581470e09001600080030ec207dc0118235000a002c00691ff01ea003e0f280f703f900360fb802320d5002e00280ed0002000c3b081f7046a) (ReplayFast.packedGroup 1 0x2802303ee002400080030ec2001c007804b00b6021a003c0030ec2001c004c0050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31918 : (runProg 6 (evenMask 217) (s31918,get4 s31918 0) p31918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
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
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h62 h80 h84 h87 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4641 u39 39) u62 62) u103 103) u126 126)
  have u81 := (R (R (R (R Z4642 u39 39) u62 62) u103 103) u126 126)
  have u33 := (R (R (R (R Z4643 u39 39) u62 62) u103 103) u126 126)
  have u97 := (R (R (R (R Z4644 u39 39) u62 62) u103 103) u126 126)
  have u20 := (R (R (R (R (R Z5395 u39 39) u62 62) u84 84) u103 103) u126 126)
  have good : Claims4 f s31918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z768,Z5174,Z768,Z768⟩,⟨(R Z1630 u16 16),Z6064,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2515 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z185,Z3848,Z185,Z185⟩,⟨Z1132,Z5457,Z1132,Z1132⟩,⟨(R u108 Z1858 108),(R (R Z6304 u16 16) u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2737,(R (R Z7398 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨Z366,(R (R Z4857 u62 62) u126 126),Z366,Z366⟩,⟨Z1307,Z5666,Z1307,Z1307⟩,⟨(R Z2077 u103 103),(R Z6492 u128 128),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2890 u128 128),Z7507,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z539,(R (R Z5029 u39 39) u103 103),Z539,Z539⟩,⟨(R u124 Z1446 124),(R (R (R (R Z5821 u39 39) u62 62) u103 103) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2313 109),Z6760,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3274,(R Z7765 u128 128),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z933 u81 81) u84 84),Z5247,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1736 u33 33),Z6126,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2553 113),Z7158,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z262,Z4736,Z262,Z262⟩,⟨(R u87 Z1178 87),(R (R (R (R Z5486 u39 39) u62 62) u103 103) u126 126),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1925,(R (R Z6344 u16 16) u80 80),Z1925,Z1925⟩,⟨(R Z2784 u126 126),(R (R Z7425 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z400 u80 80),Z4885,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1348,(R (R Z5707 u62 62) u126 126),Z1348,Z1348⟩,⟨(R Z2157 u44 44),Z6536,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z2975 124),Z7618,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z560,Z5069,Z560,Z560⟩,⟨(R u93 Z1487 93),(R (R Z5868 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3353,(R Z7836 u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u20 Z998 20),Z5281,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1789 u33 33),Z6194,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2591 49),Z7233,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z288,Z4764,Z288,Z288⟩,⟨(R u87 Z1200 87),Z5603,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1967,Z6404,Z1967,Z1967⟩,⟨Z2842,(R (R Z7445 u16 16) u80 80),Z2842,Z2842⟩⟩,⟨⟨Z471,Z4926,Z471,Z471⟩,⟨Z1381,Z5739,Z1381,Z1381⟩,⟨(R u108 Z2218 108),Z6584,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u124 Z3029 124),Z7673,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u108 Z595 108),Z5121,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1503 29),Z5988,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2386 45),Z6820,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),Z5434,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z6248,Z1837,Z1837⟩,⟨(R u124 Z2659 124),(R (R Z7303 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z328,(R (R Z4811 u62 62) u126 126),Z328,Z328⟩,⟨(R u87 Z1236 87),(R (R Z5631 u39 39) u103 103),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2048,Z6450,Z2048,Z2048⟩,⟨Z2858,(R (R (R Z7467 u16 16) u80 80) u128 128),Z2858,Z2858⟩⟩,⟨⟨Z502,(R (R Z4989 u62 62) u126 126),Z502,Z502⟩,⟨Z1412,Z5775,Z1412,Z1412⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z6688 u128 128),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z7711 u128 128),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R Z692 u16 16),Z5148,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1569 29),(R Z6026 u128 128),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2461 u16 16) u44 44),(R Z6847 u128 128),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z774 u80 80),(R (R Z5188 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1654 u128 128),Z6078,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2524 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3861,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1137,Z5464,Z1137,Z1137⟩,⟨(R u108 Z1862 108),(R (R Z6312 u16 16) u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2758 u62 62),(R (R Z7403 u16 16) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R Z378 u16 16),Z4864,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1323,(R (R Z5678 u62 62) u126 126),Z1323,Z1323⟩,⟨(R Z2081 u103 103),Z6500,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u49 Z2895 49),Z7533,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z544,Z5038,Z544,Z544⟩,⟨(R u124 Z1455 124),(R (R Z5827 u39 39) u103 103),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2317 109),Z6769,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3319,Z7774,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z979 87),Z5254,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1755,Z6138,Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z269,Z4742,Z269,Z269⟩,⟨(R u87 Z1184 87),Z5493,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1940,Z6354,Z1940,Z1940⟩,⟨(R Z2809 u23 23),(R (R Z7430 u16 16) u80 80),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z404 u80 80),Z4900,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1353,(R (R Z5717 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u108 Z2166 108),Z6548,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z2987 124),Z7643,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z564,Z5090,Z564,Z564⟩,⟨(R u93 Z1491 93),Z5958,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1002 20),(R (R Z5288 u39 39) u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1815 u97 97),Z6202,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2605 113),Z7248,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z292,Z4772,Z292,Z292⟩,⟨(R u20 Z1214 20),Z5608,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1972,Z6412,Z1972,Z1972⟩,⟨Z2846,(R (R Z7451 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z478,(R (R Z4935 u62 62) u126 126),Z478,Z478⟩,⟨Z1391,(R (R Z5748 u62 62) u126 126),Z1391,Z1391⟩,⟨(R u108 Z2223 108),(R Z6600 u128 128),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3033 124),Z7678,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z605,Z5127,Z605,Z605⟩,⟨(R u93 Z1527 93),Z5996,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),(R Z6828 u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3436⟩⟩,⟨⟨⟨Z139,Z3816,Z139,Z139⟩,⟨Z1095,Z5439,Z1095,Z1095⟩,⟨(R u108 Z1846 108),Z6256,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2666,Z7309,Z2666,Z2666⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4830 u39 39) u103 103),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1243,(R (R Z5641 u62 62) u126 126),Z1243,Z1243⟩,⟨(R Z2052 u39 39),Z6460,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2869,(R (R (R Z7478 u16 16) u80 80) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z506,(R (R Z4994 u39 39) u103 103),Z506,Z506⟩,⟨Z1416,(R (R Z5788 u62 62) u126 126),Z1416,Z1416⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z6708 u128 128),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7735,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z696,Z5156,Z696,Z696⟩,⟨(R u93 Z1583 93),Z6036,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),Z6854,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z903,Z5211,Z903,Z903⟩,⟨(R (R Z1658 u80 80) u128 128),Z6086,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2528 49),Z7010,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3880,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1142,Z5474,Z1142,Z1142⟩,⟨Z1871,(R (R Z6320 u16 16) u80 80),Z1871,Z1871⟩,⟨Z2770,(R (R (R Z7410 u16 16) u80 80) u128 128),Z2770,Z2770⟩⟩,⟨⟨Z383,(R (R Z4874 u62 62) u126 126),Z383,Z383⟩,⟨Z1335,(R (R (R (R Z5685 u39 39) u62 62) u103 103) u126 126),Z1335,Z1335⟩,⟨(R u109 Z2115 109),Z6512,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2939 113),Z7567,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z550,Z5053,Z550,Z550⟩,⟨(R u29 Z1469 29),(R (R (R (R Z5837 u39 39) u62 62) u103 103) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2321 109),Z6777,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3326,(R Z7786 u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z990 20),(R (R Z5260 u39 39) u103 103),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1761 u97 97),(R Z6168 u128 128),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2576 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z276,(R (R Z4749 u62 62) u126 126),Z276,Z276⟩,⟨(R u87 Z1191 87),(R (R Z5508 u62 62) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1954,Z6368,Z1954,Z1954⟩,⟨Z2818,(R (R Z7435 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z434 65),Z4910,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,Z5724,Z1357,Z1357⟩,⟨(R u108 Z2177 108),Z6558,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2999,Z7648,Z2999,Z2999⟩⟩,⟨⟨Z573,Z5098,Z573,Z573⟩,⟨(R u93 Z1495 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),(R Z6805 u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3765,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1006 20),Z5299,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1821,Z6218,Z1821,Z1821⟩,⟨(R u113 Z2615 113),Z7266,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z296,(R (R Z4776 u39 39) u103 103),Z296,Z296⟩,⟨(R u20 Z1218 20),Z5618,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1976,Z6426,Z1976,Z1976⟩,⟨Z2850,(R (R Z7456 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z491,Z4959,Z491,Z491⟩,⟨Z1400,Z5754,Z1400,Z1400⟩,⟨Z2235,Z6656,Z2235,Z2235⟩,⟨Z3051,Z7688,Z3051,Z3051⟩⟩,⟨⟨(R Z612 u80 80),Z5137,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1532 93),Z6008,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),Z6833,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3455⟩⟩,⟨⟨⟨Z159,Z3823,Z159,Z159⟩,⟨Z1111,(R (R Z5446 u39 39) u103 103),Z1111,Z1111⟩,⟨Z1850,Z6276,Z1850,Z1850⟩,⟨Z2681,Z7345,Z2681,Z2681⟩⟩,⟨⟨Z353,Z4837,Z353,Z353⟩,⟨(R u29 Z1255 29),(R (R Z5652 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2069,Z6476,Z2069,Z2069⟩,⟨Z2876,(R (R Z7484 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨Z510,Z5008,Z510,Z510⟩,⟨(R u20 Z1424 20),(R (R Z5795 u39 39) u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6731,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3235,Z7742,Z3235,Z3235⟩⟩,⟨⟨(R Z719 u80 80),Z5161,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 (R u87 Z1593 87) 93),Z6046,(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨(R u49 Z2496 49),Z6859,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3642,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z929,Z5235,Z929,Z929⟩,⟨Z1730,Z6096,Z1730,Z1730⟩,⟨(R u113 Z2549 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z244,Z3885,Z244,Z244⟩,⟨Z1146,(R (R Z5481 u39 39) u103 103),Z1146,Z1146⟩,⟨(R u109 Z1905 109),(R (R Z6332 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,(R (R Z7421 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z391,(R (R Z4878 u39 39) u103 103),Z391,Z391⟩,⟨Z1342,Z5694,Z1342,Z1342⟩,⟨(R u109 Z2128 109),Z6526,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2968 u60 60) u62 62),Z7582,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z556,Z5062,Z556,Z556⟩,⟨(R u29 Z1483 29),(R (R Z5858 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2325 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3337,(R Z7807 u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z994 20),Z5271,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1773,Z6182,Z1773,Z1773⟩,⟨(R u49 Z2586 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z284,Z4755,Z284,Z284⟩,⟨(R u87 Z1196 87),Z5597,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1962,Z6394,Z1962,Z1962⟩,⟨(R u87 Z2831 87),(R (R Z7440 u16 16) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z455,Z4920,Z455,Z455⟩,⟨Z1368,(R (R (R (R Z5730 u39 39) u62 62) u103 103) u126 126),Z1368,Z1368⟩,⟨Z2205,(R Z6568 u128 128),Z2205,Z2205⟩,⟨(R Z3020 u60 60),Z7656,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5116,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1499 93),Z5980,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2381 u126 126),Z6813,(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1015 20),Z5309,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1828,Z6238,Z1828,Z1828⟩,⟨Z2628,(R (R Z7298 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z300,Z4800,Z300,Z300⟩,⟨(R u87 Z1229 87),(R (R Z5626 u39 39) u103 103),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2043,Z6438,Z2043,Z2043⟩,⟨Z2854,(R (R Z7462 u16 16) u80 80),Z2854,Z2854⟩⟩,⟨⟨Z497,Z4980,Z497,Z497⟩,⟨Z1408,(R (R Z5764 u39 39) u103 103),Z1408,Z1408⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6668,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z7696 u128 128),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5142,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),Z6018,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6840,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3463⟩⟩,⟨⟨⟨Z172,Z3842,Z172,Z172⟩,⟨Z1121,Z5453,Z1121,Z1121⟩,⟨Z1854,(R (R Z6294 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u113 Z2719 113),Z7362,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z359,(R (R Z4847 u62 62) u126 126),Z359,Z359⟩,⟨(R u93 Z1292 93),Z5657,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2073,Z6484,Z2073,Z2073⟩,⟨Z2885,(R (R (R Z7488 u16 16) u80 80) u128 128),Z2885,Z2885⟩⟩,⟨⟨Z519,(R (R Z5019 u62 62) u126 126),Z519,Z519⟩,⟨Z1440,Z5806,Z1440,Z1440⟩,⟨(R u45 Z2299 45),Z6754,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3261 u128 128),(R Z7747 u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z724,(R (R Z5168 u39 39) u103 103),Z724,Z724⟩,⟨Z1624,Z6056,Z1624,Z1624⟩,⟨(R u113 Z2507 113),Z6872,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3614,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z771 u80 80),(R (R Z5176 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1631 u16 16),Z6066,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z6934 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3850,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1133,Z5458,Z1133,Z1133⟩,⟨(R u108 Z1859 108),(R (R Z6306 u16 16) u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2750,(R (R Z7399 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z369,Z4858,Z369,Z369⟩,⟨Z1310,(R (R Z5670 u62 62) u126 126),Z1310,Z1310⟩,⟨(R Z2078 u103 103),Z6494,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2891 u128 128),(R Z7511 u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z541,(R (R Z5032 u39 39) u103 103),Z541,Z541⟩,⟨(R u124 Z1449 124),(R (R Z5822 u39 39) u103 103),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2314 109),Z6762,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3284,Z7770,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z934 u81 81),Z5248,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1737 u33 33),Z6130,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2554 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z263,Z4738,Z263,Z263⟩,⟨(R u87 Z1179 87),(R (R Z5487 u39 39) u103 103),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1931,(R (R (R Z6346 u16 16) u80 80) u128 128),Z1931,Z1931⟩,⟨(R Z2785 u126 126),(R (R Z7426 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4887 u62 62) u126 126),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1349,(R (R Z5709 u39 39) u103 103),Z1349,Z1349⟩,⟨(R Z2158 u44 44),Z6538,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z2976 124),(R Z7622 u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z561,(R (R Z5071 u62 62) u126 126),Z561,Z561⟩,⟨(R u93 Z1488 93),(R (R Z5871 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3359,(R Z7839 u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z999 20),(R (R Z5283 u62 62) u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6196,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2602 113),Z7238,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z289,(R (R Z4766 u62 62) u126 126),Z289,Z289⟩,⟨Z1201,Z5604,Z1201,Z1201⟩,⟨Z1968,Z6406,Z1968,Z1968⟩,⟨Z2843,(R (R Z7447 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z472,Z4928,Z472,Z472⟩,⟨Z1383,(R (R Z5741 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u108 Z2219 108),Z6588,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 Z3030 124),Z7674,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z599,Z5123,Z599,Z599⟩,⟨(R u29 Z1505 29),Z5990,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2394 45),Z6821,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1842 u44 44),Z6250,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2660,(R (R Z7305 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u87 Z329 87),Z4812,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1237 87),Z5632,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2049,Z6452,Z2049,Z2049⟩,⟨Z2859,(R (R Z7474 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z503,Z4991,Z503,Z503⟩,⟨Z1413,(R (R Z5777 u62 62) u126 126),Z1413,Z1413⟩,⟨(R u108 Z2281 108),Z6690,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7718,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z5149 u39 39) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1580 93),(R Z6028 u128 128),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2466 108),Z6848,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z776,Z5189,Z776,Z776⟩,⟨(R (R Z1655 u80 80) u128 128),Z6080,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2525 49),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3866,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1138,(R (R Z5465 u39 39) u103 103),Z1138,Z1138⟩,⟨Z1863,(R (R Z6314 u16 16) u80 80),Z1863,Z1863⟩,⟨(R Z2760 u62 62),(R (R Z7405 u16 16) u80 80),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4866 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1326,Z5679,Z1326,Z1326⟩,⟨Z2082,Z6502,Z2082,Z2082⟩,⟨(R u113 Z2927 113),Z7552,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z545,(R (R Z5040 u62 62) u126 126),Z545,Z545⟩,⟨(R u124 Z1458 124),(R (R (R (R Z5830 u39 39) u62 62) u103 103) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2318 109),Z6770,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3320,(R Z7775 u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z61,Z3690,Z61,Z61⟩,⟨(R u87 Z980 87),(R (R Z5256 u62 62) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1756,Z6146,Z1756,Z1756⟩,⟨(R u113 Z2558 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z270,(R (R Z4743 u39 39) u103 103),Z270,Z270⟩,⟨(R u87 Z1186 87),(R (R Z5497 u62 62) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1943,Z6358,Z1943,Z1943⟩,⟨(R (R Z2810 u23 23) u39 39),(R (R Z7432 u16 16) u80 80),(R (R Z2810 u23 23) u39 39),(R (R Z2810 u23 23) u39 39)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4903 u62 62) u126 126),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1354,Z5718,Z1354,Z1354⟩,⟨Z2171,Z6552,Z2171,Z2171⟩,⟨(R u124 Z2988 124),Z7644,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z565,Z5093,Z565,Z565⟩,⟨(R u93 Z1492 93),Z5964,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2338 45),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1003 20),(R (R (R (R Z5290 u39 39) u62 62) u103 103) u126 126),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6210,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2612 113),Z7255,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z293,Z4773,Z293,Z293⟩,⟨Z1215,Z5610,Z1215,Z1215⟩,⟨Z1973,Z6414,Z1973,Z1973⟩,⟨Z2847,(R (R (R Z7452 u16 16) u80 80) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z483,Z4936,Z483,Z483⟩,⟨Z1394,Z5749,Z1394,Z1394⟩,⟨(R u108 Z2224 108),Z6606,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3034 124),Z7679,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z5130 u39 39) u103 103),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1528 93),Z5998,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2411 109),Z6829,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3451⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,⟨Z1098,(R (R Z5441 u62 62) u126 126),Z1098,Z1098⟩,⟨Z1847,Z6258,Z1847,Z1847⟩,⟨(R u124 Z2668 124),Z7314,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u87 Z340 87),Z4831,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1247,Z5642,Z1247,Z1247⟩,⟨(R Z2053 u39 39),Z6464,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2870,(R (R Z7479 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z507,(R (R Z5000 u62 62) u126 126),Z507,Z507⟩,⟨(R u20 Z1418 20),(R (R Z5789 u39 39) u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z6712 u128 128),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7736,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z714,(R (R Z5157 u39 39) u103 103),Z714,Z714⟩,⟨(R u93 (R u87 Z1590 87) 93),Z6038,(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨(R u49 Z2491 49),(R Z6855 u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3635,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z908 u17 17),Z5218,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1712,Z6088,Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z7011,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3881,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1143,Z5475,Z1143,Z1143⟩,⟨(R u45 Z1879 45),(R (R Z6326 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2772,(R (R Z7411 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z385,Z4875,Z385,Z385⟩,⟨Z1336,(R (R Z5686 u39 39) u103 103),Z1336,Z1336⟩,⟨(R u109 Z2116 109),Z6516,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2942,Z7570,Z2942,Z2942⟩⟩,⟨⟨Z551,(R (R Z5056 u62 62) u126 126),Z551,Z551⟩,⟨(R u29 Z1470 29),(R (R Z5841 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3328,(R Z7793 u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z991 20),Z5262,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1762 u97 97),(R (R Z6174 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2577 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z277,Z4750,Z277,Z277⟩,⟨(R u87 Z1192 87),Z5587,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1956,Z6378,Z1956,Z1956⟩,⟨(R u87 Z2820 87),(R (R Z7436 u16 16) u80 80),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u65 Z441 65),Z4911,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1358,(R (R Z5725 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2182,Z6560,Z2182,Z2182⟩,⟨Z3011,(R Z7651 u128 128),Z3011,Z3011⟩⟩,⟨⟨Z579,(R (R Z5100 u62 62) u126 126),Z579,Z579⟩,⟨(R u93 Z1496 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),Z6806,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1007 20),(R (R Z5301 u62 62) u126 126),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1822,(R Z6232 u128 128),Z1822,Z1822⟩,⟨(R u113 Z2616 113),Z7278,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z297,Z4780,Z297,Z297⟩,⟨(R u20 Z1219 20),Z5619,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2030,Z6428,Z2030,Z2030⟩,⟨Z2851,(R (R Z7457 u16 16) u80 80),Z2851,Z2851⟩⟩,⟨⟨Z492,Z4962,Z492,Z492⟩,⟨Z1403,Z5757,Z1403,Z1403⟩,⟨Z2241,Z6658,Z2241,Z2241⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7689,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5139,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),Z6012,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2424 109),Z6834,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3824,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1114,Z5447,Z1114,Z1114⟩,⟨Z1851,Z6278,Z1851,Z1851⟩,⟨(R u49 Z2682 49),Z7353,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z354,Z4838,Z354,Z354⟩,⟨(R u93 Z1281 93),Z5653,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2070,Z6478,Z2070,Z2070⟩,⟨Z2878,(R (R (R Z7485 u16 16) u80 80) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z511,(R (R Z5010 u62 62) u126 126),Z511,Z511⟩,⟨Z1425,Z5798,Z1425,Z1425⟩,⟨(R u108 Z2290 108),(R (R Z6733 u16 16) u80 80),(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3237,Z7743,Z3237,Z3237⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5163 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 (R u87 Z1594 87) 93),Z6050,(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨(R u49 Z2499 49),Z6861,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5239 u39 39) u103 103),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1731,(R Z6100 u128 128),Z1731,Z1731⟩,⟨(R u113 Z2550 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,Z3886,Z247,Z247⟩,⟨Z1147,(R (R Z5482 u39 39) u103 103),Z1147,Z1147⟩,⟨(R u109 Z1906 109),(R (R Z6336 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2781 u126 126),(R (R (R Z7422 u16 16) u80 80) u128 128),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z392,(R (R Z4879 u39 39) u103 103),Z392,Z392⟩,⟨Z1344,(R (R Z5696 u62 62) u126 126),Z1344,Z1344⟩,⟨(R Z2133 u97 97),(R Z6530 u128 128),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z2969 u60 60) u62 62),Z7583,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z557,Z5063,Z557,Z557⟩,⟨(R u93 Z1484 93),Z5859,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3339,(R Z7811 u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z995 20),(R (R Z5275 u62 62) u126 126),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1774,Z6184,Z1774,Z1774⟩,⟨(R u49 Z2587 49),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z285,Z4757,Z285,Z285⟩,⟨(R u87 Z1197 87),(R (R Z5600 u39 39) u103 103),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1963,(R Z6398 u128 128),Z1963,Z1963⟩,⟨(R Z2834 u103 103),(R (R Z7442 u16 16) u80 80),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z459,Z4922,Z459,Z459⟩,⟨Z1370,(R (R Z5731 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2209,Z6572,Z2209,Z2209⟩,⟨(R Z3023 u60 60),(R Z7659 u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5117,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1500,Z5982,Z1500,Z1500⟩,⟨Z2382,(R Z6817 u128 128),Z2382,Z2382⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1042,(R (R Z5312 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1830,Z6242,Z1830,Z1830⟩,⟨(R u20 Z2644 20),(R (R Z7299 u16 16) u80 80),(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z302,Z4804,Z302,Z302⟩,⟨(R u87 Z1230 87),(R (R Z5627 u39 39) u103 103),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2044,Z6440,Z2044,Z2044⟩,⟨Z2855,(R (R Z7463 u16 16) u80 80),Z2855,Z2855⟩⟩,⟨⟨Z498,Z4981,Z498,Z498⟩,⟨Z1409,(R (R (R (R Z5766 u39 39) u62 62) u103 103) u126 126),Z1409,Z1409⟩,⟨(R u108 Z2275 108),(R Z6672 u128 128),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7697,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5144,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),Z6020,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6842,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3465⟩⟩,⟨⟨⟨Z174,Z3843,Z174,Z174⟩,⟨Z1124,Z5454,Z1124,Z1124⟩,⟨(R u108 Z1855 108),(R (R Z6298 u16 16) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2726 113),Z7364,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z360,Z4848,Z360,Z360⟩,⟨(R u93 Z1293 93),Z5659,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2074,Z6486,Z2074,Z2074⟩,⟨(R Z2887 u128 128),Z7489,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z522,Z5020,Z522,Z522⟩,⟨Z1442,(R (R Z5812 u62 62) u126 126),Z1442,Z1442⟩,⟨(R u45 Z2303 45),Z6755,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3263,Z7754,Z3263,Z3263⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R (R Z5170 u39 39) u62 62) u103 103) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1627 u16 16),Z6058,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2508 113),(R Z6873 u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3615,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z772 u80 80),(R (R Z5181 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1632 u16 16),Z6068,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2522,(R (R Z6938 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z189,Z3852,Z189,Z189⟩,⟨Z1134,(R (R Z5462 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1860,(R (R Z6308 u16 16) u80 80),Z1860,Z1860⟩,⟨(R Z2755 u62 62),(R (R Z7400 u16 16) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z372,(R (R Z4860 u39 39) u103 103),Z372,Z372⟩,⟨Z1321,(R (R Z5672 u39 39) u103 103),Z1321,Z1321⟩,⟨(R Z2079 u103 103),Z6496,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R Z2892 u128 128),Z7522,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z542,(R (R (R (R Z5034 u39 39) u62 62) u103 103) u126 126),Z542,Z542⟩,⟨Z1451,(R (R Z5824 u39 39) u103 103),Z1451,Z1451⟩,⟨(R u109 Z2315 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3317,Z7771,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,Z5249,Z936,Z936⟩,⟨Z1750,Z6132,Z1750,Z1750⟩,⟨(R u113 Z2555 113),Z7179,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z264,Z4739,Z264,Z264⟩,⟨(R u87 Z1180 87),Z5490,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1936,(R (R (R Z6348 u16 16) u80 80) u128 128),Z1936,Z1936⟩,⟨(R Z2786 u126 126),(R (R Z7428 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z402,Z4888,Z402,Z402⟩,⟨Z1350,(R (R Z5715 u62 62) u126 126),Z1350,Z1350⟩,⟨(R Z2159 u44 44),Z6540,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2982,Z7634,Z2982,Z2982⟩⟩,⟨⟨Z562,Z5072,Z562,Z562⟩,⟨(R u93 Z1489 93),Z5954,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),(R (R Z6789 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3372,(R Z7845 u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1000 20),(R (R Z5285 u39 39) u103 103),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6198,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2603 113),Z7239,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z290,Z4767,Z290,Z290⟩,⟨(R u20 Z1212 20),(R (R Z5606 u62 62) u126 126),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1969,Z6408,Z1969,Z1969⟩,⟨Z2844,(R (R Z7448 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z475,(R (R Z4929 u39 39) u103 103),Z475,Z475⟩,⟨Z1388,Z5742,Z1388,Z1388⟩,⟨(R u108 Z2220 108),Z6592,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z3031 124),Z7676,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z5125 u62 62) u126 126),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1506 29),Z5992,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2395 45),Z6823,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5436,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R Z1843 u44 44),Z6252,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u124 Z2662 124),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z331,Z4826,Z331,Z331⟩,⟨Z1241,(R (R Z5636 u62 62) u126 126),Z1241,Z1241⟩,⟨Z2050,Z6456,Z2050,Z2050⟩,⟨Z2860,(R (R Z7475 u16 16) u80 80),Z2860,Z2860⟩⟩,⟨⟨Z504,Z4992,Z504,Z504⟩,⟨Z1414,(R (R Z5784 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6692,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7722 u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z694 u16 16),Z5150,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 (R u87 Z1581 87) 93),Z6030,(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,⟨(R u108 Z2472 108),Z6850,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,(R (R Z5192 u62 62) u126 126),Z883,Z883⟩,⟨(R (R Z1656 u80 80) u128 128),Z6082,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2526 49),(R Z6981 u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3868,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1139,(R (R Z5471 u62 62) u126 126),Z1139,Z1139⟩,⟨(R u108 Z1864 108),(R (R Z6316 u16 16) u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2763,(R (R Z7406 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z380,Z4867,Z380,Z380⟩,⟨Z1327,(R (R Z5681 u39 39) u103 103),Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z6504,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),(R Z7556 u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z546,(R (R Z5045 u62 62) u126 126),Z546,Z546⟩,⟨(R Z1460 u84 84),(R (R (R (R Z5833 u39 39) u62 62) u103 103) u126 126),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2319 109),Z6771,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3321,Z7782,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z981 87),Z5257,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1759 u97 97),Z6148,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2574,(R (R Z7191 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z273,Z4744,Z273,Z273⟩,⟨(R u87 Z1187 87),Z5498,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1948,Z6362,Z1948,Z1948⟩,⟨Z2815,(R (R (R Z7433 u16 16) u80 80) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z406,Z4904,Z406,Z406⟩,⟨Z1355,Z5721,Z1355,Z1355⟩,⟨(R u108 Z2175 108),Z6554,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2992,Z7646,Z2992,Z2992⟩⟩,⟨⟨Z567,(R (R Z5094 u39 39) u103 103),Z567,Z567⟩,⟨(R u93 Z1493 93),Z5966,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z6794,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1004 20),(R (R Z5291 u39 39) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1818,Z6212,Z1818,Z1818⟩,⟨(R u113 Z2613 113),Z7257,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z294,Z4774,Z294,Z294⟩,⟨Z1216,(R (R Z5615 u62 62) u126 126),Z1216,Z1216⟩,⟨Z1974,Z6416,Z1974,Z1974⟩,⟨Z2848,(R (R Z7453 u16 16) u80 80),Z2848,Z2848⟩⟩,⟨⟨Z486,Z4954,Z486,Z486⟩,⟨Z1395,(R (R Z5752 u62 62) u126 126),Z1395,Z1395⟩,⟨Z2231,Z6608,Z2231,Z2231⟩,⟨(R u124 Z3035 124),(R Z7681 u128 128),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u108 Z607 108),Z5132,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1529 93),Z6000,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2412 109),Z6830,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3820,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1107,Z5442,Z1107,Z1107⟩,⟨Z1848,Z6260,Z1848,Z1848⟩,⟨(R u124 Z2671 124),Z7335,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u87 Z343 87),Z4834,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1253 u84 84),(R (R Z5648 u62 62) u126 126),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2067,Z6470,Z2067,Z2067⟩,⟨Z2872,(R (R Z7481 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z508,(R (R Z5004 u39 39) u103 103),Z508,Z508⟩,⟨Z1419,(R (R Z5792 u39 39) u103 103),Z1419,Z1419⟩,⟨(R u108 Z2286 108),Z6714,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3216,Z7739,Z3216,Z3216⟩⟩,⟨⟨Z715,Z5158,Z715,Z715⟩,⟨(R u93 Z1591 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2492 49),Z6857,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨Z35,Z3637,Z35,Z35⟩,⟨Z926,(R (R Z5220 u62 62) u126 126),Z926,Z926⟩,⟨Z1723,Z6090,Z1723,Z1723⟩,⟨(R u49 Z2531 49),Z7022,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3882,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1144,Z5477,Z1144,Z1144⟩,⟨(R u45 Z1880 45),(R (R Z6328 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2773,(R (R Z7412 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z386,(R (R Z4876 u39 39) u103 103),Z386,Z386⟩,⟨Z1337,Z5689,Z1337,Z1337⟩,⟨(R u109 Z2121 109),Z6518,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,Z7572,Z2946,Z2946⟩⟩,⟨⟨Z554,Z5058,Z554,Z554⟩,⟨(R u29 Z1473 29),(R (R Z5848 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3330,Z7803,Z3330,Z3330⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z992 20),Z5264,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1763 u97 97),(R (R Z6176 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2578 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z281,Z4751,Z281,Z281⟩,⟨(R u87 Z1193 87),(R (R Z5590 u39 39) u103 103),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1957,Z6382,Z1957,Z1957⟩,⟨(R u87 Z2822 87),(R (R Z7438 u16 16) u80 80),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4913 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1359,(R (R Z5726 u39 39) u103 103),Z1359,Z1359⟩,⟨Z2187,Z6564,Z2187,Z2187⟩,⟨Z3016,Z7652,Z3016,Z3016⟩⟩,⟨⟨(R Z586 u16 16),Z5101,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1497 93),Z5974,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2362 109),Z6807,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1008 20),Z5302,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1824,(R (R Z6234 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u113 Z2617 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z298,(R (R Z4782 u62 62) u126 126),Z298,Z298⟩,⟨(R u20 Z1220 20),Z5621,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2041,Z6432,Z2041,Z2041⟩,⟨Z2852,(R (R Z7459 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z495,(R (R Z4964 u62 62) u126 126),Z495,Z495⟩,⟨Z1406,(R (R Z5759 u62 62) u126 126),Z1406,Z1406⟩,⟨(R u108 Z2269 108),Z6660,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7691,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5140 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z6014,Z1553,Z1553⟩,⟨Z2435,(R Z6838 u128 128),Z2435,Z2435⟩,Z3460⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3825,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1118,Z5448,Z1118,Z1118⟩,⟨(R u108 Z1852 108),Z6280,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2693 49),Z7354,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z356,(R (R Z4841 u39 39) u103 103),Z356,Z356⟩,⟨(R u93 Z1286 93),Z5654,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2071,Z6480,Z2071,Z2071⟩,⟨Z2879,(R (R Z7486 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z512,Z5011,Z512,Z512⟩,⟨(R u20 Z1427 20),(R (R Z5800 u62 62) u126 126),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2297 45),Z6748,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3259 u128 128),Z7744,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5165 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1595 93),Z6052,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6862 u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z5245 u62 62) u126 126),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1734 u33 33),(R (R Z6110 u16 16) u80 80),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2551 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z255,Z4733,Z255,Z255⟩,⟨(R u87 Z1175 87),(R (R Z5483 u39 39) u103 103),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z6338 u16 16) u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R Z2782 u126 126),(R (R Z7423 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z395,(R (R (R (R Z4881 u39 39) u62 62) u103 103) u126 126),Z395,Z395⟩,⟨Z1345,Z5697,Z1345,Z1345⟩,⟨Z2136,(R Z6532 u128 128),Z2136,Z2136⟩,⟨(R Z2970 u60 60),(R Z7587 u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z558,Z5064,Z558,Z558⟩,⟨(R u93 Z1485 93),(R (R Z5862 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3351,(R Z7814 u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z996 20),(R (R Z5277 u39 39) u103 103),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6186,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 Z2588 49),Z7203,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z286,(R (R Z4760 u39 39) u103 103),Z286,Z286⟩,⟨(R u87 Z1198 87),Z5601,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1965,(R Z6400 u128 128),Z1965,Z1965⟩,⟨Z2840,(R (R (R Z7443 u16 16) u80 80) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z460,Z4924,Z460,Z460⟩,⟨Z1376,Z5734,Z1376,Z1376⟩,⟨(R Z2212 u44 44),Z6578,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3026 124),Z7661,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5118,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1501 29),Z5984,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z6818,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3795,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1065 u17 17) u23 23),Z5431,(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z1831,Z6244,Z1831,Z1831⟩,⟨(R u20 Z2647 20),(R (R Z7301 u16 16) u80 80),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z305,(R (R Z4805 u39 39) u103 103),Z305,Z305⟩,⟨(R u87 Z1231 87),(R (R Z5628 u39 39) u103 103),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2045,Z6444,Z2045,Z2045⟩,⟨Z2856,(R (R Z7464 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z499,(R (R Z4983 u39 39) u103 103),Z499,Z499⟩,⟨Z1410,(R (R Z5767 u39 39) u103 103),Z1410,Z1410⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6676,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 Z3093 124),Z7699,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5146 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),Z6022,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2459 u16 16),Z6843,(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3495⟩⟩,⟨⟨⟨Z178,Z3845,Z178,Z178⟩,⟨Z1127,Z5455,Z1127,Z1127⟩,⟨Z1856,(R (R Z6300 u16 16) u80 80),Z1856,Z1856⟩,⟨Z2731,Z7371,Z2731,Z2731⟩⟩,⟨⟨Z363,(R (R Z4851 u39 39) u103 103),Z363,Z363⟩,⟨(R u93 Z1299 93),(R (R Z5661 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2075,Z6488,Z2075,Z2075⟩,⟨(R Z2888 u128 128),Z7496,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z525,Z5025,Z525,Z525⟩,⟨(R u124 Z1443 124),(R (R Z5816 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2306 45),Z6756,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3272,(R Z7758 u128 128),Z3272,Z3272⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5171 u39 39) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1628,Z6060,Z1628,Z1628⟩,⟨(R u113 Z2511 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z773 u80 80),Z5182,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1653 u80 80),Z6070,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2523 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3854,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1135,Z5463,Z1135,Z1135⟩,⟨(R u108 Z1861 108),(R (R Z6310 u16 16) u80 80),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2757,(R (R Z7402 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R Z374 u16 16),Z4861,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1322,Z5674,Z1322,Z1322⟩,⟨(R Z2080 u103 103),Z6498,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2893,Z7525,Z2893,Z2893⟩⟩,⟨⟨Z543,(R (R Z5035 u39 39) u103 103),Z543,Z543⟩,⟨(R u124 Z1452 124),(R (R (R (R Z5826 u39 39) u62 62) u103 103) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2316 109),Z6768,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3318,Z7772,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z962 u17 17) u23 23),(R (R Z5250 u39 39) u103 103),(R (R Z962 u17 17) u23 23),(R (R Z962 u17 17) u23 23)⟩,⟨Z1751,Z6136,Z1751,Z1751⟩,⟨(R u113 Z2556 113),Z7180,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z267,Z4740,Z267,Z267⟩,⟨(R u87 Z1181 87),(R (R Z5492 u62 62) u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1937,Z6350,Z1937,Z1937⟩,⟨Z2787,(R (R Z7429 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4899 u62 62) u126 126),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1351,Z5716,Z1351,Z1351⟩,⟨(R u108 Z2164 108),Z6546,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z2986 124),Z7637,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z563,Z5089,Z563,Z563⟩,⟨(R u93 Z1490 93),Z5956,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1001 20),(R (R Z5286 u39 39) u103 103),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6200,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2604 113),Z7240,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z291,Z4769,Z291,Z291⟩,⟨(R u20 Z1213 20),Z5607,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1971,Z6410,Z1971,Z1971⟩,⟨Z2845,(R (R Z7449 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨Z477,Z4933,Z477,Z477⟩,⟨Z1389,(R (R Z5745 u62 62) u126 126),Z1389,Z1389⟩,⟨(R u108 Z2222 108),Z6596,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 Z3032 124),(R Z7677 u128 128),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u108 Z601 108),Z5126,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u29 Z1508 29),Z5994,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2398 45),Z6825,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3814,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5437,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1845,Z6254,Z1845,Z1845⟩,⟨(R u124 Z2665 124),Z7308,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u87 Z332 87),Z4827,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1242,Z5637,Z1242,Z1242⟩,⟨(R Z2051 u39 39),Z6458,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2867,(R (R Z7477 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z505,Z4993,Z505,Z505⟩,⟨(R u20 Z1415 20),Z5785,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u108 Z2283 108),(R Z6700 u128 128),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7733,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z5155 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1582 93),Z6034,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6851,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z894 20),Z5209,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6084,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2527 49),(R Z6991 u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,(R (R Z5473 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1867,(R (R Z6318 u16 16) u80 80),Z1867,Z1867⟩,⟨Z2764,(R (R Z7409 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z382,(R (R Z4868 u39 39) u103 103),Z382,Z382⟩,⟨Z1328,(R (R Z5683 u39 39) u103 103),Z1328,Z1328⟩,⟨(R u109 Z2110 109),Z6510,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2934 113),(R Z7560 u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z548,(R (R Z5052 u62 62) u126 126),Z548,Z548⟩,⟨(R u29 Z1468 29),(R (R Z5834 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),Z6773,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,Z7785,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z5258,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1760 u97 97),Z6152,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2575,(R (R Z7192 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z275,Z4747,Z275,Z275⟩,⟨(R u87 Z1190 87),(R (R Z5504 u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1951,Z6366,Z1951,Z1951⟩,⟨(R u87 Z2817 87),(R (R Z7434 u16 16) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u1 Z408 1),Z4909,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,(R (R Z5723 u62 62) u126 126),Z1356,Z1356⟩,⟨(R u108 Z2176 108),Z6556,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2997 u126 126),Z7647,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z568,Z5096,Z568,Z568⟩,⟨(R u93 Z1494 93),Z5968,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z6801,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3764,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1005 20),(R (R Z5296 u62 62) u126 126),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1819,Z6216,Z1819,Z1819⟩,⟨(R u113 Z2614 113),Z7259,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z295,Z4775,Z295,Z295⟩,⟨Z1217,(R (R Z5617 u39 39) u103 103),Z1217,Z1217⟩,⟨Z1975,Z6420,Z1975,Z1975⟩,⟨Z2849,(R (R Z7455 u16 16) u80 80),Z2849,Z2849⟩⟩,⟨⟨Z488,Z4957,Z488,Z488⟩,⟨Z1396,(R (R Z5753 u39 39) u103 103),Z1396,Z1396⟩,⟨Z2232,Z6620,Z2232,Z2232⟩,⟨Z3044,(R Z7684 u128 128),Z3044,Z3044⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z5136 u62 62) u126 126),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1531 93),Z6006,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),Z6831,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3821,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1108,Z5443,Z1108,Z1108⟩,⟨(R u108 Z1849 108),Z6270,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2677 u84 84),Z7344,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4836 u62 62) u126 126),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1254,Z5649,Z1254,Z1254⟩,⟨Z2068,Z6472,Z2068,Z2068⟩,⟨Z2873,(R (R (R Z7482 u16 16) u80 80) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z509,Z5005,Z509,Z509⟩,⟨(R u20 Z1421 20),(R (R (R (R Z5794 u39 39) u62 62) u103 103) u126 126),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z6716 u16 16) u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3234,(R Z7740 u128 128),Z3234,Z3234⟩⟩,⟨⟨(R Z718 u80 80),Z5159,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1592 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2495 49),Z6858,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3639,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,Z5221,Z927,Z927⟩,⟨Z1729,Z6092,Z1729,Z1729⟩,⟨(R u49 Z2532 49),(R Z7030 u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3883,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1145,(R (R Z5479 u62 62) u126 126),Z1145,Z1145⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R Z6330 u16 16) u80 80),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2776,(R (R Z7417 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z389,(R (R Z4877 u39 39) u103 103),Z389,Z389⟩,⟨Z1341,(R (R Z5691 u62 62) u126 126),Z1341,Z1341⟩,⟨(R u109 Z2122 109),Z6520,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z7577 u128 128),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z555,Z5060,Z555,Z555⟩,⟨(R u29 Z1474 29),(R (R Z5852 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),(R (R Z6781 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3333,Z7806,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z993 20),(R (R Z5266 u62 62) u126 126),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1765,Z6178,Z1765,Z1765⟩,⟨(R u49 Z2579 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z282,Z4753,Z282,Z282⟩,⟨(R u87 Z1195 87),(R (R Z5596 u62 62) u126 126),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1961,Z6386,Z1961,Z1961⟩,⟨(R u87 Z2828 87),(R (R Z7439 u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4919 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1360,(R (R Z5728 u39 39) u103 103),Z1360,Z1360⟩,⟨Z2189,(R Z6566 u128 128),Z2189,Z2189⟩,⟨Z3018,Z7654,Z3018,Z3018⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5115,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1498 93),Z5978,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),Z6812,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1009 20),(R (R Z5308 u62 62) u126 126),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1825,(R (R Z6236 u16 16) u80 80),Z1825,Z1825⟩,⟨Z2626,(R (R Z7297 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z299,Z4783,Z299,Z299⟩,⟨Z1221,(R (R Z5623 u62 62) u126 126),Z1221,Z1221⟩,⟨Z2042,Z6436,Z2042,Z2042⟩,⟨Z2853,(R (R (R Z7460 u16 16) u80 80) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z496,Z4979,Z496,Z496⟩,⟨Z1407,Z5760,Z1407,Z1407⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6664,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3087 124),Z7695,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5141,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),Z6016,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2456 u44 44),Z6839,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3462⟩⟩,⟨⟨⟨Z163,Z3830,Z163,Z163⟩,⟨Z1119,(R (R Z5452 u62 62) u126 126),Z1119,Z1119⟩,⟨(R u108 Z1853 108),(R Z6292 u128 128),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2708 113),Z7356,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z357,Z4842,Z357,Z357⟩,⟨(R u93 Z1287 93),(R (R Z5655 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2072,Z6482,Z2072,Z2072⟩,⟨Z2882,(R (R (R Z7487 u16 16) u80 80) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z518,Z5014,Z518,Z518⟩,⟨(R u20 Z1430 20),(R (R Z5805 u62 62) u126 126),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2298 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3260 u128 128),Z7746,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z722,(R (R Z5166 u39 39) u103 103),Z722,Z722⟩,⟨Z1606,Z6054,Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z6869,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3649,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z932 u81 81) u84 84),Z5246,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1735 u33 33),(R (R Z6112 u16 16) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2552 113),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z261,Z4734,Z261,Z261⟩,⟨(R u87 Z1177 87),(R (R Z5484 u39 39) u103 103),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1924,(R (R Z6342 u16 16) u80 80),Z1924,Z1924⟩,⟨Z2783,(R (R Z7424 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z398,(R (R Z4882 u39 39) u103 103),Z398,Z398⟩,⟨Z1347,(R (R Z5703 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2156,Z6534,Z2156,Z2156⟩,⟨(R (R Z2972 u60 60) u62 62),Z7606,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z559,(R (R Z5065 u39 39) u103 103),Z559,Z559⟩,⟨(R u93 Z1486 93),(R (R Z5864 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R (R Z6785 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3352,Z7833,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z997 20),Z5279,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6190,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2589 49),Z7204,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z287,Z4761,Z287,Z287⟩,⟨(R u87 Z1199 87),Z5602,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1966,Z6402,Z1966,Z1966⟩,⟨Z2841,(R (R Z7444 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z466,Z4925,Z466,Z466⟩,⟨Z1380,(R (R Z5736 u62 62) u126 126),Z1380,Z1380⟩,⟨(R u108 Z2217 108),Z6580,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3028 124),Z7662,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z593,(R (R Z5119 u39 39) u103 103),Z593,Z593⟩,⟨(R u29 Z1502 29),Z5986,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),Z6819,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),Z5432,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1834,Z6246,Z1834,Z1834⟩,⟨(R Z2649 u60 60),(R (R Z7302 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z4806,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,⟨(R u87 Z1235 87),(R (R (R (R Z5630 u39 39) u62 62) u103 103) u126 126),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2047,(R Z6448 u128 128),Z2047,Z2047⟩,⟨Z2857,(R (R Z7466 u16 16) u80 80),Z2857,Z2857⟩⟩,⟨⟨Z501,Z4985,Z501,Z501⟩,⟨Z1411,(R (R Z5772 u62 62) u126 126),Z1411,Z1411⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6680,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7706,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z671,Z5147,Z671,Z671⟩,⟨(R u29 Z1566 29),Z6024,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6846,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3496⟩⟩,⟨⟨⟨Z180,Z3847,Z180,Z180⟩,⟨Z1128,(R (R Z5456 u39 39) u103 103),Z1128,Z1128⟩,⟨Z1857,(R (R Z6302 u16 16) u80 80),Z1857,Z1857⟩,⟨Z2734,Z7383,Z2734,Z2734⟩⟩,⟨⟨Z365,Z4852,Z365,Z365⟩,⟨(R Z1304 u81 81),Z5662,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2076,(R Z6490 u128 128),Z2076,Z2076⟩,⟨Z2889,Z7506,Z2889,Z2889⟩⟩,⟨⟨Z531,(R (R Z5027 u62 62) u126 126),Z531,Z531⟩,⟨Z1445,(R (R Z5819 u39 39) u103 103),Z1445,Z1445⟩,⟨(R u45 Z2312 45),Z6758,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3273,(R Z7762 u128 128),Z3273,Z3273⟩⟩,⟨⟨(R Z748 u16 16),Z5172,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1629 u16 16),Z6062,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2512 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31918 ok31918)
