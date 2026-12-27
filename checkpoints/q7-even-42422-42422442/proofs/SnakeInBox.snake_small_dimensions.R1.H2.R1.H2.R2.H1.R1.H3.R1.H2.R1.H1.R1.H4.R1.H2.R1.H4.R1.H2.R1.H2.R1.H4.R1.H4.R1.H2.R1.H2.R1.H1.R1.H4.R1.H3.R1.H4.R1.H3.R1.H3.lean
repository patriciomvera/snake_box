import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s30136 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 57349) (lf 57349)) (node (lf 7046750245) (lf 1144026463994478659) (lf 7046750245) (lf 7046750245)) (node (lf 48933166964805) (lf 9371954901322555981888) (lf 48933166964805) (lf 48933166964805)) (node (lf 123709958095056) (lf 9002983960264349253640) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1677860873) (lf 3178841) (lf 1677860873) (lf 1677860873)) (node (lf 1071961176664260750) (lf 7527136352371890192400) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827939107644646129676) (lf 1130512367651176462) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908967) (lf 7231952421693516349462) (lf 1908967) (lf 1908967))) (node (node (lf 44531361882121) (lf 107212047581200) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968320663) (lf 918839882200645656) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762089264516544363790356) (lf 1130512371275055172) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576181) (lf 1062940778772693030) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759285257) (lf 1135014320024813612) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523358271) (lf 7822320302841473335342) (lf 8523358271) (lf 8523358271)) (node (lf 15101272277) (lf 7231799291609604079624) (lf 15101272277) (lf 15101272277)) (node (lf 70927023792239) (lf 7674737355146901635140) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1335431) (lf 3359035) (lf 1335431) (lf 1335431)) (node (lf 7046897673) (lf 1135030264486920288) (lf 7046897673) (lf 7046897673)) (node (lf 48933703852041) (lf 9298167931624653324364) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892515) (lf 7674674273965792755724) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 3490145) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 8265096187314162008080) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 1130494776001740822) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429788191944845590572) (lf 882795691481890852) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 114358941237388) (lf 963849490866397200) (lf 114358941237388) (lf 114358941237388)) (node (lf 3825639449) (lf 1144026463994478616) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834406036) (lf 1130531063107223622) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13798700558169410289718) (lf 1071947979370119206) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 120958896734348) (lf 963869287243235380) (lf 120958896734348) (lf 120958896734348)) (node (lf 4362543153) (lf 7527136372163099492404) (lf 4362543153) (lf 4362543153)) (node (lf 1827019) (lf 6789149491433807593480) (lf 1827019) (lf 1827019)) (node (lf 70927023841345) (lf 1044943973791891526) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238059478307651620) (lf 963849490866044944) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455598217) (lf 74770012135432) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 8781388847497343172622) (lf 16443580645) (lf 16443580645))) (node (node (lf 13758472331) (lf 3482023) (lf 13758472331) (lf 13758472331)) (node (lf 134702322573461) (lf 963864884028997656) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223433) (lf 137999849750566) (lf 6510223433) (lf 6510223433)) (node (lf 16040943791) (lf 7305793448880598712356) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981059645284720644) (lf 105564055535640) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 94905178124558540946620442) (lf 7084369473998944649260) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804250415303) (lf 1130531064315183192) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577798329) (lf 107760730013744) (lf 16577798329) (lf 16577798329))) (node (node (lf 352291) (lf 900827140743299136) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 7527136373262611120182) (lf 1630403) (lf 1630403)) (node (lf 1843421) (lf 7231952413996934955016) (lf 1843421) (lf 1843421)) (lf 3326217))) (node (node (node (lf 2617368583) (lf 3440975) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060967) (lf 8264925050528321617936) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772262603) (lf 137997837139976) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 972858889278455828) (lf 7449927719) (lf 7449927719))) (node (node (lf 96216999387271) (lf 3391869) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424767508519) (lf 900818886352863256) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101206673) (lf 138004547862576) (lf 15101206673) (lf 15101206673)) (node (lf 16577896691) (lf 9002947946860493013028) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 138546787147800) (lf 12282159239) (lf 12282159239)) (node (lf 4094074925) (lf 9371954890327439704108) (lf 4094074925) (lf 4094074925)) (node (lf 48934106505241) (lf 138005084897396) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056435) (lf 134149009473584) (lf 2056435) (lf 2056435))) (node (node (lf 1368103) (lf 1144021520621748288) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 8265042170506912530496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843423) (lf 9076680864566774104072) (lf 1843423) (lf 1843423)) (lf 3408153)))) (node (node (node (node (lf 548869) (lf 3522863) (lf 548869) (lf 548869)) (node (lf 3825524745) (lf 1008922877850550356) (lf 3825524745) (lf 3825524745)) (node (lf 57729796874311) (lf 7896161336625625464904) (lf 57729796874311) (lf 57729796874311)) (node (lf 876647) (lf 9076842994153359736840) (lf 876647) (lf 876647))) (node (node (lf 79791760533807327459983364) (lf 3293529) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 35737416622125) (lf 9298023783451228373008) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886871749) (lf 1130534357884059662) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908937) (lf 8781587010278994346006) (lf 1908937) (lf 1908937))) (node (node (lf 3288473609) (lf 783705504496336912) (lf 3288473609) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 1135012667535654936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307530389) (lf 1130522266879852612) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443547829) (lf 7231952430489609371686) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972893705) (lf 878307492130979886) (lf 5972893705) (lf 5972893705)) (node (lf 12953575607) (lf 7896125293534955274286) (lf 12953575607) (lf 12953575607)) (node (lf 761931) (lf 6125057697579801018376) (lf 761931) (lf 761931)) (node (lf 115457138711704186634747998) (lf 891820486949388356) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1597579) (lf 3506491) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 1144052852273938467) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 9371909876321398472788) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990819) (lf 8707754992490189996044) (lf 1990819) (lf 1990819))) (node (node (lf 909820592747806859) (lf 3309923) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8929043885775664726162) (lf 9298122862643030704144) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449747471) (lf 1130517865746268182) (lf 7449747471) (lf 7449747471)) (node (lf 15906726061) (lf 1044925280483147812) (lf 15906726061) (lf 15906726061))) (node (node (lf 1543675923) (lf 1135014318145765392) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 1144030862041055256) (lf 12953526455) (lf 12953526455)) (node (lf 1761367) (lf 1107994367903711259) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 936849882931986480) (lf 17114783975) (lf 17114783975))) (node (node (lf 14899396750) (lf 1008913530995081268) (lf 14899396750) (lf 14899396750)) (node (lf 96718788228421268288241712) (lf 9298023803242437673012) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 2056395) (lf 8560036922513145774088) (lf 2056395) (lf 2056395)) (node (lf 3162371) (lf 9076861052532334362712) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3260743) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 6420241635954756255760) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668971721) (lf 882780298318929928) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676933) (lf 828740400520232974) (lf 15906676933) (lf 15906676933))) (node (node (lf 13758505101) (lf 3309941) (lf 13758505101) (lf 13758505101)) (node (lf 134702591025301) (lf 810743593928343576) (lf 134702591025301) (lf 134702591025301)) (node (lf 44535388905489) (lf 1130517866820010022) (lf 44535388905489) (lf 44535388905489)) (node (lf 1144045712696983726) (lf 7674737337554715590692) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14295408773) (lf 109964249595928) (lf 14295408773) (lf 14295408773)) (node (lf 2056381) (lf 7822284272944942678060) (lf 2056381) (lf 2056381)) (node (lf 9076798002144061571270) (lf 1108004263508508699) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443449529) (lf 1062958370958917680) (lf 16443449529) (lf 16443449529))) (node (node (lf 1400995) (lf 954870336271843392) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 9298023804341949300790) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353229) (lf 8560117987306438590472) (lf 16980353229) (lf 16980353229)) (lf 3260685))) (node (node (node (lf 4765048839) (lf 3375445) (lf 4765048839) (lf 4765048839)) (node (lf 91276186993368266130636814) (lf 7379508356586416799760) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1679437) (lf 137998104920076) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 7674728321559367811092) (lf 16040927463) (lf 16040927463))) (node (node (lf 783705509597364358) (lf 3506557) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93696104730989123407855654) (lf 1008905279020367896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150867) (lf 8590327835) (lf 14430150867) (lf 14430150867)) (node (lf 16577880243) (lf 8781623046772594769956) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910037) (lf 139651063988248) (lf 1677910037) (lf 1677910037)) (node (lf 12953559213) (lf 7084369475098456277038) (lf 12953559213) (lf 12953559213)) (node (lf 53332287234073) (lf 7305541231908302716936) (lf 53332287234073) (lf 53332287234073)) (node (lf 68727329366077) (lf 882806690624864312) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88859811120685952352403462) (lf 1008916280780783688) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 7896125303430559924288) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1843297) (lf 8560181037701221892104) (lf 1843297) (lf 1843297)) (lf 3277089)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473717) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288637449) (lf 1008923970718318659) (lf 3288637449) (lf 3288637449)) (node (lf 57729259986953) (lf 9298167929425630068808) (lf 57729259986953) (lf 57729259986953)) (node (lf 106994141370981130044981282) (lf 7969633027961332547596) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900799099506311300) (lf 3440987) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416622097) (lf 8265042144118633463824) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912724033677) (lf 1130511268542185492) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 7305658340891777351716) (lf 15906726091) (lf 15906726091))) (node (node (lf 82209907429028706310520840) (lf 864780748316999696) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 35737953558581) (lf 963880277192015896) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704738771141) (lf 1130537660042870852) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298262528114529304756) (lf 828753599491670054) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 221203) (lf 963865983540813870) (lf 221203) (lf 221203)) (node (lf 12819292335) (lf 8265105211006091182126) (lf 12819292335) (lf 12819292335)) (node (lf 679963) (lf 7305649318299359805448) (lf 679963) (lf 679963)) (node (lf 115457101795695841518534718) (lf 972885280242204740) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (node (lf 15772016811) (lf 774698303697911824) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013063) (lf 9371954913417183887446) (lf 119311039013063) (lf 119311039013063)) (node (lf 7852597349) (lf 6125057700878335901710) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217674757) (lf 3228009) (lf 42334217674757) (lf 42334217674757)) (node (lf 64325255864341) (lf 9372080975723843518480) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322848423588385046542) (lf 1130537656955863062) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16980484301) (lf 1107975676205858852) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013723795) (lf 107213926793240) (lf 12013723795) (lf 12013723795)) (node (lf 499739) (lf 1135030259721961496) (lf 499739) (lf 499739)) (node (lf 65426780905495) (lf 972891874627551259) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 1071957873766367280) (lf 16577781943) (lf 16577781943))) (node (node (lf 4362280977) (lf 918834384642531382) (lf 4362280977) (lf 4362280977)) (node (lf 12953567420) (lf 8265060178308352278580) (lf 12953567420) (lf 12953567420)) (node (lf 6510321741) (lf 882780298319101960) (lf 6510321741) (lf 6510321741)) (node (lf 3293443) (lf 1099008060041363564) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3375437) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 7895981161854204739600) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262142083443769540) (lf 1130517864806744072) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 9076861011850404134926) (lf 15369543845) (lf 15369543845))) (node (node (lf 13758734477) (lf 3252619) (lf 13758734477) (lf 13758734477)) (node (lf 9002857885867424759972) (lf 918829986595848216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432137) (lf 1130537658029604902) (lf 14027432137) (lf 14027432137)) (node (lf 15906709713) (lf 8781541981979301953572) (lf 15906709713) (lf 15906709713))) (node (node (lf 47832447000599) (lf 116559171977240) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466539) (lf 9371810775139363586092) (lf 1466539) (lf 1466539)) (node (lf 9076798002144061472918) (lf 1130534363923857512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1108019664322756792) (lf 1044953867785797680) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 99517413499013) (lf 1008911880586788928) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 9298077847537477845046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338135) (lf 828737106817253384) (lf 6510338135) (lf 6510338135)) (lf 3457297))) (node (node (node (lf 13355786375) (lf 3490133) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943849737030778894) (lf 9371756716550672252944) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59928820162629) (lf 1130533258238197772) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577847527) (lf 738672805482364950) (lf 16577847527) (lf 16577847527))) (node (node (lf 1140973577) (lf 3408255) (lf 1140973577) (lf 1140973577)) (node (lf 93696104730988573316399126) (lf 900819985864507416) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8929188018558074372242) (lf 1130517868027969592) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329169461) (lf 9076861023945032040484) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1677910025) (lf 878307491996762156) (lf 1677910025) (lf 1677910025)) (node (lf 1548469) (lf 7379562416274619760686) (lf 1548469) (lf 1548469)) (node (lf 12691792317210438467608) (lf 7969633025762309292040) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 114852675792889672121417788) (lf 8560226100085774745656) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 819750800901554310) (lf 1144024269602144328) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023044231) (lf 7896161332227578953792) (lf 127008023044231) (lf 127008023044231)) (node (lf 8657838169) (lf 9076689871766028861448) (lf 8657838169) (lf 8657838169)) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 1335429) (lf 1335429)) (node (lf 7046733833) (lf 1144031961552699459) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745221) (lf 9298113888429124780108) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876163) (lf 7305649320498383061004) (lf 1876163) (lf 1876163))) (node (node (lf 109960827576452) (lf 3375457) (lf 109960827576452) (lf 109960827576452)) (node (lf 4362477585) (lf 8265060158517142978576) (lf 4362477585) (lf 4362477585)) (node (lf 8117504253868195217548) (lf 1130531059751780372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 8781397866791225835556) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697043081) (lf 900827137522073616) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953558553) (lf 954875276826345496) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510330671253) (lf 138001863671876) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975162423) (lf 8560226090190170095654) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12617678988) (lf 864790088998453300) (lf 12617678988) (lf 12617678988)) (node (lf 17114325167) (lf 7084369478396991160372) (lf 17114325167) (lf 17114325167)) (node (lf 1810643) (lf 9002749773083725561864) (lf 1810643) (lf 1810643)) (node (lf 1148555360443547838) (lf 8560226107782356140102) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416805) (lf 864770297587499024) (lf 59926672416805) (lf 59926672416805)) (node (lf 119310502125705) (lf 1130481580922486792) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852564549) (lf 7305649321597894688782) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887797121270329483268) (lf 3195245) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 93091568025198314593337364) (lf 864785690750451736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 137999715532836) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 7969822192339821985828) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 98966985670680) (lf 46732801155093) (lf 46732801155093)) (node (lf 417835) (lf 8264925065921484406828) (lf 417835) (lf 417835)) (node (lf 103367511432038939215052822) (lf 1130534362313244752) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372058511608756486326) (lf 891820483057057840) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 158333969563664) (lf 1008913531129298998) (lf 158333969563664) (lf 158333969563664)) (node (lf 581699) (lf 9298167918430513791028) (lf 581699) (lf 581699)) (node (lf 8389369933) (lf 1044909887320358920) (lf 8389369933) (lf 8389369933)) (lf 3547567))) (node (node (node (lf 1105927) (lf 3490125) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 6715398548333900709904) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443769480) (lf 1130533257969762312) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274567) (lf 7305649324896429572116) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961448974183116652550) (lf 3449251) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424645268) (lf 1135002771930857496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027432081) (lf 138001997414448) (lf 14027432081) (lf 14027432081)) (node (lf 15973843152) (lf 7969930278730879074340) (lf 15973843152) (lf 15973843152))) (node (node (lf 84023517546404981246148614) (lf 123156241842200) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548349) (lf 8265060173910305767468) (lf 1548349) (lf 1548349)) (node (lf 48934106603593) (lf 1130534364192292972) (lf 48934106603593) (lf 48934106603593)) (node (lf 1040507) (lf 1099005860212703280) (lf 1040507) (lf 1040507))) (node (node (lf 1026919682631049378) (lf 1135012667535679552) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111478853765) (lf 9371954895824997842998) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523604055) (lf 8560172030501967134728) (lf 8523604055) (lf 8523604055)) (lf 3162391))) (node (node (node (lf 11208417415) (lf 3424599) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 8264961079325340647440) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 1130494775464869902) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781927) (lf 747680004737122326) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435957263) (lf 3539327) (lf 5435957263) (lf 5435957263)) (node (lf 135802102669479) (lf 1008906378532012056) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972254741) (lf 1130534360702631992) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549875) (lf 882796790993518630) (lf 16980549875) (lf 16980549875))) (node (node (lf 48932092846103) (lf 963864884029186092) (lf 48932092846103) (lf 48932092846103)) (node (lf 2072765) (lf 8265006131814288850990) (lf 2072765) (lf 2072765)) (node (lf 14564384981) (lf 7305577260705321746440) (lf 14564384981) (lf 14564384981)) (node (lf 1139548161054572732) (lf 9076861034940148318264) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8486322024707295297670) (lf 1008918473160097859) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 8265105220901695832128) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890961617) (lf 8781587002582412951560) (lf 123709890961617) (lf 123709890961617)) (lf 3440941))))) (node (node (node (node (node (lf 90117) (lf 3408175) (lf 90117) (lf 90117)) (node (lf 3825606695) (lf 963886874261880899) (lf 3825606695) (lf 3825606695)) (node (lf 57729259987013) (lf 9372081002112122585152) (lf 57729259987013) (lf 57729259987013)) (node (lf 123709958062288) (lf 9076770936559321677832) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 40133852274697) (lf 3211609) (lf 40133852274697) (lf 40133852274697)) (node (lf 1071961176664227982) (lf 7822284257551779889168) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939109294114897932) (lf 1130517865209397262) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257865) (lf 7674674279463350894614) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288473613) (lf 774708755769425936) (lf 3288473613) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 954868679756480536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 936856480001851419) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549845) (lf 1098969576328527910) (lf 16980549845) (lf 16980549845))) (node (node (lf 48929945329673) (lf 810743594935025710) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228309039) (lf 8265042160611307880494) (lf 4228309039) (lf 4228309039)) (node (lf 14564368585) (lf 7305586267904576503816) (lf 14564368585) (lf 14564368585)) (node (lf 70927023726655) (lf 7969885260326791331908) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1597575) (lf 3391803) (lf 1597575) (lf 1597575)) (node (lf 10920724719606016802824) (lf 1144037461594194016) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 57729796874249) (lf 9371954907919625748556) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 8707691942095406694412) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3514795) (lf 13624254603) (lf 13624254603)) (node (lf 16308936883) (lf 9298113855443775946768) (lf 16308936883) (lf 16308936883)) (node (lf 7449747531) (lf 137998776008726) (lf 7449747531) (lf 7449747531)) (node (lf 13429720636300764741676) (lf 891802890870849572) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114358941237384) (lf 1008885487811190800) (lf 114358941237384) (lf 114358941237384)) (node (lf 4362543129) (lf 963886874261880856) (lf 4362543129) (lf 4362543129)) (node (lf 9002984002601856041108) (lf 1130533262130511942) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783987) (lf 1098969577134391334) (lf 17114783987) (lf 17114783987))) (node (node (lf 12819030159) (lf 963869282075697204) (lf 12819030159) (lf 12819030159)) (node (lf 70922862534705) (lf 7822284277342989189172) (lf 70922862534705) (lf 70922862534705)) (node (lf 2056415) (lf 7231871349203642138632) (lf 2056415) (lf 2056415)) (node (lf 70927023611969) (lf 9076861042636729712710) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 4630814725) (lf 4630814725)) (node (lf 90673421184014633310388236) (lf 1008885487810838544) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128107668906181) (lf 74775045472264) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241477) (lf 9002749776382260445198) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731940485) (lf 3178869) (lf 9731940485) (lf 9731940485)) (node (lf 103916265447589) (lf 1008900880973791256) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436416017) (lf 1130504672680280102) (lf 5436416017) (lf 5436416017)) (node (lf 17114718439) (lf 7674728330355460833316) (lf 17114718439) (lf 17114718439))) (node (node (lf 12147925139) (lf 105557613084696) (lf 12147925139) (lf 12147925139)) (node (lf 1564861) (lf 8264961094718503436332) (lf 1564861) (lf 1564861)) (node (lf 119311441649815) (lf 1062968266563715099) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577667257) (lf 936857579513495600) (lf 16577667257) (lf 16577667257))) (node (node (lf 417827) (lf 918839882200670272) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 7822284278442500816950) (lf 1663171) (lf 1663171)) (node (lf 14832804045) (lf 7305739390291907379208) (lf 14832804045) (lf 14832804045)) (lf 3178765))) (node (node (node (lf 4764852231) (lf 3457359) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060943) (lf 9297942718657935556624) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980235) (lf 1130481581190922252) (lf 13758980235) (lf 13758980235)) (node (lf 7986798663) (lf 81372450783252) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745239183) (lf 3416479) (lf 11745239183) (lf 11745239183)) (node (lf 65424767508503) (lf 918833285130780696) (lf 65424767508503) (lf 65424767508503)) (node (lf 1008921229187940496) (lf 138004682096688) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443662547) (lf 9076734923155465437220) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642887) (lf 138551552344088) (lf 14429642887) (lf 14429642887)) (node (lf 8389107765) (lf 9372080991117006307372) (lf 8389107765) (lf 8389107765)) (node (lf 53332287332425) (lf 138005219115126) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056427) (lf 135248521117744) (lf 2056427) (lf 2056427))) (node (node (lf 3691372583) (lf 918844288233209928) (lf 3691372583) (lf 3691372583)) (node (lf 8412670172895966150788) (lf 9298059838636526469184) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587351) (lf 882780302345797640) (lf 17114587351) (lf 17114587351)) (lf 3424537)))) (node (node (node (node (lf 155655) (lf 3375413) (lf 155655) (lf 155655)) (node (lf 7046897703) (lf 1135023662652096579) (lf 7046897703) (lf 7046897703)) (node (lf 44535120453641) (lf 8265096218100487585864) (lf 44535120453641) (lf 44535120453641)) (node (lf 942183) (lf 1044909888931430408) (lf 942183) (lf 942183))) (node (node (lf 110510650499207) (lf 3342681) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941189365777) (lf 9371810759746200797200) (lf 26941189365777) (lf 26941189365777)) (node (lf 112713566560397) (lf 1130538755930636302) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 9076861016248450646038) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435957257) (lf 810737552788455440) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 1144019866924613656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470319301) (lf 1130531062973005892) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443416757) (lf 7674674288259443916838) (lf 16443416757) (lf 16443416757))) (node (node (lf 5973155865) (lf 900827139535339566) (lf 5973155865) (lf 5973155865)) (node (lf 12953575599) (lf 8265060175009817395246) (lf 12953575599) (lf 12953575599)) (node (lf 761883) (lf 738665108900970504) (lf 761883) (lf 761883)) (node (lf 115457138711704186634747966) (lf 7969930296323065118788) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 1144052854756982908) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125765) (lf 9298167936022699835476) (lf 119310502125765) (lf 119310502125765)) (node (lf 8929278100447367282850) (lf 9076861010750892507148) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 3342691) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 9371909838938003128336) (lf 1482805) (lf 1482805)) (node (lf 7449698375) (lf 1130522263792844822) (lf 7449698375) (lf 7449698375)) (node (lf 16980484325) (lf 1062939679261065252) (lf 16980484325) (lf 16980484325))) (node (node (lf 10134659219) (lf 1143993478645571600) (lf 10134659219) (lf 10134659219)) (node (lf 12953526453) (lf 1008923970718318616) (lf 12953526453) (lf 12953526453)) (node (lf 65426915254343) (lf 1130538759688732742) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783959) (lf 972878680487821360) (lf 17114783959) (lf 17114783959))) (node (node (lf 14899724438) (lf 1135006073083625524) (lf 14899724438) (lf 14899724438)) (node (lf 106115624304824) (lf 9371810779537410097204) (lf 106115624304824) (lf 106115624304824)) (node (lf 1126021967398977738) (lf 9002758780282980319240) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3187075) (lf 9076861061328427384936) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125901) (lf 6641602564839673528336) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311039013001) (lf 1130511267736879112) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676901) (lf 78073915899918) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552868493) (lf 3162487) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915996881045) (lf 819750793317302296) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750395921) (lf 1130531060959739942) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040960233) (lf 7969885242734605287460) (lf 16040960233) (lf 16040960233))) (node (node (lf 14295670933) (lf 112161125400600) (lf 14295670933) (lf 14295670933)) (node (lf 1564851) (lf 7896071249239915102252) (lf 1564851) (lf 1564851)) (node (lf 8191327264458147414166) (lf 118755846455323) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 15638143161) (lf 1098987168514752560) (lf 15638143161) (lf 15638143161))) (node (node (lf 1466531) (lf 963875884313002048) (lf 1466531) (lf 1466531)) (node (lf 97926681115943860034904130) (lf 9371810780636921724982) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1810637) (lf 8707691939896383438856) (lf 1810637) (lf 1810637)) (lf 3162383))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122169894) (lf 7896017190651223769104) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928551710789) (lf 1130512367516958732) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577798375) (lf 7674737328758622568468) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187857) (lf 3539325) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 1135006070465789976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916691) (lf 16845373488) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056519836713138) (lf 972867688056160292) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13745439023113) (lf 783720904101576748) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581245) (lf 7896026214343152943150) (lf 1581245) (lf 1581245)) (node (lf 12691792317210438565960) (lf 7674476113383164837896) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 114852675792889672658419804) (lf 8560181064089500958776) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 100617059360903) (lf 1135017065582231619) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023060679) (lf 8265060184905422045248) (lf 127008023060679) (lf 127008023060679)) (node (lf 8657838175) (lf 8707754990291166740488) (lf 8657838175) (lf 8657838175)) (lf 3211559)))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 1106053) (lf 1106053)) (node (lf 7046832165) (lf 1008923977362178134) (lf 7046832165) (lf 7046832165)) (node (lf 48933703852101) (lf 9371954905720602493000) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892581) (lf 6789077436038792790028) (lf 1892581) (lf 1892581))) (node (node (lf 900799099506311300) (lf 3473755) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362477613) (lf 9298059812248247402512) (lf 4362477613) (lf 4362477613)) (node (lf 130306960629957) (lf 1130512368053829652) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 7674593222366639472676) (lf 15906726059) (lf 15906726059))) (node (node (lf 79724190736521) (lf 864770297789153296) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655861) (lf 1008916274136809496) (lf 3825655861) (lf 3825655861)) (node (lf 119311307415701) (lf 1107993268392067099) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 7305793449980110340134) (lf 2023543) (lf 2023543))) (node (node (lf 221195) (lf 1008901980485607470) (lf 221195) (lf 221195)) (node (lf 1564855) (lf 9371909855430677545006) (lf 1564855) (lf 1564855)) (node (lf 614427) (lf 7674584199774221926408) (lf 614427) (lf 614427)) (node (lf 140204310388959) (lf 1044942874280263748) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 872488965) (lf 3522881) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 783705503086870544) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035271) (lf 9372081014206750490710) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047258181) (lf 738668407435853838) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887652990688889487364) (lf 3260777) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64324987297813) (lf 783720896249823256) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879407054862) (lf 1130538756467507222) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16980484269) (lf 90168543805476) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161207443) (lf 95668450738200) (lf 14161207443) (lf 14161207443)) (node (lf 1007677) (lf 1144037459110920216) (lf 1007677) (lf 1007677)) (node (lf 103367511432038939215151174) (lf 1130522267685158992) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 1098979471933243440) (lf 16577650871) (lf 16577650871))) (node (node (lf 6509764625) (lf 954863182198366262) (lf 6509764625) (lf 6509764625)) (node (lf 12953567416) (lf 9298077846437966217268) (lf 12953567416) (lf 12953567416)) (node (lf 8389402717) (lf 891787497708060680) (lf 8389402717) (lf 8389402717)) (node (lf 3318163) (lf 1108015259296120940) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674276) (lf 8264916043329066860560) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7969930299079227113608) (lf 972852292208517128) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 1071934785230585870) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 3277175) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424759956) (lf 954858784151683096) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 114912724066449) (lf 137999850405926) (lf 114912724066449) (lf 114912724066449)) (node (lf 130857723298000) (lf 9002902910864219226148) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10256632912558071889926) (lf 116553870237720) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 2056371) (lf 7896107278036934131756) (lf 2056371) (lf 2056371)) (node (lf 9076798001593970114710) (lf 1130537662458789992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134155989614776) (lf 1098997064119550000) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 125906229502117) (lf 1008911876090257472) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 8265096208204882935862) (lf 117111747322053) (lf 117111747322053)) (node (lf 794719) (lf 7305793433487435923464) (lf 794719) (lf 794719)) (lf 3522833))) (node (node (node (lf 10134610055) (lf 3539285) (lf 10134610055) (lf 10134610055)) (node (lf 131403384971431) (lf 7084369458605781860368) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388872717) (lf 1130534357749841932) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911047) (lf 7305649325995941199894) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854089) (lf 3441023) (lf 26939175854089) (lf 26939175854089)) (node (lf 101717107957927) (lf 918834384642424856) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 1130522266074546232) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798484) (lf 1098968477622763556) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3825410071) (lf 900827139401121836) (lf 3825410071) (lf 3825410071)) (node (lf 16980091061) (lf 7527136368864564609070) (lf 16980091061) (lf 16980091061)) (node (lf 12691792317210304249880) (lf 5534689829625983565832) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 114852565098911132447113276) (lf 936849886153408568) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1035927981531652258) (lf 954875276826345539) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1035945575462789314) (lf 8265096213702441074752) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8657838161) (lf 891787501600555016) (lf 8657838161) (lf 8657838161)) (lf 3424553)))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 3825606665) (lf 1144031966183538774) (lf 3825606665) (lf 3825606665)) (node (lf 48933166948361) (lf 9371900864724097204300) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876131) (lf 828739301008605196) (lf 1876131) (lf 1876131))) (node (node (lf 1138699) (lf 3408225) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 9298077826646756917264) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 1130534358286712852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 9002758795676143108132) (lf 1941613) (lf 1941613))) (node (node (lf 79724123619464) (lf 918813493921603600) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825655833) (lf 963882476215304216) (lf 3825655833) (lf 3825655833)) (node (lf 134704470204565) (lf 1130517868967493702) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975031351) (lf 8560262118987189125158) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14765162636) (lf 900818886352986164) (lf 14765162636) (lf 14765162636)) (node (lf 2089151) (lf 8264961099116549947444) (lf 2089151) (lf 2089151)) (node (lf 1810635) (lf 9076536749378697986056) (lf 1810635) (lf 1810635)) (node (lf 1148555359906676926) (lf 8560262136579375169606) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416781) (lf 900799095143333904) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147913) (lf 1130484879457419272) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564517) (lf 7674584203072756809742) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731940491) (lf 3244397) (lf 9731940491) (lf 9731940491)) (node (lf 93091568025198314593222676) (lf 900814488306286616) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436448841) (lf 1130512369127571492) (lf 5436448841) (lf 5436448841)) (node (lf 8523735147) (lf 8560118002699601379364) (lf 8523735147) (lf 8523735147))) (node (node (lf 10182981044251920580612) (lf 98960543219736) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 417819) (lf 7527082324569524437036) (lf 417819) (lf 417819)) (node (lf 103367511432038389123694614) (lf 1130537660848177232) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577896681) (lf 972885277557686320) (lf 16577896681) (lf 16577896681))) (node (node (lf 158336117047312) (lf 1135007172595253302) (lf 158336117047312) (lf 158336117047312)) (node (lf 614467) (lf 9371954894725486215220) (lf 614467) (lf 614467)) (node (lf 15101305045) (lf 1062924286098276360) (lf 15101305045) (lf 15101305045)) (lf 3178761))) (node (node (node (lf 1543577607) (lf 3539277) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763625100) (lf 7084333429808762830864) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560262142083443753096) (lf 1130534357481406472) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274535) (lf 7674584206371291693076) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956875) (lf 3187075) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 1144009971319816216) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 138002668585008) (lf 15101206729) (lf 15101206729)) (node (lf 15973810384) (lf 8560226089090658467876) (lf 15973810384) (lf 15973810384))) (node (node (lf 10256777044238889312262) (lf 123151745310744) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4362575925) (lf 8265096202707324796972) (lf 4362575925) (lf 4362575925)) (node (lf 48934106603545) (lf 1130537662727225452) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007723) (lf 127551939608624) (lf 1007723) (lf 1007723))) (node (node (lf 1026915284114751620) (lf 1135014321366990912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172896167502018) (lf 7527172407557188288576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1040479) (lf 8707745983091911983112) (lf 1040479) (lf 1040479)) (lf 3277079))) (node (node (node (lf 13355901063) (lf 3473751) (lf 13355901063) (lf 13355901063)) (node (lf 855780147877691534) (lf 9297978747454954586128) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344237589254090412032012) (lf 137998239137806) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15503777959) (lf 828744798566744086) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398543) (lf 3244417) (lf 44533509398543) (lf 44533509398543)) (node (lf 135802102669463) (lf 1135007169977434136) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327403610133) (lf 1130537659237564472) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662549) (lf 936839987327270950) (lf 16443662549) (lf 16443662549))) (node (node (lf 1677893641) (lf 1008900885470511148) (lf 1677893641) (lf 1677893641)) (node (lf 1564735) (lf 9298023799943902789678) (lf 1564735) (lf 1564735)) (node (lf 123709622509769) (lf 7674512142180183867400) (lf 123709622509769) (lf 123709622509769)) (node (lf 1139548160517701820) (lf 1062950675720011832) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3288653861) (lf 1008918479804039244) (lf 3288653861) (lf 3288653861)) (node (lf 1035945575395639430) (lf 9298122889031309770816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1013431976714764496) (lf 8560262102494514708488) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3457325))))) (node (node (node (node (node (lf 155653) (lf 3440943) (lf 155653) (lf 155653)) (node (lf 3288653833) (lf 963886881576763476) (lf 3288653833) (lf 3288653833)) (node (lf 40136939708425) (lf 9298077857433082495048) (lf 40136939708425) (lf 40136939708425)) (node (lf 123709823844560) (lf 972852294893371400) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 4899086345) (lf 3227993) (lf 4899086345) (lf 4899086345)) (node (lf 8781505959233624260750) (lf 7896071233846752313360) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082885) (lf 1130531059349127182) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257865) (lf 828744803398647830) (lf 15638257865) (lf 15638257865))) (node (node (lf 5435957261) (lf 774698305241579536) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 963875879145439256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726246480931749908) (lf 1130517868833275972) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980549813) (lf 1107976775717486630) (lf 16980549813) (lf 16980549813))) (node (node (lf 48932092846101) (lf 864786796906020910) (lf 48932092846101) (lf 48932092846101)) (node (lf 8523341879) (lf 9298059828740921819182) (lf 8523341879) (lf 8523341879)) (node (lf 15101272265) (lf 7969669054559328321544) (lf 15101272265) (lf 15101272265)) (node (lf 69826975227999) (lf 8560181070686570725444) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1204363) (lf 3440955) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 1144037459110920259) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 9372081008709192351820) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925283) (lf 828739305840508940) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3162467) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 9371900831738748370960) (lf 12282388627) (lf 12282388627)) (node (lf 7449747527) (lf 1130504671606538262) (lf 7449747527) (lf 7449747527)) (node (lf 16980484331) (lf 936838887815643172) (lf 16980484331) (lf 16980484331))) (node (node (lf 114358941221000) (lf 1008913528579162128) (lf 114358941221000) (lf 114358941221000)) (node (lf 106115288719541) (lf 1008922871206674456) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002017000365523092) (lf 1130534361642156102) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880279) (lf 882806686598234160) (lf 16577880279) (lf 16577880279))) (node (node (lf 14966513807) (lf 1008905283517022260) (lf 14966513807) (lf 14966513807)) (node (lf 8657575993) (lf 7896071253637961613364) (lf 8657575993) (lf 8657575993)) (node (lf 1728715) (lf 7305658325498614562824) (lf 1728715) (lf 1728715)) (node (lf 70926889394241) (lf 9076861048134287851600) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 1134986279256260624) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119310502109321) (lf 137997836484616) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241445) (lf 9076536752677232869390) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743109) (lf 3195253) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973625493) (lf 1135001672419213336) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223377) (lf 1130511269750145062) (lf 6510223377) (lf 6510223377)) (node (lf 16040911023) (lf 7969876235535350530084) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408787) (lf 107215269134360) (lf 14295408787) (lf 14295408787)) (node (lf 1548467) (lf 7379562415175108132908) (lf 1548467) (lf 1548467)) (node (lf 135804653068487) (lf 1130533263338471512) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443580633) (lf 972886377069330480) (lf 16443580633) (lf 16443580633))) (node (node (lf 1351843) (lf 918841539252813888) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 7896071254737473241142) (lf 1728707) (lf 1728707)) (node (lf 16980353237) (lf 7674674271766769500168) (lf 16980353237) (lf 16980353237)) (lf 3195149))) (node (node (node (lf 2617434119) (lf 3539279) (lf 2617434119) (lf 2617434119)) (node (lf 25841409253391) (lf 9371729694952907980816) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772246155) (lf 1130484879725854732) (lf 15772246155) (lf 15772246155)) (node (lf 7986798631) (lf 828743703887020052) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222795) (lf 3441021) (lf 11745222795) (lf 11745222795)) (node (lf 65424633159703) (lf 954862082686615576) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728595) (lf 138005084799024) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 936838891037130788) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429905047) (lf 139648916504600) (lf 14429905047) (lf 14429905047)) (node (lf 8389107757) (lf 7084360467899201519662) (lf 8389107757) (lf 8389107757)) (node (lf 53332287332377) (lf 630578717843881992) (lf 53332287332377) (lf 53332287332377)) (node (lf 2072701) (lf 7305793459875714990136) (lf 2072701) (lf 2072701))) (node (node (lf 30239724199943) (lf 963880282359513160) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630279) (lf 9371846814931498893376) (lf 1630279) (lf 1630279)) (node (lf 1827031) (lf 7674737322161552801800) (lf 1827031) (lf 1827031)) (lf 3522841)))) (node (node (node (node (lf 155659) (lf 3391797) (lf 155659) (lf 155659)) (node (lf 7046750217) (lf 1135023667417153620) (lf 7046750217) (lf 7046750217)) (node (lf 57730333745223) (lf 9298113886230101524552) (lf 57730333745223) (lf 57730333745223)) (node (lf 843843) (lf 9003074032256896827400) (lf 843843) (lf 843843))) (node (node (lf 110510650499205) (lf 3359067) (lf 110510650499205) (lf 110510650499205)) (node (lf 4362477615) (lf 7822320286348798918672) (lf 4362477615) (lf 4362477615)) (node (lf 130305886871693) (lf 137998641790996) (lf 130305886871693) (lf 130305886871693)) (node (lf 109412288176133265261412394) (lf 747687701318516772) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 44533509398537) (lf 810727102260609040) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076653868811560468630) (lf 918844280247222296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 117112149942421) (lf 1130533261996294212) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461525) (lf 8560118003799113007142) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 48932092846089) (lf 954858784151855150) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581247) (lf 7896161322331974303790) (lf 1581247) (lf 1581247)) (node (lf 778267) (lf 6789140484234552836104) (lf 778267) (lf 778267)) (node (lf 115457138711704186634616894) (lf 8560226106682844512324) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 15772000427) (lf 1144052852273938499) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 9371954912317672259668) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876069) (lf 6051198666989325418510) (lf 1876069) (lf 1876069))) (node (node (lf 42334217674763) (lf 3178857) (lf 42334217674763) (lf 42334217674763)) (node (lf 64324987412517) (lf 9298167898639304491024) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449665551) (lf 1130531059885998102) (lf 7449665551) (lf 7449665551)) (node (lf 15906676941) (lf 1071946878650023972) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 94568939094040) (lf 12013707411) (lf 12013707411)) (node (lf 105565532897460) (lf 1135024762163740696) (lf 105565532897460) (lf 105565532897460)) (node (lf 48934106488855) (lf 108860241657883) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783927) (lf 1044936275599491120) (lf 17114783927) (lf 17114783927))) (node (node (lf 14899724430) (lf 864791194952532022) (lf 14899724430) (lf 14899724430)) (node (lf 106115624304824) (lf 8265042163909842763828) (lf 106115624304824) (lf 106115624304824)) (node (lf 1810525) (lf 747672313524437000) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 9076870070726705397868) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3424585) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 7084324422609508073488) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035209) (lf 891787497707888648) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547845) (lf 828740405352136718) (lf 16443547845) (lf 16443547845))) (node (node (lf 11610988677) (lf 3211639) (lf 11610988677) (lf 11610988677)) (node (lf 134702322458773) (lf 864786790262095896) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396644407632368042000) (lf 1130533259983028262) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040960209) (lf 8560181053094384680996) (lf 16040960209) (lf 16040960209))) (node (node (lf 954862087049461892) (lf 112155286855704) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564843) (lf 8265006130714777223212) (lf 1564843) (lf 1564843)) (node (lf 9076798002144061571222) (lf 138003205849176) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135256306679992) (lf 108860241657904) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1351717) (lf 963875879145463872) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 8265042165009354391606) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2072797) (lf 8781478916191355863048) (lf 2072797) (lf 2072797)) (lf 3244303))) (node (node (node (lf 10134560903) (lf 3424597) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122169870) (lf 8264952072126085890064) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 42336231399437) (lf 1130517865075179532) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257863) (lf 9003074038853966594068) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 3359103) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104703966975552176150) (lf 1144013269854748696) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16309215443) (lf 1130511270958104632) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 8781695104366632828964) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301653) (lf 864785697394393132) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980123837) (lf 8264961095818015064110) (lf 16980123837) (lf 16980123837)) (node (lf 12691792317210438565912) (lf 7969624018563054534664) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 114852675792889672658419772) (lf 9002902921859335503928) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 127005875364007) (lf 1135017070347386952) (lf 127005875364007) (lf 127005875364007)) (node (lf 118210990497927) (lf 9298077853035035983936) (lf 118210990497927) (lf 118210990497927)) (node (lf 8657838173) (lf 8781541966586139164680) (lf 8657838173) (lf 8657838173)) (lf 3227943)))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 1138821) (lf 1138821)) (node (lf 3825508361) (lf 1135024762163740739) (lf 3825508361) (lf 3825508361)) (node (lf 57729796874309) (lf 9372081006510169096264) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925349) (lf 738667307924226060) (lf 1925349) (lf 1925349))) (node (node (lf 109960357789828) (lf 3490139) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288702993) (lf 9371846788543219826704) (lf 3288702993) (lf 3288702993)) (node (lf 130305886822541) (lf 1130517865612050452) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 7969741127546529169444) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697059469) (lf 878307490117713936) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772813337) (lf 1135017065582231576) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704738771093) (lf 1130538759554515012) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826975260759) (lf 7969876236634862157862) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12684796045) (lf 1008913530592428078) (lf 12684796045) (lf 12684796045)) (node (lf 17114325175) (lf 9298167915131978907694) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825608356753915930) (lf 7969732104954111623176) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1148555360443678942) (lf 9076861041537218084932) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 810727101253746704) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 9372081019704308629600) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852630117) (lf 6789140487533087719438) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887797105876965343236) (lf 3309929) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93089501971846011145191444) (lf 810742494416699416) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920488879407022094) (lf 137998776664086) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 15906480301) (lf 7305739405685070168100) (lf 15906480301) (lf 15906480301))) (node (node (lf 945853788350218387) (lf 95662008287256) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 516147) (lf 1144052852273938456) (lf 516147) (lf 516147)) (node (lf 103366625961301253300994070) (lf 1130531063778312272) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310421687) (lf 1107986671322202160) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 6510092313) (lf 1008906383028650038) (lf 6510092313) (lf 6510092313)) (node (lf 12953551032) (lf 8265096207105371308084) (lf 12953551032) (lf 12953551032)) (node (lf 6241820749) (lf 936823494652854280) (lf 6241820749) (lf 6241820749)) (lf 3449251))) (node (node (node (lf 13221666949) (lf 3440973) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 9297933711458680799248) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560226109437932765320) (lf 1130522262853320712) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 7969669061156398088212) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3309943) (lf 1171471) (lf 1171471)) (node (lf 9002839869819446395028) (lf 963865983540641816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206733) (lf 138001057775664) (lf 15101206733) (lf 15101206733)) (node (lf 15973843176) (lf 9076689887159191650340) (lf 15973843176) (lf 15973843176))) (node (node (lf 10256777027746147745798) (lf 117653516083224) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 2056363) (lf 8265042159511796252716) (lf 2056363) (lf 2056363)) (node (lf 1777753) (lf 1130538761970434152) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 1108004263508508720) (lf 2056315) (lf 2056315))) (node (node (lf 125905692565637) (lf 1008913531800387648) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713432342661) (lf 8265105215404137693238) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523620447) (lf 7674728314962298044424) (lf 8523620447) (lf 8523620447)) (lf 3195157))) (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971407) (lf 7379517363785671557136) (lf 131403384971407) (lf 131403384971407)) (node (lf 59929625468997) (lf 1130485979371716622) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911015) (lf 7674584207470803320854) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 3473791) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015777091735) (lf 954863182198259736) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135158341) (lf 1130531062167699512) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936101522781798452) (lf 1107975676877520932) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5972893719) (lf 954857684640227372) (lf 5972893719) (lf 5972893719)) (node (lf 1548461) (lf 7822284274044454305838) (lf 1548461) (lf 1548461)) (node (lf 123709622509781) (lf 666607514862911496) (lf 123709622509781) (lf 123709622509781)) (node (lf 1139548161054703836) (lf 972878683172438072) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1035923583015338118) (lf 963882476215304259) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 963880284776317062) (lf 9298113881832055013440) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 106390194929471084095537232) (lf 7969930263337716285448) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3375405)))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 1138823) (lf 1138823)) (node (lf 7046897713) (lf 1135030262339436640) (lf 7046897713) (lf 7046897713)) (node (lf 57729259970569) (lf 8265105227498765598796) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 891789696731316236) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3440993) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 9371864802941729341456) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 1130537656821645332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792478797) (lf 747687706687225892) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 936828446616682632) (lf 954852740864573456) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362543157) (lf 1008918473160097816) (lf 4362543157) (lf 4362543157)) (node (lf 9003002018649834406084) (lf 972886377069330459) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13798732086116386390102) (lf 1044926381605847078) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14765490324) (lf 954862087988478004) (lf 14765490324) (lf 14765490324)) (node (lf 1581121) (lf 9371765743541136310324) (lf 1581121) (lf 1581121)) (node (lf 2056413) (lf 738665114269679624) (lf 2056413) (lf 2056413)) (node (lf 9408965512754617893054) (lf 972886379753832518) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 918813493921251344) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013061) (lf 1130485978969063432) (lf 119311039013061) (lf 119311039013061)) (node (lf 6778560549) (lf 7969732108252646506510) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743115) (lf 3309933) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716973740197) (lf 918828887084204056) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223437) (lf 1130531060825522212) (lf 6510223437) (lf 6510223437)) (node (lf 8523735087) (lf 8707691955289546227748) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182981059645284720658) (lf 100066497314840) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1007667) (lf 8264952087519248678956) (lf 1007667) (lf 1007667)) (node (lf 119311441748119) (lf 1130538760359821392) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577896633) (lf 1044942872669356080) (lf 16577896633) (lf 16577896633))) (node (node (lf 303139) (lf 900825489529700416) (lf 303139) (lf 303139)) (node (lf 680003) (lf 9372080995515052818484) (lf 680003) (lf 680003)) (node (lf 15101305037) (lf 1098953083654111240) (lf 15101305037) (lf 15101305037)) (lf 3211529))) (node (node (node (lf 4764803079) (lf 3359055) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 7822203192758487072784) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 1130537656016338952) (lf 1663051) (lf 1663051)) (node (lf 7986864231) (lf 747678905225494548) (lf 7986864231) (lf 7986864231))) (node (node (lf 96216999387275) (lf 3219847) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339772796967) (lf 819754091852234776) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085524113) (lf 138003205521456) (lf 123709085524113) (lf 123709085524113)) (node (lf 15839592656) (lf 8707800041680603316260) (lf 15839592656) (lf 15839592656))) (node (node (lf 12282159251) (lf 123158389325848) (lf 12282159251) (lf 12282159251)) (node (lf 4362575917) (lf 8265105209906579554348) (lf 4362575917) (lf 4362575917)) (node (lf 53332287348809) (lf 1130538762238869612) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072827) (lf 1108015258624950320) (lf 2072827) (lf 2072827))) (node (node (lf 1026919682161262724) (lf 1144019869408149568) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7822338331541218279556) (lf 7822320312737077985344) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101321431) (lf 8781532959386884407304) (lf 15101321431) (lf 15101321431)) (lf 3326231))) (node (node (node (lf 13356032135) (lf 3490135) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260774) (lf 9371765723749927010320) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827885064449117683724) (lf 1130504671069667342) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908841) (lf 972859988790083606) (lf 1908841) (lf 1908841))) (node (node (lf 1140957193) (lf 89619861536784) (lf 1140957193) (lf 1140957193)) (node (lf 100617327796375) (lf 1144014369366392856) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 138001058365496) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662517) (lf 972868784883105830) (lf 16443662517) (lf 16443662517))) (node (node (lf 3825410069) (lf 1008900880973979692) (lf 3825410069) (lf 3825410069)) (node (lf 4362592311) (lf 9371810776238875213870) (lf 4362592311) (lf 4362592311)) (node (lf 15101272279) (lf 7969660047360073564168) (lf 15101272279) (lf 15101272279)) (node (lf 9335178535360133824700) (lf 1071957874974769208) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3825524773) (lf 1135019264605519939) (lf 3825524773) (lf 3825524773)) (node (lf 1646665) (lf 9371909865326282195008) (lf 1646665) (lf 1646665)) (node (lf 1013431976714764496) (lf 8707836055084459556872) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3506477))))) (node (node (node (node (node (lf 286725) (lf 3457327) (lf 286725) (lf 286725)) (node (lf 7046832167) (lf 1008922871206674499) (lf 7046832167) (lf 7046832167)) (node (lf 48933703852103) (lf 9371864833728054919240) (lf 48933703852103) (lf 48933703852103)) (node (lf 942181) (lf 9003056017858387312648) (lf 942181) (lf 942181))) (node (node (lf 4899151881) (lf 3277145) (lf 4899151881) (lf 4899151881)) (node (lf 3288719405) (lf 8265006115321614434320) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082829) (lf 1130533258372415502) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908965) (lf 7305793441184017317910) (lf 1908965) (lf 1908965))) (node (node (lf 44533509398541) (lf 783715955024183312) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076653869361651925142) (lf 1008911876090232856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400518164) (lf 972885277557686299) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443547861) (lf 91268055433254) (lf 16443547861) (lf 16443547861))) (node (node (lf 3825410057) (lf 864786790463569966) (lf 3825410057) (lf 3825410057)) (node (lf 8523341871) (lf 7822338317239982850094) (lf 8523341871) (lf 8523341871)) (node (lf 1008925627905638600) (lf 9076473698983914684424) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 69826975227967) (lf 9076689904751377694788) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1335435) (lf 3473723) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 1144037463741677664) (lf 3154485291) (lf 3154485291)) (node (lf 99135164195684672269221896) (lf 9298122900026426048596) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990851) (lf 7969876222341210996748) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3195235) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 8265105194513416765456) (lf 16308953267) (lf 16308953267)) (node (lf 5436399631) (lf 1130511268676403222) (lf 5436399631) (lf 5436399631)) (node (lf 15906726093) (lf 972867685371478052) (lf 15906726093) (lf 15906726093))) (node (node (lf 1204243) (lf 1134986279256612880) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 1135023662652096536) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834291348) (lf 1130537660177088582) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880247) (lf 891813885987192880) (lf 16577880247) (lf 16577880247))) (node (node (lf 12751913102) (lf 1008905279020490804) (lf 12751913102) (lf 12751913102)) (node (lf 8657575985) (lf 8265006135112823734324) (lf 8657575985) (lf 8657575985)) (node (lf 2056403) (lf 7969741112153366380552) (lf 2056403) (lf 2056403)) (node (lf 1729453183866765376) (lf 1044953869396541528) (lf 1729453183866765376) (lf 1729453183866765376)))) (node (node (node (lf 10000343173) (lf 3227975) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307602444) (lf 1143993478645219344) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128106595131529) (lf 1130504670667014152) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443613413) (lf 747675612059320334) (lf 16443613413) (lf 16443613413))) (node (node (lf 11611021453) (lf 3277173) (lf 11611021453) (lf 11611021453)) (node (lf 134702591025317) (lf 1144008871808172056) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395977) (lf 1130512369261789222) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718383) (lf 8560172045895129923620) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147925125) (lf 109955995164696) (lf 12147925125) (lf 12147925125)) (node (lf 1548459) (lf 7527136367765052981292) (lf 1548459) (lf 1548459)) (node (lf 135804116066455) (lf 1130537661385048152) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443580601) (lf 1044943972181000240) (lf 16443580601) (lf 16443580601))) (node (node (lf 1368227) (lf 954868679756505152) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 8265006136212335362102) (lf 1613893) (lf 1613893)) (node (lf 1810645) (lf 7969822176946659196936) (lf 1810645) (lf 1810645)) (lf 3244301))) (node (node (node (lf 4764917767) (lf 3244369) (lf 4764917767) (lf 4764917767)) (node (lf 61026049777679) (lf 7084360451406527102992) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 1130494775330652172) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 6912794663) (lf 7305793440084505690132) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222791) (lf 3473789) (lf 11745222791) (lf 11745222791)) (node (lf 93694038668630720082395158) (lf 963869282075574296) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839167571) (lf 138005219033136) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 8560262117887677497380) (lf 16577880275) (lf 16577880275))) (node (node (lf 963870385950048390) (lf 139646432993304) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559221) (lf 8264952088618760306734) (lf 12953559221) (lf 12953559221)) (node (lf 48933972287513) (lf 6789032397843495747592) (lf 48933972287513) (lf 48933972287513)) (node (lf 70926889558125) (lf 8560172056890246201400) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 56628540203047) (lf 1008916274136809539) (lf 56628540203047) (lf 56628540203047)) (node (lf 5839069255) (lf 7822338327135587500096) (lf 5839069255) (lf 5839069255)) (node (lf 2089183) (lf 7969885227341442498568) (lf 2089183) (lf 2089183)) (lf 3178785)))) (node (node (node (node (lf 548875) (lf 3424565) (lf 548875) (lf 548875)) (node (lf 3825606693) (lf 1144030862041055299) (lf 3825606693) (lf 3825606693)) (node (lf 48933166964745) (lf 8265105225299742343240) (lf 48933166964745) (lf 48933166964745)) (node (lf 942187) (lf 9076861008551869251592) (lf 942187) (lf 942187))) (node (node (lf 79174032212100) (lf 3391835) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719377) (lf 7896107262643771342864) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323589) (lf 1130504671472320532) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 6789149506826970382372) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436219409) (lf 819734301515366416) (lf 5436219409) (lf 5436219409)) (node (lf 1515577) (lf 954873077803057176) (lf 1515577) (lf 1515577)) (node (lf 121510599237781) (lf 1130534361507938372) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664461493) (lf 9002839861568947552294) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 84628054252196339615170568) (lf 954870335063883822) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 17114341567) (lf 8265096203806836424750) (lf 17114341567) (lf 17114341567)) (node (lf 680011) (lf 7231862342004387381256) (lf 680011) (lf 680011)) (node (lf 115457138711704186097745982) (lf 8560262135479863541828) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 1144052856904466556) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 9298167937122211463254) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315726437) (lf 6051207674188580175886) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217707533) (lf 3211625) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864357) (lf 9371954874934276915216) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920488879407054918) (lf 1130534358420930582) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 15906676909) (lf 1098968476816900132) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 94562496643096) (lf 14161191059) (lf 14161191059)) (node (lf 499755) (lf 1144031961552699416) (lf 499755) (lf 499755)) (node (lf 65426915254295) (lf 138001997889606) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577781975) (lf 1062950674377408560) (lf 16577781975) (lf 16577781975))) (node (node (lf 122058542596238) (lf 864791188510081078) (lf 122058542596238) (lf 122058542596238)) (node (lf 106115624304824) (lf 9371846808334429126708) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510321749) (lf 828737101985349640) (lf 6510321749) (lf 6510321749)) (node (lf 3285391) (lf 9076897092324469669996) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 7379472327789397770256) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 1130512367248523272) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547813) (lf 8707754993589701623822) (lf 16443547813) (lf 16443547813))) (node (node (lf 13758472325) (lf 3228023) (lf 13758472325) (lf 13758472325)) (node (lf 6936804533563976614036) (lf 900815587817930776) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 1130534359494672422) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040927441) (lf 8707755005684329529380) (lf 16040927441) (lf 16040927441))) (node (node (lf 1237015) (lf 112163272884248) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 9298023798844391161900) (lf 2056383) (lf 2056383)) (node (lf 9076770979996205891734) (lf 1130533264412213352) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135256306548920) (lf 1044949469739221040) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 3557138469) (lf 963877535526600768) (lf 3557138469) (lf 3557138469)) (node (lf 97926681079912863791333380) (lf 8265060179407863906358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 9002839845076273135624) (lf 1826911) (lf 1826911)) (lf 3375377))) (node (node (node (lf 11208302727) (lf 3473749) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943850287122137102) (lf 9297969740255699828752) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551710733) (lf 1130531059214909452) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257831) (lf 9076861015148939018260) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854093) (lf 3383707) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407757334) (lf 864791188308672536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134419) (lf 1130512370469748792) (lf 14430134419) (lf 14430134419)) (node (lf 68727329415253) (lf 1044925282094219300) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 48929945346069) (lf 864785690951942188) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058221) (lf 9371765740242601426990) (lf 12685058221) (lf 12685058221)) (node (lf 12691760790363645214744) (lf 6789041405042750504968) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 114852675792889672658288700) (lf 891813889879621688) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 127005338427527) (lf 1144024264971190339) (lf 127005338427527) (lf 127005338427527)) (node (lf 127007083520135) (lf 9371864829330008408128) (lf 127007083520135) (lf 127007083520135)) (node (lf 6510288977) (lf 9002902895471056437256) (lf 6510288977) (lf 6510288977)) (lf 3260711)))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (node (lf 7046897701) (lf 1135024766928781398) (lf 7046897701) (lf 7046897701)) (node (lf 44535120437257) (lf 7896161338824648720460) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990885) (lf 6789140486433576091660) (lf 1990885) (lf 1990885))) (node (node (lf 109960827576454) (lf 3318163) (lf 109960827576454) (lf 109960827576454)) (node (lf 35737416605713) (lf 7896125277042280857616) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898132676) (lf 1130522263658627092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 8560036937906308562980) (lf 16040943787) (lf 16040943787))) (node (node (lf 114908697059465) (lf 900809545336029200) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362543159) (lf 1144024264971190296) (lf 4362543159) (lf 4362543159)) (node (lf 134705007206597) (lf 107760730013723) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975260727) (lf 7969885243834116915238) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14832607373) (lf 864790095440904244) (lf 14832607373) (lf 14832607373)) (node (lf 1564847) (lf 9371954891426951331886) (lf 1564847) (lf 1564847)) (node (lf 1827037) (lf 8560027915313891016712) (lf 1827037) (lf 1827037)) (node (lf 1148555360443678910) (lf 7969930297422576746566) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 819734300642705424) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906183) (lf 138002668584987) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693637) (lf 7231862345302922264590) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017446539126980612) (lf 3391851) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93091568025198314593337380) (lf 819749693805658136) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920488879004368910) (lf 1130494776941264932) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 9298226494919463764140) (lf 7674674287159932289060) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220629) (lf 107214061027352) (lf 1220629) (lf 1220629)) (node (lf 516123) (lf 7084333445201925619756) (lf 516123) (lf 516123)) (node (lf 103367511432038939215151126) (lf 1130533262801600592) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310323383) (lf 101163660148784) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6510092305) (lf 1008906378532118582) (lf 6510092305) (lf 6510092305)) (node (lf 565315) (lf 8265105214304626065460) (lf 565315) (lf 565315)) (node (lf 8389369941) (lf 972852292208689160) (lf 8389369941) (lf 8389369941)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 3457357) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674252) (lf 6641611572038928285712) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8560262138234951729288) (lf 1130531058946473992) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986815079) (lf 738671705970737172) (lf 7986815079) (lf 7986815079))) (node (node (lf 3154255887) (lf 3342711) (lf 3154255887) (lf 3154255887)) (node (lf 9002857884217955877012) (lf 1008901980485435416) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556881) (lf 138001863180336) (lf 123709085556881) (lf 123709085556881)) (node (lf 130857723298000) (lf 891802894763343908) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10256777044238889312274) (lf 117660831105048) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1126004373065187498) (lf 9298059827641410191404) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 53332287348821) (lf 138004279591016) (lf 53332287348821) (lf 53332287348821)) (node (lf 1024123) (lf 118755846455344) (lf 1024123) (lf 1024123))) (node (node (lf 810742502000967812) (lf 1135012670153392192) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377215173) (lf 9298167919530025418806) (lf 125908377215173) (lf 125908377215173)) (node (lf 778327) (lf 7969876220142187741192) (lf 778327) (lf 778327)) (lf 3277077))) (node (node (node (lf 13355835527) (lf 3408215) (lf 13355835527) (lf 13355835527)) (node (lf 131404458746023) (lf 7896026197850478526480) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 1130493675953225742) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781959) (lf 7969732112650693017622) (lf 16577781959) (lf 16577781959))) (node (node (lf 3288473615) (lf 3506559) (lf 3288473615) (lf 3288473615)) (node (lf 101717107859607) (lf 963870381587218456) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327403610181) (lf 1130533261190987832) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724904574675183108148) (lf 828753594659766310) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 48929945346057) (lf 963864889196724268) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980091053) (lf 7896071250339426730030) (lf 16980091053) (lf 16980091053)) (node (lf 119311441764553) (lf 7231790284410349322248) (lf 119311441764553) (lf 119311441764553)) (node (lf 1139548161054703804) (lf 1044936277210497080) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1035927981061849222) (lf 1008918477656555596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035937878814244998) (lf 9371900858127027437632) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123710025179345) (lf 8560226073697495678984) (lf 123710025179345) (lf 123710025179345)) (lf 3391789)))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 1204359) (lf 1204359)) (node (lf 7046832137) (lf 1135030259721961539) (lf 7046832137) (lf 7046832137)) (node (lf 57730333810761) (lf 9298122895628379537484) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892547) (lf 936825693676109836) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 3473761) (lf 9597722763) (lf 9597722763)) (node (lf 12282405043) (lf 7896161305839299887120) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 137998642446356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 828752495148138532) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 936828446616682632) (lf 954842291477438480) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737953542169) (lf 1135019264605519896) (lf 35737953542169) (lf 35737953542169)) (node (lf 8117540287063797563540) (lf 1130522267014070342) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13798732086116386390070) (lf 9076861025044543668262) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 14765490316) (lf 954862082686738484) (lf 14765490316) (lf 14765490316)) (node (lf 8657575999) (lf 7379562419573154644020) (lf 8657575999) (lf 8657575999)) (node (lf 1827027) (lf 747672308155727880) (lf 1827027) (lf 1827027)) (node (lf 70927023841377) (lf 9003056051943247773766) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 2483200005) (lf 2483200005)) (node (lf 90671650296583557193433100) (lf 954842291477086224) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035269) (lf 1130494775062216712) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709733) (lf 8560027918612425900046) (lf 15906709733) (lf 15906709733))) (node (node (lf 11610988683) (lf 3285391) (lf 11610988683) (lf 11610988683)) (node (lf 99517816152213) (lf 954857684640038936) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448785) (lf 137999716188196) (lf 5436448785) (lf 5436448785)) (node (lf 17114718443) (lf 828752499980042276) (lf 17114718443) (lf 17114718443))) (node (node (lf 83418980840614172431630340) (lf 100060054863896) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 352283) (lf 9297969755648862617644) (lf 352283) (lf 352283)) (node (lf 122610110881943) (lf 138002668978256) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577798361) (lf 1071964470836232240) (lf 16577798361) (lf 16577798361))) (node (node (lf 319523) (lf 900825483422752832) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 7379562420672666271798) (lf 1614019) (lf 1614019)) (node (lf 16980386013) (lf 74775381016584) (lf 16980386013) (lf 16980386013)) (lf 3260681))) (node (node (node (lf 1543626759) (lf 3408207) (lf 1543626759) (lf 1543626759)) (node (lf 26941189316623) (lf 7895990169053459496976) (lf 26941189316623) (lf 26941189316623)) (node (lf 630859) (lf 1130538755527983112) (lf 630859) (lf 630859)) (node (lf 7449927751) (lf 828743699055116308) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731956871) (lf 3375485) (lf 9731956871) (lf 9731956871)) (node (lf 31339772698647) (lf 864790088797028376) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027399313) (lf 138004279394352) (lf 14027399313) (lf 14027399313)) (node (lf 7986913395) (lf 8781587017975575740452) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429642899) (lf 138549404860440) (lf 14429642899) (lf 14429642899)) (node (lf 8389140541) (lf 9298167914032467279916) (lf 8389140541) (lf 8389140541)) (node (lf 53332287348761) (lf 138004548026476) (lf 53332287348761) (lf 53332287348761)) (node (lf 2089211) (lf 130850474541104) (lf 2089211) (lf 2089211))) (node (node (lf 8412526040113556504708) (lf 1144019866924638272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 7896107289032050409536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114603743) (lf 9002893888271801679880) (lf 17114603743) (lf 17114603743)) (lf 3375385))) (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (node (lf 1071952929991475342) (lf 7379562399781945344016) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114947084) (lf 1130511268139532302) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621353597059760200) (lf 1107967979624464406) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 26939175837705) (lf 79169333690384) (lf 26939175837705) (lf 26939175837705)) (node (lf 135801968418967) (lf 900825483422728216) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726248130400632900) (lf 891820483057057819) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664576213) (lf 1044926379994775590) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5972893717) (lf 1008913530458210348) (lf 5972893717) (lf 5972893717)) (node (lf 4362592303) (lf 7527172397661583638574) (lf 4362592303) (lf 4362592303)) (node (lf 14564384969) (lf 675614714117668872) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 1098979472739041336) (lf 2089087) (lf 2089087))) (node (node (lf 2617548809) (lf 1135019269370642508) (lf 2617548809) (lf 2617548809)) (node (lf 44535120453701) (lf 9298167925027583557696) (lf 44535120453701) (lf 44535120453701)) (node (lf 123709958095064) (lf 8781623031379431981064) (lf 123709958095064) (lf 123709958095064)) (lf 3522861))))))
set_option maxRecDepth 524288 in
private def p30136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25402391010e8a3b6487f90b0a203396c75b8ee105aa0ac457050ff8e66153a87ec17f1db143ee0ba8ed88f9b1f34423415580c60ee429683e902aa211c00687cd91a21f3406c50f9877e0f8287bc5c7033543d62d285a10a9143ce1b58198a1d3010427c812907a2056441b87d991b61f62832d0e920c943ae1df805121d5438e42590e30e414356289851521aa3b0a878c83909f223744418572a1df1a2c3514fb98d163ee2876c12902b1429e33683c1086e429a875c49507bd43a60848ea4a1cf062486dc5f10ae1435631c8ee08e471c8c31550cf80ba4312832cedb21ce436c75b90651d26081475250658e8e3b843a58ed91dc6071c33781f720820b6c73a90d51d920f04867817700b6419286ac1770cc64352873c74121b9439641688d6914f23744538610a1c7225c46a50e1838e07da3d9c7b3107d437e46d88caa0cb00dc82e90650111437675b90db84363a9286ac05d077214b41f488431092236c45f87bb0fb6435286cc8c50de9435e050802ea1ab02240028158a1a70be40fb50d1876e00dc1e850c7877e431a118c23106ad433e761842d07ed41968328838a19b00dc82e50cb895a38ea863c055218d43263379040a18f110c1f050c58772198c29583e8a1870e6c860c5e7035542fe7fd8844a17b42bc85dc84b0a7f42ec33f453d8a7e14f42d550bb912e22d285cd059115941761db863909ee0f422a8c3c1085e41722a7c54f0b3e154285bc07d203142d627c83d0a1671934288905e9f8f0efc7e3415587720fa40aa90a5109142c62968b10a15f198c29883e8a15b01b404a430b8cee01c41fc430986120d2c18550ab80be0552854c8d10f99429e2a183f887e70f041f950a5917e1f6a16cc07707ed0b5616c834505a9428e2dd85dd0bf93fe603e8ff8a143184438e88a711ba233284fc6570c621b7c33f88ad11b6232c38f509d838a013c0eb509b86420c4c18e8aeea133136c2c28602a12f00940608fcca12b239c3fdc8c10ff51ffe41a87fea127089c13641df8ca2077a848c50d0b55423e1a1908d8bc206b20fcc393072e07e2845c3910605422642988e310bd3f1613687591f89421e095814ca10b027c074507d813e034a099c1330b5518160a2907c84b303a4115809f04b1180e30285970c0520ae47c8341106a20aa841c2eb210323cc40dc8d9103541fe1df864d07c6171c28d819ca0fb171c0ce507b908a41e646e88c4a0ef0724115802ea0eb0e2c1d55073804218aa838c3b900d20fa2463c8bf118d41be14f8356a0db071c33a862aa0d7048404b50698cea01bc0fa5067812a025c0358120a0cb23743de506389fe4186472886d91b221b282fc3bf088a417602583e08dcf18ac3b086e70b55416e1bf83a88edb0d7c3b6476b8b661daa1e7c3b7079d416646d88428edb1d5c3b6505780da024270fc0fd0216042470f476b8eae1daa371c7610dc541561db8633082a0f3a371c6e30b55414e22f85b108f541462f3839b0f35413e2e183d309311c3634484d10db91bfe1c7875f0e461e622c4c70d0dfe18aa241c3650d3e1dc223ec47d0b12120a3bdc75d0b8a1c0c3be46e18ebe0e3c3cd45c98b921dea1dac75d0ef21dec37086470c550ece0e280490c9e0b1c0ee4099876a0d0c1d940978132004c04b504d80da025a825c05507b9412634a8466a08f028c24380d287f701ec1fd504591da22623f1c8d90fc50fee1e085470cee0fea821c64307b541060e382f703ed145e1ca87968a17142c28b85aaa07f19bc0fb503d854e0d5a81dc70b0ea140e61e084330cda0fe281bc29f060940d602a814c8f5f1ebc443856ea06704ac0b3479d8ebe1e721fac3c107e92056216902a8003002c00088148fab23743ea47b38f662322818c65100ae0f7a817c897107d205609f88150add0fd62a1843107e940b6219902b8cda4082814c4f9161d409e0968356a04b22fc443502387820fd2810c3c107ed407e339867b04f940661e090189f871ae414048639f86218a80ec85d11bd406e3af81f90cea19e43ce50198cf60fda80bc67903ed40560e381f8899f133c2fe50138b823ed2808c4630151403e0a48145005d40361148280a017170c28f500987820fea803c3c10cf60fea802c1c70cf607e2801c69b0481400627485249fff20ec3e3c8d10f8d3fae1b683b090bb23bc42e47d7917e1f5a45dc8d1117520567f587d48f731ee440a48fb91a223ea7fec75d0ef53fee46e88389ff319ec0fb487591de21d23dbc7b710c51fde47187f69fef238444d487d9fea14ea43cc8a310f91ed63da88789feb21f4451881c9fe7172c7f8c36b033d3fbe2b78fed90723fae46e88829f6f172c7db4fb98c223ee441b4fe98b9a3fa23cbc75f0f2d3fa61bc819e9fcf203c46c88e49fcb23b446f4fe381ca04ac073802e9fc3033c0cf4fdf8392072c1ab4fdd8452095a7e4c37d1f913f6e7e783a89fb3039c0d64133826606aa406c8e310193f5e1e183c50b553f5627385369fa70a7c7e8c22906de0d5a7e7c8e110613f360cf819b06e205327e5c26d06720baa7e4c29d05d53f1e32683e0914b23e41d488338f7220ca404c7b910111eae3d588a50c213f167df878e9f87230447a4fc184da3efe47a88079182201a400c8ef10013ef6095802e9f7713a429048e191c62382476c8ef11d93ee646d88a49f6f03447dac375033d) (ReplayFast.packedGroup 6 0x438c771806f038e03c4764865907720fa485785291cea0bdc0fb81f10cea432c76f511b918a05f475b4ee187ee03c431886331dc242cc76150e380de3b6a3f8c82d0fe1231689583f71d2601bc0788ec9118a3b642068659222a3b6c771852b218a212c44b88b511aa19fc1fb806f1db63b8c303872105b6448a86cc1c705ee04ac81981f1005e179406d8edd872e06b2462d11f1d920fdc46283fd01e2100c76183bf0a26412c82f861b0c92438c73a8edd21663b84316865922423a4c88d8eb70e863b9477187670a620b9436f91270e42049c466903511ba0aac86c511b81e223141fe91212235438e023806d21c60242890c3f721ff011c88c50e3825600bc06485cb08c6127285ec1f705e60d5a462c3f7008e231474990ff1d6e438c73a806d025642b42bf858320660c9c0a648c58c5a0fdc0788659077201bc88a8edb22423b8c85e8e748c5b0fdc078862d0c66231288fd11f225b3a4c895cea52253081c07851278dbe14c4872c2e521c9438e078865907721d0c3a48ee31dc21b7c29890e3215d20fe0258445215914fe29f883ea24b059c01280e8a23f445472d80f11d9219641fb806f1db63b8c88f8ed9081a14ac862884b1092225c45f88b511aa1f6c89182db05ee0f8473a512387ee01bc76d8ee3038e03c40fb86751dbe3b9438ec7810cfe181c38e511f87ee01bc76480f1223e44161fe84032209447e88a8ec907ee01bc76d8ee301e219641dc91211cea447c857512187ee01bc0e380f10cb20ee417b81f103ee19d476f90cb0a520fa488fc84b112e22d43a48ee1223b18c433f50cb87ee059c00b808f01c6432a872c1590e4243943ee511b84163a4a88cc06f0129445e0479017802a03a2180c1c70602405a88aceb701e2444e10e8ea483f3071c0fc81a6a223071c17c867903e5425e2e590969db7071c76d486b91c621aa85ac3b70c6642d26c9c3b91b25424603e90068a33146484843d1876e0f421fbc3f71d4944360e3910c9b2714b41f443f787ee364a887c1c705f23fe2886c2f71ff1442e05185aaa1a701dc8044edb8cf2434a3f7c2db03ed0fde10f80f181e23a921f0c12902de0562078c7ef1db60f8433683c101e20ff410283f71b2544263f88611105a22aa853c07b214d142628485aa8a8f0f0403d854707f11fbe76d83e10cda0f0407883fd0fde3a4a86ec66d11870f041fbc07107ed1fbe03e83f687c33b6c76488c300b20f846c9806d00de01ac73a8e931c7606fc33390dd1d6e1d2c3a087471db23b8c770852d05ca1b7c39088d3117e1fbc0f4825f1d49437646183e11b2601bc87f8e9287c3230c00980231d9203c41fe8edb081e101476c8ec30e961cfc3a2864310720f8475b8ee31dc2396c16a857903020ac41048ae71d2614c403c8e749173237445c48c39d9203c41fe8edb11861d2c76c840f080244146c948c39d92230c0788ed908023b0c1fe840f21ce364a461ceb71d9243746c98ea51db6080c749866f1db61cfc77187451dc21b7c07883fd038e07dc88182db1cb60ac446188cb220b3b0c873c04b0129232e31c84fd0ded230e76d87451dc203c439f8ee30dbe198c46188db11960f9c39047cb91b61f2a863c23b0c6e11dc87748398c8620e2421c00d02a520e628990c6904323bc410834081e33b6c41c805901e201f403d80711d2639d46c988430e961d043a38ed91dc63b840bb82e50cca14bc36f872111ae20b43ee815a908701c403e8e931b26082475b40f19072016476d8ec901e2210c036806f1cea3a4c333874b0e821d1c76c8ee31dc214b486286df21c70b94871415582ea055286dc38f076143560c68ace827f04a40b784f9008204fa462d0d520be3b0a421cedb107203c47648d930e961d0476c8ee51dc6433c295884311b62204873418d872e069a078cec90772016475b80f100da01bc73a8e9305be199c4628ed902f20632462ce931d6e39d416f844f0e7e23120c6c52d07d2212445f87db02b503c675b8d9322163adc6c98ec92212016403c80751cea38ec078818ca15720b43ee418d9d923b642968d93031a3b9486d8005215617c43ee91050ae1436e296818d01121f04416888b21b5442675b910900f2442e1048e92a2133adc1dc80591cea1cfc3a28ee31dc2198c29882e3215e1b7c8715101871a069a832c3b7220120e68328d931db620e4858c3c10cda10ec1fb503f838e3fe2462c30902e62bc241cd0651b263b6c76490b10e961d043a38ed91dca3b8c77086630a561b7c81f8e7521923a4c03490c5108a212c42188dd112e236c41c88c511aa220438e9109012a111c761863909ee1bcc3cf856aa21300c4025905d1d8540fe33183b900ce42bc425889711aa1c8416d82e51d26071c81f50b18d1242c2293c047011d148e29185990a4d440627c80410ade220c44488dd112e20e446a83d10c0e1c82858cec921623adc8858ed9221a3a4c04a80471cb60614880873b22123b8a886ced91d92071c33781f7012a0c0402580471dc63b0c72d852b09f206145878b1109d2147c2cb8548a2170ee439f87451dc63b8436f80950062012c0238ec31cb618e415884fd07a21ecc37b510980d214ac862884311b62204883d0db1dc942c634490b0a20b20b444550b19cea3adc858816d1cb6440e0238094a16342c47498eb721ff080c75250b19cea3b240e3866f03ee)) (q (ReplayFast.packedGroup 6 0x19fa825d0f11069401633990089fb311147604eed87363ae62f381ac9d3312a480486731d31390e25490090ce63bb2460ceb911812c4601e8fd89183230482590051dca390c71c8e2f21d2432c85a8b10a19714c43a08e44a16b05d43a58e3c9c87390c835c4a700c5410e31c83d09c87412c46090051dca3a4473990491c8605d43a58ecaa00b42d47188e3f040e38ca7fcc67f1c8a22b482c88a89fc31d0c7584e43a1aa069c0f1839315e12366753852f1d61230646c88c100c63f843a588d900c623048258e2f1fc23b9482188391c5a42cc7218e391c6a0b540b682b107ce2b9a7f0d0051ff23b1e03890e691b3236475cc06f012a011483548d9a16a23043a588d89cef012c32183de91b3413486548c180c6230446c8fe11c7a3b942038e3891832304025911891b33ae4031904b209a236473b84a700c63b2c82881750e82180c7638b2a9d73018c8268eb8a1d338d471982031c6143660d38393072e07c2867c36b0339432e03184a72091432642490250ae142d68268063094e40c2857c2a10269428e0378092a0d31d1c29048ef91de3aec74782071d3d41562e5819a9d8f14b42978ed491b7219c41d48c191b601c44608ec71d8a105477350538bc206a2828c5ef1d953b4625484a71da13f1e28d8fc6a09b01c48114ee580e2230275cceb91dca412275cceb5080e3ae273bce77080e39ca825c097215a011409050499d223ad41018ea2a08738e41ff8e369f933f2475a50319d9a3a441038ea29d8f107c2098ec6a03719cc1fc50059c7e102471c4ff99c7e105471b4fe19c7a107c71f4fd988e641527e9ce33043a38fa7e4cea3043a3b32772c4071d4e080c74a4ee3817600ba76cc12b02ce3b261c9908c9ceb17040cd4e41894e129472048d991b23b2c2048ee691df238c75482031d2d238e105821d1d19237633a81f491b7236c76583ff1d89236e20984071d8100463eb801091b3107c2038ecc91a719ec1fc48d181f2043c71948c18cda0fe245fc16f21d122de03c8e749157071c80d40f1877e03c2454c3b9215d120e3ab8482914712f482948a18b963f823b9c7570ee50f2e1db83ca879b0edc1e6489786223f220f4c1bf03d10fa61dc83e8912b0e5c7ec478b8eb21e2a3c8c7590f211e363ac878c8f131d643c4476f8eae1dba3b8c7570ee11e3e3ac878e906b1064772481f906a207a3f2c8350fc91f4e41a87d2904f228c41348719146228242cc8a310e120b645188588f8320b43e047b1912e1ec2444c8971111212e44b884a90af230442b484f9182213a3e8c8c10fa1213646c884c901f236440747f391b21fca346c8e30d19209647188248f5b238c3d6485391c6214a446c8ef1119205e4778816912722fc46947e9917e1fa2433c8d110cd1f1646e87c48f53236c3d4468d916e1a32308c8ab0c21224645486108b2b22442ca488f91261652446c88d0b29209e44a8594904b223c2ca4341904a0d02411c82706811eb6411834080231eb400847a98f5200423d8c7b100213ade2ba90a29d4b103c86742d987820b620efc1c503bd3a4e0e390689c770f0c82445c98eba1722459c3bf20950fd603d83f4910f0efc82146eb8ec21baa119c1c904651e563af87948f331d7c3cc479b8ebe1e6a0fac1c703e907ce0e381f288cf0f0c23341dd838a07720ecc1c503b1076e0e281da83e3071c0f843dd877e0f721f1c3bf07c51a663b186988ef31d743bc47778eba1dda3bac75d0ee90fe61e083f88553072c15444f1878a13c20ebc1c503ad1df63ae877c87bf0efc1ef43db877e0f6a180c0790601151e33b85468c0f01e486443f78ebe414212dc07d200907de1df903081e312441ef406381e20fdc12d806d0c0e3b240fb806300d238ec74981c7110e3a9410e88b2910f3adc30383f704b601b4078867d209a023c02588869d6f181c76481f700d23a4c0318e3b07ee096c03680f11db23adc73a4ed98c0e3b240fb80691d260fdc12d806d01e2023c00b81671d6f0bdc7e948b39d6e0bdc4594ec3805e187c0fa4e75838e22ce07181f0910f15fc22847dd868606623edc0db005d181e8958e9304b6443488a430b8c6614fc772425b8616445212ac255068e096a185c7db07ee0c2c76c912d00de39d403386071d911f6e1fb830b1db244b403781f70c0f19ec21c9020861739d40ba80f11cea0c2c89683f700de019c764867b21c63b8c297865720420ff42178ec30c6619fc45988bf110e441a185ce7502ea39d41fb912d21c63b8c29781c703ee3fe416d80f106160ff432b815b0fb61f7445f882d1166235c3035019a0ba3fb42b94e5b80e24022316c595068218b444a430b83ee0c2c1fb807101e2440c04a8e5b00963b0c1db8633083243a2185c3c107ee14a4297830b1dc53f4e8898eb69dcb010485a4ee180e23b7e3399020918b01c480c48298c9243aa0fbc1f71d491fbe1c88fd283ef44a40788ec907ee3a4c037910503ed1c7609881668c5b228c41441f79d2623147708e5b222a07dc316460787ee438c77186071dc918b61fb806f220603c433e8451077e011c04790fb21b239d2303c3f700de071c078871d0cfe3b7c30386750fde1c820fbc1f71096225c45a80f11d921964316867ea17b01bc0e390690cea09cc13b90bc9dc33a4c46280f11d92196488d81f71096225c45a90fd01e23b8433f41f787ee) (ReplayFast.packedGroup 6 0x3eac04e813f03ae12b47d6821d040e3de478f82c3217904fe7ca8e2b007a004477880490f9a03ac7d48235027e07743278faf20ba20ec3e380b2827f0044778836f027e06e61628198827f1fb47ae40d99f4600e43e6808b00223bc40248f5d1aba12e42288e390c8a3c7c0ee81db06de036409dc2031ef103663e680111de20b142538e510226066201cc4411f4a00e40dd8e508073111c7d5865908823e940088ef100921f3432881db03ba0dbc1df808b07fa03ac7d481131c56095c83b8e3d024e17bc45788ad11621f5482c8867001a1334745846902560f8c73784f302fe00e409d40119eba004406c8447118903663e680d9022e3e940088113039a09547ae8e2b046e1f2c0dc813e8f9701ac2178edf20561b5a06ccf5d01b204fe4ac8e8a81b3004472880d91f4a06ec2538fa300e212a409f41bb885e23020dcc14f1f523e8c2a7852d080e2d4a06cce510f9a03ac7d48f5d023238ac0ba803b813a08dc01d805f01661f0c3e487cb0fd2036414681b8802306f43e68fa91eba3e547208e8b042607ec1078fab1e3e3de403781bb022e04642268e511c56440c3a3805f013a39bc7d782b3002106ee7208e8b1f5205d47ae81fb1e3e01bc1098fab0cde438416d81f504ba1f347d281bb1ca2044c72241bb9f5217bc0ba87cd01d6210c3f381ba9087017c3e587d9108603622fec59f0bf9391625c8f95039a3d747158255093608dc2398abc9c8325647ae47cd9c821f32721c4f907a139067ae89591de201246c94959842607ec1078fab1e3e181c7bc48c584263eaa45fc21d1f551fb610e8f788f9b1f3471580451c863e8c03887ed12b23eaa3f6ce431f4601c445f85290fb61fb245fcf5d1cb2390c7d180711d163904728805f1f5223141fe842f1f2a0edc319903f05b622fc2938e6e918b390c4628fa29c87390404b8f5d1c863eac7228e59840e3c7a722c06f21b1390e728844d18ed39063e68e2b1c7f01143f5c06b011d1f76296840707d11f367d487cd1ca21f743f54a4f809209523f5c06b01563d74049804b00923e547788255046e1fac0818a4e8fd7104c20c84011f4a1fac7d547dd8f9a39440358f5d0fba3e8c21d84351f561b5c10382fd1e3d1f767d48e8b0fba0ff41f280670a5a153c71f8fab0cb238f485c83e89c7f02ac223844d1f2a3e9424d8473152d38f67ae821d04263de477883b3223a3eba3eec1031eb91f367458fa91eba0274077809707fa1f74293805f1eba01c40378fa31e3e14b4333825f0f9a0fa23eec0d501561f740d34e398cde191471bd0e103ea07743f781da9c6b19440ee482b851228c23c5c82b0f1538be32881da9c5b003429687af8f5e21226c9c06d011d32ee02481d6827f3b7c7d6401180820edc0948011027d31de2538fa492b310ec04948dd80e242c2460c4a71f451fb68038f1e8fd740b47d147db840e3d72250c03d013a11cc5888fff016d126e24d859b0941146e02090f08a1f1ad436b427984f219d480a450982561f6a17ec27911b9092e1c9830683f3143c28440618c66432a006c0671b25000e006800311820ff403187eb1c7207e47178067049638f4296806121c639144548849214a390463b806f0cea42f487082db07c238b4023808f032a0482030c00d118238d4719821d00c1092e4608003001a1fac71c81f91c5e019c1fe844f088a38fc71b86590c66092c71a90e31ff1092e00688c1089e3f4a0fcc00d0fd638e4001806f1182018c1258e3d089e38fc0fc800d00c61fac7208e3884970c04722866300de0ff42f7852b049638fc33784470c0e438471b8e3505b6062c59590651db238b2125c06f1c8207e633a90e11c660bdc10e8e34831b0d5c0a9c24b0d261fb2006d06b001903ee28d83e2801b23040fc8fd912b2063417e8cbb00c618cc07d800300de0ff472190e31daa195c33f88af115a3fec3e587d91622386474886751d2642f4870825d05b60bdc739805f01b200340a98169032a3962748ced100c5390e33e8fc89c631a5c3f6c0a104650bf6031800300de1fb446041f9800638c43f58ecd03f20bf475a41f98cde01bc30381f885fb000c0378e310fd63b3433781f9031a38c403188c10bde1fac1d0818b00063b34337806f21c207d41c884471d8232ec1fe82fd1da209cc81883571cb23b641b58b069c63000c031867d0fd601bc7e48ed10cea438417b81f892b32564766844f1d95256621c843b1dcd1fb621c8ee8831b000c037818c8fd7000c0379006831b401c75140f9871a0ec2001c8c1000638c4719820700c31a2471f4003a0d6018c0018e9100e23a62001c8c11c86113c21d8ea304be3b2c0319051000639cc0ba8603031a2b5a001c8c11c86113c21d90491d46097c2238ec11d96018c03080f907fa01b4768895902fe396481982db05f63b5433281e90fd61fb47fd90a901b2000c82e8ed292b301b4460843b088e3b042278ecb00c641441fe90311cb2011c76c812b2066023c4ae8ad712b20e4c09090d704f540c627c804121f611c43658ece9c87018c81880710952390c80482070ce63ab2882c2071dcd3f6688284391fb14416765842f1d8943f627c816f0add43ee2b98fed079943c627c83cc9da71d1c76950eba04a2122864d0c50a564322874c62f2175439e1a3819ea1ab18bc33f50cb8a7e2c42774c4a9201219cc77450b5915e))) (q (q (ReplayFast.packedGroup 6 0x9b476984b2a2770cac1d7513986c20a7418981cf056a447c12351378c96076289ac72d0f3144ce1b59131826e0662897c0c91fe544b635885c8a2570ae44058813104221642c88502a25317141b68f1ea24f1a7c2dc8772a2470de47fe51218b72120a88fc80f0ff1446e3789048a22b04dc280511388be11fa883c5c10bbe1384300508b90da140a448c1eb21151ec63d88890a1f71abc354862aa1e30e043c650d9863a416a7fcc5811ff1435e26b8e98a1970d8c378876e818b3b4429b40bd818a02f2821c377208502f605e802ea17b0a7c16950b98b421272858c4e1024942a67ed876ea12b0ea47e78770a0d73fd417550679d9a11e2832c2eb21021e32828c45f08f141261b18fa90edd410e2df8fe6a0630dd4818504189d604d281cc1ff1dfd40c62e08e90a02b13a42a55007818e3fa2174c1e305d13ffe06381989ff313843014fef88be12ca7f3c6b31ff93f6647488710be93f4e35a80cb04ad3f2612f82e69f8f42541204fbd87120ca41d74edf872e3b7a7d9c67707e53ebe2ed845f1f493eb634d82569f571af43c74fa99fce0ae27d2c78f10c612ca7d1c14b03393e5619580989ef320b447b4f5d8e0a1de22eec5dd0afa17fa78fc7030ef10e2e1c583b09de30f9c29c4ee98bb60f9c38d855909ce14ca773c5c1219d3b9638d878c9db3160476c4edf81c6423276cc5bb0bfd3b5607182809da720244324ed190f223da766c82d11d13ad632781d89d33119c2d54e9391ce215c23f4e91818e067a745c05303ad39ce19480989cdf19140ec4e5983b2075c309801303e939462e0819e9c8b01ec8114e41830a13e40208fef07a138f6322804903b538ae21d8ee49c1f01cc7de4d5d89ce18b263bc69706ad09e603a827896a717940d549598bbe1e6217ec0771dbd047e27e90428063194421e80f08023047c018805f00223c7a02fc07505f90046008805f1c1d1fd641087f50489210e3288842823f3d7408f8f1f0022081470747cd80a61f32462c5e503591b9637282a8918301e482042cd80a6193c16681dc8fcf21dc29942f380a20f7213bc65100ae0f8a139c0a31c75047e0088e0f1ca23d740188675118a3eac3678fa51f6625647bc88c103ea1b1c08f82111de1047e6ae80310cea438417981f504ee09cc1ab8fa50022383c7288f5d01e6191471c87e70586013c7ca849b03b238ac08f836906ee11cc54e8a9b0f422a02460c07d11812566008821b1c1d2316008821f1c1d22fe11983568d2f1a5c11948b182560b140a6484380ae43e240ac42901e11fb628988b28fd3190c21f80f08fcf015c71c47db80aa3f1a078c05101e11f5623f8857111d1ea632187a88f9b19143e1c2c503b9146e03e8814849b01ec81540d98cda1f3201dc29f060d00c67d680111c1e00ec1268fab0a3600c4715804f01b1146e7ae80111c1e086c1088f791de2015c7ca874b08363ea2018c24d1f5600c400980111c1e3d74102821b042203fc78f8f791de219bc303805700a643847458f951cde0b6c02d816b025202243de87bb1ff61f640ac85290a363e9481c8fa30a5a1f0a28dc4a50a363e8a3e6c43305b1146e816902b1f4a10dc239851b1f511f0e3a58fa88f5310b41ef424d8022093470744a18cf607d2126c21f1eb900ee0088e0f0076036677882111eb900ee0088e0f00763c7c02fc2051eb900ee7d680111c1e35747ae821f1f5638e403e80751f4612b472840118022017c21c8fa3007601147ae844f1f56081c78f806f011e044c728844b18ed017e01d8045002203647bc8f5d00be025201dc01101b23de47ae803b00bf01bc78f82070e963eaa01dc05f1f4a00442258097022e3944075824d1d1638ac7ae9103012a39bc024816900763bc202fc4b90022017c025844520cd017e7ae8e2b020e09347458f95076e00f423984a10f9a394404e805f0f5201c446047a9849a3a2c7158f5d22060254737804902523bc40de82370f521f0c05b47cd849a3a2c0359103012a39bc02481691c8a3bc2250c0111eba10e42278fa31f56081c78f84a5094e01bc7d682fd1ca1093606c8f7900223d74036824d0872112c2278fa31f4a3eac1038f1f094a129c17b8fad04f23942126cf5d215a01244ac8ef081b33d7406c82031e3d03667ae80d9117d06ee436859482ab193c0ee40d99eba35740dd820f1de100e614f8391060d00466ae80111de2012401c807101b21f5478f903f02aa19ec0fa87ef03b6193c3a8803902aa1f5478f8327207d05563ea8f1f1eba03647d5803902aa10d47d2842f1f2a01c40088ef100921f340758d5d03ae08d436b82fd1ca208747bc90bd049a128471547d581b21f6c7d547cb8b2e15320dcc6132041055601c807100223bc409dc0490129036646e803981b23eac01c80111de201247ae91191cb1036601c8fa300223bc43e68fa901b210042038f951f4a13640fb40d99aba004477881bb1e3e012432281dd0f9a3d740aa8e51022604ec06c836f002206e477841559f4635740088ef103763c7c333804900721f340758fa91eba097c0aa90ad1d1506ee024806f1c7104fe32281da81b300e47d180111de201240ed809500223bc43228fab0cb23ea43288f9508021f340758f5d00de01b40358f1f1d16394412f815480733e8c0088ef100921f347ae8d5d07fa00e406c8fa5022e04642268e511c56) (ReplayFast.packedGroup 6 0x368a151c4ed0e4a1bf41514d878e3605446c3524b880637926d6cdad1b7e081c7055249853e0c0a923cdbd1b7e1d9c6dd5245835601cc0d6524386de051c0668198a483023c91e8047033148fe46f88ed1dc9421684281a6a47b0114047523b85ba311c10e8c5685bb311466a822119bd099616e8264a45748ac6d64b538b8e2d4a076c0ed1c491e2e15f835684cb0e0c17082650f15445e0359116a47301b40b3523790360bb291ac01702cd48ce0f6827ca46301bc870522f89ee3da27e8c3971fa146f635791bca45b0c8c4ae4fd5819a0942183c55b1fa909be35e826e84b71ccc0b2830683e707cc12d81f100f2153a915cd9d0402382a137c0d704dd48a60a8871b05d9489e0b181a8a44b0c8c18b8af89157179c1cd88aa85430a8409582cea42b48545eb4fcb8bce0fdc8d781ab035a1ae4389814f01aa3f2a911c35f0edd48863829160a43f078413f521d86e644b2076c0ed1ba1486e34d8244a4331acc8ca52178d6a0952244c3f70d7e12221dacfd7076948560f18b949f571ae438991d088fb176c7d5414189920f2423e413d8282001409e5213839647ba908c317136942e62cb90b8845b1d8c116835683a70dbc0e9870905a11cde035809281a3034439b4eb98736035475c520f89860f9c258520d85423f428fac0e723e9482e8908ecd239d091e0a382469c93392489f8ef6a413134428752078dda1dba902c6df0f65480e0d6809f23b548060a18147005d47fe39691aea39f16e434f91cea3fb45f40d551fb86de0d4415f8250915722ac03a8eb8a3f3078c18b8ef6a24b46bc3969124a3ef0d441a382d0a3eb039401751f3835604cc0b342a385461baa3d9c7b3023d47c616882d300a6076a4bdc97b12fe18aa8f7c2a1005d47b68e28bf2a2270a2c11383650b721a7c05791c30ffa20b488947378b96068239ac7370e6922a62e58371115222840ce8895212e47ae0a1802ea3cb09f48f28280a3d311842318232a3c706748f1819ea3cf0a4414b8b38a3cb01d487051e3809a034a8f0c19f033a013483e51df8d121b6a8eec2a306ad476e0d581ad00e603a28ecc05107c544962f3839b235e06ac0d6872b00e644928ebc02502cd396e22d8e5b08a13c066dd8f0123ab01bc0f851d387a6125a15ec2bd06ad47462f387948e6b1cd431551b98b8e46e28e7c0af222712fc88951c38d3e470a8e6c0d50359472e35c83f6a3930e4c1ab51c78ff645528e2c37111512d4e1b7814b01a20682398c39716a50c16315872703da0c12393c7270e6218aa8e1c0af0489470641687fc84970a7c12551bf86e206728dec36f03a646c61148252a35b1b04362862aa35710948d65029883640a2825c4192095425e00a9096a3371c2c8cd517b8ba246c28b5c65521a945961b191649c8712f48bd47dd8bb645aa3adc0670fb901060208e428d1b1d6c34648e3842e238a772c3851dc946561b99194a30b01c48d551278c9e4612865c5b72195433620d90cc823f010408f4fa386ca449a748c3751d2122a62e38fa28dcb019c45442c185821b9207dc64d01f538be02b8e2e9cef111c73b48d380fa234a0efc05703bd20a60fb882904a146ee0cf917f01a546e60ce819f013e403a8dbc1490341466e14f814b23353b962ec8ee4a36b177c1ca8798a3671b1c1fb51b18aae3f528d7c5e707361e628cac7050eed1ca62e5819e8e470e64363879689271ca439144898736179c1fb87990d861c8a19ac489092616aa177c64723290bb6177833505d90cf619e833b111d0cce1998331111d45be2eb84e722de14d2372c12d0dc946b6319853f219946ae21a91a681f7015407d50dd888e4372851c4d9214546a60369032a0e7008c8395029830640a28c9c42923253fde7fb8770891f123c0fb424f809e093a465c7490ef11ece3d988ca849f192c12781daa34f04640228092a34b160c22c51a391b60f3a250c07d0941468676d854ca33f1cac2a4518f8c92012c220918ea2cb04e48b2519d885e0bf28cdc32705a5466682c8529232f01741f451958d1e41b28c9c649231d4646324843d231f123c1ef4c078f02301a8c6c61d0d6d462e04e80ef016d460e33a918303e922f645e902f079d43b602d816b21d9462633781f4a30f150418347af8a561ebc8625185858e07628c1c6c520411a9e35386ad0c55457e1bc85cd22be3ff437c870ea303171c053809f0b560d240cf517f9fd201348a543d589a20f5422d517d82be058c017457789d215dc28f517b8b62444a387c6ab0d4a18aa380c7010e1e18aa8b5c22701ae45aa8bcc3930bca05940d551778ba217545fe51759fd217341bc9173833a01341f1907f0d561df28b8c66d201145be258916d8f6e21ea8b5c28b22d30e1c35e8fc4a2cf0e4c0b081a6848f033c0d04243848e0cbc1214df79f1a37dc2028f98a2cb16dc378877320c2458e273855b0a053a4e2dc8e93224d452e2e6914aa2ab0d741449154a2c317348afc3790ef145764368506a2471734891515b87320a0e39585e30f3109fe141834d04fd45663788bdc890716c47ec8482a2af0a1c8aac2270489454e273888ca2a31b1c1cc879aa29f23cc3c6514d81923fa28a5c3790339452635e826ca28f03240cd51458f4242527e0c6bd1f821e420f9c67903e5450e0558198a2730a1c89c514186da3ff289fc07503e1422e84588e4a27b)) (q (ReplayFast.packedGroup 6 0x27144ed92f112e13be639985489d870e041bf837d16dd28162ae856314093aee0e38ec289db13b478482051b8113b610d84ec8c9b36c477c82091e490f8e32683e28a2314441694e1181f647da6b8c67b0c5503be0778d7101fe384224ac4951d754c4e9898a3b0abe2a3a7a3cdc10806370a79ecf3d080a3d1a7b3cf67080a3daa98fc83107514c767c7931b9bae4c6c6fd530ba61637ec1038da69adb36e46d884031b6503ce30983f881df03bc0798d6ca63302bc74952ef804a005c0694915838a4c72480d2ef120206d448a52ef836e4bba15ed039057a337c622923b841a330216ed23b05b94c4e2b49312a49b02941ab523ba476086c10f8cf49f3748040ce4d9fa49a367a7c7d3191f1e10147cd531d8392094a98dc4031bcd4c66208841d1f054c5e32586b6a4fb49f483e53159472159454153138aba2902988c1f707b622cc32682d4a61f17347f4809f23751906320864505a14c362ea8482a617081410f8f1aa613387c1ee53078b6616bc5fa5305a60a2c0c2af8bf0a60b15942ab8b04984f4c14593855f184d4c162b2855716594c0e6b38daf020e371270fc371028e01440cc4d6b9ad6387c082810f1ac94c067538efd03fe36da926d24d2602081c10e8da0a60349346d482031b914bfe1b8921305a60b440e29200a5fb4bf46d381fb1b294bf610882051d294bee30d86250d6d4636309918ca4af2fec8908b4aa3b30b1497d4a9b8b6616c454d4547a3a20e6c2a381aa9dff19241ed4ebb8c924762161c0710092024a15ec2c305793a5e74b82210416495a74bce971d7607f410a92569d773c340ff8dc89d2f3aec74b82091b2d367e97e8ef71dfe08846cf52fda5fa36e41058daea5fb08341048f2ca49301cc03a9248a5e3131c2414a4994924bc297dc1f7058e148a97cc5b30b622fb297bc37123df3f7c8f78356a5e34bc459b829514b5292614c8a48988703243944c419886310441052f58b6616c42d78c1894930a341498a48a5e7174429951d7803a475a749c69f06ca3a4a978c28f050e2932977c1b312894aae2e38e908df71bec95552ed850e089c13552eb9c5e44dc84e849a8b8b17142c48778a59f0a7496752e9a13a3a2c0cc463f8c7e191c3a650db86d6436a973c5c7033d0aa6154835698ef00941528c76a59b171c28f43b587361d7c1bc8fdf076936d61cd91ff05ff0a0c0b342a985fe0aa2076c0ed1c9935ae70f8d6b020636d2939c01524e50da61c78368a1034ab491c46e98092023a154c1310dd20aa2174c5db01ae4b320abc3850e36055c84082e8a5cb3c7c96352e38b8a1472452c8a51dc94b861af831121963f3e7e7905aa3fb17948fe40d186ea034296fc20d1e0d46de2e38375019a46da96ec38502ad4a6e75a9137213a077c745929aa5b702ac7f452d9803e053296bc2671e0d4b561ad82b8a5a7014c12852cb86be1dc27d4cfa925951b9e33b86e6a5a304e48b146158c26185292ec22705164972967c22706c21eb207cc36b01f14b3635e92bea5970d8c3b952c9802a00940a652c7a29645fc0a642ad8fee1eb41568240a58b0ddc1ab52c3804a007c07452c1862a0baa841c5c30b56122c2924a23870a055c38d815121051bf643a8ee882b71bc42db81392091055e2ec86fc8017056c00581568a0f0f2428346158c2a1b2250eca2314393c7e2e28f1ea57f117c25f84b2a57b054495b52bb871a0da61b483b0a5730df41c08bd88d2f19b4315427584ea1a5a95bc3850e36420c77252b18c964ac295ac253009e4ace32281dca56301240ee52afa01616948274e3580ae38d2189c31317360c745e3431386260c5c5d352ad802e007c04752ab8e0e18aa954c25704a605560278154a54f16840d652a586ba090291ad29f246a034a951c35d04894a86169805305a14a7e00e801301a54a767728b2aa537170c24f85a50a49499e9338049059d48969128bc706362c1a94ccc5d0ece316294bc4a71c994a5611780c120214a4e2b08bf8a5231e845b0500b87a6402a947c16111214a369058bea9e870f9c7a1528b80f209fa944c9d50f42289a511c9d10f42288a943c1c9038e09f2942cf2f1d3e08f470d5267859e499c0ed46fd8e361e42182c29f0e121bf418242318ec608c2941c16102ba00ba940d27b24ff01e413d42f183c20bc28eec76123b949f6026804f05a949ee140827b24f319d4870527786e63d7293ac5e7240549ce00980e88d2f029434b527187923cea1dac5cd22460ed434783f6848f172c1b88246a3d747141b885cb1142425c8f591bea4df04dc8b1425b8726096a4fbc9f713f600ba936c5d924d71c6c772855b09ce054406252699fae172c4fd52638e16171c9315135872a44d2933c2cf0c9e0b4a932c371028e0b540278198a4bb0e1c06b86bd0bb612fc22f913ca3930a7c8e451e7a3ce49745bc52638296496a930c2d10c9647c27e0c5db1f81497e057869f04851fd612287f50ffa164c416847ea4bb0a441458b4c83cf079c0f287b0a4b715e47dd5149870e035c8a45259842e3bfa92bcda11b12085c6d452558b4e167428f477d8d661df2927c5e71fad40e69278ea9207236e2927d24f041a08647464fa58bb63e921dac75d235e0fdc2f386710769494e14c828f16f149466df8f0703fe3aca927cd8b0402367a7eac36f03a23f52926c21b043e081478644ed8406) (ReplayFast.packedGroup 6 0x4d61fe813524220fc238ac3550692075c0ee864b04ad1506161919306aa0d246858e2f1fa607da09ac1352326150468586bba32607143288d712345150609a83fd043e08342a090b7198915060e286511ae233021f8c1c5026a312c32881b99ae230fc8c9854118ad04d61e0876306aa16a43b085a3069e16743af8353038a0edc8c38633083a06e46b886e70c56194c339813500b201ec03b807107e230f41868285187230fc62f8c5b05ca099c0df8b6b16de07a435d8715221104d68c3841d038a06e46b883fd082a04d4308cc3f0a83081c6224135838a0f046b883550b520d4c2d380490586076c8569103026a00bc05e80a9022e0b6666d8207199106e68c38419083a0ff4327864b0c2618cc1db834f06a60b640dc805900f601f40388c3d187e315462c8c5d1872196c6328c5b0d16099c3088c5f0e860c0c2a04611837e1b7c17286110fe207a2917d29918c1461e8c9918718ae0ff4908c0710275464e0e286450069461e20d841707fa34d46a0918707ea464c81f91a39996081466f51938e860d3c1a990b70619461e1fe83f519ea0d3c1a991870412332a2a0c7610ebe19dc2a05187a07e461c4694d718ec61d841e08d708d3b1a7400388a68a23210c2898510a323014c45851858806047a863c633083a434234bc05706aa0d2434b4e858ec61d7c7424c658ec60d541a7875f0ce60bf413d86c88d2f00c48c88256806b1d8c3b083c10d2d00ce019803518c941c62888842a05b11dc1e745418a821ce2815c411083a340280ccd41082231527f1cd19080a31827cecc5f1a56101468a4f91987e331c2028cc49a3f3e4462a8d1f080a34227c8cf911896103c6804f918802106c6274f7f8a863912078c0f104ad3df608b81ac9ef7168c1a781aa9ee733240348d1a9ebb168c1a781ac9d0b19cc3644e658ec61d840e283bf0ca218aa726c6590cb6331a716cd211a16101462b4e258c6618c46884dd188e218dc8d184cc917b42ec0064815a3ae476a3dfc7a321e11ef629586630e411eee1cb81ab1fc606b23d4c3730b7e3d720aac2c702a915be716852d0c1615bc37b907911051a8e03691028c1318243518df28a8b15147d946a39f12106c7ce46098c1238142028f908c1310042078de2893b032424d4335a4222742076c1fd1e0d027634387410e7e3dd4304809d07fa03b41ef83351ba243747b784071ee61b3c26c8f7d0e6e4cd219ac40f1ede146c79b82051e2103b67ba801300963744210840f1ee640b47b7409d8e82182404e8dd121ba3dbc2238e77009602540358e4d012e13642538f72816f03ac04b409d8e7e1d047ba86a31d0a05dc02d80b71c4a00cc04e808901fe3cda04ec73f0e823dd43518e85013a3dbc29681770c121cec7bf86870f761efc82c90250c1e00342b78f110cbe22f47be843f1ee6017c94b40b78e8202747b786090fd23dcc94b87410c121fa47b9873f1eea1a8c742809d1ede14b439d8f7f0d0e1a2445e873311024164307875b1e22197c02f8f7c813b1d04304866b085a027405b87e91ee603d416c8e4c816f01fc71280ed020203647b9409d8e82182439f873b0d463dd47428177085a39943d4846900b61a1c19a8f73102a464c06c8e251ef63934019809d01121ef43e280b704763cda19ac73f0cd61cec3a086870c121a8c2168f751d0a05dc73287a90972406487c8cfd066a122c8158518866b1824343842d0e7e1cec3a086a31eea3a140bb8e6521f219ac3d490190a1a170c67e849d066a40ae2a283f2893b1a1c335849d1f6640ac230872520e540667ba8e8502ee399487c85c324b60fca732cf7f00aa015c16a8e651d7e0acc57048bd89e613ec87c80551cc91a8e3a083011e221d041028f368c131d043048dd11e6e0424351473382ee14b42b746a38e823cdc7b4873f1eea1cec7bf86091ba2433442087c1006e4cc41028f110e66016c3514733811205dc351c3011d0918263a08f370e821cfc7ba88bd1ee617bc304460f8cce41c2304c73b0e821cfc7ba922f1efe3da431c9331117a3dcc3048e2508e60f2c41d8867020e1332304c741117a3dcc998873b1ed21cfc7ba80450c123dec7bf824f1d7e010c0fd8f1106023a142f78175203118263a088bd1ee64cc439d8f7f1ed218e439f8f75245e11c41e5883b107a22ec46390c70d46183c37b82ab0c124acc75f46098e761d0439f8f75245e3dfc7b48639266222f47b98471079620ec45d90c70d46182441b90590cd607ec788830124623a14399875b2665431e11a82391c7a3afa45ed3310e821cec7bf8f690c72113436886cf1ef63df445e8e250232461245ec477007a22f48635185808a461439b8f6f266b12b472653318e823da439f8f750cd60ff49984c1587ce379a5d7cc15232a2eba999ce2b1edd48be9178f7ea663100420d8dd111863dba997cdc10802370a6d2cda50802368a996c1cf06423a7a6c7cd8f08023642762c4051d8916962d2859b0a3917f62dd85fd0a394cae2e1851ca653234c399903ea03313dc80c53279bfa38143b38e00a3fb0e348fe4fbb8b7615d47dd52bd853a4af2992c36d22594c8e18883a8a3630ddc35891b0a117432c378908aa31301d48c44f3d9e7a10742088f3888fb0e1c23e519b86e2466a284c0730a114c861b8920124260b5a980c38516d14bc610981fb1e3147de97e93009e13)))) (q (q (q (ReplayFast.packedGroup 6 0x3554656830123450c2e0068cab01720f2c2aa800d0ec21d7416e830b0c9e0b341d7c2c724aa1c42185c0b90796003432c82dd0c6600c4185864b0e9e3d7410f91ab19c90c2e1e585550b4e167428e80b9001a0f9422b865900620c2c62e821f19c90c2e0bc875d09ee30343b391ab18c105e662c821f19c100361e580b9001a0b341d98179075e0c2c647821d19190ebe05c83cb001a0b341d988b102f10c2e01880b90796003416683b302f2196418541798aaa49546858c9909f205e2000c1850a5600043d7417999ea15541a485a3069e16746ab83af0bfe17c41d28bf2801b0f2c2aa80b9006216742d3851d001a342c6a9869d02f232b403683490b3a1ba41d5c119033d05e667a84f70c7215541f283490b460d3c2d3814f0a5a05e42a5856f063a0eac5f8469d8c7200c409d8c99008220f48128baf195a14b487e400d879615542d3859d0a3a01240188355069e196471287511a221a740068cb10f862d4c668820719c91f0e3a887c28d3b00c44228ffb008232743e1813b8e9e0b1434e864b02763a2a3a8ce250cb20f2c01888bd0ea230ea61ecc3d198608746604c3d8416081c66a4c3b975e32841038ca2975f01240368d9309be0252463ccc5040e335a3a8c3cb1c4a19642aa85a70b3a1474018806f118e1d44006884911262ebc27b84fb1a2a324436f87bd05b60b8c9188ced0c261d3a5d7c52d0b460f942aa85a70a9201240188bae8ea3168c1f283cb0aaa169c2ce851d1c4a231c2a4806f009200c41aa834f0ea22d4c6598ca70a5613dc5d7cc0916d7137c0474b5380de364c17b811724f647523a8c3cb0aaa389446380b90ea1231e32c83cb0062438c18088c7001a329410e8ca2918f196401890ba87970f2c5d747d790ba0ba23e1ccfb043a33921e5c7c307961f5c05c8d5516a6317c10f8ce68faf1d0c3e147c9889604ec04b47c381720f946a086591a821f0c6238d09006216742d38049076614746a387c9192e440c16292d88f9318cc72047c39a12350431980310b3a169c26f8457076614746a3869d1c82325a34ec049058a4ab40a643cb81720f945d7869d079635043eb845687971a745d7866301720ee40188749089633cc3e18c5718ba18cc33f88af115a3fec82c91850dca30ec61e874f232213cc1e547c3975e1a743e185a3069e2dac0d547c3975e1a7467987490cc602e401887c31aa6326431c86df023e13f441b883d20b2231c3729197195a14a43d986f31aae0aac3b38d4f0c961f240ee8ccb002e004c17b81668f871d2433186330f8622bc7fd8031043e3dec08f8ce49ef7087c6464cf38172342c2258cab9896087c66b4b6b8b06464234ecbaf0cc602e4018859d0b4e32ac3a4869d1a163444712867f0dbe22bc456907920b21b946538b6b09e61494379874f0c9634343b38d188d3b3dec34e84f316d746445b547c3806219fa34eccf30c663dec3e187490cc60ee4018859d0b4e0f2c3a785250d3a3d7662e8c3b1c8314fc08f469da1a23d748cc8836879700c4309864b11820f2c62e820d19a10f2e31986df0cfe22bc7fd9079218e0f441e586f30d3a3162679c0b91ef61f0c3a48663006216742d38d5318ae18e436f8cf3106e20f482c88c7232e14a47208f5d0a4a1d3c3258d4f1aae1d9c3794f5d961e161c04084e11519390627984fd23223262679c6390062047c8688c9909e6464266ed0bb0dc932ae05c8d41175e1f5c623cc55043e33725d7c0b9175e3504679821d19b912ae255888c975f02e416e8b538b460d3c3e181aa916333b410e8cd68faf012468486330cc600c42ce85a7076614746a3867f115e22b47fd9059230a1b9464b88b119551f2666f8031106e41643728205195a315c3e1c049089642b23a7c0530f8502e634480b90e9e1a0432280310ec61d840e2862b123202044a4474f9eba04541a4859d033d02e6368813d0172316209ec6450ec61d84024844d1c7a04ec049868120e504ee1aa8349230d02e662586370172317462586450ec61d842ce875d0b4e071409d8c5f0cd61cfc3158c610a3a315494c84f7141904ee62e8c4b00621b7c09d8c3b00a61f3495982ab0279125e342862a827b1c4c3af8c610e9e4a642248baf0d9e1e0462d413b98ba047c27e883d118e48bc37940b9989600c41668745187631543a3873b188e317c2958e40806304ec1fe88a103ee04f401881350d0202e209ac13508161014682413598a20ffc62540b982760ff445081f7027a04d468f80310c8a3f8c3a58745038a1d843b1862b06920d3c3ae86d1075a02e46228c4725320e8c4ed413d82760ff445081f7026a00c43228d1f0e7e3e743b187610eba1d7c0e28c4f1a02105c68d86cf1a4a34bc3c0813d0cde18ac3a286d1145e349c3b38d22827b04ec1fe88a103ee04d46278f91040a336205cc40519ae086c67640338b52167424c824f092d00c65a9813b026a0ff47168c571a4238bc71a81f71086103c2058235055611a427990191a6a00c42898c6f193200cc07e817b017204f43eb87c896a704d409d902b1c5e0ff40fb8e3516a6210a815d02b189e100c62548a18692168c1a7859d038a06747db819f1142030497481db02861864922802ea30f046412b5109894a3222632c06d035d2dbe34b8e2e827704ec036806b069e168c0d7413b87fa04ea5b5c3490b3a06721f8c2031991) (ReplayFast.packedGroup 6 0x16743ae85a7038a041c6808d21076e18dc322813b0f9a0eb464985251a4e047c27e883702aa18ac50687671a5d055632986690cd619bc6928d2b198e1a2c36f81bf0f5504ee0008cef0002086c66c4107800e02e48c98cdf00fe0b7410281d5199502e600381550cfa000408380b919de087466c40b981720b72083c13b017231140ea81068277003431780010062313c09d8ffb115e19fc32b8e4d21c634aa0aac0010382001c0aa81d5075f087c91d415580fe05521d6c7610eba193c16683ae812701242d1834f0e6e319404940b98b460d3c05c41d58b46169c33d903f00fa443417c9021201210c42a641c38862138a0aac67d05b904ee0008d01001a1a6c018859d0b4e0ecc693811f192604ec162851d0f923a2a006c001006205546808d230c9633643688d210386313c02481dd0556087467783b3058a349c0068c9283871b4469081c1843e33620aac1c5232605546a7864b1ae2337c665820502f3315c0248071086a02520aac1c502aa35c432590b7086a05e20aac5a3069e041c660820d01723112083c5a3069e081c10f8c3f017310d47be82c2800f00040e28d1b232634d40038d370c9635c416c40078002346c8c98d35075a000468d91931a6a041c69d80b9046a34143198c3700621d540aa8cc9207e01f488682db05f232a469e86df0cae001c69c8cdb0cfe22b486f87210a5214bc80d8d330872087c62840078cae1b7c31983b70d1645ac84f88af115a1e1c3c288b91ff6229c86f90ef0d42070400381c30e4211ac23a87691aba0f420aac0011a36464c69a81071a7602e411a8d050c6600c41e581d508ee125c69c868b22d622bc45c81550d41125e1e085a3038a1eec7424477a32634d432d86330062390464a43cba32634d432d81bf0c660edc1e080310ec616a43b085a30b3a0714373874f0c5634f464a86730dbe047c7dc8d38820f000468d91931a6a1d843ae81c50c9e0b346b88107075f1d241d741079992082c67840b98002346c8c98d35006600c41a48353038a02e463683a31a6e041c69d864f059a449c75a8d7124ce33241068c50820f041c1d643a38ec61d7498b41079a0a18cc23b84971ff622bc0aa83a30e86041a1d1c6ed1a0a16743ae85a71a66147427b8c1882ab1d9c69f41079a7a195c33f40b98002346c8c98d351a0a00c4027909d03b60aac3278d3b01720b140068c948173000468d9193075a34d2006c633023e1ecc7fd860b21690006006869d020e000469a80b91a760e8c0aa43ad99e2087466d43a38062093c3258cdb043e08741038c5119e2332402490e30e9e1c5469e87331929055600680010dae041c006869d000234d431986590062336c10f821d040e31446788cc921c619d469e88c119ba32a205cccdb043e087462883b319e10006083869d001a00c432280b9059a3254000874524a902e60068107006219140aa86cb1a7212b464187630ec2071405c866f00ea4384315801b03ba0c9c69f8cdb06920d3c1d140b9820e003469d81550d9634e466d869d00620d541a7859d0b4e332413e8261040633c43e68c950a4a13f45c0898f0171055600686d9020e003469b864500621d8c1aa876106920d3c0e286690c56006c09f8cdb04ae34fc0aa83a399e20eb41d1868913810556083869d001a16743ae85a70f9a055464a85251a7613f43b38a0c820f1a74006803300621d8c3b081c50f86041c322866920e618ac00d813f0d960d541a48257079611c441e43cb99c20f2c02f8ccd040a3164185c1132479041e34e810708e211cc1858d4f049e31ba185c7c30d3a041c23988b1116e093c18548b78f861a740838473116d041e3e18107117a093c63784a71162318a45ec1070f8622f466f8c6f094e321402f8ccb040a1d4462b48bd8f86041c45bc8b1094e19640188c87108231ec33a821f043a30e463e90e31182322c63a90e90dc922c602f86391162330410f8751187d22c610682070ea2311231ccc69040e319a083c107001a1b72083c69d094e00f43e180310c96018466f8d57020e18e4642805f199518e634e800d006600c42ce875d0ebe169c102820318ae33d41d9874f0c72354c2928c99079e13f441d8c1b1832219c3cf84cc9083321463d820718f11f0e34e800d006600c43b1875d038a12943e18d59049e192c35b8c7308e621046a880618cb20182420c761107a1a0487d483d8d12278a3e1c4a50d3a00c431b84710f86316c02e8037079e21047fd87c1115e20f4671810d043608140448cf9199e1f343038c9b02d632ba41ecd510cb243523e1c69b094a003436b8355069238f42538c8904ae1d4603587c28e670aac902469d801a34143a88d0b0e663434365869c8e670034682869d0e661a6c3a88d0b0c8a1d8c1aa876106920714334862b0036076c12b87511a1619143b087630cd2017c662907319ae081462587c382261ba2399c00d0e6634123d7c2f7116d1d460068d05094a129c6878c7f00be231a399c4a718fd1a762528d0e80031d843ae87110e8a1cec3a382ab1a6634f467884f9000102e63b18761038a02e231cc6330c72354a2b7c68908a1125e01e902c8797129c643430b894e318a05cc645092d00361e5855501720f9400684570616342c62b856f059a49548148c988adf02e41858d0b001a315c1e580311aa613dc8668837107a41648128ea50e66)) (q (ReplayFast.packedGroup 6 0x73410792fd1b8e07d487082f911821d1c8d88e031b0a153c9938531142d04ee2028f44820f2c4420a853e81e31a3c349828081271d047014057838e18ac839801b1c6d01266fd8d95042636da019c36b071500c62e080118bc217fa006cf3d1ad9001e1b591b88003001c008800d19e2336c000821d1a69000600880070002336c0068cf11cca19bc1f8400d801a001c0088d33000238d41558e650ca238bc018859d0b4e0b1c3a78d3b0a42325413b84fb006634d4318850f0ce619d43388d1b1ee6024c69e4033801a000471a82c70ca21d3c2ce85a70a42210c3428e64802300440008e3500661c2c02440338002003401986510e9e16742d3852110860126268827680670004008843f08820b72008c001069219447178355091e03c2006c0011c6a0d241a9800d002210f428840118066001c0088d34806700340008e3506920d4c221883920e100460038033002234ea019c00d000e33c400090b304423142008c00d000e33c40008e651c6a38bc1a483530dda0b4c289884304ee004469c867504163322008c67d0d724822006c007000239943298e3500620b1c00880331a7618c433f8033000e000471a82c71a760044732800d0cf234f431886df0ca20aac45790790dee13cc82f8c51043e336a019cb6f000100460008e65001a19bc0038e2f0d2e34d2006c007000238bc34b800d0e9634d2006c007000238bc34b82d8800f0004717805709720034003844503ee025404b806b01960482003c0330002399400880070cf230f2003c011000e00cc33e804900010046003800d000219442ce85a7076605e2003c0330cfa00047178651077e1d8c3b0884304ee001c8369208800f000413b8843006619f47179209000209dc328800d20be001c71780110d6a3512008c0010ca200342a88e650ce209dc01980070ca638bc0188011076630f2008c0110d6a356a008c6310cfe1ad44568d23199a004482c8069218902e603480938dbe431483d86f68067003400380010ca238bc2ce85a70126111c2228d4f00660ecc3a785210d6a09da019c00d0002024c2238cdf0066348432883bf0ec61d8467a8203199641b405c4093800207dc0068e2f06aa0d247e98096806700041e3842f0a810036000800d012600cc35d80011cca34843378cd9040a331a019c093001a07040e280010ca235c433e8033012700040068651038a06e4627400d89721d8c00083bf0ec21944006906d1cca19bc36d400d8002399400683e5000e12e471780930cd2353c35a813d03ed024e00380011c5e12946ac8d510d121ad40fb403382aa38d2006c67d000238d40aa8610800f12e40008e650d36001c0ea800d0066313c00381d5001a315c622813b000e00340008651077e1d8c3b0906d027d00360ea80011c5e1a6c1aa834904ae399412780930cea0034690810719b1003604980011c5e1a6c1aa834904ae0034732867503aa129c4204093800238bc34d83550692095c049821b001b000402b800c81270004717869b06aa0d2412b824f01263492127c0011c5e10bc16180cb03ed024e34d80011c5e0d541a482570002024c217805709523204006c06b0019024e0008e2f03ee032c04941d5800238bc34d83550692095c0038e65232619a40ea84471cee032c04b421b894e44220eacc4f027f129462d4049a07638d2003c69b000e12e40008e65009200047328681000238bc1aa834904ae01fc25c8e650b460d3c22c86d703ee1b1409f41798e9e14820aac07f06aa0d3c16e821f057904fe0659202800f0004003869b0b061c3413b413da34a09da05cc4a51aa101268c980338ce61b5a003c001114207da000c0070972012403f8001232600cc33d807d216e40242bf845a806701240009193075e468a000c001017201240008d01006e001c25c803300620714322813d1a4618dc23883cf107622ec09f823521de0754692413f80023404003813d1a4611c40248037006218dc1e788370c8a0edc3b18761038a39bc09f801b0c5619bc0aa8cc71a4e08241638cee8093001c25c8033000200c41aa8349038a012432291931a02313c71e813d1a46095c23881d51a4a1d440bc41d58ec61d84334883d0c5504f600091931a02191400384b9006600c43b187610ebe071412786cb18d634942398d2f107a18ac3358683180e34aa024c049027905e62548c80827b000405cc0071a4202e40008d010c66001c25c80330062093c1d18c6b19b208d401e8473162220ec7fd87c7115e462c640810700be349432a867e820f081c6634049838a041c09e804918b2192c6b886108277081c61f4049800e12e4038804902f207546ac867319c2081c666821d19ee04ec72d901a83ab0f043b18761038a192c6b8862b0ce6338c1038cce809307140248d0d0c9635c446340498062195400386330cfe22bc7fd8b1100e201240e281d5049e192c6b8863883ab31c400684a9190d05e602485a3069e10e485681aa827b041c1e08007097200cc018876306aa1d841a7859d0b4e07146a78d0b18ae093c3258c6f1ae218ac66f8473199619cc6a8827d04c22dfc21c83eb040635045c48ad119ea156c1d6851d170d04ee2d185a7221a4682083c0070d3602e625c86dc801b044c04740078002001c006869b0172041c09d81791a4104ee8c9813d189d041e05c8007001a000401887630ec2) (ReplayFast.packedGroup 6 0x4af44dc83930952067c1a3854d08fa1e3c4ca80e31f8515362918511144223c4470912105a627ea254c97f1442188c30c83c1005a008c00d8029015603244fb86b70b72117c22c912111be239c476885708fa1e3c23f8995094a12a40718e4e8a83171c29f8a27255625fc311861f1fae0d3c0d680e3132a1b2435e828919c514fe3af924e8a4724940d8895c8a230aac1bc802d25c9143e35991228a0f1ac489144538b9a0de4891912d08a513b61bb86b30eed12b64f485670a0d123e1bb8fe688ef073c1498e9e88a71acc8dd43d187360a0a1e2c48f1ece3722192c37f070226548d98a2683b700b400d837503b50b4e1e183bf0b96136410ec0c90931076e06392ab029a06620d0c6b322810606071899481a3257409b86230c320efc0bd914b01a2282409c89a906e246fc0cc85970b3a172c93481db018e06040d086b708b2376c27e8e0c83b725740688a0902720b4a0d0c13712ba03445048139135246fc2ce859724d2172c1b88199229605fc0be817b0c46186406386b708b206046fe87491b9506060d080d1826e452c510895d02fa034433e83c1077e0f140c085c721ee160c1e8819d0a4a27a43a4892506d6123c10e81131dda4a22068c1db0046034400d808e83b7034419281a1826e2574504813913520dc40d089fb00fe188c30c801b229646fc0cc8a210b2e02ac063811312fe076c35b845906ca114c3768fa311ce1fec8ab8edd1329114e01182d505ae0cac193834b06a227544dc927b052626540f18f00864b006c01180d1012a04dc2c181808343172c06481a081a325740688925064a04e450485c707a3257409b81b1033a0dac4ea432581a22574169c92513520dc40d883d113a903461e083bf01a2114a0c0c3bf078a4b320b5c379034103460c0895d026e1864016802300360efc25687450e960c9423b816b010e27a42c1857f0892282409c89a906e20b5416981db053e0344063816713f6384c74084731d050c964ae8137064911de3a58745077e373c23b8dc0895b06041df84ad1bb213b46e487491c0e11de27e8a090b0615e423b44ed82fa2572256c95d07820efc04384ad13d106064ae83c1077e13b42878f851bd206040438f6b13d21d242c18f9f09fa2822287c95d026e0f043a2874b0a1e370c192d22d06420c6c4ea89a9064a26e2287c74b0e8a25741e083bf0302021c7b68f6513d213f42c18a0889db0f041df845380ae27a426f8452864b0d9c19244ad89be115224bc5cb228d123e7a38411083a3d9223bc9e907ce284a23aceaf1d3608146cc44718736476a235c35f21510e261b18fdb21950c9614f832505a50c0e14f832507120c0a22cca210d3e25fa21fc5d307e312f424143d1871a44ea1d5c3c11a5e0efc68c83490046006c1ff8fe31a7e0eac04843cb91c2432a1d9c5d50f7d0ebe82285f4858f16fc3ae82c6875b1e844f643a388be4c6217cc21303f63c6a127c38d118907767a48ea3047a387209dc9c50792272202bc05707fa008c00d809480af015c09d81dd0422093a0eec3bf0782015c30c861f0276077468f8023003638dc17c8405040a3c5a17cc3bf040a3c52127c1dd00ae0f041df8ec51d9504ee0ee805707820efc09d8f3a83bb015c20d840f077e0f0409e8d1f0046006c79c820504223c4c71c8ec0827b3e3c207842508363e1202bc057027a07741e586d12245077602b83c1077e04f430c801b05f21b44127919503ba1d1c6c7932f074610041078db08747083c6d942f987820efc17c82c3880210346ec424f8062015c0fa83a3027a187c30c83c10046006c1df83c50da246543ba81dd0b2e363c2a4824f0e82438499781fd1b4907d638183ae80af04f401883c100ae0b0c51381f51426305450983c1077e0fdc36783e705f10b0e018805714420f041df8609027a0eb41618401081a376436886cf1bb637743b387811bbe1cec6f043ad8062015c51083c1077e182409e83cb0da21b3c9938dff0e761e0470142c387820efc6e984191bd21b443678deb1bda1d9c3c08def0e7637c202bc057075a0b0c1e083bf0c121e7c09e83b307961b44993874701310ece2b48968875b0b0c1c781f5075a15742b48956875b04f41e586d10d9e4c9c39d879685870f041df86090f3e1e944f081f5139e157460a405787820efc304805713b61e8c51782c30aba0eca161c3c1077e18241d38db680af04f4311861f0c32189c16183cb1b6e0eb426c805712520a544c043ad87960efc6eb83c5075a02643a385c70a390b0e2b48962827b04f416143cb87820efc98d43b383ea285a1d7c3bf078a4b8a1d6ca0d079227fa1d1ca051426156450441f58bc607d217ccdd305bb10646f442d98b820b1e1e183c50bc216aa161c3c1077e0b0c6eb8de707fe37d2161c3c1077e0b0c20584171f050b0e1e083bf1f1610147cb421d87820efc10e424f87820f1477c413d827a0f041df824e857b1074925424f849e374c2038dd4849f104c2008de4827b106c09e421d9ede3da42018f7684370f041df84df0add07d61e083c5233d075622f906683830e6c1b383b0837301fc22a4179897a253a0aac75f0bbe3f5a09fc4ed0c9904f61e083bf0842103c7c04057803641cc35a8c551b6e04f46ca80572566369c90c813f0406371a09fc3bf1bae0b1c3e68e010a4635f499384fd141904f61e08de70d6a))) (q (q (ReplayFast.packedGroup 6 0xb646ab83ab1a9a04cc64f8001197e019c68c863d0802010441b9059077e318427c85a70b3a147c303835321c632d409d8c08877f0c3c752809d1ac50eae16c83ab1aad019e16c8d57058e1d2c00d80351a5e0b646ab82c70c861d046b186630266327c0008cbf0ec61d842d185a71a9a152429583bf00ce2794424862b214a19bc66981ff00d2318402590ad196a0b941f043bf9a9a0b646ab8643026600d469782c70b3a169c2078c61009641a487c43ad8e821d2c6b1852b1a990d4e2d185a70c0e154c3a1854a80cf183c1f48cd300ce181c65a42d9800232fc1098cea806b000465f80351aae080416c40358266327c1638001197e0d242ce83530b4e19b43a38d6105ae0acc1d68d190a4a13f44ce868700690eb600d8c9f000232fc6b082b306a60d2416b87630ec216742d386430e9618ac6a6852109f626721d5c74b058d0b6685b8cd2858f33f400082c7197d0b4e0239056858f083c675413399d6000465f821103f6318487f8cd2825f04bc099821d8686067210dc4e90aea14720fac01b01863b8a0ded30517e62fe42ad8b06808706f431e80430f61055688a914a81a321b442a402d810a37ca011c5d90eb2139c2d785f5113223b443a878d0f1214cc19b84aa8037006c0fa80d08037086c01183c1005a006c1df8031058e0b4c2fc85f70cf605547eb8353069200042c28581043a18243a2874b05a205340ce42d38d760b6210ec0f913e20eb44e0421b83ea03442e08023043617847eb90990756246210dc1f501a21704018821b0bc23f5c2c281f501a2170407c83ab1381086e0fa80d10b8206c42f08fd704360eac4a4421b8c9607d601180f9120105e6476847c827f038c1cb900c827714c46b141358d36448a02bc3971da900a62f2861e804704d406881f5043a05e41fe80570a7e155407c8619005a008c00d83bf00520b4c31c863725ea131c4e489e1138a04ec2ea85f50436226c1ba80c710a621ac0cc81370a02163c23c869b04aa3f743a780951d7604fa263c13501a214fc26381b512d1131e01681f50c7204d406882d325ea05e41fe80570b0e18dc10e853f0aaa17542fa889911da06d42f2861f0ce9087629f80f9005a18e430841f5826a034429f817900ae03e40fa85150c2107d609a80d10a7e05e402b85790cf24aac28a82d303ea06d410dc0570aaa03e478441f580ae15544a784c70d0504d62f0817900ae1604016801b0b823f347eb834f211a045408981348303177c3ca41078c66041a0bcc0f90302034429f866b0ba608740bc81f50b2e16b42e686110c3e188c47b8871043617d2311c0f90cea06d44f0847d131107d6016801b1d22188c8a59221029a160c0fa462381f208740bc853f0ba6188c30c86110d6e1b644a289c512e2276c241869f0abe273c2f28d5f1fad0876269821c8db306d407c853f0c22174c0bc86830437155410d466b81f227040da8948830303e43118619005a006c01885850b02270476f85e1058e17044c590311f9a3f5c4b980c9051219ac35b8ce0826b0f041df813482f303e40bc81b503011aee2ce85a30c011a8672592d71ebd1a7606382508d2f137c8ef46858f3e4482341c94f1262120c4b14219a45607fc10c8f1c8cf7008c00d844b01211936477864d041e084c0fd8f0c8c9b19340fe92588cf317542e88a1a8ceb25a423e89368ce30e1c35e80d71f4919ae4f189730d3e27b2211c4090846374a09ac1351a36313c20b8d008cd316dc27381392115195e1c981aa87630d241d84653842207ec1098da88ca30004128464f9d1e3a7c1028d8c8c9b3bdc1008f2c80c30ffc030464ba13203422a0c3790a8119161c68fea8c734884963413b8276270231bc4bd0982278a317ceb30c4f3bbc1038e9c8c17378c3058df28c3f038c76e46118c2228bc3d289e08c231e8c3cf89da878702ac090421d87860efc10e460b8806382a28ad1610a2a452a304d02b1c590d5600083550692094a10ec5cb043916a60718eec8adf10446ea454d90ae227a2a0d22125c9148e1f384ae8a231e9491144ad9de63d840fd8f22864b1d0c8d741db872a179c0d591af05f602620c0c4bd1389034606880f913a903460ed89a9244228841af832503b626a406891c5141216dc4ae8181074a0c643b789b911ca45e443691631425060600d802d0052008c0ed89a906e225740d88925188627dc51091c5141216dc1af832501a215043b788e510da060429184ac830325740d889250a820c94288846b0b2e0dec1bf8181035915061ce8540864b0c9451086ed22c10c961ce83250a834a2429fc02d0046179c1cd8db503550c96192895d0362249429f829312fd14fe0ed89a906e23a44063859d033247ec7e8828d1329148e311861f0c32189c26f828d052626544bd80e308b3031c090432588b20f04011801b077e0c944f4809500190c964ae81b1124a076c4d491c5141216dc1af83250ee21a6c254c4df0db90c961af88eb10660c942544511803600b4014802312ba06c449281db13520dc462189f706be3a4429f897f144e44841c088eb106612a691683a888b31a244f480570e9648b479b41db8a22288415580d10c46186401680230036189c01485230952282438886f1029a076c24b86b713ee116473644a992ba148c955897f0b8e1444510839d063e14fc5139289070215042e785e51426) (ReplayFast.packedGroup 6 0x3d5c15984fb0c761b7c37b88c9205e02541fe844720ba3d024abc3871f890cd618b83350f4a26ea4a8c0190042009c06987450e961a0a4a7c3711885252e1b291210d3e3f1a10cc21924563a741068eee92930dd47ef494587ce3642327c64f143924de2d98fd92195231e2f087c323b51f262f084d50c011a861cb88c68c9f1a844ee879f13ad08460e381c50c9e08443e449338f462ac233cc6db0d1e1b720e8c1d10cf11f6e21687da92634bbc963492580e62492496c3fd0cb219fa494c04b088a4462492c0e9034649323bbc3790eed1c3e0d481a70b2e1c3a48ec0170026059a372c12905c605b40ac411f8dca42fc08f49198f461e7c58449179c6a126a2e1c4d909390c1619383048267170c09946e78aae1b9a161c40f05850af620a82bc8f8f0c5495e4769808e364a386c7c70e1916ee00b8768843716ec10d4691891a1a4248ac4351dc10ab61c18fca84cb0d8415641e784ce09920dfc1bf03cd242e92291f29207475c91a430587220c12353c3710d4d24062eb920e91fb0d948e1426f870e09ba477c3871f81151e2f38546917b47149844703861e3a5a312c70322c10e3e1c7828284fb43042848eec84bf097c45e837501f207240e28251018e09f44c28907036224ca13ec1c9122a071c1cb8fdf04fa334c36582071aad097e45e81c504be072434e42638196485a12fc25d0c4a18840e38021004e0dd417080e90d92098c729825f1e41231e3ae92c48d3b0dd434e48bd80ce25b445e828d120622c44b5462f838e18bc4628f0704023d6a462c1fb04263c72108c1c7038a193c0fd82111b412306188829d25a90e660e381c907310db6992836d0b9a06848f148bd85320a544b646c78d9a09fa1ccc3990d8d22ee2f081aa8c072384903457b8af6180a45cc29d02b514462d98510916f053c29a48b1838e07241cb88a0915317543c746a18f4a1e8c51542e18ebe0e6c7ef416b8b9a05aa16fc6a105be0b8473d42df85ca0b7c77b46a19e6a0b7c73f40ed838e071475980ed1e6d186e0e782871d65019e1c6806684c71ae4350826304c2391a1d8c8f108f904ce26891d280cf0ec430d4041838e0714020813319bd01060e381c50082019c65e48a7803200845b58094895b071c0e284ac8b7f081c6cb447588ea16fc78181ff1b792286071827a913f441474a462f838e071431748919d7a3cbc11b8e229077082474647c99b5e07fc77b462989b2049230dc36b1fbd17de77d82011e9d16fe10881fb1b55034e00c802b01a60fe40a68ee689e313c42df817102f639522dfc4f11afa05a46c244f182fe06240ba8d7287f3178476c40d3907616fc00c802b006216040a685850afa034c2fb890a81a717040ce8375004218841fc861b003243e40158fcd004e13c448e8091122e034c09c84d50f9113c62e0819d069218a401584f10c4a009c24b85e11d31210634f91648bef17842fb4711851220da2dfc83b11fa25042df895f206217dc2ef89650f423fe4496895f1272186c00c802b0c521c440a68951092e1bc44a592fb0d3e3ec22fbc5c10bba006401586291db217fc300814d09e217dc41ec349033920ee07585e10b82177400c802b0c523b64300814d1f9a13c40ce834906ea411c2d548378ea2416a3e6c71b0f3517de31280270bee435a2dfc5bf0b0200ac96347c98f921f3473584171ccd1f36202840b1cd11f266bc8d7707fe35ea2dfc5bf0021152e2a4854b0e26053c83247c78eba0de47ef47c38bbe4542363c6c704f91e6e14e92c08d331a943e1879b0b2e16847fe83470d311f0e1a1834d1ffa166c34c45178c46145a3dfc62b1dd91eee1618dd28f670a04943862a8f630a7c44847ab8eae16dc412458f88f6163c2804799872e42323cbc39701c6069a3c6c12b033911c62f384708f130e5c3a747878512416a3c2c5b5079212023bdc35321951dd60d692450c311da6012801f0d051d8e34d877a8eab178444a475182f220ba2f1c5e30f291d3e2f0908d003606aa39ac69b2281137626e860285bf0b8c16f8f0485c339fc1708e788e6725dc0e789a08e571de42cb87991fbe124a393c09f009a006a38ac1ad0e1f0d0c0cf470d8b7e17841bc819d1ca245fc84681ab013e006a380c72d23691bee03b90228dc71a3c33984aa8a171b8c285871083bf126c0ef80628dcf139c2e885348db3045483e46918d22028c233401b8036383a003c01b000d1aee00d91fc8d4f006c7cd468380364bfa33dc01b264119e600d92128ceb006c8f7466f80364bda2e2c01b0b8919ae00d92008cc7006c37d464b80364a0a182c01b060918f600d91ea8c6f006c454462b803647d2244c01b0911188e00d87348c33006c8dc44938036124a177c01b05dd184600d90fa8c1f006c8d6460980361c9a2fcc01b22f9169e00d915e8b13006c387453f80361a9a292c01b0e01147600d900e817b006c05e45098036142228ac01b20ed131e00d85888957006c315402f803600ba1f0d0210c3a119a1e0c5e30e561e521dfc4e70b6e422a1d6c5d507e10eae02583dc86a705e446f42d9808e01b409581671d6e0532163c05d081e432209dc001197104ce65c82011981019e10981fb199501060008207042632da01ac001197e0b1c01a8d2f05b2355c0998c9f00ce346431e83ab1a9a1004020883720b204ec66983ad0c1d04ee16380351a5e)) (q (ReplayFast.packedGroup 6 0x175c299887b0f6e3ae425b465783c60bb22efc22722790fe607c83f8898718244ec43f98bbe0fe44a14427877a0eec3ac85d911190fe61fc81830bbe273484c89bf0ab20edc1de873b0cae21dc43d886b109e14042da85b713b2182426184268caf060c2ef89cd0eea277c2ec83f9213226fc2ac83bd077214d40a781510bc2195a3bac73b07f2060c2ef89cd213226fc2ac83b7077a0ee41cd90c30e1a053c4ec85b70a0221a443a874f8bae14d239dc5c107f2177c09b8139237e26622d3c3bd0772169a1fcc5df01f20fe44e346578cae26ba399c9fd225e249a261c5df2132130c4df472790d21402307c60f111d1bde1db83bb0b72419c89046e3815611ea311c3bd0772188a2a3ceed05fa151a35dc0db0172125a2efc63d0bbd1a9e621863706e2268a2efc5df0b7a246c0d8894c8d470f7c10d418187e63ecc0c044c98992109a33dc375202602fc0ce80cd092518de1db83bd21961bc483145df8062177c31b85c10bc2259c30081b109c224aa2d3c5a70fcd060636181808cd7430c48591d71c75177e2ef857d226a198e883839b2186475c4634427876e0ee404184268c9f217443446378afa160431b8953036218f448f46378c2215542c0864b0c6e17042da85e10eb211a484c83b7077a0ee41dd84b90c9e215423d80ab1cea394409b88b3068614040d588691efe3e2467f87a1111a176450a464f876e0ef41dc884d10da140409b813902f646fc213899a8c9717042f085810eba3fa48a5917f0f5205348918691025d18de23486110972138447f863712c2410c31c46378bc20eec3d0920b0ce224bc31b89348c7b138430846399fd24bbc31c4637872e1e640d5862f8b820dd4809862b898e06722bbc3d90aed096e14f825a8c47169c43b85348c43239c42b84808c3321dc43585008b7b16f43e446118bc21704300460f8f6e12ba29dc3bd07721c6c29d44cf8b7a133a304c9c3229a244a2fdd129123d17e62f2901485f30be444f42a584520d1415282531fba013c015441d883a3e4c2028fa0883b10742088f888b8b08a495442698706078c14782688b4f0eec1de882488b71a24268845a8b131af47d2453f83ea439c05445258bc2147616781aa825f04bc2d5451786f24c3a284c02b029a02fc97344fb853a446a26ec0e304fd09f644488d48033006413e44c780321c9a256c0190a2d12ae00c86e2892700643c4448980321d3a1ccc0190f7d0cd600c877483eb00640fa401b8032006a003c019000d0c3600c86ba860b006435342ff803219ea17ac0190b890b8600c866a85bf006433142cf8032192a159c01906090a0e00c863c84bf006431b4211803218aa107c019091107fe00c862283f7006430c41cb8032124a0e4c0190c21071e00c860e838b00643044165803217e2094c0190b4d03b600c858881a7006429f40bd8032149205cc0190a39019e00c80bc80830064284403f8032131a017c019095500ae00c802e804f117c48040218b2e06aa00cc0212296008400c802b004e18940a64027a442008603381c7038a00fc01080270082080c1078e9c8083071c0e28ebf03f63c42013c1c7038a0084326803f074e250434488c9137a08440438203041e3622010c03f0172009c01080ed04be0a544588910804302e41cb8020804f00fc14983a704bd00862e080d3064e188400c81c90042009c33791e50b4601043a586cf0bf503b61cc864e817300fc0e481c501720a64149828d12d61a7448340b9930a072401f828f12220714143869d12d902762708122807f00fc0e381c5013a03b432680b90c9e47fc1fb839b05061a243678129066a084435190c282531884010900913a226f44e584c11e8502e604e81c7038a19344a88030813b00fc0e381c5017204a404e90c30c9e17842e080310c021d2c4539038813b02741964129838e072c19391ff0726034c186864f0e8218ba05cc1c7004200ac0e28db501720c9c17a82fb02ca034c3278ceb1d6618bc9288f6312921d2c71587331eae047e2958f4c817300ac010803f1b6a40cc196809d0306193a04ec2c905560c3c0e38021038a3acc783862f24a20274256863b0e96440c223843b1ec63d5c1fe8f411e9a13dc05c403f804200ac01f811f0252193c8ff82e106860bfa094c11f004200ac0698129064e059c0c1c57d006104a606981cb038a0dc4167411f807e047c0e281c7207204a400c80210306023c26e8094830700fc861864e8253071c0e2864d003200843a180950b0a1bda08fc03f038e071408f874b0e8a1cfc16a830905be034c4d689391375047e0e381c5025239847538efd1cfa07fc0fe8db71e5623243a383fd088e10ec7a98f3b1e8a047c3a08f548253071c00c8021038a04a472b8e5d03fe35d43448094825300fc0e281831ce20acc09484758e8e3aba094c16f02521d040e281c71d1a019446c8eb10cca1b7c87242b3838a39c40b78e9f0e760b5475782b109f5060e01f818305661cec0b781851cf50ace0e282d508ea0acc27dc0d309f51cee0e3873b06120b7c49e49398f4a26d223ac1c71e0607f47994183838e07144ae818312721d1c23a49398dda0acc0e581c512720dc416b418382de060c6bf495d8d12232600c802101291bde8d7864e89f7265c4d587a5134900fe0e38019004207147318eb30c5e03b4928803f0e8e1d043a584ad1ec6) (ReplayFast.packedGroup 6 0xfc61fc895b0ba20edc1de83b907760fc497988770f6a23cc2a389670eb201d41d988250f3e250c6898961264a44a48ba454787f2256c1dc83bd07e24bcc43b85d1076e0eec1da89610eae20946948d130a8e35221f8c3f112c217ec30483b512cd18261fc895b0ba21d641bc85cd076e0ef41dd912322c23c7c376895309fe21a40cf888d092a345a2fdc3f112c20de41fc895b076a259c3d1871b12863ef449f43f187f2256c1f885a78f4a1e7c4a18513a1b6259a1f8c3f112ce430c0a7839b07f2256c2e883bd07720eec29a887b0f6e179c8e881ad0d72035425b43f187f2256c1db83bd07721c6c49f83f112a618dc49d8371064e092c0a786e710ee21ac28084ff026e1bb485e43f187f2256c2e88e7312860c0e1fc895b036e23fc955892f02d215441f8894c82d303cc1c985c7034e06b40ae85a103ea14fc13440f381be459a03ac5d1077a0ee497985a70f6a0cdc8a7402186622232003c1690ba217ec0798151000e06d40a789c7135e430c1c989df034e008403a89d90366244c95580df01b615444b780b913861dd4241407586f2452c0fd807700d6144a010c6250f3e2762003c14f109a053c010836b02a2440403a80071f7a26ca010c36b009a067c1c6802080eb053c00f807700ea01ac289814d060626ca289c171076e0ee46e985131bcd17ee07c85fb02d20ee41de85d10a6a21ec3db887710a618222a3c42b0a8d18260d981b50bda17cc30489d90f3e277c8e587a88c130edc1dd8fe90dc618222fdc0f302d20ee41de85d10a6a1ed444e88f310ee238442983b7077606cc0da86191fd202ac2fd86090b62222424045fb8c4644bc2fd462387720ef42e885350f6a23cc31489f312363fa48a580bb01720ed406f91670c4518a67f480ab0b9a0ee41de85d10a6a21dc42983b7077616c439a84808c33174430c89c713b2244c8e285b3255626642fa896f06c612e4890877113861a6c62180c90aa20d0c85c81ac8c33174431485f50c32247c89784bd13e518a62d885b30e65186626485e70b8e3fc4867836b071a181429484b90c3207d406f81a722ce46a4091462394023b944d8461992563b947de890e8b93179c264453b8aa23bb20b4c0f307f2281c0b4873b144909a605c90f682d30fe40b48625143d070e2ec83850e36054429d8315053a41aa0b4c3f9238a269c2e381690386274c3d087c7136e0e4c1348923092e05240a28551034e06b48b382cf0b4214fa2a8c0df0d7509a61fc862903870fe40b48fb712fa171c7f890cf225e030449180b9038621ec403836b07f200cc7de8993136e035c1138268838717641fc83bd077214d4299814f02a21c4c88089b700ea0ca4184416987f2171c1db83b9077627e42dc81691246154425f81b113a63fc4055847b10a2109c6838cff0386340a0b4c5b907f247144d383630bb20edc1de83b907764aac4be869f0b92274c1c087a1063e448446f88e511ce23ac43a8427101e215c4198535067612041d48169046e0ad22e4c5c7076e0ef41dc83bb1fe2433c1c680ab0176120405c885101be21d445b81a68aa30fe44fc85b90bb2171c1db83bd07720eec07584bf0362274c7f890cf0156144c23d885110ea109c29a8d311a3a05c444f84e289930dac1c6833481e70fe41de83b90f7e1d642ec80f30aa2172450f85b7111e27e445889230f12165c30c81b113a60e340d5814f0a6a188c43d88a7109e13244f348b187f2223c4fc85c9143e16dc45885970b3a231c4d391650c6e1a7c3d0897d11934aec4e948c789e609dc1db83bd06e2387c45e907f118e21a4280813705ae06641a583510176491433748c78bb20ef41dc8875084e14d40b888a6916316dc1fc83b7077a0eec748897d0d3e45944d38371237e067c09b80ab0a020344240488f87f2172450f85cb0f12248c8978c4313a60dc43d08669134d1e261fc85c9143e16dc2ec84f30a520edc1de83b90c3206c44e990cf026e14044348875084e14d4453814f0b0e440437d8d1c8b930de42e684f31fd212542e491728c5306c44e9455187f203cc3df84f30a520edc1dc8629111e1e247c18dd700e215442da85b713f2287c1bc8c4324811e2629484f3111e17643ac83f9076e0ef445888c7143e16dc3c448c78a5213cc1db83b91ba60fe444785cd06f2452c8bf88cb1b8205cc3118d810b6a01ec09589f905060532458c52907f213cc44785510b6a16dc4fc8a1f0a520fe41db858708960ee421c8f81229a248c0878f38911f0fe41db83b91a0e33fc62484390b0d18a63df888f0b6a18a2447c5d90c330edc1de83b902e205ec30c85348c5303cc1fc807f13f2223c0418923019218a2447c0f307f227e44f384d10102248c621849d06e2269c1fc869b0d62459450f40f38f7e13cc29483f9076e0ee444780f31a0e33fc2c3843911623122079c7bf111e13cc29483f90772231c2c38d1d01e622c462948c78f7e223c1dc88a7116316bc1db83bd077205c40bd86190dcd229e44f8d1d088a313244fc42b085e314a447c5af0aa317643ac83b7077a1e22079c07101e615423c4c4270c4621a43c448898d36244c063912312de1a7c4ec484d871a008486747e790d644523dfc3f90e7628940da80f913bd1ea677680d507720eec2e884b68f1305a42804775898a12f4489849713851cee1fb86b9235e1c4c1de83b90776))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55492d819d0a3e066c383834306920f6428581ab014605920aac5e509d205140a480b32302059401583ed0bf102ce2f284e90b8e06a40d6871502ca0d3c88540098f3e001c0aa894d02f20024497800f8d3e1bda004c00702f205544a6807511fe1e7c2d983b7001e00241de860d07720eec11a83752556031c0cc8953026e158c4a381bb10a221a423d84790a0a02cc34d87c5115e137c344911d0242049436b8f8d233a3e620ddc8ed005211f449a417982aa12f44a6415580ea23fc2f7879f225e250c1c08c4306860eec2f28029035a24d406a858880eb06dc07c8942800f001c17784b702aa18640bc81bb11fe16cc3cf85d50bca06dc4a1838d049e132492280d512a601d449d8283129a132c2fa889910ba18da0ddc1bb066e24bc1d6c3751ffd0cde0dd8497129a1e7c1d641bb8f3e17543ac81370a8e015431489530e7606ec434833711da1e3c01486bd126918a62e3814507f5151e09b854712a6171c0a2814907f7179419881a907f61c522a3c5b3076e1cec0dd886b1a0e226c2fa857f0982251a0bcc6190a8e1e7c2ea81b30c5a17941c6824f099206ac48f815f00ea24343148137028e1cec108886902f22422314c5e5071a4914264891f00ea2434141891b0b6618a2316c62d21e6030c37c462d8c5a013437cc0bb061918b609b912f0f3e3fc42cb85c70df227cc1c6824f005218b492280db05c11be67f885c70b2e04dc3cf83bb22f20e341278029248a035406d82e10c5a26cc4c683850d7a12f47d2462d80ea1cec4c1817910d1151e3cf86190efe18b403a81b50366266448985e506e213bc62189c30a8e067c0cc859b028e1efa2a3c5b30156031c2a3896e8c5b18b4327c1b5138d18b63ac85b30f3e18642ea83bd077606d40d991c5122626648bc802925560d8c4d7898712de0e1414e82270c5a15e46a546198f3e17542a689f50c32268c03a8a030b8e25540d98921097a3a4424189788c3317543cf854d13ea471450185b3076e0eec30c84bd0bea226c429886b08f61be439d4619939a06d44aa454d92aa15340d989208a9b44bc0da89cc898715342fa44ab9fd202ac8a583b7077a0eec8b0912301f61a6c68b861882ab03e425b815513b206d44b0415585de12dc0aa85070f4617541db83bb0c9e130c2d885f51136214c255464f897a130e0da894c82ab12dc26189c3097a055431289c6898711a44a184b70366130a25bc2ef000e0fe450884b712b518861fc80ab018e1cd431044b787f20edc1dd87a9143e1e244e9836b0fce25f42f2824f071a132406a81ab140e057c2db84b71246193c0ce90f30b9602ac4fc869f09022154436873b02723e544d3464f8b6e0fe41db83bb026e131c39d8ff310de27e442b869f015e120225bc3f90992281c1c6924507720eec30f81f5132643cc2ed86bd026e12dc327873a8fcf0fe4464878987f21ea450f87a103621e2449185e50c3e264c388897d06ea4aac0638e91140e06642cd8075134e050c92187bf866217ec0d68165069a02a2388c35f0f421c423d4c3f9076e1d742e6914b1fd245fc35389d30362248c8a690070176179430f8165035225f44c9833105121af40a2812f22ea09cc79f478987f20c648bc89b68eeb0fe418f895a83770ef41dd85b703761cee1db83bd0b6e140239ac69f12f91be605591328d4f1794127838d1fd2452c27fc4c703550fee05d816485df001c17784ff07f60f4486d89cc87f70fec307c3d114290fee1fc86f907f60f4450843fb8eae0ef41dc83bb0b661e9435390c3235e0fdc1fd86b90ba612f4696860e8d4f1e942d983d113ea248429d86a714051be61fc81b70c8f06c44ad44ff800e0bbc5168a190df2280427f8647125513fe1fc8a250b6613fc4ef83f9144a0edc1de85e5071a093c26481ab248a0354507815f03ea12f431b90f30fce217a399d12105123f3a37cc3f9144a191c495912f12ce06d44ef46478c8e259a371c5e50991191e1fc81b3144913fe27f896689df13bc0af8143215d13fe1fc81b514490bbe27f912305de1ac450042ef89fe0bbc28389f485df0de478f916122461734177912d22e905562d883b707760554255d2db08f505561db83bd10aa21b40aa42ef8df2191c1db83b9078212ac17786cb1f063c4c7c288cb04163d9227fc46907f20edc1de83bb224618948b081290d361824376873309fe21bc42b8479097a28443718a248e67280c50786e38d860f0235dc6bd08fa218c25b463787720eec2e984b08c5312f41db83bb0bea120c44d890510a60dd48a1847a8c430edc1dd86212595188e1fc85b30b7227e230cc88d10a21202304c3f907e2281c2da89f88bf70cc438745a79ef211f22a3c3b707761a7c240885711ce448434287a513bd0fc62d785b113e50cc606f80db00550c0e1cb8211034d01d62db8636800f0fe4003895b00ea16bc2d989530c4a258203ac3f912b6174429483bd07720fc438992f300ea259c2a389610b4e0eec1de88770eae20941cd85e706760cc419b887f103e238438990c3029e49142fd8953238a132449d8943112e0c0c49f45fb8ede1bb40a787130c6e24ec396893f23ae2474175830f0d05151e1bc83f912b60ee41de83f10e264bcc43b886b076e458437684ff1e3e254a03ac3f912b60ee41de83f10e264bcc3da88f30eb201d41d9879f128625848b0873d0131) (ReplayFast.packedGroup 6 0x2a3c54b80311db244842dc8555153e23943788139079245721dec0f9150a1e841a585c106e246fc7288147077a3edc05f849314be2a5c8e28a9f01f22a141a59099151e22f41e4828d1e810ef62e087c906e239442e091bf028e0eec8f0890320a50eee1c98525013e42321dcc6f1053a0c448248137240606621dbcecd1c850e3e0e482a486972a9c07c8a85036a2902186c0d505df1af425e8fae8397078c18b81c3851a3bda069c0d30db906ee325803082f304c403c81668297051480540d18eba49dc8ca83730e0a16642cb86ab0d4a1cac0e5834b0dd61e5436180ec805f1cbc392802e80eb08bc16740098d7e1a62003c3f90012052c50380d11fd2287c2db80f913a60d7c003819b20aa06642cb89f906860dd41b881ad12fa269c06a869f02f21bc43ba8773015e237c49188010c3e264c1bf82890e22089c13691cb1449001e1fc800901f2274c0688fe9143e052c5038007026e01d41a1834d0736067c51285970b360bbc3d089a70286051c4ad830d0ab6068c50880a902c901d609b83f9001203e44e9814b140e03447f48a1f0b6e06ec03a89a706e2050c0a3819f12b6165c0d681b10662248a0ddc3f9001203e44e980d11fd2287c3d081bb144a179c86191ff248a40ca068c3f90012052c5038007038603444e983b9071a179427f824e81a3070c09b80ab07f200240a5895b01a200241fc814b140e001c2ad8a110b6e06c40dd8923019218844fc430d871e06a2068ca1f07f2002450383b7077a0eec8b091230dda1a6c35889f90c121204068850485df16dc3d0807483870fe4004814b140e452c50f85b705de27e42e58497219e06748df892313a60d0c4d381c300ea04e44ad42ef80120fe48a58a1f0156052c503817912fa031c49182ef07f2002405f80cd000e0c341dcca110ab6256a0bcc5b707f20edc1dd869f0902216c42b87ff11ce44847d186f1134e3e544e991550f4205e20a5c3f900120edc1dd85c70c4a287c0a590cf13a60ee449192ab0336125c4be80ab13f2188c34f862109021e8442d8a250ffe16a48aa899287730fe400485c70296433c177c64713a5070e07583f90f4228948d9927482f328948d98992829700241fc80070772256c0bc81c302963bb451241c3832a131c0fd807700d605d40c48d8282970fe40048179032a052c4d3895b029205143128a1f000e15541b58a11038626dc177838f22ce05a40608509124627e4905897c871f176c1fc83b90776035410886bb13250dae0ca81490166131c0fd80770bf10bbe1fc87a11f7a274a0bcc3f90012171c0bc8ff113a505e61fc8009029205140bc838106fe28941cc899282f30fe4004895b029205142e3817905de28420bcc3f9001205e44fc895b0296269c18f80070aaa0edc1dc856113ce0f4c1c785a508c2118c16f80b906d60fbc7b28e870e7a14bc7c3438f89a2413a1b5c3f90012256c0a589a7063e0e740a483b7077202e4167807b065a3d921a7c2cf034d0cde2f28165035d05e61fc80090c4a287c2e381790d3e3ed44be417980120fe40bc8a1107f200244ad8149028a171c177c3fb0362248a0ddc3f90f420f44512417980120fe43128a1f0b72052c4d3895b029205142eb81bb144a1e840e18179136e12fc491833102d106ee2eb83f9077a0ee48d791ff0e2626dc0a8887d0f35055634484a88013001c004815505de0cdc1b581b30376254c2b189470d4e0d3c3d1838e83770f642b281ba87b3254c2af8a02866f05540048007066e0dae505856512c10cde1778155000e0cdc1b5438f876e0ee4283812922ea0fac7c44337866e0d3c3d185d50eb245341f881b5095625321b5c91f0aca23fa1a7c9c70aca250a19bd0071fd202ac8a5813706f217348a092210d360e2c7de83370aca267c4d989752272263219bc935127624fc89c892e85df0554004800705de0d3c50785630aae27bc50c833707d604a21a7c007001205541da82ee866f448c1db83b91fd212542f88f8881830304067802a85df28b450585570c1d055600480070c4a055450a855f12c105562aa80a313d615a44b0400f8b8e058c0b280b90aed00260038009001e055417785650abe283c1c78a0285df259c4a9838f0377155c4aa4155801e05544b389530aae0f444aa41558aca193a007c5f10eca003c28985550ad2157c2e48154801f1d942aa85ef001e15a42af81b5137e028c4e6400f92ce250c0db88ff255614ec497800f129905564f780a3143100661cd801880eb0edc1de86f1219641842824009800e00240aa81bb0aae157c3cf8953129a17bc007892f255601d447f41bb82aa15742ab855f037623fc0db82ef1fe6250a177c1550abe15742ab81bb11fe06dc2f78fb70b961e7c2d98555076e0ee41dd80cf0182254c4a18947125e0dac86784c907a60d9430280b90b3e4cac33886ed126a1dbc18188df00f633fc21341bb98860d0c0648953128e154426992a7209d05560aa854d13e905563cf85ef001e25e42d983b70776055423d80ab1f6a171c501856512a905563cf85ef001e25e442888ed02aa248407c81b7139905e61db83bd077611e442b88e706661dc20aace910b2e187c23e89908013001c2aa80090ad205542b2879f077645e44d98385036a06cc2f789c7123e093c01480d50b1226320aac6e30eca028c0da89be814717948e284e90b8e)) (q (ReplayFast.packedGroup 6 0x6b40d4859b06861cd60b28199008e046a397c361044e117c89e838f10be203442982b5046e08e47214725836645e45458bcb16fa300c2e9870d0e4a2eac3238bf7255615e45a880a3090615a45f2472583662a2c386917917960e0c60185e50be21b8c1b18725018602ec063816516a206a40d5822701be0d0c38881fb17ed1c963928bf70b8e43dc38a872b82920514198472586c60a7418a83830de204e438882b9044a089c4078b5111ca0dd47d687728e1b1794277870d018602ec198872382ca06a2388c7570de20c5414e813922551c362f284ef0d4a17ec0b283310b351c268bc85e516022b345778b0916160e0c22f85d30f3e1af43c7867105de23c451c80d511c206b40d491210686057c0b18ab903ea13d4325819916060b848658ade8e0f3fa41bc85cd07f649dc78f802112610ebe1d7847c8e032fdc3238baa8d4b0dc40a3819887f717943ae91230b9a3fa48bf8691025e0fea34cc5e5004206b41a186f90d32171c059801523c51a6634c86a5262a06d45188a33147a0d4c34246f98dee06d45408a8915164c3452646f7948a291c518930d147917de25e8a808b3706b41a6859b0e2907ae11481ea854f128488882f70a9d094e1538062843f07dc4148252840b087c1028f1c871f174c7f742a7a5e217da0f5c1eb06ae0a9c0f6838e859b0b3412a427784ee384217cc2f91d4e3bf41008f5084af4ad412b43e39e0e3d6c1008eb2842f012c1f141fd80c61bdc10b81fd1e311bde7b882011e15194e04086528d9316cc2d88b1e8cf31b6c33c86c88ca740e42dfc6530b7e3622325c22b0c951bae5f6879f17dd1b8e5d5879f17511afe5e18bc107922efa35dc7090d0e1d4a359c84304a91a8611486a08d63095c12a80530a291a5634a80a708cd096e193825a8d4f12f451e46a5948e15945524699948a1594551467b8b321f2a231c463017119de14c828f16f9198e06b8b7c88cb00043c5402f88ca00ba2b7cdf7057a15bc7c0464f870218de1c393008c17182c57e831115d9115e81a804708ad182e18c831f17390f861f085aa883b1074305459b8b3602a20a6c60d202e05320b5c015029a05aa2d2c0bf0b490f062d783c08c5f0d3492285148c3317941cb81ad0356057c10843c18b62306a1dcc1e305cd0afe2e984bd126d00862f2837500420e5c11481ad035603940b280cd25a6066212cc38705dd008607c8637004209640da87a307a2291a12cc25907a22a2a12cc77f0a1e18a2010c6371f6e0dd48bc85e5004206d45198a3d146e16c431780d50c32291c3af839b076a430c9228a45077228d449292030ba612f422f8199057e096434d92cb11be217425986b907810ee61cd8335147e0ed41dc8a448c5f45e451b83750bca06b40d4862f069a057c0b18a3f0c9600ac8bf80cd248629140cc8a350de204dc14e8311209118661bf8fb7061a28f227ac3750b8e15e47da836b033900867db837522f2179451c8a73150216c4327861915161d7c1cd83b52186491419a8a8915061d5c323856514ce480c4928199057e174c25e845f04b217d434d88991136214c47084790ed61dc427a80208c3328e432780d514b645e453983831f6e1dfc30c464fa2f229cc2f281ad035218bc1a68a830c9605948bf92431512191c533464b817e02a42cd8fb48c8f0c5445c463981aa186231bc1b7036618dc31c83d1161518e60d9850f123118de0d981b7159a3edc58083d107de2c2a317d1b7016518b61f78b008c5318a43d289328c532a2c3cf8a888c470a345324621851a295a30cca5b15160bbc540460f897a130e2618e42834315dc2e684ab264a06842f741ff83fe1c8a306c01f00260532304cb2f0aca30a22fcc025025a22fa255c577037612aa2e2c3970e1905e60bc827a895712ac0ad44ed86ee1acc2e284ec8bdf189431c45c9826a390a2d2c0cd0055052e275814a80730c9c01c44ab895606dc0d98b048b1748dc47945898b6e16e460b447b879211ea254c381095115de2bb8b2d02b603e40d88bfa8aef0fac2bb815b099216242de8b1a8b1316243d08b2f0e02198a2c4c5c124162b048098375008602fc066819d15aa12241cd83ef165d15de26481b102b515363b0903c8087170433d4007800e010a0dfc007037d151e00390a08a7708ac167452f86ea0ef2145c22705160912289c28b044e23f2285c4510a0b19dc72d44ff85e622cc73a44c987d617040ad85e101f213241cb87550f3206ac072862f060a2d2c5d286110972135476c8be917e202bc22f86f11d2513261f580f90bc217040ad8b770c2212e426d84d517be2fa422f85b922262d2c1ba8fb5077a02ac3318bfd05d2217c4298ed908f60f245f844b786e20ef21f5c15b01f20fac255cb2b03622fe222dc3d30b06116a132c8e10eae4b2c3b6858b04c90fae07c815b07d606dc58244a986fe2e4a249c3830f35109e1148375072e46f48ee8fd5038e0a043d980e701ca48342ce830487f3033c13443f1a41a1fbc0b343ef85d2218c23e43ed81ce07ea1f5c1b302b50f663cf87a517f90d2e89f81f100f244020adc15b03760d2a0adcaa90696056c331834b0e02056a1dec5c11ca2067402683ba82b703e45428aab0f420d2c52085c10bc20ef4535831f07b229441ba9013033a01341dd8a77053a056c76c8a9e87b303e454287a1069617042f090990f92) (ReplayFast.packedGroup 6 0x48ca152c50f0abe2a241528a67084e1c6452d42a58b62157c3e3836314e60a9c38c8a5b03d617d434d8ff683d708a41c983751fba0d5405f81eb06ae09ec07382a4865f0c6c1dc40c58e36031215fc0e30ded095600380f90e4609542af91770b6212f42fa889b10a60afc1978fe901561722197cc03087e2d441ba80c725563a440cc832f0b2e1cac921814306610afe1c982bf18061d741bc91230a823fa48a5902701c2054a15fc0f3087e2d441ba80c725561bdc0cc8bf701b60b8415f8baa84ab001c07c87230abe45dc2d8841d01c6187c3cb86f70b2e24747488549097a17d444c889b11da23847728254883b001c07c87230abe45dc2d8841d0e4a448c7f4869b0156183a392c55f0e4a157c1ba80c71d2206642cb872b01be036c170871916d21f1c5b2472b83521a768d4811a883b0e4c20e875d06f204a4803869c883b001c07c87230abe45dc39286f701b603cc1c98375018e4aac74881990b2e0b840d5908702ba011c02a86b1024a1b4426f90230e3210745b847258e322dec21f8b368def0e4c0d681a70b2e1bda391d17717fa1c8c5bb80e30c3e1e5c2cb86f7123a3a442a48b4b17f6448434f843f11ce15a442b8bdf0787390c26f83c28e4717a438c847d037a23c431292ab11c2495a38cc5b10e2f12f41d74709897a1c1e38d802287170e2c1a380e325021e5a2a4c3790a911bde079816902ba07d47e6811b008e066a364c37924423c7c22bd17f08ad1a762a0914b0d3318742fc4549a4423c7c22bd0872295001e22b8549000e2c0434c81b71479001e0da80068c6f0d741ad8b3a800f115c2a48007036600a454045498066001a22bc457000e456c2a480f90e0e246431b8b0a8a931a640108457000e456c07c8517836617bc31444cb89962d443d28b6289971e8c3cf8b4e88af1a7434c84cb07a2115a258ca31036e2ae222bc5e5000e0e5c0d680d50c32005c00a92450d32008434e85b10d9206dc5188a470a2e174c22f8a450dee1a7c890855511be239c476885d10ae0ecc2588e4320a21c4c1f284010156152451d86a504d21664344845703351b261cb81ad0d92145c07c87019472482c58446c981f22ae234ec3d1036a12f40038619002a0e5c2f281ab03661a64010917f01f21be42b49315001e29fa34cc5e50c3e001a334c66911811a06538879f14dd07be1c8906e83db07bc13f40e186f2173409486c50d0207b413f86db022a067a06ec0dd01c200aa1dbc69f076d19e61c181e325d919a632b88108ac7158c49b400781f2001a32bc8571c85139627285028997132c353452589be14922fbc31b0cad16be1c38759259d152e0e7823e87830f043128c248a4b1a240aa918d0cf111968438198854f13142fb41f3854e07ca1c7c4bd071d0b2e165846489e30e4c29244ed8ab619a2186c38506190dde90c84ec861701ac18542ad87360ab20f3c75903cd008e2ab8022861b05443e64191872e1eca051c3770ef9001e0c8800701460c340da84c11619028e0c88007061a1c1c2f981b7036a2b4458f8a3d0e1a2b8c2bf80a307a22c643bd8b208323001c0c883e1897a13045ed41918e0e064400342efa2422ae20c8d1790be613142fb82ef0afe12f45f68bc10e1a028c0c840bd86e602f43bc430d897a001a177c4bd16010ade5fb879f17e909565e49121168100d62d885af1631001e00381b5036e17948bc87070d9218dc1e88ec305de2b645688adb14662b2c2e9870d15920c4414e825515a613a42e385790166028c2a580df01b600d41f0425586be0afc37890cb2092239447384f9101e215c82888a3056e1a6c34f80ab039a095455942ef87a2001c0da87070c6e45e40db82ef147a2c845798b1f0e1a11f457188f111f20c444708833219611e458c92ab15790bbe003917907a23b0c0da87070c6e1b240db82ef148e0c3434c42efa2f2179438684f105de02cc06f80db03f609a41a180c30c7305940d542ef8e1a45e42f282ef01aa06b40d4834302be058c0fa859b0e690bbe31c82ef0c1518e61b582ef15fa2bb45948ac70de20a741ba80c722624122278cafb15d62cd4188835b053a0bbc23e80d511e623e40d4881b1066053c27846378f461e941e88b3489e33f2482d447986ba1e1a1b5c35f0e650cbe5e58701180509c6023811c83cb019c09040b38b8e179405980c30e2906465d0864717cd001e8bc870725f20f4438481b3000e2dcc5e08a8117de1bac5f6847d0e1a174c47b8ba110e2191c2fa8be70aaa15a40518bda800f1c1c1e88709036645e497c87250c6e001c0c886390d3106468bc83d10e4a18dc2ea81e5255615e4051819116f62cdc5b885690905079638691790c6e17540c88b7b16ea064c5b2419188be179435e8fa50322035406180bb0e45064e2b289368323179422f86bd1f4a035439d40078e0e4be43848725036618a400385790322030c05d836b0166059408984f0832343dc3958760800f45e43cf8bc90c521c345d4829d062a2dec35e86370baa17945fa8139000e030c05d80c702ca2d3c0d480d50e5d001e3cf86290e1a2ea45fa813922f22f2414e831516f61af422f86370baa1d6497c876101aa0e3c397885f10ca1edc5a7880911ea1e4438c8717000e0cbc0f18270800f214c406829d056a073434e8255044a1a6c3d682710d1a11e40c8819303ca001a3b0c5e50e77))) (q (q (ReplayFast.packedGroup 6 0x2fba140c13104f348840038019036a07ec28785ef0e3219145e087c7174107ee3228be8826306d400c813103b703e45f741318032001c2ea81db036647140fd8f9517da2a045f383b9168e0d94098926b1781094e47987b5060d04c614f8327026203cc4788603050104c615f813083f73e545f441db8032001c0d981db03f603e45d041fb8f8e07ec07c8bc083f739cc5f68a8109da05a45f341db81f22fa2098c47d16e500660da801880af139c32885028033015c1da805703b600648d7871307ee1ae48d985e707361d7c2d880070be23bb4861924501aa1a540a791ff06d236d448591d7123a04c41f885c704ea19bc1ab835903f60e3c430881b0f6a45ec5ba8bc309262e8a0fdcb7716962fec5d28bc517e20e0c113871083b7001c00c91af07ee4aec0e08eed2186076c04c8279123a1d0c3a081d70be20be20b5c3e7177d03b625686c318ee0bd4076854d1c6205ac1194057803203e402b92210d32001c00c825301f2015c91084650abe132c1b891770b6217a48e282b709ce07ec1788c030eae1a7c19780e30c3e1e5c2cb91d708be12f48df819f060a46a4055807902461f5436384df0b0e350a197c007003203e402b922103f60bc45be80070032094c07c8057244211940fd82f11796132c601869f0eae471415b91770682165c1a280ab065d0d161b886a50a760662197c4bd08be054427385b11c861f54428833b102e0cba1a0c4bd08be300c34f83650eae471415b84e706e216c40cf80ab0faa0cec29b42f188ca471415b84e722ee16c43ac879f179205441c2871b22f621dc43d887f0f6a1edc40f88f325ba1ae422f847f0d7a20945bd833b05e209fa0fdc01904a603e402b9221238a0adc003846509960dc48bb85b1053e0c9c20e80f308be12f40fd8c0305021bb47d18e9311ca02ac436926f03310a061b892a10b761a0c0fa8331033e165c2cd405784a603e400c80570a2d04a60a8871b060d015e1a2825301f200642d8800700ae1d741bc812922464584312914b1fd245fc2a0861d0d361bb49828137015615243cb85f906f60d041408bfd0cae2fda1a0c5b1174a2e8c328916285031d642d882811c86214442a881710da0c342f5428196962f145f88b7706c20c542ca4057a2ee132c23286e300ae300c34f828122ca2fda140c4bd0b8e45dc265846500ae2f2c14e8c030d3e0d8426e8343068e117c1a080e30c3e0a042d7859f0d721b0436280ab032a0b7c721852110a2160c2c84341a2ee132c232805717960a740a88c030d3e1d5c1b0855f16fa0e0c113852517ca0f9c2d780ab0682390a2d7d0f702920514198869d0bf513762e38c030d3e2f2c23291770c0a067c0ce81f50156037c29b8b7d0f2e46a403c845f1c86048c26e885109be1ae42c8c85d0a462f9229bcc030d3e1d5c2d88383044e0a1c3fa434190a221d441085910a69015e1b0855f0eb21e7c5e48151062a0c3414e83850e36206440e881b144621e435c85370b2216bc1a08b7b044a015a1a2c253068a17bc38cc1290c3a0de43ae8393057e452c2fc8540868b006407c86e3068a1a660d98628868b006412980f90996001c34c8169056e0d144208c02868b0afc12980f9003212f422f84cb000e45dc0fdc79f16f60e1c11386bd050e44f406a86f682d303cc0b480db03f609a405c8345018607d4167904088ff0354071847f071d1a661c981a108ca1d741bc81292296150407086988e0b3fd41834657a5a2194632b886e8bd74b445e14595853a089c895446f86e61c148ca8327053e4982129c50f00324aec2f885eb0be606cc2d880070bd218a42328375018e4aac1dc8e9103320adc3718597026e139c30f82530b0e22cc3288c0317ca1d5c8b2860f079221b46838e2708de1652328c4e70b621e7c5bd8be30ca20f243934253818e137c34481550d2e1164092805f2562094a307c6f125a10ee61ba80c70772183a0e4c39306ea0722328c79f10ba205c1868bc90dee035435e838e88ff1af45bd42b586de0e4c193829f217a4a84168822d03a60b2c0e282b488cb0f645fd41ff801207fc3558ffc87e30dd40638718803306d400c4369a36644920f5c3750ca100660d981eb076a07ac776800700320da41f8855f0ba203542d8872287e3179c1cd92451dda16c42f4815b16962fec06d869f2242239c22f84bd087e215c23f81bd015609a21b4d0db03d500660f5875f000e0da400c839b0bce430c92283f12186179c1cd800723fe205200cc1eb24860dbc063801903310da61b481eb000e0dd423284ab14ce0e6c2f383b5066a2a24397c4ed150511961ba81eb000e031c95581990c1a430c23280190e4b04ac02386b1024a1abc35486cd09591c8e25e85f5113221748e5838e8e33430c776891d0082066237cc61d23c90cbe1c1832e837f06fc17646518736179c19a4465818e0dd486192ab123a11921b4c36903d706d40f541ef845e07ba307d2431d2206642e4c5970a77050c198872a883b038c30f80f30f2e165c2d0815d0a7e0c121dcc0c706ea490c7da819901e616740a1851523910d561b782290ca23f4203ac07523910ad629d824a84ab0d6c14981cf254a0ce415a41eb84aa03e40f582a583662a2a0f5c1b304aa03e400384ab03d6157c2f782a70df107ae003825501f245dc00384ab03660a920e4c22903d6153435781c9038e) (ReplayFast.packedGroup 6 0x11fe89b8e6f0da907560ea8e9f0cfa32ec72c8d9e88f739bc65d8e591eb64b7c6d641df80c644dc0ef40b38aa202ca23bc3930a390fee9488b5e855309d415443b980aa0f7a1a9c1291da24b721a7d29317c104fe803813e82531764094413fa44204fa183c2e1229509be7df867884d70c7423b413f8c8a04fa0f3c5d9061a1c6c0a88704827f1c6428391610c4a09bc376813f169a2cf45a18b5916b60d6c18f829d027216d415c881310b24b441fd8b5c827f079c8b086ed22461a6c283826f0c4a173438c875d076a0fec8a58fe90a821a4409b80ab025e173c09f8ba716ce2ec45da8bb722aa16d41359162827f0de409f8bc718022fe40a88306827f0d8409f834f1182202c09a8817061a2e421a7cb6d17a62f3c5ea91550b6a09ac968413f86c22e5c09f8bd88683139c06243078e360c3440e88791e3e0c1c5f94297972e078c5ec41ff87260d3a0edc4b9096507567968e6f1d3d02261fe808882830c64033413f918204d6113828910221fec09a8244815b0d7c1888265263d019e1c088a4805b0e9c1d28f2e804f03e4033802d04de060c1b48b0b14722c0401385e121323b6457f8b032026010c0558acd015a42241744027895628e45808ab9015e06ec584869f0bc2426476c8aff16060504428885b10ba1ffc2898acd0f320354013402d80ce09bc09f85e106d2170459081bb163e1e8484c8ed90bba2c3458c84ab07ce00b41ba8043077a2b44579829708f900b684c8b0d0b8217741b48b210bc228f455e87dd15a222548118097005904fe84c85c10bba12ac23d85e106d2184476c84b909fe04fc0ed87a10bb207548098375008602ac1de835303fe117c33883c115962b4c87882979da23ba20ffca3f1466169c05641d583aa117c338920b15662afc55d889507920f9c8118f8883ab16e45188a3f14761a7c89083c903a9076e5238b29162e139c2eb81ff158e404c0ed80ab01ae02b4844802683ff117c2dc87570d3e0a5c05791cf0faa216c19f87ff11f904fe27f85e1164e2c541a0813f158a0dd40ff83bd015a2bec37e8850827f1d6422f8b1507ce0f242da8a45015e0ee4056889510a2408c67f813e88f7410c2f7435394760fbc567434183762cd2156c227051245a2137c63d00cd079634f81e5224109ae42c87fc848348fc89041e5a38e239a0edc04315b504fe2eb91528237225c51b40d18736256439681da817b0d1c3c640b1863a2bb2056c5b508be12ec23d406781f2019a054c2e91da609ba033cb1d160e03445988067148602a4056836916660a649058ac3160e2be40588ae9084e09aa058c37d06be0c441c483a9164a20bc27a88ed253902b63d08369166502a65218b0706d22ccc3d0920b055a2b0a033cb07015a02c41d383a100ce2be40548b33051a2b5c11483970f2e00a4071814f165602f413d871b11e6078491b40a984822c1a033c0f3051a2b5c11487970c3e038c09f815d0b42019c0f280a902361b3452782ce85f3175c22f84bb0a4509062d4828d15ad02c60688b31015a2c1c9558e91065e2c942cb8ae90c3e2b5c0588af925c21e8459981bf87a20fc2058c32f15d247fc59987a105f102b658380d116622c7456182930d3e2c1c1af85b9015a2b5c01485a916661e843b888df11da0afc05e40ad8d3e2c1c1af85b9015a2ccc3d08340815b089c583837f0d3e0d7c2dc8eed2186035406f80db029e117c1fb91af0d721c4c1368803100a1fdc470868d1036455412092cb1f4602ac05880ad074a18ec13491ff1b6a2c9457c81270dde06fa1a0c3530ee1034628780d0855b0724135c3ef15ad03862f2863881a317bc58380d1074a03840f3c39701c60d02070cad715863fa48a5912322c2488405581370d36038488f915481c32ba43768ac306ba073c15d40d18bde2c1c068825d23662ccc0708af90f2e00a430f814f165602f42cb871b11e649dc40d889715d103465838ac306ba2b5c1bf822705121c6457c80d11666176c23e86bd11ea23e44ab8807106609ac82d8ce903cd0346583828901a22ba41888479105e200440b82ac82af1af414e815687832b2c38d8ad48773291492e8ad8872b0c5c18e8adc845f0d1c11791e2856f0adc1f9437b86e246fc0a1834583ea067a1a0c6c9034d0cbe38683b885f34aac3bd8b24856f1bec15b42f5a63a04f43dd42b78ce642dc13f41ff8156404a0edc3f707a217040ed40ed8e022c0205ec0ed1dca02f457c40ed96563b7c56a40bd9dbe2b2a004d1230d56143c2e6800906f21d7c1ca80bd03fe03b20edc5e707361d7c33541c18032076c0e082b683b70a040ed8131000e0bc63af839b0bce0fc486192451dda475c48e866f04ea0fda0e0c281038204c215bc1b503662a02140c131076a076c098875f0032001c1cd85e71dda06d486d82810b8e242c34a83f685032fa45f68ba109da2f9a13cd0c301e63bb40ae81f50d4a0cc20fdc5b3259502f600480bd0c261b0c25641dba3fe04c600c81db026216cc1e041db8262076c2f6827883b704c42d98019000e307c97a81b30bda471454d8bb302d21f1c5e840c59dca05440624131803207ec15b81fb0262006461287a503b507ee0988019000e1e8c17885cd06f21de40fd848f0dda49dc31286450bde2e845f3871925a20a045e042f181f21baa140c30d103e21ca098c01902620a0415bc1b50c8a)) (q (ReplayFast.packedGroup 6 0x16dc307435186a2009a01ac035004d14ce0fd8b668a4b0aac0fd401988d20062291c0250a7d148681f90388967214c435858e84ab0c7412a449986fa4c8a237c4c10ac510fe2ae843e83bf2d240e781de883b0a741dfc311256d0ede188836a86830a4c84a4135844e0a241ad8311026a11e446088310dda1fdc90d8776866f155c25e845f0bea226442e887509663eac8bd432b85120c4403342f5a2f212aa137c557077d097e14492e0840b155c49b4023865608148e280e70382001c25883510ba612ac01183b501da06dc51f8a3d04de2912011c32b040a039c00384ab038212c48e28023036e0edc23780ec80470cac10280e7000e12ac0e085d306a212c48e28a3f147a291c2ab84830046291438d846f146d039e8e282ab03f617a412f82f5066e091c2e785e7003e039c8b384ab0606053c20e81bd076e06cc5458a7306822a0a1dbca3916162bbc1db8b02883b06d40db8a3f0932291a102c2ab03f6187c2cb80e30f2e253c0038371083a06741bd91a90a2e01e409186cf040914762c58ee4876f13143834367876e1a12195c36705560cac83a81fa8a2f01cc945420d9e0636f41068f588a272cb43d28b04891b2cbc3d18b0485df0bbc580424b849618221f1c2750ce90bd62e5909706090b0e1f182c30c4d098e48c826316150b76243848d0da50b0e46283e2827b4c7417a813d05860b721d9cfe5076514467018d850a62379a26ec55f09b90f562bf83d4856708c41594503872e4a040d342059b5a081496f8f5a89df19048f8426d84da2c2a26ec5570aba2c3a0f6c6c503d90d4626286a680df01bc047411f9eae047c7b1417986a205e219bc39709de091c1089295066d12ee170819889330ad451b447b8c2e184c39c4459965a1e7c59743b18baa13041d742f983822c6a015c09f00550bc60e08b0484df155c2414219a5860be20fdc26f21b60ec4137821903f60bc45b2426f84320ec41378f9515920fae897813084df0ec410c81fb16ca09bc56643b184320ec47ca8a5703662b221d8c21903f6096e52d81b3159908661d890db0431034e37086c30dfe1d04069421983f6096c1f583b1062e08621f5cadf00322e821d8c0f904b607ec56f81310762141c37143b18432096c0fd8adf02620ec45d5414582d215440a281a7247204721d8c4d908fa23c44708c43229a125c06485cb06860d645d485b30ee21a6c85c85c30e2a06ac02a804084330da410c42cba4e61cda127c64d1976367a10cc1fb04b60b2c95d81fb04b60b2c32281fb04b60b2c1f583290696093c10c868103662bb43cf8aea84330ec422c847b0431093e88b92ad2202093c91c44598d1239bc04b925087d7096c0fd809905950ec6143828f14950b2e53381b315bd096e12d82cb05e30f4417842f9814a00aa165c36904b50a962ab855d17b9096e0fd825b1f2a09bc58582a504de47144a78b010bd21c340de8b0b065e2ae421f9221059509be4a7813084b73e540fd825b04de2c2c152d221123109be098921d03f61a6412dd2211f2a096c5858a390c5a28e47db87dd1571096e7ca82a505f2008412d81b3149a29cc35e826f08f90be62ea81c10aee157c0d991c505062a0c27380c514e60e4c1938280854b3e541524281a492459a136cee515dd092e2af8557165107ee0fd824b036a2b2211fc047024907ee125823f03f609b414087a5076a2ecc00c8aea8503001c1408ae315ce17441fb91ff0d7212f422f837f07e23bb455a80d50512177a136c1fb062e08fa0fdc24b047e07ec003813115da2b8c57387a304da2bac80386250e322b943848adc84db1e8c12c847d0d7a035447888f511c21edc89082f9156a2b8426f845883f7092c0fd87a30f4a141c5de41fb849608fc8a6837f036a2bb45758fb70192172c23e86bd156a23c447a8289044e2384403826d03f6035434d84d921721c52125c24b047e0fac00382f102622b4456d91c50f460ec41979221156610fc56c43eb929e08fa1d8c3b10abe15945c643b195a6155c56a424b847e092c18b800705e347fc178431789b2083c34386ad0db9092e910824b065e08fa125c23f036a092c3d182638f4a2cd2125c1b504962b1c59a870d238a253c5978b2904c62c82125c1b50baa0b2c2d9824b0e1a47144a78ac1157e2af42ab8716849716cc2ea81b506ba0a24113894f000e471423e86bd11e223cc47b88f912ae23843da88711066448482d8b1b16320c3c2ab84e70bea129c3738533029e0b8c389824b15e50b2e2ea870d06e2471462192f5184e1c5c58f42b58e363b94768917a84c7155c21f423f847e06d40db82632442291211fc5e90b661e9418b81b5036e098c8e29179146628fc1f591ff0aae1744523823f09720eba11fc1b5036e28cc3d283b111c208fc25d8510847f17a48bc83eb036a06dc1ce91c5147e139c2ab829f064e0dc4519839306be1e942d987f710d623840fd85110dda0ad485e82d1096204dc16581cd044e1a7c280823f147a0f1c05585cb23d2126225dc6ed056a0a4218bc317036a06dc51b431786d206d40db8a33148e0c5c1af87a50bd212ec01083eb051a019a25dc39d036a1e9425884ad8ea211e2148c2911055098e0da81b71469032e26c80cb0d6a245c13142a98ebe0e6c1fb91af1dda0aa4861438d89b20324090438b871a39cc1c5449389b24baa0ecc1d90c2a) (ReplayFast.packedGroup 6 0x4a6c04b8087039e3672152c625147d04d6059813484e32c1423e80b311e20f2c581426d81a6006401a81b51515098e05984d90269097e1ba85a51fb9064e00c8192840b174400c820481a700640698368849728e4541864714e508fe3978a3884632a240d98b0881db00640e080ed0961047e00c811e8427006401a801d15aa125c8bc813711822b2a0ffc019225e00720feca3d029628ea0abd129212e0db200cc157003203e40eb80190c5206cc13141d783ae114a0a5c68909a2116c1e985830296114403880c1209e118c95741ed86da075e012854082af00641b4403fa13a3a2c0cd4019803200fc897800681970d840e78321057500fe00c86450032032c01f83eb08b1032e86d80198032001c06484d90166415484b8c430686015e11f80e0803300fc00c80570a0e00fc00c81310919015e1ec84650f4630ca00cc3b507a200fc28981b500320c5c5f44053a046391403b81a6807f014c32280530a0e032c09885cd091e448c34d91610dda00fc0fd80570f462c8438c815715f9015e02980cb0a0e04c48a581371fd202ac891869b22c21bb429485e9160216c43128b03037a015a0abd14b026e3fa4055866881970ed4029c05302ae44bc13181b500a6055c01f912f0a4a1b8c06584cb09b2124c0e785f300c5055e029813101f2098a029c317007e149486d852905de0fdc10791ff218646bc77680530d721a1c455814f123a1c4c06a815703ae14a43d28c270ba207b20abc15703af137c19681d70be607f20f6c53b073e0e9c0f683e70a7245b425a41ed980a2e145ab845f0bbd055e1f085d102ae21ec3db838f096a0f9c5ed4157854a174429c917b028b0f9c5ee403f806616a43cb80ad02621b241314035803a00fc01a80d3862e007201ac0d306c600d42768529036a007462183431f6e44bc06485b309b202b409a8b4917ee2dd41c3847d0d7a23c447a88e1100e1dc4143869b212642e48e6413598860d0c24b80c90289034e00e8317006a157c00e84d9036a44bc283849718863edc0698c03026e0d645a78b7b0f8e089c5e4816908fa4c1c5fa88f109ce1fdc4358501078e12740e782872005047e8a6801c81a702b400e4035806a007401fc0ad03f500d600e84d9007e026401a85e701a646ba01ac03f0556007424980cb01320ca4187852907160d2c01a811f0c36055c55b411f95660f040e782c30e823bd201fc01d062e007401f80ad81c60e3201fc01d09b2007462183470686125c09b8fb701921744294803f04de02b480881a7023a46a402382ce815b03542a88abf16062b4c1568b28807f45347db849701922cd45628b0915b2084c156816901aa425c13881fe806b2b6c30d8ac6803b03e400e8007006a16a430f80e30f2e165c0a786f71d2224740119087229607b400381c115ca2b9c57682b515b900d600e81fb007e0ed429280070382014c01a8ac115aa2c145968b2305124b848ff8af6806b001c29280531dda03541da81c123fe0fdc35c82f9006a2c6458f8b0115e6097c55e4035a186053c77680d5000e07042e980350bd202b425e8135037a155c55f83b715e902b619b8b2680a73bb406f90c3075a031c1ba83f10e4a421a01fc1c103f600fc003805315aa2cb4591877b165d014e0e081fb007e014c08f80d50dee07b40a7870f0352069c0558597068602b40ce813704260d8c1378b2904622c0a109c35d1669047e0e085d3023e2b445908b01055a2af208fc1c10ba6047c10984bd0269084e00381c10bd206f42ab824b078a2b4a09ac93709062afa029c525000e07041d680c71d220dd409b859700a61cac06a8135163209bc58f4135823e09bc594825915a5047e56c82591669014e30685e9072606ac843815d00a6011c35881250d5e1aa426f86d1038a13742c38e451f4e047c1098eea807f3fa48a59007015604dc00381c10e32448c34d8135076609b456a803f160909b60e085d3006a09b426143b3838212f409acad116022bcc09a8abc84db001c0e085e9037a155c125835b15a608c655f832b15e902b65688adb15b20d9c559403f958204d457b401d815a00cc05685a9015a001c0e0861f072e038c3cb85970b42053c95591c502d200740bc803f03da2bac5718aed15ce2ad41208adc83db0704003823103da2c6c5908b01083a2bca0f6c1c1000e07b489088df11da0ecc13682f08767070400381ed224223ac41988e710ae1a7c1e183b315ee0a4c24c43b3a242237c476843f15e23b9458b423195f62cd4584841d165907b65638ac11572107455b403f86f2452c11880b903da00fc3bc42f983822b4456c8ab3071e407489040ad815a001c177c5c70ebe430c0b48eed0bce0e6c8eb80df121609a413983f6815b03e495581fb038214940b48625015a2c845638adb16162cd4305836a815b02b429281c105de2b4455e8b010c6e0cac57942ef815a070417c835d078a09b47f282ee86bb2b1457d8b0906ba0caa17cc00703822b3456c8ab307820ecc89040ad800e070456a8b0515822cb417c84a915ee089c34f828901590f1623e88f910660f1229dc4bd098230121c1c64f16fa0e0c5e543c586b60a3486c400d878a0e84006446f8ba611ba28ec71b0a390f5634483d485e3001c1784523a20e0da2062c5d9018913ee2db84fa803b0074291449986b6126217cc00705f1124e06584928a6f)))) (q (q (q (ReplayFast.packedGroup 6 0x2faa1a0c00717c10cfe0038b3c866f001c5d8432b800e29b2194c00715d10c460038bb685f3001c5d342f1800e2ee2161c00717750b060038b2a8577001c57c42b5800e2cca153c00716610a960038b128523001c5294289800e2d0a138c00716bd09be0038b4c84db001c5214265800e2ab212dc007171509660038b7884ab001c608424b800e300211fc007184508c60038c348427001c5574205800e2e5a0ffc00716c107f60038c1283f7001c54841ed800e2eb20f2c0071705077e0038b54838317848469181091106de0038bff09c2001c3088bfe836b0c8c18d8a728367224411c823b1c2d066e2e091be832701dc8024157800e0fea09ac007169a2ffc5f5911316f104ce0038b4d251a2ffa098c00714da2ab455084fb14f104b60038b3d16be0e245ad411f89220bca08dcdaf1e52040470d40ed800e2d340e78ba681c3038400391e681cf001c5a68295150d03860038a8714a60a2453040d386ea14542d282508167001c5368a8714f20c440038a6d150e2ab45578a7915421e8427d40ad8f42019a042c3a317b5015e35c8516806b473c8e0925e806716e434f83408047001c5438aaf1532294c3d081e48043001c8f6401da0a606ac1a191e08033001c0e78b42800f008400c8007003a00cc0da894f00460be40fd40238032001c00e80ad00ae0064003801d010a098c00c8007003a172c7db80c9004617540108033036a2b4c5918abf0bca00d2042c023000e00cc0da801921961bc446f88e511da203c23e821280af0064003801d0b963edc064811f004617540108033036a2cb456280290bca2b6401ac71501aa0ab2011c0210032001c00e8033036a034c597811f129e125c0599179166a2bb409b8b2915fa182c27d4021803200d4003c033036a06dc1ce80190046068400391790bca039c51b8a3506220084519861905862254067917f20aa09a4522813709f628fa010c033036a06dc00c839d0046068400380e7146a45e451b8311004212c406984ad148d008e01981b5036e015c1ce8085147a03b451f814b14760f9c294839700a603842588023146a006494d81cf1dad0216019839d036e06d40768a3f0b8e03842588023146a021452280d3148e00641b3869f224202ac47288e70336203c3fd813704a903b6019839d036a038425881b7004628d40428a450b660d6c0698a47070217543ac801909ce432c137820511be239c474813706a223b43fd9055115202ac2518827067e0a4c2a540e1806606d40db8023146a02145228057072e034c523801906ea3edc1148351040a28fc8db83ed066a069c32585a3029e0b3c1ab8a3705360efa011c0570032109c0114085806606d40db82a505560de42e6914b0eba015c1cb84f3258e04b481386a10a0e08ba02bc529006606dc0da80d3148e0e042ea839d003207ec519835b00ae29142d9808509620a441958227146e0e4c0708a3f08fa0ab447880d511c209940d680ed0d0a1a6c2d09313026628f2076c033036e06d40698a470baa006438b83b103f9038601981b5036e28cc02b8a4503f6034c52380190ef5021601981b5036e015c52285b3146607ec29280d3148e175400c83751f6e28f41a886bd08fa096438b845f040a23cc47a80d5147e206c3db85c7236e1814257819d0a1214b429591670235015e01981b503f60d6c0db8a330a4a034c52385d5073a00647f483790156143c25882910656089c51b839308fa0ab447880d50fee069c951876308ad00ce070803301c2015c0698019010a04c40d98fb70586008c0568a6701da06848bc85e50c32092c44a83f881db0064069808502623edc01181b301c202b45338057047e052c15a408581c2015c00c813501da039c1618adf010a06842f28619112a033c82a8269008e2c0c1ea846f15fd021600c80e1026a03b40738adf1f6e2ae42e58a39098a0e5c02b8529040a2c0c0a58aff00a60f9c01f8097039e02146c840ed81c204d451c84c5072e015c3b28019000e03b41788375039208a42138adf040a2c0c30291b70606059c108927e826b006401480351609038607c852500ae00640fd8157003a07040f6803509b204d484b819301c2191c3bd8b6922f22dda070c019006a00746218343092e2fc407084c1008e0f545ee41938032007426c81350ba6015c0c984d91f6e03240ef41ed838200640ab801d03f6015c01a82711599070600c8157003a03ac0fd805701a62c2c1368bfd016645e45fb864703fd055e0fd80570032055c15381c1036608c40d0917914e6191c0f6423183660a9c02b801909da07b626082ba8383131451c415782ae175412d81fb00ae16cc3b28019038203b40f681b303260ebc2b482ba83db055c00c8337147107060ab80191f6e070458083ef1471055e0698a8b03662c2a02bc15700ae03ac0f680f9046107b607581ed0a0e452c07581b306522b342f780a38b9a028c0e482c10d410ca60d9834b06522c021a5c0eb036600647db83378fba12c2194c01907dd015e07c832900322a2400e803509b2310c064849717f60d0c059909700ad0ca608f81d682af055c0d980eb01a6075c59a415781a6055c194811f02af034c5588a8b148e055c09841ff81a62f2c0ff8a7c865307fc60141d184520dbc1aa81d104a10be60148ae685df1ae490f42c381ca4a5215dca83029629fa15aca7f149a) (ReplayFast.packedGroup 6 0x16dc1b280ab026e051c0a183990c320c0c108824b099206f40b380790a2604a406286b910ee0a143fb886b044a09143b391628347430c0398eec82ab0dc43b28155004e06c4027819f237e051c09a80bf015609641a591c501ae12fc0d181652186092c17488650fa6020408841a38eca013c01384c903461d7c1fb91af0f260e6c139890a8347092c35e85128323078c05e415586e247143b285cb1f6e0a0c1239097033e46fc23880ab026e05540d8802104de096412580d70b6e0d9411387dd0d7a23bc8a485130e26200c2bb87f710d617940b2828b03521d9c03b854f0aa61554272415586aa0ad43d084bc817302e40aa8507004d02a6054824a803300641ec415581720a9a0a6c0b9027e09b205cc0df017104be09f850f0195037e09f81d681af035c12c40cb8532039a05cc0f906a2029c0d88264814f03e405380b8817b04a47fa922881730f0c1b0815106a20c6405e91c5129e0cbc1d182710ab60a4c05c80cb09be055434b86890d1e463435c86b706a612bc11883251cb5032e22d91c5074609542c388bd24e102e605c8f2b1cf6161c03680790d12367a05ec36107860d4418c82f1065a0a7405c80df1dda08c40f38a2307461ae4955847f04d609c205cc3c3015e118c30f879701c6140c2cb80bd02cd02be12e828d03e247e2053c3c301f20d4418c870d0052118c052849303e20cb40e140a58bca037c9134035814e07e2007c00f039209bc17c835522f20d9c05283b1072e013c1a88459007e039c0768081006a0d2c0a5834100a6025c4a240a586a21bc409c853710e607243dc80cb04dd003e1aa82f90796003c1b380a50762079c8d9824a814b0d541e5836702a20c5414e835108b202942f3824b061a1c6c5118819103a1ae44298879000e052c1a591cf04de0dd411491b70c0a0642003c3670bae0d040038ef0814b0e5c02781ab112a0cd48eb816706920dd413480b9025e13ac977848b2106147c23082df0e8a1b1416e400f872e013c30c85e5002a004c0d580a5066a13a4007826902920d242d58051019e400413986910a3e138c3a286d2814b0e5c2f281ad01aa06ac0a786190026005c1aa82f907960c5414e835106c6013c22c83b107c216dc378813909820ae434d91510266202c125885d102e0e143cd8781257e0d2c0609055206a127c24d845d03b5013e1a885970b5a171c2e583b106960d541b4824b009e0be41b18139014a0e5c44a81ab015e0f2c0f384c106ce1a6c34f815f04be09ba057d17903920d9c420826e814b0ec417c86f106c60d5422c8259014a0f2c8bc839306ce06ac0d6924522ca0574057869f04dd02be1ba85a5029a0662052c139053a0c5415c87d71015013e1a880a508b20da412581330b9616742cb804f026a0fbc2cb859d06e2490c05783cb04b20da412583550b8e0ec42e581a30352192c0a7816506ce04a438d887f103e17da0d1c37f04b2092c22c83550696165c2cc81a3097e1af417485130f6e0d9c47a87910e2619ec2a9857f05fa0b2c27184b087df0dc492181ad248a4b0c31785a506ae47ec0cc40af872647240d5815d0c5d013e1b88133069611641cb8427112a06ac0d6826f029e0354072845f097e473c05782e109763a4c428907d0dda217440b804f24fa4afc16b830f064e1e0c3c0829b05d60f2a099c5d70bb60d9c1e8824a814b172c2e3845906aa0da412580a5069604cc8bc83e1084e0fbc12c40a586aa171c1d885cb0b3a165c1a88367037a031427683cb05f20dc409983932392490c0d681ab014a0b3a233c6f908cd152680f9020836706cc942454188e62c4446d83f884371a8c10d80551f7514fe18c831f07b10f8617c83510762191c1e5437f86fe09641c3824a86ff0e041bf8204875f11941f083ae898b06c426280268a77078c5b945398932116414684828a4b090412541e183c22282284c30100be1e72211c43920990e561ca909b15bd0af6284856f057a108a28ac32306362f02289c3cb04960d4c1d845098ade142420b83ff1bd114266ec840b1f0913ee198905289bb253c013433f867e07fc247838f0f8e0a22266c61f0b2e3a42265ceff0d65031627380c4898b491414144c384e204fc14842538bb2094c87844c1862a0a743788fa887c3118c1f086470a6512f623282b50fba123a25ac26d091a0cac3e38212896337e40b88e88895f190c32486dc83970d040f281cb07a512b612c81e3079512a61af90948923111c02590f887e706142484379882e12a21a7c5e307e506363bb8379031a3fa2156c5db0559001e003834e852f001c14b413f800e04fa013c007004d0b1e00382c68953001c6e84313800e0c4a251c0072571127600392248933001c9294493800e4852248c0072095123e0038ac2891b001c53c4483800e2982237c007167111960038ad688c7001c5ca445b800e308222cc007150d114e0038a98887f001c2b643fb800e15c21fcc00709990fc600387a687db001c2b543eb800e15ca1f0c00716d90f660038b9a87ab001c5e743d3800e2f321e5c007178d0f0e0038bd68783001c5ec43bf800e302a1dbc00715410ed60038b248767001c5e943b1800e2fca1d7c007171d0e8e0038c2a873f001c616438f800e2d721c4c007181d0db60038c1c86cf001c5fc4361800e30ba1aec00718610d560038b0686a3001c5ff434b800e)) (q (ReplayFast.packedGroup 6 0x1e15f8797029e00a40718eed1dbe02e4003832906aa0ad415d82c10f421072003cedf0f2e053c01480e31dda00cc17c836704960f2c14e830d0e360c54511881d0d7221e434b8006806700a476f80b90142038c776813f072e00cc3d0838d099a08fc0ab82350d3e00b407886b708f618fa019cedf0a7e02e41af80e300523bb41c684cd067e00cc1ae83c1047e0a4c033403381c63bb476f8029099a0cfc1c6853f01720d7c2518397035a173c3cb814f014600cc1ea40a381460db41889121053a237c47688170f1e0bbc17340a38f8e090419b40a1857e3b7c1cb80e3035a165c0148797065a253c8df91c506f646a403d851702461b3c26f8011117a161c09e4085853e05e203cc455057a0042028c13d002100ee12c81b108c900c63b280b9053e0dcc3ae803103de0c9c947830680630e4c14f875d0062452c164818c806345fc3ae837323920e4c01881ad034e165c16780a1033d00c6924821880470f24008400180a247fc109803100a2466c1db80f908b20a7c1b880df04ca16dc3d080010dda488c46f88ed08fa120c1c882b28003084c07c845901be09943d0803b052200c40288327053e0dc493282d1039a000424180e1044e008c4a580ab0e52114a011c0f900a200c4011828307260a02000c03100a20c9c1b8829f05a200040f7868302c21ec201dc051072600c4028829f064e074c9218371045a071481b803b00f2021400083570456092425d408586e20a84069405181f20214018829100a2099422c829302a90216028826500620554213853880a31d940a64031806203e422c80df04ca1e840eb4031865603e422c826d00a20edc09c831f0062099409884ed05e900c602880310eca115c963914b1fd20534051801f07264212028c03100a203e422c808502b612d4109832b039204a2042c4f5006101460f5803180a20edc2e3829101f21164042821307020cac136831f06b600c40ad84b50726037c132803f039e0a4c1d4883111c24484229814b0022025c02983e7010e3642028c32b04da00c40ad84ed01be0992018c0df010a03e4136832b00620edc09c9179016500c6018819909d2171c30c8163002a052413480510af2147a0ccc731006102168d980318522120c07c8459065609b418f8479105e23b423e81d6802303e401883410b7a066431e803101f206642e08a7f010a2dc40e58010810b03e40cc8031008602145a241cb81f200c453f81990a462f942ed8bdb070e1af4174925d0f6e2d1447a857d0a5e1e440ed81a0810b00c45ed84bf033217042f085c50eaa1e645f180e5010a0c145cf8ed922b1066601880f9068103462be84aa818b16f40134031839616f401381cb0bc23b642de80df073a06c42e080d10c2200c42ee81e109c215542558a93151a1e8427680c514d212dc0cc41cb83ce077c0fe81cb236607920e5c1df03fa47fc1ce825d115607b419681ca83db077c0fe813f04aa47fc1ce828d00fd077e152813f04aa1e840fc81fb03320c64014870d03ca07b423e864711f20efc41992ab08f2077a0fdd17903f3088c1c481f9027e09543d082a503f606640b483bf0b0e156c7ba422386460a920fcc1f903320a941ce81fb07121c3419641fb827e09543d0871b02a21f1c12981ed238a0efa0fcc13f04aa1e84152832703da05a48bc83bf09da0e220f3c2a5036207ea0f0c1fd036218f454a41db8e3606620ddc31b1731037e0dd80de83870c8453341b986460c8417c4199833218f41e94199833203e45df419994ea06c45784025804a0dc414192ef097504ce30382f700f249e436d4129878a120a08ec3fd07f102ee75587671d5d01fe1b88155065e1c3403f875f21863bb41cd81a307ee24748eb83e280ff055419780ad129e01fc1e583d505120f0425185b90d3e1e8424e909480ff055419780ad093a01fa056c35f06ca09ba03fc1550e1a253c19791c509ba070c03f834b015a08fa03fc1550e1a253c19791c509ba070c1b881db025201fc0cc86a50b92067a03fc32f0eca055c34f87a1015602ec061807f10321fdc4708243254645547d181cd044a081437682ff072e1e5c03c88a080ff02ac26e81510b72128c3d0832f0eca055c34f91c5073e156c273811d06e21d5c0f087f90ffa1fec3f187f310da20b44738fa30dda04cc0dc829b00fe04dc0bd91bf05ae165c0e6861f052e088a03fd1c5073e139c26e855b02a2063c280807f078e0f240fe84df0d1211541f2874e8373139c2ad88230fea164c2c684b909021e1429a83c709fa07f41f2818f0d1206e2099c2250672089c099411d90ee21fc3fb881f023a02ac0f0d2a322aa089419c8133840a0b9c1cb81e0823b21fc3f2887710d647141cf837103321a9409b8143031e1404198807f0792047426f81fc825316e40a883b104de06f4125813309ce1a7c1c281290e3621dc43f87f710d6207c1758339067609143d580ab08da44540cc41db80ce149413740678b72128c84a80670d3e07fa0e1c36706da0e3c2c4835d06be0c64251869f228905560aa848d0386075e1b48212838711641be826d06320d7c3b287a100ce0ea42bb882f1062179447688e108fa120c30c88950506114c8909243052105568e28155084e0e5c0e1835f0362131415d85e70bca0ad416087a1093a019a0e1c39706e21d941e5804f06aa0084137819f237e) (ReplayFast.packedGroup 6 0x9a01cc0590a52000c03580390096023a01cc05900de3a7c0588e7102663a342948003007202cc751866103263ab2059c05900c601c475080b31c2a00e4751843b020e3aa201cc06f00723a7a059c0590a5238fc00140b180e2002c753852d1d4610ec21788d900b214a4282406f80b214a4001806300e2002c753806f1d4610ec21781931d523a8475683f30caa041c72b8e15098e39c428588d880df002c753852d1ce21da472b818500b214a4001806b00e201bc75484471d4213e491e8027034a4abc26783b480df002c753852d1ce214ac758830111c5016603780591d3e01c40058ea709a6062c013406f80163a9c038844d1d52016474f84411d42082c74683f31cae011c037409182fe395a02cc07109be016203dc1751ce1016603884351d4600e402c844d1d521104750863312590166038844d1d5210d4751865908823a840058ea7115e22b47fd9059106a07e472b80590a4d00e60058ea70a5214b403d800b1d4e14ac29680391d6101ee8408e7080e3002c75380711d46076c0e581a71d52018c75082371ced01c6461807b00c601c40058ea70c2619b475481ef1d42012c04883de80f7002c753810d00f63a8486e8ea88133443c81c40958016062475340858e823aa203cd0eb0445018639e8eae80bb13dc8668fed03f500e617d8e708017002c02e844b1b16018404080391d5210f475080370c6610c47518659044e22bc032cffb042611a401340618016017426f805d0016136c000405d80161614005805d1d4610e46c58063007240e40308e3301ea02ca030c05f0db5017602e8ea100c600e41f2807900ca000c030830b1c29018601c80611d5101962bf800a80bb002c01c8ea9088a362c02e82211d3d017600584451b1610ac751805d00723aa432c80630e86160c3a48eb100ca3abc31882270dba22b424a90591c2a07e40808531000239c43d7903880cb018c2538e328017002c01c903900723aa40058d8b03be0262005c0391d52002c746892901623a82005c00b0a5200e4754865b012a034474f87430e9215e47588eaf0dbe0214738806505ca1c8446b87f103d2025c08b84d91c660eac1338ea11d5a070448a8ea2810b15e404a80391d52150c75181c11d4204c41d5400b80723aa42118ea303823a848598eaf0c6202548c7865b01a23a7c042883f1ce205b43a18eb11d661b7c29880bb0e42233446b907921561bcc37a800b09e60aac09c90351cad05b60688e9f05ca3f8204ac039012a3aa2068c0391d52034404ac09500c5034618780391d52034475081c11d4642dc32640d181a20c3c01c804b21461932048c4d9012104c602584d920ad034601c8ea9004e034475181c11d421fb40eb40d182e63dfc73840b18382026685b8ea2812b07ac0e98ea11d8e3a8a01cc0391d4602c46c5844f02da026403181991d4204c40258575000601ac04a409982da02c46c5844f00723a8c3a58099036e009c26b806701a106de0588d8b0e963a7c0b6844f02e605f47388e5700da04ac16991a7022e021c2ba812882db02c46c5816d036e113c013823789b2025a0dbc74b0162362c22780391d46018c0cc8ea121663abc41c8e5702da3a7c16a82b1065105b60588d8b089e00e4751874b0e8a3a7c06f8097036e018c0cc8ea1107220fc72b816d1ce106de74f8eb30da2026405d83a5036d075e0be8e568163075c058806300723a8c22481c51d421fa470a883901fa000426c90f7110d075e058806300723a8c22481c51d421fa441c8e74816300e475181d708863a8408580b083db197c333814d9d5a017c74640b1829a3aac36584a51d5900e621b803911ba362c058806303da3a84321857d0b0245c400990f8816300e485380d920a500e68538e710cda10dc3a5873f0e8a3acc74f8eb11d5e0b8c36f80391d5a1b2c05d80b9061201f48c140398d7219743c0834f0e3e0f04467830911f612841f88039064602c208dc18d00223aa408d8ea0846b1d14277422f83ca1442116d099000108ae5ba828f1505089e1fe867e84470ff41fd421987fa0f32109c3fd079d07f61fe83ec83f70ff41f541f987fa0fa2008c41b002107be20c801083db105c00841eb882a00420f3c421002107962b0801083c3156400841df882200420eec40f0021076e206801083af102c00841d3881200420e5c4070021071620280108383100c00841a7880200420ccc3ff00210636212801080f7107c0084025a03e01ea00fc01f004905260a481c0830308a411740a7827e029a0bcc4150a81032e07580ca82c70bcc265416187a206020a7c3710975053601b837882973b0c1c1413d836e2a22098c643092104a62e08e75008e3f3208dc64307710436209801081ff0ca4135848e81e30f841aa40e385260a3423740e18ace0042041c0830021034e2da84b28167048c0004029823600a498140a3852a0a645a340a189d243d42d540879d9248e2042c017003e0252018c13f006101ee84890d304f5019e1f3801080af06b40d5890b098e20f2019c1dd0066386411c8e28806708dc11d8ece8053043407f8e20801b021c0084007871600cc15f839701c61e5c0148007010a02840d685a30b2e253c1b891bf238a0dec1ab91a904ee01ec28b81230d9e137c006801080670afc003839701c606b42cb80291dda1e5c76f835506ce47141bd80570a25))) (q (q (ReplayFast.packedGroup 6 0x9c0d88005007200bc0258045004e020c05b80eb002229240b1801b0afa07cc0158da70a762f0200dc04501d6004452481630096001401c802f004e020c05b84ab007a0584147801b00ce374a01ec0eb095601145248163004e020c01b80b7007a3ecc722828f0cee361c5b44011809600bc0028039008a009c0418037016e03ac3e1801109560adc01e81f7110e3bfc1ee86d5002649e4329403d80ce379c6e9874b00461afc6f48bef040e02f2008c04b0f8600bc0028039065a01140138083016e15f41518e05007a46f400881c71bce40fc13f80d9261500f604180a30056047c0fb88871dfe47dc077805f0da900460b191bd0056375c0e38bef038237fc6fd878101250016017832d0096011401380b7002200140d882951692060c1148027010603ac25582b702a2019c6c18c4f0bc200f47e880730e3900e60258045004e03ac0f28183095500be01b8045004e020c05b80f71ade00e402580eb0bc200bc52486d9072e06ac0c1891c805f012c2f080b7006e01140138083007203dc6b7809f01d6010c89f91db01d236841a1834d00ee087c6e18dc10382372436786d104ae37348e2802e8097011407584e2808b16f47db80ca808304240878dc4807b0e5c94081ae807304240818d66805300a40e8832c806f12742de803900821c2c01e802707421274147829506362d045b4836f045200dc10f85fc808300f401380830a2a00e418780b72622010201ec0eb093a15f42558039061e1604988802701060e8405b820306361afc6d1903f02d6374a01bc0270106145424e803924420e8401b830f016e03ac35d803d07b60106015831b000900ae070802a807b1aec385821b0ea612ac36881e5264d00e614c8395213606ea01bcb0906362f22017c261003500ae0118dd680370044011829916e5004607582990455002e5f78bf700ce117c0f0916e800b0a645e140038006362c0028e9f00160884754400b800a3a7c0018d8b003639c402d800b1d4e05dc0088eb111b20b1c1718ea3005e088c21684331102222c75080630fb21f0401b82090dca05640448e8d1cae049c08080f500fa3854719804d005500be0058ea70006362c00d8e7102ee004475882c71d46001474f90b7107500460028e9f0006362c0058ea704123a3434481dd26523a8a002c0031b16002c7538005031a3aa43a0800b003639c446c8eb10006362c7538005031a3aa40178ea30cda079c03186cf0da21d1c7568eab1d5e3acc1a780df0cba1a2c31a87670dbe1e045148546800b006c73880031b1600bc751800b1d4e05dc01c8003005e3a8c00d8e710016001404c88d8800b000c6c580051cae00bc751801b1ce2002c7538177044622043ec803d21d900160178ea30006362c00d8e7100163a9c0bb80111d52063400284291d4200dc319804111b2088c032888280830044754800b1d4e000c6c5801b1ce205dc0178ea3031a00142148ea100ba0182002c003002200bc75180630132000c6c5800b1d4e0044754818d005e3a8c00d8e7102ee2364111888111161f643e08004807b0b6c29040058006362c0058ea71d52063402d81770216022481c800500fa40fc76d82db11b20562008c02f1d46002c75380031b16006c7388177027600f40f380110236018c75086430fb601542428eaf0a3643e474684f30a32151475888d90dbe1994172843f04fa1c8201ec02f1d46000c6c5801b1ce2002c7538177007310b4750805d08e900be0018d8b003639c402d800b1d4e05dc0ee852d058e088c758888120b207e432c80848037006c75480031b16002c753802f00361a24754402f83ba0934751401b8006362c0058ea70cfa40e4110830100363a7c758910d058e3a8a00dc003012a362a001c00b1d4e01c402c80030036111c2178ea91d46196401e802f05b6010401c8e7102660bec7468eb100d207e44249025112607f43de84f30dbe085c7574039808200e4038801b085e3a8c2238ea90cb20164031800b1d4e1d6c0b7884b1cae22d407d8eaf0c62089a020c469008a00f4038801b085e3a8c2238ea90cb2012c001805900c604cc746806903f2211c4338040805f00e40058ea7005e0242020c11d01d6364a017c01b009601c4217800b0276010402291a9210e17940b285c707ae146401780a0808b00e4005807b1d4d010601c800b1d4e01ec00d804b00da46a4386808e807b00e40058ea703163a7a01cc071003610bc75184471d521964001805900c6002c75382231102416425381f91c661294034814c8037000c02c806300e2002c753801b1c2a00e4045803d02ea05fc7388e57025607d201ec0eb004e088c234888510ce047201cc01b1c2a000c02c806300722344022806b0342027c30c80e8807308b4038401b800601640318071020a006c000857b02b5006e0058ea700e23a8401e805900c611cc0588e57020a02ac001812100723a8c22881ed003639c43ad817500f1006e03881ed008e01640318473007a000c095801b01ba026c8c48e8d00d207e442287c5016900e602c80711d42018c082843b02f23aa2001c05900c601c40058ea70a52000c01c808d022638540378ea1007a11cc0588e57008239c42968ea3087642447548e8d0cb6041a058c4f902fe07ec7f6821880df01642948003007201c4046800b1d4e10bc751852d1ce2010472b817f092e) (ReplayFast.packedGroup 6 0x38c005826b014a02bc237402381c6075200bc007027e03e40b48016803f0dfc071801300360c740e7812c80370ca429982f10372011200bc37f01c6076400180130bb6005c0ab87a1039e0bc200bc0e30006005c187812d075220bc476878f0d7a073c299401781fe06e479b40158bce003c1b880f9002a44d41964015801e3bb41a185e7218614240028371041e1a1c127400f80120014000800701c603e400782a904f201fc05c400f800a0024000800f1886001c071813f004e005411881ff040a08fc191836b0d3e005c97480130005005e00380f906f601fc2ce86f723920c9c06d82330d2600b200ac0011886001400480270646310c01380f9027e001c0078017002a006c1bd85ad0b3a0dfc071801f0172118c37b91c904ea1af41938f30803f001c07c87a100fe12a437b869f01aa0ab412d401b800e038c07584c308de0c8c022401586fe038c97481b9000600540ab812c802f171c3028344802b073c19b853300820bc2007cc43000e038c0d180f3014a003c05c401383fe073c161400f81f202b4013807f25d20cb400581ff265a0b0a005c0030032009c3d08141067e4cb418840018012001407c8001002206c401d8027007200dc3d0800b06e2007c0aa8247005612f2005c0270b96123c01f801306510026002800901f209bc075813f000e04f412c8287001601fc07986f706f6036c2cb814f018611da005c26f04b20a1c17c80ed000639bc01f8eb5197639642e3820d0de20ec2004c00501f2039c0048fe9009e002c0cf400981f200141aa80e70012065c005c371007e03b4001400981f200140738001010200240188015238a007c1a8804d02aa45e414f802b037a0c9c0058c451b6e47242c382351c62054c00786d6801749041859166801303e400280e701da42740014005800a002c0008fb701f2009c0d8802506ea00242878eed2186013c3154009800a002c07c80010022005c00d8fb7004e02040d88008803700047db8027036203e4014401781f23edc0138025017e000404081b10062005417081a3084e0022005cfb706ea4aac1d68e91018e165c2d68027065e1834964800b072645e423b8017008e015435881250da2003c2c3805300a1002e1978007018e04fc1d692ab01f2029c0df860d03e20cb40dc81370296002c00d802307620be425686f106c61304787869b0599008e3d080af0409006e1e587a10781002e19680f1075e0a34057846b07b21bc41d940059f6e0dd407c903120260ef42f080430b82009c05580cd017e067409b848900360e6c002800b036a410c84c8183001a18442ff8ed9034212e42aa80490096008c6df404b94e629f40228a58804700340a8818f0fbe1f8440b804b153a008c552404b82a21c6c3d085f714b501265318a7b15620644551400b800a3edc01381b11f6e03e40138081202602fc06683750b820674244839b2062178400d81370156010c1de9099030618442ff8ed9034212e42aa8049063605440058daf031e0cb4162874b0e861f7c7048d9b102e0804176404997822f2c5b486bf1786034c42f82e88017054438d8663001500161ba83bd01f2001480980bf019a17040ce84890736010c818804b009229cc1468a588097188c5454049a0620dd41de80f9000a3edc01381b50086178402483a714b6078c0c18ed9034202f41154049a0620dd41de80f9000a3edc01381b50086060c0d081510a3a078c52d87c724da18848e28a5c80431d2c2ff401b86161da40d4400981d6008400d8009095900f6001803d055e36bc0e28f26807b3d2c0e28dbc8067071401e8a5501fa3872017c0030066071401740238046034a022c35f0f4220da020c7a106d500f67a58f490ece3d3201dc0df054d00e6013831706d100de06282b4805f359411e8dba804312fc1a54013839e000a007c0f90026137c26d800109a2003c0d88026801f12e4010802f01be003a017c027097200840dc80010102035c004832d095a3922004c00101ae00ec013834b0726002401280ab240604442f387cf0fae092a010c001004e02041a5845f00620dc4010801506a2013c2db8147028605540cf839322f20a7c05584ab0bae139c015800901ae480c2d281110b46179c8b387cf0fa20d5c1bf911706660cf41128c4080570e4c1088303035a168c03a4009869609bc09a825900124974125402986ee003a012c00103623ed47f4804e80370d2c0548258802703e426d84df0026000200ac0010362013c8df4011800a03ac00884990a5e2922008c005002207240654011818a00141c985e103561e6407591790956040c08481c9096e0ef42e0803f068e009484c80970c02135405185ff1db213fc00882f70e96194a008c1b1002205f40338d79098e35a2008cdc11b86008c0a24005800a004426d801381d614e406580eb1f6e009c09781b1084e003a008c0eb002214e406582290a0603ac0088539019608a4009832d1faa0052009c0130616004424e8040802b004c1858011019603ac29c832d0212043c1cb821118a24832009c011019603ac29c80130fd635aa009c229093a03ac00a801300521ba41ba825080234264002c011000a1842008c0eb0a72032c0088427065900460028037016e0102002c0b7008a009c041802f009600142c0832d23b203ac93184ab03ca4bf4024903f0c0e1d041174005808a)) (q (ReplayFast.packedGroup 4 0x5c8bc832d207e006a00bc90311a60bdc00d40158b82178406780c1090e0eec095815f043a015a007c0070002001400485c1007e40e2001c00f000239d409585c10bc217fc7288343002a1c547f480070012001401f80030b0a005c06c874b0e8a1b4400c82151b62491c01e802f167d00666d78f25036600ca00bc0010b8217842ff8585000a00fc0018e750256005c7288343002a001c00483f50afa247400f821500360bec3a48018803f36c46d981c11b71006e7938daf03be3cb200cc74d05ee40e200bce5106920d0c2f085c10e2a39d424480351f99005681a850d0291004e0098f2b031236ba009c187031636da007c61100010026004806d0ed248f473a40098bc2414c0d5806b06864902003c0010b82001c1de8e51033a002408c830b05b2414a004c0f90002001c1de832d1886009c2e0819d1ca2002409184c7001e36bc0b88e7a801f061c0b98d7e801313840004007800203e41a1908f1176001c84780db068622ec0b484f102ba030c09490b0800f0cb42708007004e002409281950017002c0c3817d1ae9002e6d7817b1cbd002618582d91ce9001e26b80c9092e0b640924001800a03e40048001027e001c071800f06b20dc400a801701720c4c19680230026006c3d0801f04c6001c189832d0046006400981cd0172) (q (ReplayFast.packedGroup 3 0xe00080f9000a000c52487550b8206041cb85e10012003c3cc90990a9247841a480e5002217fc003815b22f214f471d8466800f170401f80270022002c0068007065a0bdc3a585be80170e840e1400780ce370a001c00121320014000800f0026000c2e091e1032a00242f08027000e00840054013800a000400780090b82178401380f9211e1c541de819d23c64a7c977832d02ce4b242ba8012800f0014000800f00e6001c00280010b820054004803f0e0500560028001001e002401380f90006005c1878187002615f42c088d309fe007a007c5c10bc20072003c0030002001c004800501f2184400a800f002f) (ReplayFast.packedGroup 2 0x85bd0002000c0cd8143028e001c00184b706e23944002800f0306240a003c70d066213ec043809c800700042f085c10006001c7288e750e2a0d0c06d8489008e42c2003c0030002170406183bb000e0c2c08c908f20a60b640ce40078002000c04e81150c21)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30136 : (runProg 6 (evenMask 217) (s30136,get4 s30136 0) p30136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h76 h78 h79 h80 h88 h103 h120 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s30136 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z993 20),Z4619,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1820,Z5746,Z1820,Z1820⟩,⟨(R (R Z2485 u80 80) u128 128),Z6866,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u20 Z158 20),Z3725,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1198 u88 88),Z4850,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1949,Z6136,Z1949,Z1949⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7343,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z366,(R Z3976 u76 76),Z366,Z366⟩,⟨Z1406,(R Z5003 u76 76),Z1406,Z1406⟩,⟨Z2158,Z6536,Z2158,Z2158⟩,⟨Z2979,(R Z7573 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z579,Z4364,Z579,Z579⟩,⟨(R u29 Z1557 29),Z5544,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u124 Z2280 124),Z6769,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3216,Z7733,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1009 20),Z4704,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1836,Z5809,Z1836,Z1836⟩,⟨(R u113 Z2514 113),Z6984,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1286 93),Z4884,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,Z6244,Z1976,Z1976⟩,⟨(R Z2756 u56 56),(R Z7502 u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4027,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u20 Z1427 20),(R Z5028 u76 76),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2185,Z6580,Z2185,Z2185⟩,⟨(R Z3023 u60 60),(R Z7629 u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4446,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u16 Z1623 16),Z5599,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2319 109),Z6807,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3268,(R Z7786 u128 128),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1117,(R Z4745 u76 76),Z1117,Z1117⟩,⟨Z1857,(R Z5981 u88 88),Z1857,Z1857⟩,⟨(R u113 Z2550 113),Z7091,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3830,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1343,(R Z4960 u76 76),Z1343,Z1343⟩,⟨(R u39 Z2035 39),(R Z6404 u88 88),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2817 120),Z7522,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z485 u14 14),(R Z4078 u76 76),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u29 Z1483 29),Z5443,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2223,Z6632,Z2223,Z2223⟩,⟨(R u124 Z3087 124),(R (R Z7651 u88 88) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4516,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5654,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6829,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3683,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1155,Z4821,Z1155,Z1155⟩,⟨(R u109 Z1905 109),(R Z6028 u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2588 49),(R Z7231 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z332,Z3874,Z332,Z332⟩,⟨Z1369,(R Z4981 u76 76),Z1369,Z1369⟩,⟨(R u120 Z2076 120),(R Z6476 u88 88),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u113 Z2921 113),Z7543,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4115 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1505 29),Z5502,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2251,(R Z6708 u128 128),Z2251,Z2251⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7686 u88 88) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z936,Z4552,Z936,Z936⟩,⟨Z1762,Z5712,Z1762,Z1762⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6846,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3543,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z997 20),Z4656,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1824,Z5768,Z1824,Z1824⟩,⟨(R u49 Z2495 49),Z6872,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z163,Z3730,Z163,Z163⟩,⟨Z1203,Z4857,Z1203,Z1203⟩,⟨Z1956,Z6156,Z1956,Z1956⟩,⟨(R u124 (R u120 Z2671 120) 124),Z7373,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R u16 Z370 16),Z3995,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1410,(R Z5010 u76 76),Z1410,Z1410⟩,⟨Z2166,Z6544,Z2166,Z2166⟩,⟨(R u124 Z2987 124),Z7578,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z583 16),Z4380,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1580 93),Z5553,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2299 45),Z6793,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3232,(R Z7740 u128 128),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),Z4729,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1845,Z5842,Z1845,Z1845⟩,⟨(R u113 Z2519 113),Z7004,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3773,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1304,Z4892,Z1304,Z1304⟩,⟨(R u39 Z1987 39),Z6264,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2764 120),(R Z7506 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4044,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 Z1446 124),(R Z5041 u76 76),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2189,Z6593,Z2189,Z2189⟩,⟨(R u124 Z3030 124),(R Z7635 u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4452,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1628,Z5606,Z1628,Z1628⟩,⟨(R u109 Z2325 109),Z6812,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3317,Z7825,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1127,Z4799,Z1127,Z1127⟩,⟨Z1861,Z5989,Z1861,Z1861⟩,⟨(R u113 Z2554 113),(R Z7107 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z288 78),Z3848,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1349,(R Z4966 u76 76),Z1349,Z1349⟩,⟨Z2043,Z6420,Z2043,Z2043⟩,⟨(R Z2839 u103 103),Z7531,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4084 u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 Z1488 93),Z5457,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2236,Z6645,Z2236,Z2236⟩,⟨(R u124 Z3094 124),(R Z7655 u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4528,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,Z5661,Z1723,Z1723⟩,⟨(R u109 Z2363 109),Z6833,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1169,Z4828,Z1169,Z1169⟩,⟨Z1924,(R Z6056 u88 88),Z1924,Z1924⟩,⟨(R u113 Z2602 113),Z7249,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3878,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1382,(R Z4986 u76 76),Z1382,Z1382⟩,⟨(R u109 Z2110 109),(R (R Z6489 u88 88) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2934 113),Z7548,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4120 u76 76),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1528 93),Z5521,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2260,Z6722,Z2260,Z2260⟩,⟨Z3176,(R Z7696 u128 128),Z3176,Z3176⟩⟩,⟨⟨Z962,Z4572,Z962,Z962⟩,⟨Z1789,Z5719,Z1789,Z1789⟩,⟨Z2435,Z6850,Z2435,Z2435⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3568,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1001 20),Z4675,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1828,Z5781,Z1828,Z1828⟩,⟨(R u49 Z2505 49),Z6894,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3737,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1209,Z4863,Z1209,Z1209⟩,⟨Z1963,Z6196,Z1963,Z1963⟩,⟨(R u113 Z2713 113),Z7492,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z376,Z4006,Z376,Z376⟩,⟨Z1414,(R Z5015 u76 76),Z1414,Z1414⟩,⟨Z2176,Z6560,Z2176,Z2176⟩,⟨Z2997,(R Z7587 u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4399,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1590 93),Z5572,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2308 45),Z6797,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3237,(R Z7753 u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z35,Z35⟩,⟨(R u93 Z1083 93),(R Z4736 u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1849,Z5856,Z1849,Z1849⟩,⟨(R u49 Z2524 49),Z7082,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z266,Z3795,Z266,Z266⟩,⟨Z1323,Z4903,Z1323,Z1323⟩,⟨(R u39 Z1999 39),Z6284,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2774 120),(R Z7510 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4064 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1471 29),(R Z5049 u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2209,Z6601,Z2209,Z2209⟩,⟨(R u124 Z3034 124),(R Z7639 u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z794 16),Z4479,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5620,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u45 Z2331 45),(R Z6819 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3325,(R Z7847 u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3671,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1142 u88 88),Z4807,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1865,Z6000,Z1865,Z1865⟩,⟨(R u113 Z2558 113),Z7165,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3854,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1355,(R Z4970 u76 76),Z1355,Z1355⟩,⟨(R u120 Z2068 120),Z6440,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2878 120),Z7535,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z522,(R Z4094 u76 76),Z522,Z522⟩,⟨(R u93 Z1493 93),Z5463,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2240,Z6660,Z2240,Z2240⟩,⟨(R u124 Z3102 124),(R Z7667 u88 88),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z926,Z4534,Z926,Z926⟩,⟨Z1736,Z5678,Z1736,Z1736⟩,⟨(R u45 Z2383 45),(R Z6838 u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1174,Z4837,Z1174,Z1174⟩,⟨Z1936,Z6084,Z1936,Z1936⟩,⟨(R u113 Z2612 113),(R Z7308 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3882,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1386,(R Z4992 u76 76),Z1386,Z1386⟩,⟨Z2133,Z6504,Z2133,Z2133⟩,⟨Z2965,Z7559,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z570 16),Z4328,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5532,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R Z2267 u60 60),Z6741,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3182,Z7706,Z3182,Z3182⟩⟩,⟨⟨(R Z983 u84 84),Z4588,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1811,Z5732,Z1811,Z1811⟩,⟨(R u16 Z2454 16),Z6854,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1005 20),Z4691,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1832,Z5800,Z1832,Z1832⟩,⟨(R u113 Z2509 113),Z6950,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3758,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u20 Z1218 20),Z4871,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1972,Z6212,Z1972,Z1972⟩,⟨Z2731,Z7497,Z2731,Z2731⟩⟩,⟨⟨Z392,Z4012,Z392,Z392⟩,⟨Z1419,(R Z5022 u76 76),Z1419,Z1419⟩,⟨Z2180,(R Z6568 u128 128),Z2180,Z2180⟩,⟨Z3017,Z7606,Z3017,Z3017⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4427,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1594 93),Z5587,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2314 109),Z6803,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3260 u128 128),Z7770,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,(R Z4740 u76 76),Z1108,Z1108⟩,⟨Z1853,Z5960,Z1853,Z1853⟩,⟨(R u49 Z2530 49),Z7086,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3811,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1330,(R Z4955 u76 76),Z1330,Z1330⟩,⟨Z2030,(R Z6356 u88 88),Z2030,Z2030⟩,⟨Z2787,Z7515,Z2787,Z2787⟩⟩,⟨⟨Z475,(R Z4070 u76 76),Z475,Z475⟩,⟨(R u29 Z1477 29),Z5426,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2214,Z6616,Z2214,Z2214⟩,⟨Z3051,(R Z7643 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u16 (R (R Z798 u14 14) u15 15) 16),Z4496,(R u16 (R (R Z798 u14 14) u15 15) 16),(R u16 (R (R Z798 u14 14) u15 15) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5645,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2337 45),(R Z6823 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3339⟩⟩,⟨⟨⟨Z88,Z3677,Z88,Z88⟩,⟨Z1146,Z4814,Z1146,Z1146⟩,⟨Z1869,Z6012,Z1869,Z1869⟩,⟨(R u49 Z2578 49),Z7206,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z321 u15 15),Z3861,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1359,(R Z4977 u76 76),Z1359,Z1359⟩,⟨(R u120 Z2072 120),(R Z6460 u88 88),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z7539,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z536,(R Z4102 u76 76),Z536,Z536⟩,⟨Z1500,Z5476,Z1500,Z1500⟩,⟨Z2244,Z6676,Z2244,Z2244⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7675 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z931 u84 84),Z4547,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1753,Z5701,Z1753,Z1753⟩,⟨(R u45 Z2394 45),Z6842,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1193,Z4844,Z1193,Z1193⟩,⟨Z1945,Z6120,Z1945,Z1945⟩,⟨(R u113 Z2616 113),(R Z7320 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3886,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1395,(R Z4997 u76 76),Z1395,Z1395⟩,⟨Z2151,Z6520,Z2151,Z2151⟩,⟨(R u124 Z2973 124),(R Z7568 u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z575,Z4347,Z575,Z575⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5537,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u124 Z2271 124),Z6755,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z3207 u128 128),Z7725,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z988,Z4603,Z988,Z988⟩,⟨Z1815,Z5738,Z1815,Z1815⟩,⟨Z2472,Z6859,Z2472,Z2472⟩,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3538,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z994 20),Z4651,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1821,Z5752,Z1821,Z1821⟩,⟨(R (R Z2486 u80 80) u128 128),Z6867,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z159,Z3726,Z159,Z159⟩,⟨(R Z1199 u88 88),Z4852,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1950,Z6140,Z1950,Z1950⟩,⟨(R u120 Z2660 120),Z7345,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u16 Z367 16),Z3990,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1407,(R Z5005 u76 76),Z1407,Z1407⟩,⟨Z2159,Z6537,Z2159,Z2159⟩,⟨(R u124 Z2984 124),(R Z7575 u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z580,Z4371,Z580,Z580⟩,⟨(R u29 Z1564 29),Z5546,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u124 Z2282 124),Z6770,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3220,Z7734,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1010 20),Z4706,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1837,Z5810,Z1837,Z1837⟩,⟨(R u113 Z2516 113),Z6987,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),Z4887,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1980 39),(R Z6248 u88 88),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R Z2757 u56 56),(R Z7503 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4031,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u20 Z1430 20),(R Z5036 u76 76),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2186,Z6584,Z2186,Z2186⟩,⟨(R u124 Z3026 124),(R Z7631 u128 128),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u79 Z767 79),Z4447,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1624,Z5601,Z1624,Z1624⟩,⟨(R u109 Z2320 109),Z6808,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3274,Z7789,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1118,(R Z4746 u76 76),Z1118,Z1118⟩,⟨Z1858,(R Z5983 u88 88),Z1858,Z1858⟩,⟨(R u113 Z2551 113),Z7092,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3842,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1344,(R Z4961 u76 76),Z1344,Z1344⟩,⟨(R u39 Z2037 39),Z6408,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2818 120),Z7523,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u78 Z491 78),(R Z4079 u76 76),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1484 93),Z5449,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2224,Z6633,Z2224,Z2224⟩,⟨(R u124 Z3088 124),(R Z7652 u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4519,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5656,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2360 109),Z6830,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3684,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1158,Z4824,Z1158,Z1158⟩,⟨(R u109 Z1906 109),Z6032,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2589 49),(R (R Z7237 u88 88) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3875,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1370,(R Z4982 u76 76),Z1370,Z1370⟩,⟨(R Z2078 u103 103),(R Z6480 u88 88),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u113 Z2927 113),Z7544,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4116 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1507 29),Z5508,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2253,(R Z6712 u128 128),Z2253,Z2253⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7687 u88 88) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u20 Z941 20),Z4556,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1763,Z5715,Z1763,Z1763⟩,⟨(R u109 Z2420 109),(R Z6847 u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3563,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z998 20),Z4667,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1825,Z5769,Z1825,Z1825⟩,⟨(R u49 Z2496 49),(R Z6873 u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z174,Z3732,Z174,Z174⟩,⟨Z1204,Z4858,Z1204,Z1204⟩,⟨Z1957,Z6164,Z1957,Z1957⟩,⟨(R u49 Z2682 49),Z7390,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3998,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1411,(R Z5011 u76 76),Z1411,Z1411⟩,⟨Z2170,Z6548,Z2170,Z2170⟩,⟨(R u124 Z2988 124),Z7580,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z584 16),Z4384,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1581 93),Z5554,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2301 45),(R Z6794 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3233,Z7741,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),Z4730,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1846,Z5845,Z1846,Z1846⟩,⟨(R u113 Z2521 113),Z7029,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z247,Z3774,Z247,Z247⟩,⟨Z1307,Z4893,Z1307,Z1307⟩,⟨(R u39 Z1989 39),Z6268,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2771 120),(R Z7507 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4047,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1452 124),(R Z5042 u76 76),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2197,Z6596,Z2197,Z2197⟩,⟨(R u124 Z3031 124),(R Z7636 u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4462,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5607,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6815,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3318,Z7835,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1131,Z4800,Z1131,Z1131⟩,⟨Z1862,Z5992,Z1862,Z1862⟩,⟨(R u113 Z2555 113),(R (R Z7117 u88 88) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z289,Z3850,Z289,Z289⟩,⟨Z1350,(R Z4967 u76 76),Z1350,Z1350⟩,⟨Z2045,Z6428,Z2045,Z2045⟩,⟨(R u120 Z2867 120),Z7532,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u78 Z504 78),(R Z4086 u76 76),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 Z1489 93),Z5458,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2237,(R Z6649 u128 128),Z2237,Z2237⟩,⟨(R u124 Z3098 124),(R Z7657 u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4530,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1733,Z5662,Z1733,Z1733⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6834,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1170,Z4832,Z1170,Z1170⟩,⟨Z1930,Z6068,Z1930,Z1930⟩,⟨(R u113 Z2603 113),Z7257,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z353,Z3879,Z353,Z353⟩,⟨Z1383,(R Z4989 u76 76),Z1383,Z1383⟩,⟨(R u109 Z2116 109),(R (R Z6492 u88 88) u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2942,(R Z7551 u128 128),Z2942,Z2942⟩⟩,⟨⟨Z567,Z4314,Z567,Z567⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5526,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R Z2263 u60 60),Z6723,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3179,Z7699,Z3179,Z3179⟩⟩,⟨⟨Z979,Z4583,Z979,Z979⟩,⟨Z1799,Z5720,Z1799,Z1799⟩,⟨(R u16 Z2445 16),Z6851,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1002 20),Z4676,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1829,Z5782,Z1829,Z1829⟩,⟨(R u113 Z2506 113),Z6921,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3738,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z1212 20),Z4866,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1967,Z6200,Z1967,Z1967⟩,⟨(R u113 Z2714 113),Z7493,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z380,Z4007,Z380,Z380⟩,⟨(R u20 Z1415 20),(R Z5016 u76 76),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2177,Z6561,Z2177,Z2177⟩,⟨Z2999,Z7588,Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4403,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5576,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2310 45),Z6798,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3254,(R Z7758 u128 128),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1091,(R Z4737 u76 76),Z1091,Z1091⟩,⟨Z1850,Z5862,Z1850,Z1850⟩,⟨(R u49 Z2525 49),(R Z7083 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3797,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1327,(R Z4952 u76 76),Z1327,Z1327⟩,⟨(R u39 Z2001 39),Z6288,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2775 120),(R (R Z7511 u88 88) u128 128),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4066 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1472 29),(R Z5050 u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2210,Z6604,Z2210,Z2210⟩,⟨(R u124 Z3035 124),(R Z7640 u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u16 Z795 16),Z4487,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5623,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u45 Z2332 45),(R Z6820 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3326,(R Z7848 u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1143 u88 88),Z4808,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1866,Z6001,Z1866,Z1866⟩,⟨Z2575,(R Z7169 u128 128),Z2575,Z2575⟩⟩,⟨⟨Z296,Z3855,Z296,Z296⟩,⟨Z1356,(R Z4972 u76 76),Z1356,Z1356⟩,⟨Z2069,(R Z6448 u128 128),Z2069,Z2069⟩,⟨(R (R u120 Z2887 120) u128 128),Z7536,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R Z533 u15 15),(R Z4095 u76 76),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u93 Z1495 93),Z5467,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2241,Z6664,Z2241,Z2241⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7670 u88 88),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z927,Z4535,Z927,Z927⟩,⟨Z1749,Z5688,Z1749,Z1749⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6839,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3715,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1187,Z4838,Z1187,Z1187⟩,⟨Z1937,Z6088,Z1937,Z1937⟩,⟨(R u113 Z2613 113),Z7311,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z359,Z3883,Z359,Z359⟩,⟨Z1388,(R Z4993 u76 76),Z1388,Z1388⟩,⟨Z2136,Z6508,Z2136,Z2136⟩,⟨(R Z2967 u60 60),(R Z7565 u128 128),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 Z571 16),Z4332,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1533 93),Z5533,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2268 u60 60),Z6748,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3183,(R Z7711 u128 128),Z3183,Z3183⟩⟩,⟨⟨(R Z984 u84 84),Z4595,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1812 u103 103),Z5733,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u16 Z2455 16),(R Z6855 u128 128),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1006 20),Z4692,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1833,Z5801,Z1833,Z1833⟩,⟨(R u113 Z2510 113),(R Z6971 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z194,Z3759,Z194,Z194⟩,⟨Z1254,Z4874,Z1254,Z1254⟩,⟨Z1973,Z6220,Z1973,Z1973⟩,⟨Z2734,Z7498,Z2734,Z2734⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4015,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u20 Z1421 20),(R Z5023 u76 76),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2182,Z6572,Z2182,Z2182⟩,⟨Z3018,Z7612,Z3018,Z3018⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4431,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5593,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 Z2315 109),Z6804,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3261 u128 128),Z7776,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1111,(R Z4741 u76 76),Z1111,Z1111⟩,⟨Z1854,Z5964,Z1854,Z1854⟩,⟨(R u49 Z2531 49),Z7087,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u78 Z275 78),Z3813,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1333,(R Z4956 u76 76),Z1333,Z1333⟩,⟨(R u39 Z2031 39),Z6368,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u39 Z2801 39),Z7516,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4071 u76 76),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u29 Z1478 29),Z5434,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2215,Z6620,Z2215,Z2215⟩,⟨(R u124 Z3080 124),(R Z7645 u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 (R (R Z799 u14 14) u15 15) 16),Z4506,(R u16 (R (R Z799 u14 14) u15 15) 16),(R u16 (R (R Z799 u14 14) u15 15) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5646,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2356 109),(R Z6824 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3679,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1147 u88 88),Z4815,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1870,Z6016,Z1870,Z1870⟩,⟨(R u49 Z2579 49),Z7207,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3866,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1360,(R Z4978 u76 76),Z1360,Z1360⟩,⟨(R u120 Z2073 120),(R Z6464 u88 88),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z7540,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z537 u15 15),(R Z4103 u76 76),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u29 Z1501 29),Z5489,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2246,Z6680,Z2246,Z2246⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7677 u88 88) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z932 u84 84),Z4548,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1759,Z5708,Z1759,Z1759⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6843,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3721,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1195 u88 88),Z4847,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1946,(R Z6124 u88 88),Z1946,Z1946⟩,⟨(R u113 Z2617 113),(R Z7332 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z363,Z3889,Z363,Z363⟩,⟨Z1396,(R Z5000 u76 76),Z1396,Z1396⟩,⟨Z2152,Z6524,Z2152,Z2152⟩,⟨(R u124 Z2975 124),(R Z7570 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z576 16),Z4350,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1553,Z5540,Z1553,Z1553⟩,⟨Z2273,Z6756,Z2273,Z2273⟩,⟨(R Z3208 u128 128),(R Z7726 u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u20 Z990 20),Z4604,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1817 u103 103),Z5741,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2482 u128 128),Z6863,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3539,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z995 20),Z4652,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1822,Z5759,Z1822,Z1822⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6868 u128 128),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R u20 Z160 20),Z3727,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1200,Z4853,Z1200,Z1200⟩,⟨Z1951,Z6148,Z1951,Z1951⟩,⟨(R u124 Z2662 124),(R Z7352 u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u16 Z368 16),Z3991,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1408,(R Z5006 u76 76),Z1408,Z1408⟩,⟨Z2161,Z6540,Z2161,Z2161⟩,⟨(R u124 Z2985 124),(R Z7576 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z581,Z4378,Z581,Z581⟩,⟨(R u29 Z1566 29),Z5549,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u124 Z2285 124),Z6772,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3228,Z7735,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1042,Z4707,Z1042,Z1042⟩,⟨Z1838,Z5816,Z1838,Z1838⟩,⟨(R u113 Z2517 113),(R Z6991 u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),Z4888,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1983 39),Z6252,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2762 120),(R Z7504 u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4032,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1440,(R Z5037 u76 76),Z1440,Z1440⟩,⟨Z2187,Z6588,Z2187,Z2187⟩,⟨(R u124 Z3028 124),(R Z7633 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u79 Z768 79),Z4450,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u16 Z1625 16),Z5602,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2322 109),Z6809,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3280,Z7810,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1119,(R Z4749 u76 76),Z1119,Z1119⟩,⟨Z1859,(R Z5984 u88 88),Z1859,Z1859⟩,⟨(R u113 Z2552 113),Z7093,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z285,Z3843,Z285,Z285⟩,⟨Z1347,(R Z4964 u76 76),Z1347,Z1347⟩,⟨(R u39 Z2039 39),Z6412,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2820 120),Z7524,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4080 u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 Z1485 93),Z5454,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2232,Z6636,Z2232,Z2232⟩,⟨(R u124 Z3092 124),(R Z7653 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4520,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5657,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2361 109),Z6831,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3688,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1160,Z4825,Z1160,Z1160⟩,⟨(R u109 Z1917 109),Z6036,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2590 49),(R Z7247 u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3876,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1380,(R Z4984 u76 76),Z1380,Z1380⟩,⟨Z2083,(R Z6484 u88 88),Z2083,Z2083⟩,⟨(R u113 Z2928 113),(R Z7545 u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4118 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1509 29),Z5510,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2255,(R Z6719 u88 88),Z2255,Z2255⟩,⟨Z3158,Z7688,Z3158,Z3158⟩⟩,⟨⟨Z953,Z4566,Z953,Z953⟩,⟨Z1765,Z5716,Z1765,Z1765⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6848,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3564,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z999 20),Z4668,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1826,Z5772,Z1826,Z1826⟩,⟨(R u49 Z2497 49),Z6875,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z180,Z3733,Z180,Z180⟩,⟨(R u20 Z1206 20),Z4861,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1960,(R Z6188 u88 88),Z1960,Z1960⟩,⟨Z2705,(R Z7489 u88 88),Z2705,Z2705⟩⟩,⟨⟨Z372,Z3999,Z372,Z372⟩,⟨Z1412,(R Z5012 u76 76),Z1412,Z1412⟩,⟨Z2171,Z6552,Z2171,Z2171⟩,⟨Z2989,Z7582,Z2989,Z2989⟩⟩,⟨⟨Z585,Z4395,Z585,Z585⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5566,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2305 45),Z6795,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3234,Z7742,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),Z4731,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,Z5846,Z1847,Z1847⟩,⟨Z2522,Z7039,Z2522,Z2522⟩⟩,⟨⟨Z257,Z3793,Z257,Z257⟩,⟨Z1316,Z4896,Z1316,Z1316⟩,⟨(R u39 Z1996 39),Z6272,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2772 120),(R Z7508 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4062 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5045 u76 76),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2198,(R Z6597 u128 128),Z2198,Z2198⟩,⟨(R u124 Z3032 124),(R Z7637 u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4470,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5612,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2329,(R Z6817 u128 128),Z2329,Z2329⟩,⟨Z3323,Z7844,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1138,Z4802,Z1138,Z1138⟩,⟨Z1863,Z5993,Z1863,Z1863⟩,⟨(R u113 Z2556 113),(R Z7127 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3852,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1353,(R Z4968 u76 76),Z1353,Z1353⟩,⟨(R Z2056 u56 56),Z6432,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2869 120),Z7533,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4087 u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1490 93),Z5459,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2238,(R Z6652 u128 128),Z2238,Z2238⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7659 u88 88) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z883,Z4531,Z883,Z883⟩,⟨Z1734,Z5667,Z1734,Z1734⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6835,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1172,Z4833,Z1172,Z1172⟩,⟨Z1931,Z6072,Z1931,Z1931⟩,⟨(R u113 Z2604 113),Z7284,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,Z3880,Z354,Z354⟩,⟨Z1384,(R Z4990 u76 76),Z1384,Z1384⟩,⟨(R u109 Z2121 109),Z6496,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,Z7553,Z2946,Z2946⟩⟩,⟨⟨Z568,Z4326,Z568,Z568⟩,⟨(R u93 Z1530 93),Z5527,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2265 u60 60),Z6724,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3180,Z7702,Z3180,Z3180⟩⟩,⟨⟨Z980,Z4584,Z980,Z980⟩,⟨Z1800,Z5723,Z1800,Z1800⟩,⟨(R u16 Z2451 16),Z6852,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1003 20),Z4687,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1830,Z5788,Z1830,Z1830⟩,⟨(R u113 Z2507 113),(R Z6947 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3739,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u20 Z1213 20),Z4867,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1969,Z6204,Z1969,Z1969⟩,⟨(R u113 Z2719 113),Z7494,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z383,Z4008,Z383,Z383⟩,⟨Z1416,(R Z5019 u76 76),Z1416,Z1416⟩,⟨Z2178,Z6564,Z2178,Z2178⟩,⟨Z3011,Z7590,Z3011,Z3011⟩⟩,⟨⟨(R u78 Z714 78),Z4404,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1592 93),Z5579,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2312 45),Z6799,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3258 u128 128),Z7761,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,(R Z4738 u76 76),Z1095,Z1095⟩,⟨Z1851,Z5868,Z1851,Z1851⟩,⟨(R u49 Z2527 49),Z7084,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3799,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1328,(R Z4953 u76 76),Z1328,Z1328⟩,⟨(R u39 Z2002 39),(R Z6292 u128 128),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2776 120),Z7513,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4067 u76 76),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1473 29),(R Z5056 u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2211,Z6608,Z2211,Z2211⟩,⟨Z3038,(R Z7641 u88 88),Z3038,Z3038⟩⟩,⟨⟨(R u16 Z796 16),Z4494,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5633,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u45 Z2334 45),(R Z6821 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3674,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1144 u88 88),Z4811,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1867,Z6004,Z1867,Z1867⟩,⟨(R u49 Z2576 49),Z7181,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,Z3856,Z300,Z300⟩,⟨Z1357,(R Z4973 u76 76),Z1357,Z1357⟩,⟨(R u120 Z2070 120),(R Z6452 u88 88),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z7537,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z534 u15 15),(R Z4099 u76 76),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u93 Z1497 93),Z5468,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2242,Z6668,Z2242,Z2242⟩,⟨Z3105,(R Z7671 u88 88),Z3105,Z3105⟩⟩,⟨⟨Z928,Z4536,Z928,Z928⟩,⟨Z1751,Z5693,Z1751,Z1751⟩,⟨(R u45 Z2385 45),Z6840,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1190,Z4839,Z1190,Z1190⟩,⟨Z1941,Z6108,Z1941,Z1941⟩,⟨(R u113 Z2614 113),Z7312,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,Z3884,Z360,Z360⟩,⟨Z1392,(R Z4995 u76 76),Z1392,Z1392⟩,⟨Z2144,Z6512,Z2144,Z2144⟩,⟨(R Z2968 u60 60),(R Z7566 u128 128),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u16 Z572 16),Z4343,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5535,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2269,(R Z6752 u88 88),Z2269,Z2269⟩,⟨(R Z3205 u128 128),(R Z7717 u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z985 u84 84),Z4599,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1813 u103 103),Z5736,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2456,Z6856,Z2456,Z2456⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1007 20),Z4702,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1834,Z5802,Z1834,Z1834⟩,⟨(R u113 Z2511 113),(R Z6973 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3760,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),Z4875,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,Z6224,Z1974,Z1974⟩,⟨Z2742,(R Z7500 u128 128),Z2742,Z2742⟩⟩,⟨⟨(R Z401 u80 80),Z4022,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u20 Z1424 20),(R Z5024 u76 76),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2183,Z6573,Z2183,Z2183⟩,⟨(R Z3020 u60 60),(R Z7622 u128 128),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4442,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1606,Z5597,Z1606,Z1606⟩,⟨(R u109 Z2316 109),(R Z6805 u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3263,(R Z7781 u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R Z4742 u76 76),Z1114,Z1114⟩,⟨Z1855,Z5968,Z1855,Z1855⟩,⟨(R u49 Z2532 49),Z7088,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z276,Z3816,Z276,Z276⟩,⟨Z1335,(R Z4957 u76 76),Z1335,Z1335⟩,⟨(R u39 Z2032 39),Z6380,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u39 Z2807 39),Z7517,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z482 u14 14),(R Z4074 u76 76),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u29 Z1479 29),Z5438,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2219,Z6624,Z2219,Z2219⟩,⟨(R u124 Z3082 124),(R Z7646 u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4514,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5652,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2357 109),(R Z6826 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z4819,Z1148,Z1148⟩,⟨Z1871,Z6020,Z1871,Z1871⟩,⟨(R u49 Z2586 49),(R Z7215 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z329,Z3868,Z329,Z329⟩,⟨Z1362,(R Z4979 u76 76),Z1362,Z1362⟩,⟨Z2074,(R Z6468 u88 88),Z2074,Z2074⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7541,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4104 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1502 29),Z5494,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2247,Z6684,Z2247,Z2247⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7680 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z933 u84 84),Z4550,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1760,Z5710,Z1760,Z1760⟩,⟨(R u109 Z2409 109),Z6844,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1196 u88 88),Z4848,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1947,Z6128,Z1947,Z1947⟩,⟨Z2628,(R Z7336 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u16 Z364 16),(R Z3974 u76 76),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1400,(R Z5001 u76 76),Z1400,Z1400⟩,⟨Z2156,(R Z6532 u128 128),Z2156,Z2156⟩,⟨(R u124 Z2976 124),(R Z7571 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z577 16),Z4351,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1554 29),Z5541,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u124 Z2274 124),Z6757,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3209,(R Z7729 u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u20 Z991 20),Z4615,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1818,Z5742,Z1818,Z1818⟩,⟨(R Z2483 u80 80),Z6864,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3540,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z996 20),Z4655,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1823,Z5760,Z1823,Z1823⟩,⟨(R u49 Z2492 49),Z6871,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u20 Z161 20),Z3729,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1202 20),Z4854,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1954,Z6152,Z1954,Z1954⟩,⟨(R u124 (R u120 Z2665 120) 124),Z7353,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z369,Z3994,Z369,Z369⟩,⟨Z1409,(R Z5007 u76 76),Z1409,Z1409⟩,⟨Z2162,Z6541,Z2162,Z2162⟩,⟨(R u124 Z2986 124),(R (R Z7577 u88 88) u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z582 16),Z4379,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1568 29),Z5552,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2290 u76 76),Z6777,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3229,Z7739,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),Z4708,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1840,Z5841,Z1840,Z1840⟩,⟨(R u113 Z2518 113),Z6994,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),Z4889,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1984 39),Z6256,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2763 120),(R Z7505 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z406,Z4043,Z406,Z406⟩,⟨(R u124 Z1443 124),(R Z5040 u76 76),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2188,Z6592,Z2188,Z2188⟩,⟨(R u124 Z3029 124),(R Z7634 u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4451,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u16 Z1626 16),Z5603,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2323 109),Z6811,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3289 u56 56) u60 60),(R Z7822 u128 128),(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1121,(R Z4750 u76 76),Z1121,Z1121⟩,⟨Z1860,Z5988,Z1860,Z1860⟩,⟨(R u113 Z2553 113),(R Z7106 u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3847,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1348,(R Z4965 u76 76),Z1348,Z1348⟩,⟨Z2041,Z6416,Z2041,Z2041⟩,⟨(R u120 Z2822 120),Z7525,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4083 u76 76),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1486 93),Z5455,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2235,Z6644,Z2235,Z2235⟩,⟨(R u124 Z3093 124),(R Z7654 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4527,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,Z5658,Z1712,Z1712⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6832,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3691,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1167,Z4827,Z1167,Z1167⟩,⟨(R Z1920 u103 103),Z6052,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2591 49),Z7248,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3877,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1381,(R Z4985 u76 76),Z1381,Z1381⟩,⟨(R u45 Z2084 45),(R Z6488 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),Z7546,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4119 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1527 93),Z5516,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2257,Z6720,Z2257,Z2257⟩,⟨Z3169,Z7691,Z3169,Z3169⟩⟩,⟨⟨Z954,Z4571,Z954,Z954⟩,⟨(R u39 Z1770 39),Z5718,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6849,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3566,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z1000 20),Z4671,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1827,Z5774,Z1827,Z1827⟩,⟨(R u49 Z2499 49),Z6876,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3735,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z1207 20),Z4862,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1962,Z6192,Z1962,Z1962⟩,⟨(R u113 Z2708 113),Z7490,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z373 16),Z4003,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1413,(R Z5014 u76 76),Z1413,Z1413⟩,⟨Z2175,Z6556,Z2175,Z2175⟩,⟨Z2990,Z7585,Z2990,Z2990⟩⟩,⟨⟨Z589,Z4396,Z589,Z589⟩,⟨(R u93 Z1583 93),Z5567,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2306 45),Z6796,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3235,Z7748,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),Z4732,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,Z5855,Z1848,Z1848⟩,⟨(R u49 Z2523 49),Z7054,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z263,Z3794,Z263,Z263⟩,⟨Z1322,Z4897,Z1322,Z1322⟩,⟨(R u39 Z1998 39),Z6280,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2773 120),(R Z7509 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4063 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1470 29),(R Z5046 u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2199,(R Z6600 u128 128),Z2199,Z2199⟩,⟨(R u124 Z3033 124),(R Z7638 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4471,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5616,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2330 45),(R Z6818 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3324,Z7846,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,Z4803,Z1140,Z1140⟩,⟨Z1864,Z5996,Z1864,Z1864⟩,⟨(R u113 Z2557 113),Z7140,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3853,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1354,(R Z4969 u76 76),Z1354,Z1354⟩,⟨Z2067,Z6436,Z2067,Z2067⟩,⟨(R u120 Z2872 120),Z7534,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z512,(R Z4088 u76 76),Z512,Z512⟩,⟨(R u93 Z1492 93),Z5462,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2239,Z6656,Z2239,Z2239⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7661 u88 88),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u20 Z894 20),Z4532,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1735,Z5675,Z1735,Z1735⟩,⟨Z2382,Z6836,Z2382,Z2382⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1173,Z4836,Z1173,Z1173⟩,⟨Z1934,Z6080,Z1934,Z1934⟩,⟨(R u113 Z2605 113),Z7285,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z356,Z3881,Z356,Z356⟩,⟨Z1385,(R Z4991 u76 76),Z1385,Z1385⟩,⟨(R u109 Z2122 109),Z6500,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2952,(R Z7556 u128 128),Z2952,Z2952⟩⟩,⟨⟨Z569,Z4327,Z569,Z569⟩,⟨(R u93 Z1531 93),Z5531,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2266 u60 60),Z6737,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3181,(R Z7704 u128 128),Z3181,Z3181⟩⟩,⟨⟨Z981,Z4587,Z981,Z981⟩,⟨Z1801,Z5724,Z1801,Z1801⟩,⟨(R u16 Z2453 16),Z6853,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1004 20),Z4688,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1831,Z5796,Z1831,Z1831⟩,⟨(R u113 Z2508 113),Z6948,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3756,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1215,Z4870,Z1215,Z1215⟩,⟨Z1971,Z6208,Z1971,Z1971⟩,⟨(R u113 Z2720 113),Z7495,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z386,Z4010,Z386,Z386⟩,⟨(R u20 Z1418 20),(R Z5020 u76 76),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2179,(R Z6565 u128 128),Z2179,Z2179⟩,⟨Z3012,Z7598,Z3012,Z3012⟩⟩,⟨⟨(R u78 Z717 78),Z4426,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5580,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2313 109),Z6800,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3259 u128 128),Z7769,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1107,(R Z4739 u76 76),Z1107,Z1107⟩,⟨Z1852,Z5922,Z1852,Z1852⟩,⟨(R u49 Z2528 49),Z7085,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z270,Z3803,Z270,Z270⟩,⟨Z1329,(R Z4954 u76 76),Z1329,Z1329⟩,⟨(R u39 Z2003 39),Z6352,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2785,Z7514,Z2785,Z2785⟩⟩,⟨⟨Z459,(R Z4068 u76 76),Z459,Z459⟩,⟨(R u29 Z1475 29),Z5420,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2212,Z6612,Z2212,Z2212⟩,⟨Z3043,(R (R Z7642 u88 88) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R u16 Z797 16),Z4495,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5638,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2335 45),(R Z6822 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1145 u88 88),Z4813,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1868,Z6008,Z1868,Z1868⟩,⟨(R u49 Z2577 49),(R Z7203 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3857,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1358,(R Z4974 u76 76),Z1358,Z1358⟩,⟨Z2071,(R Z6456 u88 88),Z2071,Z2071⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7538 u128 128),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z535 u15 15),(R Z4100 u76 76),(R Z535 u15 15),(R Z535 u15 15)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5471,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2243,(R Z6672 u128 128),Z2243,Z2243⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7672 u88 88) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z930 u84 84),Z4546,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1752,Z5700,Z1752,Z1752⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6841,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1192,Z4843,Z1192,Z1192⟩,⟨Z1943,Z6116,Z1943,Z1943⟩,⟨(R u113 Z2615 113),Z7313,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3885,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1394,(R Z4996 u76 76),Z1394,Z1394⟩,⟨Z2150,Z6516,Z2150,Z2150⟩,⟨(R Z2970 u60 60),(R Z7567 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z574,Z4346,Z574,Z574⟩,⟨(R u93 Z1535 93),Z5536,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2270,Z6754,Z2270,Z2270⟩,⟨(R Z3206 u128 128),(R Z7722 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z986 u84 84),Z4602,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1814 u103 103),Z5737,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2466,Z6857,Z2466,Z2466⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1008 20),Z4703,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1835,Z5805,Z1835,Z1835⟩,⟨(R u113 Z2513 113),(R Z6974 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3761,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1281 93),Z4883,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,(R Z6232 u128 128),Z1975,Z1975⟩,⟨Z2754,(R Z7501 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z402 u88 88),Z4023,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1425,(R Z5027 u76 76),Z1425,Z1425⟩,⟨Z2184,Z6576,Z2184,Z2184⟩,⟨(R Z3021 u60 60),Z7625,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4443,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u16 Z1616 16),Z5598,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u109 Z2318 109),(R Z6806 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3267,Z7784,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1116,(R Z4744 u76 76),Z1116,Z1116⟩,⟨Z1856,Z5980,Z1856,Z1856⟩,⟨(R u113 Z2549 113),Z7089,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3823,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1341,(R Z4959 u76 76),Z1341,Z1341⟩,⟨(R u39 Z2034 39),(R Z6400 u128 128),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2815 120),(R Z7521 u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z483,(R Z4075 u76 76),Z483,Z483⟩,⟨(R u29 Z1480 29),Z5441,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2222,(R Z6628 u128 128),Z2222,Z2222⟩,⟨(R u124 Z3086 124),(R Z7648 u88 88),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4515,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5653,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2358 109),(R (R Z6828 u88 88) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3682,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1154,Z4820,Z1154,Z1154⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6024,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2587 49),(R Z7227 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3873,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1368,(R Z4980 u76 76),Z1368,Z1368⟩,⟨(R u120 Z2075 120),(R Z6472 u88 88),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u49 Z2895 49),Z7542,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4114 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1504 29),Z5501,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2249,(R Z6688 u128 128),Z2249,Z2249⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7684 u88 88) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z934,Z4551,Z934,Z934⟩,⟨Z1761,Z5711,Z1761,Z1761⟩,⟨(R u109 Z2411 109),Z6845,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3432⟩⟩,⟨⟨⟨Z141,Z3724,Z141,Z141⟩,⟨(R Z1197 u88 88),Z4849,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1948,Z6132,Z1948,Z1948⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7341 u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z365,(R Z3975 u76 76),Z365,Z365⟩,⟨Z1402,(R Z5002 u76 76),Z1402,Z1402⟩,⟨Z2157,Z6533,Z2157,Z2157⟩,⟨Z2978,(R Z7572 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u16 Z578 16),Z4352,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1555 29),Z5542,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u124 Z2276 124),(R Z6767 u88 88),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3211,(R Z7731 u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u20 Z992 20),Z4616,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1819,Z5745,Z1819,Z1819⟩,⟨(R (R Z2484 u80 80) u128 128),Z6865,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3534⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30136 ok30136)
