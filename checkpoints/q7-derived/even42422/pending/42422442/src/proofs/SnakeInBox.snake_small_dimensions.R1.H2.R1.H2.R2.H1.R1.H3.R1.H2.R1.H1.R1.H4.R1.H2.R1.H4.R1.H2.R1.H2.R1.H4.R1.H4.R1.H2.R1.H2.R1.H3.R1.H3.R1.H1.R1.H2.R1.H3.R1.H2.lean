import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s21642 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 107212987498526) (lf 90117) (lf 90117)) (node (lf 97318524510375) (lf 7896026213243641315372) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192721) (lf 7231790286609372577804) (lf 62128917192721) (lf 62128917192721)) (lf 1675403390463279188)) (node (node (lf 9195012228) (lf 1080949679992307728) (lf 9195012228) (lf 9195012228)) (node (lf 31339772698647) (lf 8855392018564662329398) (lf 31339772698647) (lf 31339772698647)) (node (lf 778315) (lf 8707601874500905631764) (lf 778315) (lf 778315)) (lf 140204243271870)) (node (node (lf 810733704834072708) (lf 105564659515436) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548445) (lf 936833943771676680) (lf 1548445) (lf 1548445)) (node (lf 1990885) (lf 7674728331454972461094) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 810742502000967812) (lf 117661971955796) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964745) (lf 972886381565771846) (lf 48933166964745) (lf 48933166964745)) (lf 16175177963) (lf 3342711))) (node (node (node (lf 1597579) (lf 1080971124630487086) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715618958) (lf 8265096202707324796972) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 882802293383659532) (lf 1744981) (lf 1744981)) (lf 13798732086116386390102)) (node (node (lf 42334217805837) (lf 100060793061392) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010591510958326464662) (lf 7896161332227578953792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 6789140491931134230550) (lf 6510321693) (lf 6510321693)) (lf 3178761)) (node (node (lf 963870386419851410) (lf 117659421818926) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819292335) (lf 698139315632504846) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 1071975470382039128) (lf 7852630117) (lf 7852630117)) (lf 3260743)) (node (node (lf 3825524773) (lf 7896017197248293535772) (lf 3825524773) (lf 3825524773)) (node (lf 1679437) (lf 6789068426640514777096) (lf 1679437) (lf 1679437)) (lf 69826572574767) (lf 13086818320))) (node (node (node (lf 13221568645) (lf 131954482479176) (lf 13221568645) (lf 13221568645)) (node (lf 12282388627) (lf 1080959575597367342) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834291348) (lf 8781316789903305113614) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140204310323415)) (node (node (lf 43433863667727) (lf 1080981565829988368) (lf 43433863667727) (lf 43433863667727)) (node (lf 499763) (lf 1080987063388209224) (lf 499763) (lf 499763)) (node (lf 6510338127) (lf 936845490522816548) (lf 6510338127) (lf 6510338127)) (lf 3473693)) (node (node (lf 12684861581) (lf 12214452278) (lf 12684861581) (lf 12684861581)) (node (lf 1630403) (lf 96768030367780) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 8560262136579375169606) (lf 7047274567) (lf 7047274567)) (lf 3211609)) (node (node (lf 11745452171) (lf 6641602572536254922782) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 7674593206973476683784) (lf 130305886822541) (lf 130305886822541)) (lf 1974385) (lf 13087703092))) (node (node (node (lf 9597689991) (lf 12080021520) (lf 9597689991) (lf 9597689991)) (node (lf 101716973740181) (lf 8265060178308352278580) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 1071953477867782158) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 135256306679992)) (node (node (lf 1225023080250851340) (lf 94568603549726) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 855787295240175770) (lf 1144046255204073550) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843297) (lf 7674737337554715590692) (lf 1843297) (lf 1843297)) (lf 3359023)) (node (node (lf 15101075615) (lf 14227767368) (lf 15101075615) (lf 15101075615)) (node (lf 98531217821732469624815622) (lf 114361021718608) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9076870068535266164902) (lf 3211625)) (node (node (lf 103915728511117) (lf 7896071241543333707806) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523155985) (lf 7969876220142187741192) (lf 44535523155985) (lf 44535523155985)) (lf 132507057856689) (lf 15033172003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144021518340046878) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318524477583) (lf 7822284272944942678060) (lf 97318524477583) (lf 97318524477583)) (node (lf 15034097868) (lf 8781316788803793485836) (lf 15034097868) (lf 15034097868)) (lf 16443662517)) (node (node (lf 1122436) (lf 1144001175226662928) (lf 1122436) (lf 1122436)) (node (lf 93694038668630720082395158) (lf 9371954895824997842998) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810643) (lf 936845489449074708) (lf 1810643) (lf 1810643)) (lf 8523751521)) (node (node (lf 7822230220957683957892) (lf 116559775957036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362592287) (lf 1098963530357309448) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 1044936280431722552) (lf 1990887) (lf 1990887)) (lf 3473729)) (node (node (lf 8412526040113556504708) (lf 123159664394326) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 1099009161364930670) (lf 44535120437257) (lf 44535120437257)) (lf 16175177957) (lf 3416479))) (node (node (node (lf 1089541) (lf 1080971125033140276) (lf 1089541) (lf 1089541)) (node (lf 132504104607919) (lf 8855446056262632734764) (lf 132504104607919) (lf 132504104607919)) (node (lf 64327403610133) (lf 1044931879969292300) (lf 64327403610133) (lf 64327403610133)) (lf 13798732086115580952630)) (node (node (lf 774704907278172292) (lf 112155286896656) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076653869361651826838) (lf 9371909865326282195008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 891809493309505558) (lf 15101305045) (lf 15101305045)) (lf 3244303)) (node (node (lf 237595) (lf 100067638165556) (lf 237595) (lf 237595)) (node (lf 17114325167) (lf 891797947900542990) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 7674737355146901635140) (lf 15906709733) (lf 15906709733)) (lf 3490125)) (node (node (lf 7046897703) (lf 7896071240443822080028) (lf 7046897703) (lf 7046897703)) (node (lf 59928551661581) (lf 792716006916276232) (lf 59928551661581) (lf 59928551661581)) (lf 140203907735787) (lf 117660831105040))) (node (node (node (lf 11074183301) (lf 1144026466477916236) (lf 11074183301) (lf 11074183301)) (node (lf 31339638579237) (lf 9371954891426951331886) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254295) (lf 792723703900438542) (lf 65426915254295) (lf 65426915254295)) (lf 9372058511608756486326)) (node (node (lf 96217938911367) (lf 95667980976156) (lf 96217938911367) (lf 96217938911367)) (node (lf 417835) (lf 1144026463994495052) (lf 417835) (lf 417835)) (node (lf 8523604055) (lf 1098975077108449316) (lf 8523604055) (lf 8523604055)) (lf 3408159)) (node (node (lf 10551816850382935736334) (lf 131953610063926) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 46734412161093) (lf 1044925283906158628) (lf 46734412161093) (lf 46734412161093)) (lf 7986798631) (lf 3473755)) (node (node (lf 59926403915789) (lf 8264925058224903012382) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 882802293115224072) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129856913489) (lf 13087801408))) (node (node (node (lf 10134610055) (lf 13690830864) (lf 10134610055) (lf 10134610055)) (node (lf 103916265447573) (lf 1008905279020580916) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 8707691943194918322190) (lf 1777753) (lf 1777753)) (lf 1040507)) (node (node (lf 1543675923) (lf 105563719991326) (lf 1543675923) (lf 1543675923)) (node (lf 4362575901) (lf 9371954913417183887446) (lf 4362575901) (lf 4362575901)) (node (lf 15101321433) (lf 8781587017975575740452) (lf 15101321433) (lf 15101321433)) (lf 3522863)) (node (node (lf 123158188507292) (lf 17046683720) (lf 123158188507292) (lf 123158188507292)) (node (lf 117661100425350) (lf 130853696135278) (lf 117661100425350) (lf 117661100425350)) (lf 16175145189) (lf 3408241)) (node (node (lf 8707709976289488486564) (lf 963857187447881758) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192783) (lf 8560181037701221892104) (lf 62128917192783) (lf 62128917192783)) (lf 1085498367919587504) (lf 16107462768)))) (node (node (node (node (lf 1335429) (lf 864785697394393132) (lf 1335429) (lf 1335429)) (node (lf 96218744414351) (lf 918828887084433452) (lf 96218744414351) (lf 96218744414351)) (node (lf 131956429430988) (lf 7674584201973245181964) (lf 131956429430988) (lf 131956429430988)) (lf 2007253)) (node (node (lf 13624254603) (lf 1144008871808172048) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669491) (lf 1080969471201968192) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827019) (lf 8781478922788425629716) (lf 1827019) (lf 1827019)) (lf 3195139)) (node (node (lf 10256777031044682629126) (lf 139649520484396) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8523341879) (lf 666609718919331852) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 972885283463430212) (lf 1925315) (lf 1925315)) (lf 3195205)) (node (node (lf 88859811120685952352403462) (lf 139653010145376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333810761) (lf 792710509358055432) (lf 57730333810761) (lf 57730333810761)) (lf 15906676941) (lf 1335312))) (node (node (node (lf 4630585349) (lf 918839888039215168) (lf 4630585349) (lf 4630585349)) (node (lf 1080969475564880044) (lf 1080959575597318190) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 119311307415701) (lf 8560117989505461846028) (lf 119311307415701) (lf 119311307415701)) (lf 17114783975)) (node (node (lf 7527046286980775231620) (lf 112155421147152) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3825655861) (lf 1080976068271767624) (lf 3825655861) (lf 3825655861)) (node (lf 14832804045) (lf 6789149506826970382372) (lf 14832804045) (lf 14832804045)) (lf 3490065)) (node (node (lf 1269907) (lf 12080234548) (lf 1269907) (lf 1269907)) (node (lf 12953575609) (lf 1044920335231418382) (lf 12953575609) (lf 12953575609)) (node (lf 16443613413) (lf 8560226106682844512324) (lf 16443613413) (lf 16443613413)) (lf 3539279)) (node (node (lf 7046733833) (lf 918820091125661724) (lf 7046733833) (lf 7046733833)) (node (lf 100344827939107644646129676) (lf 6789140484234552836104) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 140203907735727) (lf 13087506460))) (node (node (node (lf 1105927) (lf 1080981571400237142) (lf 1105927) (lf 1105927)) (node (lf 64325255864357) (lf 7527136372163099492404) (lf 64325255864357) (lf 64325255864357)) (node (lf 122610110881943) (lf 792724803412082702) (lf 122610110881943) (lf 122610110881943)) (lf 16577798361)) (node (node (lf 95668115988618) (lf 10469572636) (lf 95668115988618) (lf 95668115988618)) (node (lf 1548459) (lf 9371909871923351961676) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 7674674287159932289060) (lf 8523603999) (lf 8523603999)) (lf 3260711)) (node (node (lf 10671546511) (lf 12885540928) (lf 10671546511) (lf 10671546511)) (node (lf 97926681115941660810297348) (lf 828753601303609382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638257863) (lf 3375457)) (node (node (lf 11068532865973856059404) (lf 7527082316872943042590) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 61028331806735) (lf 1044931879700856840) (lf 61028331806735) (lf 61028331806735)) (lf 13577312605488510992464) (lf 13691805772))) (node (node (node (lf 13355901063) (lf 15033171984) (lf 13355901063) (lf 13355901063)) (node (lf 134702322458773) (lf 9371900851529957670964) (lf 134702322458773) (lf 134702322458773)) (node (lf 1549287205854937160) (lf 8560226076996030562318) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 16376496316)) (node (node (lf 12013723795) (lf 116558836432926) (lf 12013723795) (lf 12013723795)) (node (lf 12953559221) (lf 698139315229851656) (lf 12953559221) (lf 12953559221)) (node (lf 15101272273) (lf 828759099599945766) (lf 15101272273) (lf 15101272273)) (lf 3473717)) (node (node (lf 303139) (lf 123158993305676) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 1044936279022436408) (lf 44535120453701) (lf 44535120453701)) (lf 16040960235) (lf 3195253)) (node (node (lf 8707709976289488437388) (lf 9371909846634584522782) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843418185) (lf 8781587002582412951560) (lf 62127843418185) (lf 62127843418185)) (lf 111830139851395719213236274) (lf 774708756574732316)))) (node (node (node (node (lf 1335431) (lf 1144008874291871788) (lf 1335431) (lf 1335431)) (node (lf 7010555477762724118670) (lf 8265060173910305767468) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16309199059) (lf 792724803277864972) (lf 16309199059) (lf 16309199059)) (lf 16443547829)) (node (node (lf 1155085) (lf 1144009971319816208) (lf 1155085) (lf 1155085)) (node (lf 135801968418983) (lf 8265060184905422045248) (lf 135801968418983) (lf 135801968418983)) (node (lf 999920077649821850) (lf 8560226080294565445652) (lf 999920077649821850) (lf 999920077649821850)) (lf 3326211)) (node (node (lf 118208171532423) (lf 11677532206) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575607) (lf 828747552983023628) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 972886382975057990) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342661)) (node (node (lf 1035927981531652258) (lf 7895981168451274506268) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 6789041405042750504968) (lf 1663051) (lf 1663051)) (lf 8855504637150434525356) (lf 98966985670672))) (node (node (node (lf 4630814725) (lf 1144019869408149568) (lf 4630814725) (lf 4630814725)) (node (lf 3691421747) (lf 8265060175009817395246) (lf 3691421747) (lf 3691421747)) (node (lf 8117540287063797563540) (lf 8707800028486463782924) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577781943)) (node (node (lf 17043571204103) (lf 116553870327824) (lf 17043571204103) (lf 17043571204103)) (node (lf 12416639157) (lf 139646433083464) (lf 12416639157) (lf 12416639157)) (node (lf 14832738461) (lf 8560036937906308562980) (lf 14832738461) (lf 14832738461)) (lf 3326231)) (node (node (lf 10478164998020038606868) (lf 131953475846196) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 869299194305118384) (lf 1071941933398343700) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547813) (lf 9002983993249698086980) (lf 16443547813) (lf 16443547813)) (lf 3424597)) (node (node (lf 7181017131) (lf 8265096193911231774748) (lf 7181017131) (lf 7181017131)) (node (lf 130305886871693) (lf 8560027915313891016712) (lf 130305886871693) (lf 130305886871693)) (lf 1080995317913796782) (lf 13087637548))) (node (node (node (lf 4764803079) (lf 10469212176) (lf 4764803079) (lf 4764803079)) (node (lf 93091568025198314593337380) (lf 8855301945472603127860) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 891809492772634638) (lf 122609976533143) (lf 122609976533143)) (lf 16443580601)) (node (node (lf 44531361898509) (lf 117658213859356) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564827) (lf 1008923970718318670) (lf 1564827) (lf 1564827)) (node (lf 17114587351) (lf 9002839860469435924516) (lf 17114587351) (lf 17114587351)) (lf 3440941)) (node (node (lf 105014031999119) (lf 131954281152576) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670172895966150788) (lf 101166882185272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040911015) (lf 3514795)) (node (node (lf 130304007577771) (lf 8264952079822667284510) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644900102929432590) (lf 8560117987306438590472) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507192074449) (lf 14228414548))) (node (node (node (lf 1140924423) (lf 85766739034128) (lf 1140924423) (lf 1140924423)) (node (lf 9002839869819446395028) (lf 9372026952319524274228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272277) (lf 6125057704176870785044) (lf 15101272277) (lf 15101272277)) (lf 2089087)) (node (node (lf 46731190509587) (lf 139648580960286) (lf 46731190509587) (lf 46731190509587)) (node (lf 12685058221) (lf 96767426232328) (lf 12685058221) (lf 12685058221)) (node (lf 942183) (lf 7231952430489609371686) (lf 942183) (lf 942183)) (lf 3359035)) (node (node (lf 1400995) (lf 14362001486) (lf 1400995) (lf 1400995)) (node (lf 48933703852103) (lf 972885282054144068) (lf 48933703852103) (lf 48933703852103)) (lf 16040943787) (lf 3211639)) (node (node (lf 11142112669538808283150) (lf 7527082324569524437036) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62127843418129) (lf 6789041407241773760524) (lf 62127843418129) (lf 62127843418129)) (lf 16577880243) (lf 918823944650850332))))) (node (node (node (node (node (lf 155653) (lf 107212987547678) (lf 155653) (lf 155653)) (node (lf 97318524510351) (lf 8264961094718503436332) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901283135817486237712) (lf 7674512144379207122956) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1675403390463279156)) (node (node (lf 9195012228) (lf 1144000075715018768) (lf 9195012228) (lf 9195012228)) (node (lf 65424767508519) (lf 8855401025763917086774) (lf 65424767508519) (lf 65424767508519)) (node (lf 680011) (lf 6789149498030877360148) (lf 680011) (lf 680011)) (lf 140204243140798)) (node (node (lf 954848892909928580) (lf 11543314476) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 972862740790706184) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 8560226090190170095654) (lf 1876163) (lf 1876163)) (lf 3375425)) (node (node (lf 1026919682631049378) (lf 123159530176596) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259986953) (lf 1044949473161969744) (lf 57729259986953) (lf 57729259986953)) (lf 132507057873069) (lf 3449251))) (node (node (node (lf 1335443) (lf 1144009973803499566) (lf 1335443) (lf 1335443)) (node (lf 8781505959233624260750) (lf 8855392013067104190508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369477) (lf 891809492638416908) (lf 48933972369477) (lf 48933972369477)) (lf 13798732086116386390070)) (node (node (lf 95118293049483) (lf 918839882200645648) (lf 95118293049483) (lf 95118293049483)) (node (lf 9076653869361651925158) (lf 8855392024062220468288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820749) (lf 7674584207470803320854) (lf 6241820749) (lf 6241820749)) (lf 3211529)) (node (node (lf 963870385950048390) (lf 123156980039726) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292319) (lf 96767426281486) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 1108004267401068632) (lf 7315693637) (lf 7315693637)) (lf 3293511)) (node (node (lf 2617548809) (lf 7896026204447548293148) (lf 2617548809) (lf 2617548809)) (node (lf 44535388921925) (lf 7231790284410349322248) (lf 44535388921925) (lf 44535388921925)) (lf 62129856700463) (lf 112163272884240))) (node (node (node (lf 10000375941) (lf 139651063988296) (lf 10000375941) (lf 10000375941)) (node (lf 16308953267) (lf 8265096203806836424750) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 792716007318929422) (lf 1761367) (lf 1761367)) (lf 140204310323383)) (node (node (lf 81605370723237347941498886) (lf 1144046255204073488) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 499755) (lf 1144046255204073544) (lf 499755) (lf 499755)) (node (lf 8523620447) (lf 972874287541846052) (lf 8523620447) (lf 8523620447)) (lf 3490077)) (node (node (lf 103914386137229) (lf 116560447045686) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663171) (lf 828752501791981604) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 8560262142076933308496) (lf 7986864231) (lf 7986864231)) (lf 3277145)) (node (node (lf 15772016811) (lf 7895981169550786134046) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132676) (lf 7969741112153366380552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129856946281) (lf 12215148598))) (node (node (node (lf 10134560903) (lf 12214255632) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025331) (lf 8855355988668131672116) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076770979996205891734) (lf 1107982274886811662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 135256306548920)) (node (node (lf 1225023080250851336) (lf 95668115193886) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1548349) (lf 8855446078252865290324) (lf 1548349) (lf 1548349)) (node (lf 6510338137) (lf 7969930278730879074340) (lf 6510338137) (lf 6510338137)) (lf 3408175)) (node (node (lf 15101075613) (lf 14362001480) (lf 15101075613) (lf 15101075613)) (node (lf 98531217821735768159698950) (lf 118759068229720) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7584161865) (lf 3309929)) (node (node (lf 130304007577741) (lf 86866653675550) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412361) (lf 8560172030501967134728) (lf 53331750412361) (lf 53331750412361)) (lf 132507057660081) (lf 15033720928)))) (node (node (node (node (lf 1106053) (lf 783720904101576748) (lf 1106053) (lf 1106053)) (node (lf 131403519221927) (lf 7896071249239915102252) (lf 131403519221927) (lf 131403519221927)) (node (lf 16107839692) (lf 7674521151578461880332) (lf 16107839692) (lf 16107839692)) (lf 16443662549)) (node (node (lf 1006739467) (lf 94562832187408) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407855654) (lf 918839882200711232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810635) (lf 972874286468104212) (lf 1810635) (lf 1810635)) (lf 8523751489)) (node (node (lf 954862087519248516) (lf 117659287601196) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8523358271) (lf 1107970729612066824) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 1107986675215024184) (lf 1892547) (lf 1892547)) (lf 3506497)) (node (node (lf 1368103) (lf 131955757547606) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 1108016360619688046) (lf 57730333745221) (lf 57730333745221)) (lf 16175177933) (lf 3359103))) (node (node (node (lf 872488965) (lf 963870386754863158) (lf 872488965) (lf 872488965)) (node (lf 132504104607917) (lf 8264961095818015064110) (lf 132504104607917) (lf 132504104607917)) (node (lf 64327135043605) (lf 1062946278478807052) (lf 64327135043605) (lf 64327135043605)) (lf 17114783987)) (node (node (lf 918820095354028164) (lf 5235081232) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076653868811560468630) (lf 8855446067257749012544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 972874286602321942) (lf 15101305037) (lf 15101305037)) (lf 3375377)) (node (node (lf 253979) (lf 105565196386356) (lf 253979) (lf 253979)) (node (lf 17114325151) (lf 936826793187565582) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 7969885260326791331908) (lf 16443580645) (lf 16443580645)) (lf 3539277)) (node (node (lf 7046750217) (lf 8265006121918684200988) (lf 7046750217) (lf 7046750217)) (node (lf 100344237589254090412032012) (lf 7674521149379438624776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132507192090799) (lf 123156241842192))) (node (node (node (lf 13221666949) (lf 131954482479182) (lf 13221666949) (lf 13221666949)) (node (lf 31339638579221) (lf 7527091336166825705524) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426780905495) (lf 7674584203072756809742) (lf 65426780905495) (lf 65426780905495)) (lf 16577896681)) (node (node (lf 783713206178758790) (lf 98966515908636) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 94905178124558540946620442) (lf 8265096220299510841420) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 1107982276363206692) (lf 6376054815) (lf 6376054815)) (lf 3440927)) (node (node (lf 10551960982613777399830) (lf 139650191573046) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 55531042086981) (lf 1071946881670430756) (lf 55531042086981) (lf 55531042086981)) (lf 6912794663) (lf 3490139)) (node (node (lf 11068316684945203691532) (lf 8855220868584682405918) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854107422429315212) (lf 891809492369981448) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584211025) (lf 1335368))) (node (node (node (lf 11208351879) (lf 638992) (lf 11208351879) (lf 11208351879)) (node (lf 101716973625493) (lf 1080962874132250676) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 8781478919489890746382) (lf 53332287348821) (lf 53332287348821)) (lf 1007731)) (node (node (lf 10134659219) (lf 10603790366) (lf 10134659219) (lf 10134659219)) (node (lf 4094074925) (lf 9372026971011221946454) (lf 4094074925) (lf 4094074925)) (node (lf 15101321425) (lf 9002947946860493013028) (lf 15101321425) (lf 15101321425)) (lf 3375413)) (node (node (lf 123158188507292) (lf 13690847308) (lf 123158188507292) (lf 123158188507292)) (node (lf 126457193447558) (lf 134152231018612) (lf 126457193447558) (lf 126457193447558)) (lf 131957033582820) (lf 3457393)) (node (node (lf 8707655931444491223180) (lf 1008893184392675358) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412305) (lf 7969930263337716285448) (lf 53331750412305) (lf 53331750412305)) (lf 1085498367650955440) (lf 16107724912)))) (node (node (node (node (lf 1597573) (lf 107213927022636) (lf 1597573) (lf 1597573)) (node (lf 131403384971431) (lf 1008900880974020652) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 8707601870102859120652) (lf 1728595) (lf 1728595)) (lf 2007221)) (node (node (lf 11476787339) (lf 864786790262095888) (lf 11476787339) (lf 11476787339)) (node (lf 101717107859607) (lf 918839882334961728) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826971) (lf 7305793440084505690132) (lf 1826971) (lf 1826971)) (lf 3219847)) (node (node (lf 10256777044238822162438) (lf 98967723868206) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228243487) (lf 738667307118845964) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 1044942877501489220) (lf 1925283) (lf 1925283)) (lf 3227973)) (node (node (lf 127005875364007) (lf 139654083887216) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852041) (lf 6789032397843495747592) (lf 48933703852041) (lf 48933703852041)) (lf 15906676909) (lf 1597456))) (node (node (node (lf 2483134469) (lf 1008911880586788928) (lf 2483134469) (lf 2483134469)) (node (lf 131954281685166) (lf 1144009971320029230) (lf 131954281685166) (lf 131954281685166)) (node (lf 134704738771093) (lf 8707691942095406694412) (lf 134704738771093) (lf 134704738771093)) (lf 17114783959)) (node (node (lf 918828892453707908) (lf 954875276826345488) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362543159) (lf 117653516173384) (lf 4362543159) (lf 4362543159)) (node (lf 1810645) (lf 7231871364596804927524) (lf 1810645) (lf 1810645)) (lf 3162391)) (node (node (lf 1269899) (lf 116560312827956) (lf 1269899) (lf 1269899)) (node (lf 12953575601) (lf 1071941932995690510) (lf 12953575601) (lf 12953575601)) (node (lf 15906676933) (lf 8707800059272789360708) (lf 15906676933) (lf 15906676933)) (lf 3244369)) (node (node (lf 7046897673) (lf 7822338307344378200092) (lf 7046897673) (lf 7046897673)) (node (lf 100344827939109294114897932) (lf 7231862342004387381256) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 140203773485231) (lf 10940039198))) (node (node (node (lf 1006706695) (lf 1144031966183538774) (lf 1006706695) (lf 1006706695)) (node (lf 64325255864341) (lf 7822284277342989189172) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415303) (lf 7674593210272011567118) (lf 135804250415303) (lf 135804250415303)) (lf 16577798329)) (node (node (lf 95668115988614) (lf 112160655638556) (lf 95668115988614) (lf 95668115988614)) (node (lf 1548443) (lf 8855446073854818779212) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 7969822192339821985828) (lf 15101321431) (lf 15101321431)) (lf 3309863)) (node (node (lf 14966579351) (lf 116561118134336) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276964839618) (lf 1044926383417786406) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 15638257831) (lf 3408225)) (node (node (lf 11068532865973856010252) (lf 810734799580200990) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 61028197523471) (lf 7231952413996934955016) (lf 61028197523471) (lf 61028197523471)) (lf 132507192107241) (lf 639011))) (node (node (node (lf 13356032135) (lf 16107044880) (lf 13356032135) (lf 13356032135)) (node (lf 6936804533563976614036) (lf 8855401024664405458996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1549291054346977352) (lf 8781587005880947834894) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 16376365244)) (node (node (lf 14161207443) (lf 117658348077086) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 698140414741495816) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976714764496) (lf 936845490657034278) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3359031)) (node (node (lf 319523) (lf 131955086458956) (lf 319523) (lf 319523)) (node (lf 48933166964805) (lf 1071957876786708536) (lf 48933166964805) (lf 48933166964805)) (lf 15906726091) (lf 3277173)) (node (node (lf 1433647) (lf 7895990184446622285868) (lf 1433647) (lf 1433647)) (node (lf 44535388905489) (lf 8560262102494514708488) (lf 44535388905489) (lf 44535388905489)) (lf 16577896691) (lf 878296495806578716)))) (node (node (node (node (lf 1597575) (lf 107214061240366) (lf 1597575) (lf 1597575)) (node (lf 8781505959783715651750) (lf 8855355984270085161004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16309215443) (lf 7674593209172499939340) (lf 16309215443) (lf 16309215443)) (lf 16443416757)) (node (node (lf 24740957921293) (lf 98960878764048) (lf 24740957921293) (lf 24740957921293)) (node (lf 135801968418967) (lf 8855355995265201438784) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 8781587009179482718228) (lf 1810525) (lf 1810525)) (lf 3482023)) (node (node (lf 118209782210711) (lf 112161863598126) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575599) (lf 936825693675937804) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 1044943977013116998) (lf 1876069) (lf 1876069)) (lf 3162439)) (node (node (lf 1035923583015338118) (lf 8264916049926136627228) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302231115) (lf 7674485120582419595272) (lf 5302231115) (lf 5302231115)) (lf 1957999) (lf 107214463729680))) (node (node (node (lf 9463472261) (lf 1144021520621748288) (lf 9463472261) (lf 9463472261)) (node (lf 12282405043) (lf 9371864819434403758126) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406036) (lf 8781587004781436207116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577650871)) (node (node (lf 25840603766799) (lf 131948912164880) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953526455) (lf 963886874261880904) (lf 12953526455) (lf 12953526455)) (node (lf 1810589) (lf 828759099465728036) (lf 1810589) (lf 1810589)) (lf 3375389)) (node (node (lf 10478164998020038606860) (lf 139650057355316) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 565315) (lf 96767426347030) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 7969930297422576746566) (lf 15369543845) (lf 15369543845)) (lf 3473749)) (node (node (lf 11745468587) (lf 8855392004271011168284) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323589) (lf 792724803009429512) (lf 130306155323589) (lf 130306155323589)) (lf 1144046262788374702) (lf 11678277678))) (node (node (node (lf 2617434119) (lf 10603446288) (lf 2617434119) (lf 2617434119)) (node (lf 93091568025198314593337364) (lf 1008905279020531764) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 936845489046421518) (lf 135804116066455) (lf 135804116066455)) (lf 16443449529)) (node (node (lf 44531361898505) (lf 123155772080156) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466539) (lf 1080981565829988430) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 7674728330355460833316) (lf 14967038111) (lf 14967038111)) (lf 3457325)) (node (node (lf 8191210140077751713934) (lf 139650862661696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 101166881923128) (lf 1630279) (lf 1630279)) (lf 16577781959) (lf 3195235)) (node (node (lf 95119232770189) (lf 8855247890182446678046) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 8707691939896383438856) (lf 1712209) (lf 1712209)) (lf 132507192074417) (lf 14228676692))) (node (node (node (lf 1140924421) (lf 918820090991050768) (lf 1140924421) (lf 1140924421)) (node (lf 9002857885867424645268) (lf 7896125297933001785398) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159866687700) (lf 792723704303091732) (lf 123159866687700) (lf 123159866687700)) (lf 8523800687)) (node (node (lf 46732801122323) (lf 95669054717996) (lf 46732801122323) (lf 46732801122323)) (node (lf 1548469) (lf 828747552714588168) (lf 1548469) (lf 1548469)) (node (lf 106994141370981130044981282) (lf 7674674288259443916838) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391803)) (node (node (lf 1466531) (lf 15033172046) (lf 1466531) (lf 1466531)) (node (lf 57729796874311) (lf 1044942876092203076) (lf 57729796874311) (lf 57729796874311)) (lf 1071986469458493610) (lf 3252619)) (node (node (lf 11142328850567594852390) (lf 7822230229749414133804) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62128917192777) (lf 6051198665889813790732) (lf 62128917192777) (lf 62128917192777)) (lf 16309182643) (lf 918841536836894748))))) (node (node (node (node (node (lf 286739) (lf 1080971123556745246) (lf 286739) (lf 286739)) (node (lf 131403519221931) (lf 864785691287486508) (lf 131403519221931) (lf 131403519221931)) (node (lf 132506252353741) (lf 7969660049559096819724) (lf 132506252353741) (lf 132506252353741)) (lf 13724904574675183108148)) (node (node (lf 9195012228) (lf 864777994168942608) (lf 9195012228) (lf 9195012228)) (node (lf 65424767508503) (lf 9371909859828724056118) (lf 65424767508503) (lf 65424767508503)) (node (lf 104576584825608356753915930) (lf 828759098391986196) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140203706269886)) (node (node (lf 954862087519248530) (lf 112161729380396) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362592311) (lf 1044920334828765192) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 936849889374634040) (lf 1876131) (lf 1876131)) (lf 3408193)) (node (node (lf 1026915284114751620) (lf 131955623329876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 1071975468972752984) (lf 48933703852101) (lf 48933703852101)) (lf 15906726093) (lf 3187075))) (node (node (node (lf 1597587) (lf 1144021519413788718) (lf 1597587) (lf 1597587)) (node (lf 106114751783085) (lf 8265105209906579554348) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327403610181) (lf 936845488912203788) (lf 64327403610181) (lf 64327403610181)) (lf 13798732086116386258998)) (node (node (lf 95118293049477) (lf 105558351282192) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653869361651925142) (lf 8265105220901695832128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 792724803948953622) (lf 6241820701) (lf 6241820701)) (lf 3260681)) (node (node (lf 963870386419851398) (lf 131953073193006) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 17114325175) (lf 96766553710606) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 7674728341350577111096) (lf 7852564549) (lf 7852564549)) (lf 3391821)) (node (node (lf 7046750245) (lf 864776895194464284) (lf 7046750245) (lf 7046750245)) (node (lf 59928551710733) (lf 7305577260705321746440) (lf 59928551710733) (lf 59928551710733)) (lf 69826438094895) (lf 13086867472))) (node (node (node (lf 11074117765) (lf 112155421147171) (lf 11074117765) (lf 11074117765)) (node (lf 8929043885775664726162) (lf 8855401021365870575662) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254343) (lf 6789077437138304417806) (lf 65426915254343) (lf 65426915254343)) (lf 140204310192311)) (node (node (lf 81605370723245044590043142) (lf 86871887822876) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 516147) (lf 963882476215320652) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 1044931881579905060) (lf 6510338079) (lf 6510338079)) (lf 3522845)) (node (node (lf 8117414155484147122316) (lf 117659958689846) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 882795697320525860) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 8707908152260916215888) (lf 7449927751) (lf 7449927751)) (lf 3293529)) (node (node (lf 8633859947400709554314) (lf 8264916051025648255006) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8117504253868195217548) (lf 8560036922513145774088) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584211053) (lf 13087719478))) (node (node (node (lf 11208302727) (lf 12885426192) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573477) (lf 954862082686828596) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061472918) (lf 7674674275065304383502) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 135255501242552)) (node (node (lf 1225023080250834952) (lf 98966650126366) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4362575925) (lf 9372026969911710318676) (lf 4362575925) (lf 4362575925)) (node (lf 6510288977) (lf 8560226089090658467876) (lf 6510288977) (lf 6510288977)) (lf 3457327)) (node (node (lf 12886196380) (lf 15033172040) (lf 12886196380) (lf 12886196380)) (node (lf 127008023044231) (lf 127555161251944) (lf 127008023044231) (lf 127008023044231)) (lf 13282160193960349040712) (lf 3285391)) (node (node (lf 130303739076749) (lf 7822338308443889827870) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434569) (lf 7674737322161552801800) (lf 62127843434569) (lf 62127843434569)) (lf 132506789224625) (lf 15033172035)))) (node (node (node (node (lf 1138821) (lf 878297596391964716) (lf 1138821) (lf 1138821)) (node (lf 131404458762415) (lf 8265006130714777223212) (lf 131404458762415) (lf 131404458762415)) (node (lf 131956429430988) (lf 792723703766220812) (lf 131956429430988) (lf 131956429430988)) (lf 16443662517)) (node (node (lf 9597722763) (lf 918828887084204048) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 954868679756546112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810587) (lf 1071953478270435348) (lf 1810587) (lf 1810587)) (lf 8523620417)) (node (node (lf 1237015) (lf 123156845821996) (lf 1237015) (lf 1237015)) (node (lf 4228309039) (lf 698136016963354636) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 891820490170613828) (lf 1892515) (lf 1892515)) (lf 3547567)) (node (node (lf 3691372583) (lf 139652339056726) (lf 3691372583) (lf 3691372583)) (node (lf 48933166948361) (lf 5460866824533992112136) (lf 48933166948361) (lf 48933166948361)) (lf 16175177901) (lf 3383707))) (node (node (node (lf 1409359877) (lf 963877534855512118) (lf 1409359877) (lf 1409359877)) (node (lf 105564995961004) (lf 7896071250339426730030) (lf 105564995961004) (lf 105564995961004)) (node (lf 102762089264516544363790356) (lf 1098975075497836556) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880279)) (node (node (lf 918828891447050372) (lf 131948912115728) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1515577) (lf 112155421147208) (lf 1515577) (lf 1515577)) (node (lf 1843421) (lf 1107982275423682582) (lf 1843421) (lf 1843421)) (lf 3408145)) (node (node (lf 1286299) (lf 12080185396) (lf 1286299) (lf 1286299)) (node (lf 1581121) (lf 936833944174329870) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 8560181070686570725444) (lf 15638241477) (lf 15638241477)) (lf 3359055)) (node (node (lf 3825508361) (lf 918820090991411228) (lf 3825508361) (lf 3825508361)) (node (lf 100344827885064449117683724) (lf 6125057697579801018376) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 140203907735783) (lf 131954482479120))) (node (node (node (lf 13221798021) (lf 139651063988302) (lf 13221798021) (lf 13221798021)) (node (lf 29140480991253) (lf 8855256909476329340980) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748167) (lf 8560027918612425900046) (lf 119311441748167) (lf 119311441748167)) (lf 16577896665)) (node (node (lf 86871016292486) (lf 100066027552796) (lf 86871016292486) (lf 86871016292486)) (node (lf 1564861) (lf 8855392030659290234956) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 7231952429390097743908) (lf 8523604047) (lf 8523604047)) (lf 3473695)) (node (node (lf 10551960982613777399822) (lf 12885491776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926090784102505085681668) (lf 96768164585510) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040927463) (lf 3539291)) (node (node (lf 11068532865973856059428) (lf 6715425577628246376478) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8707854109071898083468) (lf 936845488643768328) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7584194665) (lf 1597512))) (node (node (node (lf 13355835527) (lf 14227767312) (lf 13355835527) (lf 13355835527)) (node (lf 134702591025317) (lf 8265096207105371308084) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348809) (lf 7674737325460087685134) (lf 53332287348809) (lf 53332287348809)) (lf 16443613373)) (node (node (lf 12013707411) (lf 112160789856286) (lf 12013707411) (lf 12013707411)) (node (lf 4094074909) (lf 698134917183275016) (lf 4094074909) (lf 4094074909)) (node (lf 15101305049) (lf 9076734923155465437220) (lf 15101305049) (lf 15101305049)) (lf 3391797)) (node (node (lf 15033958558) (lf 116561923440716) (lf 15033958558) (lf 15033958558)) (node (lf 1035945575395639430) (lf 135251742646390) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1925227) (lf 3482023)) (node (node (lf 8707709976289488486540) (lf 1080950779504345118) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843434513) (lf 8560226073697495678984) (lf 62127843434513) (lf 62127843434513)) (lf 1085497268139327664) (lf 17046986878)))) (node (node (node (node (lf 1138823) (lf 918828892922937388) (lf 1138823) (lf 1138823)) (node (lf 131403384971407) (lf 1080958476085690412) (lf 131403384971407) (lf 131403384971407)) (node (lf 5839167571) (lf 8781388846397831544844) (lf 5839167571) (lf 5839167571)) (lf 16443547829)) (node (node (lf 13624270987) (lf 95662746484752) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669479) (lf 7822338327135587500096) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728667) (lf 7674728321559367811092) (lf 1728667) (lf 1728667)) (lf 3260675)) (node (node (lf 10256777044239291965446) (lf 100067235512366) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8523341871) (lf 738675560435449868) (lf 8523341871) (lf 8523341871)) (node (lf 1990851) (lf 1062957276011003972) (lf 1990851) (lf 1990851)) (lf 3260741)) (node (node (lf 127005338427527) (lf 7895918118056491204636) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874249) (lf 7674476113383164837896) (lf 57729796874249) (lf 57729796874249)) (lf 130307497500845) (lf 107212852920336))) (node (node (node (lf 4630618117) (lf 1080969474624847936) (lf 4630618117) (lf 4630618117)) (node (lf 131954281685164) (lf 7822338317239982850094) (lf 131954281685164) (lf 131954281685164)) (node (lf 134704470204565) (lf 7969930265536739541004) (lf 134704470204565) (lf 134704470204565)) (lf 17114783927)) (node (node (lf 1171471) (lf 1080976068271767568) (lf 1171471) (lf 1171471)) (node (lf 4362543157) (lf 123151745400904) (lf 4362543157) (lf 4362543157)) (node (lf 14832803997) (lf 7674593222366639472676) (lf 14832803997) (lf 14832803997)) (lf 3277079)) (node (node (lf 1286173) (lf 117659824472116) (lf 1286173) (lf 1286173)) (node (lf 12953559217) (lf 96767426330644) (lf 12953559217) (lf 12953559217)) (node (lf 15906676901) (lf 8560262135479863541828) (lf 15906676901) (lf 15906676901)) (lf 3375445)) (node (node (lf 1400875) (lf 8265060165114212745244) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 7674584199774221926408) (lf 130306155323595) (lf 130306155323595)) (lf 140203773452463) (lf 13087522846))) (node (node (node (lf 1543577607) (lf 1144046257687216240) (lf 1543577607) (lf 1543577607)) (node (lf 64324987297813) (lf 7896071253637961613364) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 828759097989333006) (lf 119311441649815) (lf 119311441649815)) (lf 16577667257)) (node (node (lf 783713206178758790) (lf 10469621788) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564851) (lf 9372026965513663807564) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 8560118002699601379364) (lf 17114603743) (lf 17114603743)) (lf 3375405)) (node (node (lf 12819095695) (lf 117660629778496) (lf 12819095695) (lf 12819095695)) (node (lf 1026932878448541828) (lf 1071947981182058534) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16577847527) (lf 3473761)) (node (node (lf 97318390292645) (lf 7822230222052832739358) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465414) (lf 7674674271766769500168) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507192107217) (lf 1335374))) (node (node (node (lf 7305658333200028598407) (lf 17046683664) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9002857885867424759972) (lf 9371909858729212428340) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384981) (lf 9076734911060837531662) (lf 14564384981) (lf 14564384981)) (lf 15839494332)) (node (node (lf 14161436819) (lf 123155906297886) (lf 14161436819) (lf 14161436819)) (node (lf 12953559197) (lf 738675560167014408) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 1044931881714122790) (lf 843877) (lf 843877)) (lf 3408183)) (node (node (lf 1351843) (lf 139651667968076) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 891820488761327684) (lf 57729259987013) (lf 57729259987013)) (lf 15906726059) (lf 3309941)) (node (node (lf 25841409253391) (lf 8264925065921484406828) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192781) (lf 5460875833932270125068) (lf 62128917192781) (lf 62128917192781)) (lf 16443662547) (lf 864780749122306076)))) (node (node (node (node (lf 1204363) (lf 107214061289518) (lf 1204363) (lf 1204363)) (node (lf 8781442908838841073806) (lf 963864884029276204) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 8781397853597086302220) (lf 14430134419) (lf 14430134419)) (lf 2023543)) (node (node (lf 42333143965709) (lf 98961281417232) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802505322663) (lf 963875879145553984) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321749) (lf 9076734914359372414996) (lf 6510321749) (lf 6510321749)) (lf 3514795)) (node (node (lf 819742003734659206) (lf 11677581358) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575583) (lf 936833944040112140) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 1107994371796418630) (lf 7315726437) (lf 7315726437)) (lf 3211591)) (node (node (lf 1035927981061849222) (lf 9371720694350722990108) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772262603) (lf 6051198663690790535176) (lf 15772262603) (lf 15772262603)) (lf 69826572574823) (lf 100066497314832))) (node (node (node (lf 10000343173) (lf 112163272884296) (lf 10000343173) (lf 10000343173)) (node (lf 12148170899) (lf 963865983540903982) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 9002947933666353479692) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140204310421719)) (node (node (lf 43432789811215) (lf 139646433083408) (lf 43432789811215) (lf 43432789811215)) (node (lf 12953526453) (lf 1008922871206674504) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 882802294994272292) (lf 1826911) (lf 1826911)) (lf 3391773)) (node (node (lf 85837127663780156267462668) (lf 12214403126) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 581699) (lf 747687708499165220) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 8560226107782356140102) (lf 1892455) (lf 1892455)) (lf 3539285)) (node (node (lf 11611234443) (lf 9371909845535072895004) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 6789149491433807593480) (lf 130306155323533) (lf 130306155323533)) (lf 1144046262788341934) (lf 13087653934))) (node (node (node (lf 4764917767) (lf 11543085072) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025196665124454420) (lf 1080962874132201524) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571270) (lf 972874286065451022) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 15638143161)) (node (node (lf 44531361882121) (lf 131951865233436) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466523) (lf 1144031961552699470) (lf 1466523) (lf 1466523)) (node (lf 17114587295) (lf 7969876235535350530084) (lf 17114587295) (lf 17114587295)) (lf 3506477)) (node (node (lf 12953313437) (lf 13690830920) (lf 12953313437) (lf 12953313437)) (node (lf 47834058006599) (lf 107763951951940) (lf 47834058006599) (lf 47834058006599)) (lf 16577781927) (lf 3342691)) (node (node (lf 130303739125901) (lf 7896026205547059920926) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412365) (lf 7305793433487435923464) (lf 53331750412365) (lf 53331750412365)) (lf 132507191877809) (lf 14362632278))) (node (node (node (lf 4899086345) (lf 85767141687312) (lf 4899086345) (lf 4899086345)) (node (lf 1499191) (lf 8855355989767643299894) (lf 1499191) (lf 1499191)) (node (lf 778333) (lf 6789140490831622602772) (lf 778333) (lf 778333)) (lf 115457101795695841518534718)) (node (node (lf 46732801187861) (lf 98967589650476) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992669) (lf 882790748243132424) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 7969822193439333613606) (lf 1892581) (lf 1892581)) (lf 3473723)) (node (node (lf 1351717) (lf 16107044942) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 1071964473856475204) (lf 44535120453641) (lf 44535120453641)) (lf 1941613) (lf 3277175)) (node (node (lf 11142328850567594852366) (lf 7896017206044386557996) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750363153) (lf 792714907673067532) (lf 53331750363153) (lf 53331750363153)) (lf 1108019665060905138) (lf 1080953531236483100))))) (node (node (node (node (node (lf 548883) (lf 1144003926154002462) (lf 548883) (lf 548883)) (node (lf 105015240155303) (lf 7527136367765052981292) (lf 105015240155303) (lf 105015240155303)) (node (lf 131956429430988) (lf 8559955859918876213260) (lf 131956429430988) (lf 131956429430988)) (lf 2007283)) (node (node (lf 1122438) (lf 1080950779503951888) (lf 1122438) (lf 1122438)) (node (lf 65424633159703) (lf 8855446061760190873654) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 891809493175287828) (lf 1827037) (lf 1827037)) (lf 1148553160883421374)) (node (node (lf 954862087049461892) (lf 11543363628) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592303) (lf 1071941932593037320) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 972878686393663544) (lf 1925351) (lf 1925351)) (lf 3440961)) (node (node (lf 1026919682161262724) (lf 139652204838996) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874309) (lf 1071984265065775208) (lf 57729796874309) (lf 57729796874309)) (lf 15906726061) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 819754099167117364) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 132503030849709) (lf 9371909854331165917228) (lf 132503030849709) (lf 132503030849709)) (node (lf 48933972254741) (lf 972874285931233292) (lf 48933972254741) (lf 48933972254741)) (lf 13798700558169410289718)) (node (node (lf 112711552966797) (lf 954868679756480528) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076626847213796245654) (lf 8855401031261475225664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241755165) (lf 828759098526203926) (lf 6241755165) (lf 6241755165)) (lf 3326217)) (node (node (lf 7896026205551422750854) (lf 139649654702126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226783) (lf 828747553117241358) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 7969876246530466807864) (lf 7852564517) (lf 7852564517)) (lf 3457357)) (node (node (lf 3825524745) (lf 7822284264148849655836) (lf 3825524745) (lf 3825524745)) (node (lf 44535388872717) (lf 7674512142180183867400) (lf 44535388872717) (lf 44535388872717)) (lf 110620845065368920025317422) (lf 116561319460880))) (node (node (node (lf 13221601413) (lf 1080976071694614604) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 9371909855430677545006) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 7674521152677973508110) (lf 48934106488855) (lf 48934106488855)) (lf 135805189939383)) (node (node (lf 96217938911371) (lf 94568469331996) (lf 96217938911371) (lf 96217938911371)) (node (lf 516139) (lf 1008918473160114252) (lf 516139) (lf 516139)) (node (lf 6376054863) (lf 1071953479344177188) (lf 6376054863) (lf 6376054863)) (lf 3359007)) (node (node (lf 1302559) (lf 123157516910646) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 936838892849070116) (lf 1613893) (lf 1613893)) (lf 7986798663) (lf 3359067)) (node (node (lf 1417261) (lf 7895990176750040891422) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 828759097586679816) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584211049) (lf 12886237248))) (node (node (node (lf 13355786375) (lf 589840) (lf 13355786375) (lf 13355786375)) (node (lf 134702322573461) (lf 963869282075787316) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798001593970114710) (lf 8560117990604973473806) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 134155989614776)) (node (node (lf 1204243) (lf 100066161770526) (lf 1204243) (lf 1204243)) (node (lf 4362575917) (lf 8855446079352376918102) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 8707800041680603316260) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506479)) (node (node (lf 15033680028) (lf 16107044936) (lf 15033680028) (lf 15033680028)) (node (lf 126458200121538) (lf 129754184507500) (lf 126458200121538) (lf 126458200121538)) (lf 16175145191) (lf 3309935)) (node (node (lf 6936768500368374268044) (lf 7896125284738862252062) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523123217) (lf 7969885227341442498568) (lf 44535523123217) (lf 44535523123217)) (lf 1085498367919587536) (lf 15033983072)))) (node (node (node (node (lf 1204357) (lf 819749701120606252) (lf 1204357) (lf 1204357)) (node (lf 131403519221903) (lf 8855301941074556616748) (lf 131403519221903) (lf 131403519221903)) (node (lf 16107962577) (lf 6789140486433576091660) (lf 16107962577) (lf 16107962577)) (lf 2007269)) (node (node (lf 11476770955) (lf 94563234840592) (lf 11476770955) (lf 11476770955)) (node (lf 101717107957927) (lf 963875879145504832) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827027) (lf 7674674278363839266836) (lf 1827027) (lf 1827027)) (lf 7584096321)) (node (node (lf 47832447049751) (lf 131952938975276) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309023) (lf 698139315498287116) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 936856486444400708) (lf 1990891) (lf 1990891)) (lf 3178821)) (node (node (lf 30239724199943) (lf 131956428636256) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259970569) (lf 6051162634893771505672) (lf 57729259970569) (lf 57729259970569)) (lf 132507057627309) (lf 3506559))) (node (node (node (lf 2483101701) (lf 1080971125167358006) (lf 2483101701) (lf 2483101701)) (node (lf 131953275027628) (lf 95662746697774) (lf 131953275027628) (lf 131953275027628)) (node (lf 102762974726248130400632852) (lf 7674674273965792755724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577880247)) (node (node (lf 918828892453707914) (lf 139646433034256) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 35737953558581) (lf 1008918473160097864) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 792724804888477732) (lf 15101304989) (lf 15101304989)) (lf 3457297)) (node (node (lf 1302683) (lf 112162266251316) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702584) (lf 936826796073680910) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 7969930296323065118788) (lf 15638241445) (lf 15638241445)) (lf 3457359)) (node (node (lf 7046897701) (lf 1080949679992668188) (lf 7046897701) (lf 7046897701)) (node (lf 100344827939109294114947084) (lf 792723703497785352) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507192058031) (lf 10940022812))) (node (node (node (lf 7231862348606289805445) (lf 963886881576763476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339638464533) (lf 864790089333997620) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 8781388847497343172622) (lf 122610110881991) (lf 122610110881991)) (lf 16577896633)) (node (node (lf 95667109314694) (lf 105563585773596) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548467) (lf 9371900864724097204300) (lf 1548467) (lf 1548467)) (node (lf 6375989279) (lf 7305739405685070168100) (lf 6375989279) (lf 6375989279)) (lf 3490079)) (node (node (lf 86441664369572064459407374) (lf 112163071557696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681079912863791333380) (lf 96768164323366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577798375) (lf 3318163)) (node (node (lf 11068532857727317475340) (lf 7084360459103108497438) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 61028331806791) (lf 972874285662797832) (lf 61028331806791) (lf 61028331806791)) (lf 7584161873) (lf 13691543628))) (node (node (node (lf 11208417415) (lf 14362001424) (lf 11208417415) (lf 11208417415)) (node (lf 134702591025301) (lf 8855392017465150701620) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332425) (lf 7969930266636251168782) (lf 53332287332425) (lf 53332287332425)) (lf 16376496348)) (node (node (lf 14161191059) (lf 10603839518) (lf 14161191059) (lf 14161191059)) (node (lf 4094009373) (lf 698136016694919176) (lf 4094009373) (lf 4094009373)) (node (lf 15101305041) (lf 8707836070477622345764) (lf 15101305041) (lf 15101305041)) (lf 3424565)) (node (node (lf 15033958556) (lf 117661435084876) (lf 15033958556) (lf 15033958556)) (node (lf 1035945575395639430) (lf 936849887965347896) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7449976939) (lf 3359091)) (node (node (lf 8707709974640019669132) (lf 7896161313535881281566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 8707800026287440527368) (lf 53331750395977) (lf 53331750395977)) (lf 7986913395) (lf 17047249022)))) (node (node (node (node (lf 1204359) (lf 918841537910636588) (lf 1204359) (lf 1204359)) (node (lf 131404458746023) (lf 7822338316140471222316) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430150867) (lf 9076536751577721241612) (lf 14430150867) (lf 14430150867)) (lf 16443547861)) (node (node (lf 13624500363) (lf 1080959575597105168) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669463) (lf 7896125303430559924288) (lf 135802102669463) (lf 135802102669463)) (node (lf 1663131) (lf 7674737328758622568468) (lf 1663131) (lf 1663131)) (lf 3318163)) (node (node (lf 118208171532435) (lf 105564793733166) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341855) (lf 96767426265100) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 1071964475265761348) (lf 1990819) (lf 1990819)) (lf 3293509)) (node (node (lf 819750800901554310) (lf 774704902646890524) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745161) (lf 792711608869699592) (lf 57730333745161) (lf 57730333745161)) (lf 15906480301) (lf 107213926793232))) (node (node (node (lf 4630683653) (lf 1080971125838446656) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 7896125293534955274286) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 8560226075896518934540) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577781975)) (node (node (lf 17043571204107) (lf 1144026463994478608) (lf 17043571204107) (lf 17043571204107)) (node (lf 106115288719541) (lf 131948912164936) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810637) (lf 7969741127546529169444) (lf 1810637) (lf 1810637)) (lf 3293463)) (node (node (lf 10478164980977407000588) (lf 123157382692916) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953526449) (lf 1044920335634071572) (lf 12953526449) (lf 12953526449)) (node (lf 16443547845) (lf 8707836088069808390212) (lf 16443547845) (lf 16443547845)) (lf 3391829)) (node (node (lf 3154485291) (lf 963856087936253980) (lf 3154485291) (lf 3154485291)) (node (lf 130305886871749) (lf 7969732104954111623176) (lf 130305886871749) (lf 130305886871749)) (lf 1144046262788374758) (lf 11544059948))) (node (node (node (lf 2617319431) (lf 1144046259834699888) (lf 2617319431) (lf 2617319431)) (node (lf 93089501971846011145191444) (lf 8265006135112823734324) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804250415255) (lf 882802293517877262) (lf 135804250415255) (lf 135804250415255)) (lf 16443580633)) (node (node (lf 9346855575561) (lf 116558702215196) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564843) (lf 963886874261880910) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 8707691955289546227748) (lf 15101321375) (lf 15101321375)) (lf 3391789)) (node (node (lf 14966579343) (lf 123158187999296) (lf 14966579343) (lf 14966579343)) (node (lf 1026937276495052932) (lf 101166881374235) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040911047) (lf 3490145)) (node (node (lf 97318390292621) (lf 7896017198347805163550) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465358) (lf 7969822176946659196936) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507192107185) (lf 1597518))) (node (node (node (lf 1122313) (lf 864776894657298448) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759956) (lf 8855446060660679245876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272279) (lf 792716007721582612) (lf 15101272279) (lf 15101272279)) (lf 134156258083004)) (node (node (lf 1220629) (lf 131951999451166) (lf 1220629) (lf 1220629)) (node (lf 1581245) (lf 747682759421771784) (lf 1581245) (lf 1581245)) (node (lf 942181) (lf 1107982276497424422) (lf 942181) (lf 942181)) (lf 3424567)) (node (node (lf 1368227) (lf 14227767374) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 936856485035114564) (lf 40136939708425) (lf 40136939708425)) (lf 16040943819) (lf 3162487)) (node (node (lf 61026049777679) (lf 7084360466799689891884) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395921) (lf 792711609138135052) (lf 53331750395921) (lf 53331750395921)) (lf 16443662515) (lf 107212853280796)))) (node (node (node (node (lf 1335435) (lf 1080959579020197934) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651726) (lf 1008900880974069804) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8929188018558074372242) (lf 828759097855115276) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 69826975031351)) (node (node (lf 42334217707533) (lf 1144013269854748688) (lf 42334217707533) (lf 42334217707533)) (node (lf 135801968320663) (lf 1080969471202017344) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 792723704437309462) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 963857191810515078) (lf 116559910174766) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17114341567) (lf 1044920335097200652) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 1044949474571255888) (lf 7047258181) (lf 7047258181)) (lf 3227975)) (node (node (lf 8486322024707295297670) (lf 7895990175650529263644) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053954476615417994) (lf 6124985639985762959368) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 69826572574799) (lf 107214597963792))) (node (node (node (lf 11074084997) (lf 13086867528) (lf 11074084997) (lf 11074084997)) (node (lf 16308936883) (lf 1008901980485697582) (lf 16308936883) (lf 16308936883)) (node (lf 9003002017000365523092) (lf 792714907807285262) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204310421687)) (node (node (lf 43433863553039) (lf 1144030862041055248) (lf 43433863553039) (lf 43433863553039)) (node (lf 105565532897460) (lf 1080980466318344264) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510338135) (lf 891809494249029668) (lf 6510338135) (lf 6510338135)) (lf 3440925)) (node (node (lf 10537312397) (lf 112162400469046) (lf 10537312397) (lf 10537312397)) (node (lf 1614019) (lf 96768029392923) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 8707800060372300988486) (lf 7986815079) (lf 7986815079)) (lf 3178841)) (node (node (lf 15772000427) (lf 8855446047466539712540) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629957) (lf 7231871349203642138632) (lf 130306960629957) (lf 130306960629957)) (lf 1144045712696983726) (lf 12080930868))) (node (node (node (lf 4765048839) (lf 11677319184) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593222676) (lf 7896125296833490157620) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8191327264458147414166) (lf 1044931880103510030) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 135256306680024)) (node (node (lf 1224988445433233416) (lf 139648446742556) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1400987) (lf 1080987063388209230) (lf 1400987) (lf 1400987)) (node (lf 1144037465621446814) (lf 8707745998485074772004) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3522861)) (node (node (lf 15100797085) (lf 639048) (lf 15100797085) (lf 15100797085)) (node (lf 98531217785703672605851654) (lf 108863463579718) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15503777959) (lf 3178857)) (node (node (lf 130304007577765) (lf 8264961087021922041886) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434573) (lf 7674728314962298044424) (lf 62127843434573) (lf 62127843434573)) (lf 132507057856721) (lf 14362894422))) (node (node (node (lf 9740205138888510980100) (lf 954848888546885648) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339772796967) (lf 963870381587415094) (lf 31339772796967) (lf 31339772796967)) (node (lf 761931) (lf 7674584206371291693076) (lf 761931) (lf 761931)) (lf 140204243271902)) (node (node (lf 46732801122309) (lf 100067101294636) (lf 46732801122309) (lf 46732801122309)) (node (lf 1548461) (lf 891797947497889800) (lf 1548461) (lf 1548461)) (node (lf 1925349) (lf 8560118003799113007142) (lf 1925349) (lf 1925349)) (lf 3506491)) (node (node (lf 3557138469) (lf 17046683726) (lf 3557138469) (lf 3557138469)) (node (lf 57730333745223) (lf 936857584546742342) (lf 57730333745223) (lf 57730333745223)) (lf 62129722466349) (lf 3309943)) (node (node (lf 11142328850567594819598) (lf 8264952087519248678956) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843385361) (lf 6789068428839538032652) (lf 62127843385361) (lf 62127843385361)) (lf 2007157) (lf 1144003926019784732))))))
set_option maxRecDepth 524288 in
private def p21642 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37f629481a7196a33042a98dd78bc215aa38bc54f0ca633440d3835f196a33840bb8e3303391a8e2cc866d1bad1a5e3a7877e8c531a5c38b453d9b3a14f2301c6a300fd169e01884650c5201fa29ecce719c20cf42d3853d0aa615342a78cb519d233b40b981a70ade334432e865919c633ac222867b0bde384a2d3c0590b4e338c1af8cd10ca619647208ced19d632d42a3875f088a17bc38e87230f0e1d3c3b8877f0c02180c3138421084a10a4123828719b631fc651804b1bf90d7e02c833d034e32d466081770336170c0f98e2f041233a4625854506be1c6c38f87850ef61a84354807f0002030a2d3c059067a194432e8ced19a2151c0d38cb5198205dc0cd85c303e638bc674835f0ade169a722c52d19b51d9e02c833d088e1d9c1b04e439822010c09f81029c83016419e81770aa637040ce8ca304fa0a5467682a908961d9e38d87210f0a1d9435086b500fe000c08945c5803a02c22d3c7230e9e1d9c2e285a69b3f15441a0836d1b3e38de2108e369c7f15c42cc4e3d852a067271dc5710b7138e62e9854d0b7119e633c867b19d2174c6c64de1867e378271bc4250852336c6f08c7e9c6b1ac43644de783860b82314cde70e2104260a181088c4b18a427c86249c6715441a0863b06d938c601884649c5f170c1048ce907a6312a716c5531b8138ae210843106a2336a3afc33d0a8e11141b045c3841636d21d0c3a101122ed21d0cce700a206cc0d5807d19a2330465a833700de01cc6518ce10b860e842a0833d0aca1d7c3c2871b0552195467643a180e633842a0833d00de328c0288ce3088e0e841b045c38b82170c119820b19d138a609f800b002e10c40814e2783c2075c17047638e9e1b4a1d0c7230ec615921a7c1e3015a0e841e08cdb00620d3a28ec00b002a1474673851f03c6336c1e080ac8ec71d3c3b14e2587a633a2232c33b0a4a10941a8446388c6123c2324e2380e63622710c42706a1387e70f8112805f0cdc0b2402b805e00ac6084111867a0d840888e1f9c2a1c8270ec44712c50aa62a3844b06c10a9e15382d50551386e3bd86a89c33003c005811c9c2f002c08f436786820d9a70ac7650d6909ee036836a84f309ec16782789adf01cc6b7445388a60d9a709c4fb0c421d6c3c387789c23121c707c3250d05049601d8081002a02b2090c125002e0482706c6351b7d382e0ba80450301382616686848db71db436d4e079c0e25f41f089729c0f0fe41f6896a8dbf1c3436f4e05836e07f261cc09f1871380e47488e5055e239a700c321054103ae075811e9bff1a2447c4ac787da10041fc8ac6936b027c4da4dfd81d6041a6fdcd5b05c217e4122419f8aba067a1d9c31b076506f606781bd011a07ba37bc7830ded37e604680aa9bef04cc09680aa883310642fe4df5811a03326f9c179037a009a6f8c0190a3137be19e835e9bdb1d943b94deb82ee156428c4de98ab201940cd4de78f0e1a8a6f2c71b0f0a1a826d7c0171b5d378e0dd82188e731e0c39c4de180960d5a460cae711820fac56d4ddf86760d3a6eec7850e35376e24684970789376619d851f070e0d3a6ebc1d905c117d62fa84988c37186c3394dd581d6040a1d5c39b093e0eaa059c4dd06561a12057c0af001a02ca6e9c3f701c1191626c86450d05374609583130182053230bc31f0c561a0a305c6170c1614626e7c31f09aa1a0c2aa82f7095a19d42b8810a9b9b13546e543b38376089410f43ad875a11fc1d94dcb863e1a126e4c4b70ce9042e33986750be614c428c4105820a003c08540898112002c0434dc7803a005c26d80cc8d270024349869086df01c41b7445b8c561a0c24785fc86df0d0422d855b06dd371619486869b8305dc6e04dc3868236626e0c293033936fe19286809b7b05dc2af819a9b77114c1b64db982ee06726dbc4e102d536d60bb8553033508460498211019536ce17a81669b63054408f8daf803a03326d6c16d095e05926d5c24305c136a602581069b4f05dc0cd4da5867e05d402680268eeb256c34489588d2f1a5c3ba4b33966612626d1c53b009a0d526d0c177032d367e22184709b3b15446c94d9b8d1624426ccc45506d9363e0a88d8e9b2f081c10082e09b2b1d943a1436986820da26c9c34106d536261a08d889afb0c6c19c46c79afa1b1a6c8c69b0d99363e066801d023936362b885b69b17067c2ac855d0d0d36262af836a9b0f15740ce4d8582ee067a6c1c0eb02393606474815f119d35fe09a816e8e5b1cb46bec78d0ea135ee1a0836e9af305840b188c49aef0d042af836e9aeb05dc2af819e9ad335a447c4d738f1a1cb26b8c7870e2135be2af819c8e5f1ac43a9469b8d361cba6b6c7530daf1e2436b4d6b91f2256c6b4c15d11bd359e25b83ca9ab30bcc6ac4d658dde1e0c35f47618e221e1c3b04d63825e04cc0664d618376086a6afc5090a1e16da6aec4fd09fe16da3b5c69b0ed5356e0bc817b05c135660dd81ec9aaf0bfc2cb86768b770c142dd4d55816a354e34d86af01c11af638286b18f121af234ec69d0d611bb63c486ec9aa30d0c1a284988dd301c41b545bd847606ec17c82e08b7708e414640d38b76141c2de40d181a20054069469f8d3e1ba2372c76d0dc91b863c686e09a9f1c0c6a6c78d0d8d1b3e3ac86ce8f171e343c54d4b8252026c09d8d4981c2351e35e87890d59) (ReplayFast.packedGroup 6 0x19646718ced19d60dcc22382870bde336c313852d0efa1d94390836307a633a4660854d0bb615aa1afcce1010e09a45da8065196a152c0b980611896018c6518051067a3394140835f0a9a153c6748ced03ee0f4c22584f486bf021c1348bb500ca32d40318ca3050233842a5817300c2312c028833d00f233941af8ce306e6111c66d8cc10a5a15ac2ed8ce903ee0f4c27a435f810e09a45da8065196a018c651828119c2152c0b980611896014419e8ce50ca2195c6768ceb089617bc313877d0eca1c84368836303220f4c0f98ce91982176c1af856a84d3021c005801b19c201e4672838106ee338c66d865d0ca2195c296820d06ae33446768ceb18fe09e423a8253034e24d465a844b00de328a043cce100f23394043865d04d1021e670808708b113d60c8876306c5021e6708ce50ca2195c27a808689f31494215860489eb33ac668807919ca0ddc66d820d18fe09e41298cc1034e32d4676807919ca170c6da8ce9040e19ec340807d113d116603c826999c60dcc66d838104d22ed2218c4e1065a05b2106c52d041910a60a8811e84d30104041420d886237820ebc78d0df20b2a002c56f0c4e1de43c087870e021d6c35c84fb000a044a03ccce500f201440eb807300e2019c0368cb519462ed46258173041a1974329865919c633b467582870a9211242f786270efa1e043b287010da21a9435c81910226045400180bb00fd098619b8234841b01cc65a806703c32ed40d38cd083af01e40288ce519c2075c0f0806300ca328c65a854b0cba194c32c8ce319da33ac223875f0bde0a1c22c41e199ca01e40eb8ce1168e2ed40f08cb50a961974329865919c633b46758e49088a17bc391871b0e9e1e143bf873f0c4e188413e867b19d233042ed842918fe0cdc15f826104d208cc1068205840a0b82214c42908e10db60a380d083c3075c670806f19460784671865308c6387219ac3d30a3615120f0c65d03af02246688bb50c4633445da8ce1066a338c0288019003601bc0358ca318960db406b8cc118220784670844719a231fc07481d719da39241428e1e83af31fc6258cd119c22d1c32581d719d609e4674825307a624c21b6cce119c62ed42d384f919da192c27a8cea866b334419a806f0c450cd6668833d00a2328c328865719da33ac2a3844b050a0aa42f78458853b0db471541d78aa6176c1058233045e066419a81d7053915162a283d31bdd143e28785b883c3002c00a806b1896035c6608c11027e02ac05481e103c6372227cc2850ecd13d6223833d1c6e11c43a087430e7e1e1c3b287850ee21c8435286b306c201fc27a84f90006181415881128b4f14b42958cdb0b4e33aa27bc33b09ed01e603c8087810e2ed234bc1771add110631d82a6887b10f4244844089ef109c01b84710e821d143c3874f0e221dfc1a884f70c4d189631d84628a7b0cfc1ab451b8186386c38f435f89fe16e214cc03d010100ee01d808280f333941af8d9d19c2016403c851b0a7a338c14c86530cb233b4675875f088a149438d8cdb0f0a0cfc39f8e3708e10a66668862519a2338402c807b034e32d414c8cc08a7b01e428d86570cba33ac66885210a4a339c66d853d0c4b30447208623834e32d229ec33f008e36ea22cc7230d2e189a1b6c4310866393466d407980f201ec311865d0ca619646718ced19d618946708cc10eee32d429e8ca306da304406b8c4b066e11621b6c07b0c461974671865919d601e43128ce10ee6194c6768cc10eee32d429e8ca30bde0db46718337057e39141238c7f085218123b9c7730ee21d943c387150e82367a29ec54908920a1c29e436d8ca633b432e8ce30cb233ac3bb8cb50a9215441a0827d0a7a110c1b647778aa205dc6e085c3033a328c674827d0892150c29e46258ca633b432c8ceb0cba338c3af84450e3a1c6c3c387850e221cfc232847119b60cfc2968e368c4701ec03c8cd1034e32d466085531c82304414c8e328a7b17bc31387790eee1e1c3c287110e7e367a14cc55302ee067413e85c319d236d410082070a7a151438e87230e361e1c3a787850e221dfc39f862319c60a6467684450c490a665a3864b05320a7c14e8ceb1c4e328c19a8465046a111c66d856908e20cfc71b46238ca2195c6768ceb0cf617bc311445982a236c40b68dad08b213ca722c043027e37540b2816f0952054c27946258cf618926cfcd9f08ca3912728cc4b01ae3042727c0e90225370e2a88dc29c83035c6608c4b1c5f08246da4dfd8a16143401347638ec61c8a6ebc01d001e02a26ddc3c106a91c5e1a0854f1b7514f62e18e2f19d215146f7435f99ca14f427a84f70a361c5c676835f19ce37f4668865d1c82338c65a80571bae15442a68ce119d21d7c222867b1c9d375e6eb8cc086bf1484675865919a2069c65a85531b3a0d7c6704e4f8e461a5c3104e4d8a4a33aa725c62b0a31392602c875e8cf317dc170429d85320a74170453d99ca14f42948cc10bc219e46708e478aa215aa33cc53d0e2e33b46fe8cd11c8232d42a480570cb233ac2f7865d19c61d7c22286790e4615343a78ce90efe19ec31046798a7a1c5c6fe8cd11c8232d4676854900ae196467585ef0cba338c3af84450e461d3c3bf86790c41390632e8ce319da05dc2a9819d1b8209f465187671c67364c67045a780aa169a3b3c5470ecd)) (q (ReplayFast.packedGroup 6 0x1c52047c1dd0aea023a37cc6db07411bce2ae8da68ddf070c28c4435886a0a7a374c579011f023c0e246d1822215963b0856489eb138420088c08807376427a84028d8b109c63c46c389c2059a35ec1e30bae08ba239c75f088a11ca35cc4ad0cdd1ade03180ea88e71c846ca84728d5309bc21b4035806a1aa21a8c52506a11ad624784f28d4b1a9465d44f589ea1c4a359c4dd02b51abe26a84f28d530e9c6ec45f38cce17cc33246a78a660a3a352ccc5035232ba351c20b0ab2369a350c5511af51a6629886a281e73544079469585de352a348c3811c3919f60348d8e8c8b05dc6c542a9867a0aa2311cdcf1b990eae1ee83aa8b7735e46c04139825204e20a4c12b02910536095814c827704a409d413d825204f209bc129026d0d3619d834c83230abc2dd414f8256053a0a5c12b029505ce0b9819086c30cf41b046218cd219f2088c38b0221181638686c4883f1d6420f45f18eb21d5a2e1c7590e510db6380836c8b7b1c0435345a78e9e1ada2b7c76d0e4d151e3b686ae8a8b1e0c377439f8f120e7a290c7890e4912163c6848488431e34210451d8f1a1bca27dc7650ef913d63bd8732890b1dbc2f844718eba13ea22bc74d090911463a4848488431d1c242441f8e961212165c6ff05950e8637e82ca873f1bec16540098d2a00221b6c69900110dae2ab836686b30e04724427b868209ea1abc4d51c110d562678dd086a701bc6e0421180d608420e2c179038906660bb8198869f0d0c1cf4145825a05120c4c1750311061e0ba8186830705d40c1418582ea061214fc33f06b109160bd8244853b0d1420f418182ea06020adc12f02b50a3e19f8354842f0cfc1a9400380de000a109c06f1c59081e0358e2e83e30c9432241eb80e635d20f0c33f1b45067625b8d5683370b6c16b82a2832f009c285819a822b07ac16881f0822300dc27a40e78aae364a062c3210b79019636182cb0eb21bfa018c06502ee37a42ac8213042e00c2061c065010d01ee193816c8063067414782e0805b0184040800d019d00ae26c8dc4800b15542b88518800705dc14f8d86800302240028bb503663344000805903c23382000c005176a06ac65a8e23000600146708541067a2ed41c180c508860d8438f877b0d521c6c3c286a10e3a1e1c38881ab196a06cc6688cc1005601bc035820708c6312c03f8295000207cc1058e25018500ae0028bb519c20e0c0d58cb502ee06cc6688cc1010e118c1498dc1032e15641d04003800a2ed406281ab196a05dc0d98cd119820dac0168c7f000a33842a0833d176a0e0c062844306c21c6c3c286a10e3a1e1c3888003040e01fc018802b1c52336a001c00519c2150419e8bb50706031422183610e421d9435a871f0ef61aa40d58cb502ee33040738001000601ec089827d033a065c2ac81f3041233a462583d30185039e5da8005005a31fc6708541067a0e0c062844306c21c843b286b50e361e14350871d0f0e1c440d58cb519820a74088807f01ce045462580d71c85045622181770412065c13e836d022900b60028ce10a820cf45da8383018a110c1b0871b0f0a1cfc350871d0f0e1c440d58cb502ee06cc6688cc1005a0d3c67184f500fe336c19f8207010e118c1498dc108e2065c27e842104120d5a103c005176a06ac1038cb4869f2ed400280c5035632d40bb81b319a233041a7836b9946114422b829300de33b46e081970ab208246e28ce9189633841e9867b12fd0d3e5da802d000a33842a0833d0706031422183610e361e14350871d0f0e1c440d58cb501d201fc0888207801601ac1a78e50822300146708541067a2ed41c180c508860d8439087650d6a044c13e81110e361e14350807f0e3a1e1c34881ab196a05dc660819d032e15641048ce918960f4c05b87d3001103160028bb519c20e0c0d58cb502ee06cc6688cc10a3a0a4c037819d032e1564104836b19d2312c38f83d30ef61aa46608005176a06ac65a806f02ee06cc6688293032e0824625820703e62d1c0908123028e007400780f1018a365c06b8c111c4e0504054451d800a2ed4670838319461474290429582ee0a542ae81988a3b2ed40028ca319c20e0c4b1851d089633b2290ce1d19c514760028bb503661954668408782ee021a229c55b08a5146e3a987890e6d13d619d851f1c41116635e832e86bf0cf41af40f38bea1264079841e874308246748c4b07a6257a1a8c33b06a1067e0378177053e067a1b5c2090416312c2a28ce8869f33045da8005002a14741a783a086bf111c1b041e180ae07840bb8cb483c3015c02a8cb519460a4c6b740878aba38f203cc3410abe3662028c1dd05c1001e0398d76800b0144672855106820d7c0f08ce50cb233ac3298ced0bde021c2a4865d19c6014402d8449050e189c3c087010d72393c63f8005176a019c14c400599820784672865319da021c143854900b6196467585ef0cba338c22486270f021c0435c80510aa201e41c68cdb022614b4003856b0bb617846748ce70a4200121b1c0711b850d7e3748ca2810f339402885510682021c65a41e180a233942a8834103c2019c1b541e186be078465a435798960d5c06b804718210d7e672805104d315441a0808780e60daa002c5430009014603c8ce519c20cf4043805104d22ed4031806500c2328c65a8c4b0a960d7c668865d0ca6) (q (ReplayFast.packedGroup 6 0x2dac21b8b6d08ba1094222884e868f177c19ac5290ad500ce169848d00662d8c0e4c6570ce5017e30886728067284402a805700f214a40198379068d00ce23481c915f22c5c0ba8b41006605dc5a6805500f214a402f870f03422d6419a8b5d08ca19645b54335891a125432c853d053210ea02fc177169a017c2a58175168204c40978ddd06be1d7c1b08b3b16da110c093829703422d620e4c175168205dc0d18b4c80af04c40998dfc80ab01e458b805503920d8c1d48af916ba2d8c1c685df0a52015c2b5407f83ee2d3202bc2df05b215342a9855116d22d3410d8b5f00ae01fc4068b23011607dc19a43a980aa2d740e48af906c62d8c1c68b1716c2376c1d38b6116c6124c24684f309ca2aba1b1c1c915f201545ae807906c62d841c48b17074e03746ed88a886c714a42ef865d0ad62d642a981a71699072602a80790a5200f41d48b6306c6177c2b5854d03910d8e03c805507522d8c5ae803f168200f416982df03ce2c5c5b08ddb074e24140bf836316be0dc44ae436385a60b6416e83630e2e197459d82a516da2d64139828514950ea65ae803f007a2cd416982df03ce2c5c096848d092a11a4213843907522d846ed83a7120a26cc04d88b2875311a42948493092a177c2b585510a9e2d7c5b6845d06e6111455d43598aa615aa1a3cb610bbe15aa0e4cb69166a2d74169849305b2123416e84950cae194432e8b6b087e1a145b68b5904ee10ac33d825314e10156026804100962d0457c8055166901fe099812f01ae36c202ac493092a06b40d18b59169a021c10985531b722db459d827d00aa19745b184610892393c70a872106b21a845af407985be0b4c0f6880b16ce2c5c03c8b5d009a01045a08af900fe06c40d68b650cba2d6203fc04115f22d8c0268b410392124c24a81b1035a068c5b28b59169a021c1098b6d08c2370459d4079962e2d9c4058497091a12541a3852307520f2c6ce81c91682012459a807916c610e4213896c80f300fc57c802900f20e3c1bb8a1116c901e66ef87190b7a04b4469809b00fe016402b805516be2d3403c8b3a9b3b123424b834707962c5c5b382d305be07b46d14a119b3a2d7a4cbc88b132e02745084dcf86e22bfa6e2c12d025e370e27881669b8311244854b45968a01340208af4968b2bf401f8b449b770a4c70c4da387522412405c2d305be07b46cf880a901b04cc09780d49017368c16982df03da125c09882d9091a04cc0978b67162e2da45a0880d03920f2c19f802702ee086c5a6880b03ee36c606a8b229b470b4c16f81ed092e04c4246813316ce2c5c6d18b41101a0f241e5833f004e05dc5a6850d0a0a06945b285d90ad520365a081c9026204cc40683a916ba0cfc0138505051d36b60d18af89b472c5c5b382d305be07b424b8131025a123409981751b4a009c1e58b5d0752205c3fd809b0f45367e0988133030a05d42818026901b04c40998815102e009a405c1310266203440580268c3712cc17d861a9b3309b40c14d95814204ea3b2c3dd093e028409d87651b251c1e18084bb1a9619d43038d8e8def1bdc383442d8aee126208cc1170232009a138c27108590f0e19f83430785364e24f878c9b1f16242c085189b17183430c85189b0f12fc2618aa89b03162c1e54d77894235d20e9c07d01c9073e0e982c3039d35d6177809b027534c66988bed06ee34f26b7c5d51c7d355e25a86111a970c04339489f8976227a241c2e7168d10b629c81888747120c1d1842c99db0ca4110c63309b21a0a10ec22105ae0872675c58b078533a62d88ce499cf1354672c3290d09338e2d281fc99c312b433a4cdb8aba0662668c2f70ce933060bf8256996b01ac6d04ca38a6a061234fc1fd0d3e0f5a3a7c5f90e9d31fe0eb86d50399304660881fc8fa70bac11c82b102fe095c3e981d298f314d40c14c4b8c6a1a0a608c6cf0dcd2ed629c85350ced2d1e0db81d0918308e40bf8258913f0c0433a47d38a8a1b623c7c5b11c191e361cd83ae8f13184c339477d895a0bfc26a83250cea1a0c34285870ef91e0e17f87828f0f0d6c22e4399873210823c2c2ff095a19ca365c6f70d951e0e256876e8f0315640cc477f80d6087a3bec55502151dee0d18cf48e7b181439e477983ce1dde29a818685170634145477387360f5a3b8c06b004d1dbe2c686748edb36441eb43a1847206341d086e503f5156e2ad83668ecf0b5c0f4448189020eba20fc41f0f1d1cc62a981988d3f1a7c39847658ade1b023b1c34f09311d862b783ae8d4f012c353475d8a5e060a3adc09f017605346e987598a8e1b323abc86b10be030442d474f81da09123a6c73305c11d2e0fe86e507411d2619584dd0d05039e26a868280db01b4073435188560d42228c69b08a1143e284850e8e8f14e40c14745808a06123a1c52d0ad51d060f9823284d70124135473f85c217de2fb82448213010c0844737838a0b82399c5790389113e02482710e211136227844d09311ca620a83af0ade1142135c52f04d6061a393c0711b3909ee2a8827a8e4b0e742bd472384760a9238fc5e504691c6e270816e8e27379403f47118a72061a386c48708c11c0629781848dff0f74435406780ce367237ec03f03011bee21981068c4f007408343cd807e02021e3c3c709160f321afc05d06bd13ee303851883bb17bc232862709f6) (ReplayFast.packedGroup 6 0xb7c16c82dd092a0a9402d806b0332087c2b885190c1217f202dcb4d034e2d62026c5fd0a32160c19a4039808a1ea201bc08915f202240178b41035a2d6401c803705be0b6414a877f010d00de16c849300721a145b48213167605c42a981770a520b7424a8b6d04d219642a1867b16be119c5b585fd067a112c2f78527006d00e62a9817706be19741b140379c26214c2b68518805f2d346d68b4080531aa402e87a700520224017888e805300dc014859b0f4e077c38c800b0bc20b7c16c8d630e2500de3d380890ca6223c3258719009203e2014c5e109260b640148571022100a63d380370a52014c5aa8629170a2e2c0d181a70e32077c0268b73069a00a40c18b7d1b32091c1c68b8906a217bc27c40378f4e02240298b030bc20b6424682dd092a2bdc01b8af300722bc402d8afb111e0a840d082810e3201345a28439084e250a02dcaf315e203a45818af700b6194c5858549050e112408985a7066e1b4c3a081728073022401b8af315ee014c58185e109260b6416e849500f2223c329846105562c2c2a4828708922a0c01c81330a462c1c3438a850b3e29fa01cc0890ca62c2c0298b030052012c57e80d503b900de0448af7006e00e4447807980921c6201cc08900a62c0c098812f0ca609ac5858af50a92049c13e833b15fa01e406a80390016047c22181dd8cb20774584433b826204b402582b90201049e2498495025e360c090807108b900de04482d3091a00dc026888f0cb219ca026c04d0e3100de0448af100a62c0c57e80d5006e196444787190016192c57d8af702620b6416e812f05462c2c09382830a92110c27b403781aa02240298b0315e2109c01b8b090a4a119438a8ded01f2194c58585ef0c0103e604482d305ba223c13b81df0eb90356044805316060dcc3908afe80bb1aa4017805c8117175c416405d81120174045880b109d022e57d880d1609017629a871903be01240c182d305ba184c13b405381120b4c16e802f130214d438c81df0092060c13b865700ba0354029405d90562c1457b81a915f5014e6e289810e3201340228029001601240ef817d005e0224351834700ba022c0298b6f03662e0a045cb7303662e1a029c08b07a2014a045cb3103662c9a029c5df092e12341e2812d00a6100c58f8b7b166e022c1d3833b0712211407c89b08807177c24b848d078a04b40d98603163101762ef802916022d145778aed160e0e9c1e88b050b920174201434783be0d1a4c0c02f0112223c4c08afb101a1e9c5824981811200bc44789810f4e213a4c0c089005e223c3d3880a911f223c57a8af703422bea314cb5503462d2a27cc62909f120b62ac820b1c7520ae415882c911f223c0d681a71679223e5a881a31685213e5b881b11685202e0d9880a905b2dc40d58b50905706cc0d38b52901b06bc0d98af490172c140d68b488f5314d40f28184879f02f41e74133826204cc415882d004d1e9e2f0852906b11d7e2f085290b311c862f085291c8d1c762aa85b88e33077c6514717888e109c4c0402f825e04b40174713844608ba387c20f01a1035610480d48d530b4c24686748d4313440a640d5826604bc03580d48d27086c068407380e636f2348c705065d180e43e888f014222c22efc5df0c06035c06c8b008c072bb406d8b1c8bbf2bbc58680dd16590f3e24b8493091a12545968b33079e2ca22dec65b0ce5152e096812f02cd148e00c801b0a9a0d7a272c4e5138e02fc4f444e58176248221fc5711c7110ae45488790142222a1a8cb7d069a2dcc1a88d9917110d365a58b7304d62ce207cc6031ae21a4c07c834c8753181c2fe4361825a04bc0b4435f8a520b7424a85710a32196432985fc86b7181c339434785a60b742a9875d1b3e36e43098049057209da154c2a907020ddc5bc42a996ea0e345c04271809209c2088c6830a9a16da061c7a908d61e9a02ec05d071e0e545bb405d96020e1c57e40598a660eec6b740418ae237aa019c033006b0b4c09682d9025e0ce40b24033806a00cc5b28131025e010408f811d05260a5c5a68059092a11a4249845d068204c4099802702ea06945a04041806a010402e84690262123424a813316ba01e459a8439084e1f6c3ec802680f304c4096848d092a040c354810080bb010458b82df02620b4c0968133067e369401381e70f6e1ebc04d8790808300d40198b6500822d3402cc1a503562d0401f8af8808301045af855f08d2124c24a808708c235ea02ac5710d09010659d846916ca124c24a835b0a820dfc1af845f0e3a35c4020869115f10106020803d16ba044459a403580662d9458b812f16c601541a38b5f0a82016457c8041007e2d745a08375035e06946e28b59169a2d8406180351b762db43878b3b1bba0174225836080b306cc1c181ab16b22d340438b6d00b200a409780791b762cec38982a8868f00cc5b2834707522be21a3c05500662d9401f8b41034a0d1a1d4c1ab068f36245a64079825a04bc06e8dc316c1015602a8dc516c5015e29983bb051d01560198b65026204cc02a802702ea05dc5a081a5169901565b0803316ca2c5c24b848d067e2d741e28387074e20f2019cb17092e04c4246813300aa00cc013833f06822d745af805716c20f141d383711079015e02a8057068e01e21b1cb6306822d7c19f8b5d0926123424a86590ca6)))) (q (q (ReplayFast.packedGroup 6 0x54c0b74b1f896e37242c2875a82a70af40a949b5813626d258bc41d09310a9619182a48e8b05f43a282728a730c94625417d84e614e413b4153905605f2079c15301e52c2e18a80bf0b4a13341f0839b0d3d0b2e1658548948706dc5864845817621142a442cb8d9e0b2a51fc2750a6a1802075c145007203aa0bec17d11b5126e19c831d02cd05f60b7817d05f6184c30d86710ce615f425b8a3e82fb08fc4fa849b01360bec309861b0ce2290c2be827f0d821b6c0e7817d04ea0b5458f449b85f6184c30d86710e4215f424d8a3f962e0bbc04d81b7161628e633581d08937184c17d8673093619c42be87210c3608fc4fa8a3901362c2c360856f08b228fa598c06902392cb60db81ca96530c5405f8ce2964f02746014b23834607e258fc22f06712c6626d811b02b52c5e11f890c95130c3418a8a88961b168c2e24b0b85de09fc2a14b098cd6072a583c1af19e92c1618f833895f72e5c62a81ad18912be65de8bad035e2f1257ac6c10db6073a579c6bb062a35342a4423f905608fa429c3e1017e038211fc23f02dd1dee4298cc50ef62f42429c853035606c46574af18346306a576c30f01c51d6e3a480b309ba15543ad4abb81ae2f1a3b3c58d0ece0ce2028c2f909760cf4028889e847f0af411f405184de098c028814490a72ebc0d28bba847f0be411f85ef8636089419c45b78a1614442db426785f2084c133423f847e0be418f833915e60be418f812f1ab6057426e8aed0c360ce43098269157617bc0ef823d000a214c13c423f95ea0c74578822b02ba08fc11d8aba95ef0a6401e8017020508fe57682f90426186c0978d5b0c2609a455d858703be078c11f823d04f2040c009800b0a3236844918af90a9a2bda57cc6610aaa2bde4c88947131e25c446d85a1031a027460e4af595e22bce11582f904260ccc0b38267825a12ec19e889f0b0e078c34c826702892bc617c8aef063a0ce2577c82b02cd2bb617c86190b2619c255dc2f90c2609a40ef8274955f00546d04a858b1a17a2541c18d03fd04de04e81368c07106c31686090c05292e0c68922943f0dd45f24a1184760a8227bc06309ed27ae225898893c72e5c5fb80dd18b527265cb8b9101b22f324dcc123001637520dece3b037915b603181228927124c1a9856d022107fe05d85490b4207fc36649b18f02336c340406180c601840ad49818c6a1d22152c63b02360a92455c00b1b4107ae66d81eb1b4201bc231488f80fa2592429c0130205213e36d86cc908b1684608482d8b1a09a2415c6130679015613c82770a6a0b5402a8598824f02cc2d4812690170fb4405480d87c22b7a405c4970f5302f4369477f87e6074a3b8c58d113d1d9605e86948eb735440854493865216d410d855d09251d66514827f15c51d0625b84b30e81067e19584dd0f02067c2494743813a3522398ccf10e6234223a0c2e90a8605cc13f8a188e43162c6e4471585d205ca389c309092d1c0616a82728ddf06fc170454989a215220ffc6e503fd12e605384b88da7354c36646b38d3a1b72354c23703ad1a4e189814c8d0f120c335c6db0d81191668481a519e118fe0dd85aa833f067c322806b022118be4c4810f11e918a650f80bd1389180e11f85fc8c0309d413b8049030917be11f860908b500ae319802a8b93185433045c586aa0c4c60844b989720512232c64308c916ae10d856d043d169e6ad86ef05c1160e05e80e28adb01ac6dc4565847e0b822a4c0bb0299150e4dc81731595149e2938a3f017a2722293c0bb017e27aa292cd4f065d148e023829e89f30ef420644f780c2044224bc0bd099e053224ac7490e3a02ca249c4dd06561a1a242c5b50a31119631f851888b30f843c6445389960532221c10f0996052a21cc519086a064c15144358c5e18e428c41fd83fa1b8438144298b5616bc28c440386261d6a03ac39700e90e8e23f83a287a70bbc3b243d187ba364a1dfc4b71b010ede0348428874f19ac242436385de0cea134c2fb04d10d7e29c8d9886a315443a1434d8682114a07cc53501f101e6133807880e314dc038434785ee338219ec4bb1a95001618f8dcb000a1a0a19dc4a71b290b7e25384591b290b7626a8e0e85570b9c197427f894a35d20b9c4a702e509ae2d880b281c705343ac80e284d3184c338408d8436087c04687708427165c6e441dd89c205b20b9c09d027505c619485b10d01050e26786830cfe0c0c2cd876d029904ce3188e4a824f0cac26e80b30d0616b4725411186561aca084c305036e0cbc165827f03f103e602281e5031103a61db83bf09310356298804080ff055419480d08087010c0a185c5021101e607685f680eb147c2b28e3080e3012c21a405d989231440d18b9680b715c42ab85b6809b278c05d88aa8073006c6f84037806e0ddc1c48b7e806f2dd41be8b76806b218407e885880531aa40148035009a016c01c80330a6a002c01b818704da0b4c246867280b72d940d88b40809b022457c403796ca06cc5ac4035806a194c0268089006e00e457c803300de01c4034805b0a462da45918b5f006601a416c806f05be08641e9807f1239013601b80390066022416f82d9025e01342a885530a9a1a4c03a404d806e00e4019800b0e0214a40c3801b02ea0b7424a805d04da013202ec529006e00e4019800b030e006c0448af902ea) (ReplayFast.packedGroup 6 0x7fc23886c905861bb40d1825c84bf25c449188f507f20c5426882598176038a0cdc00903360bcc109805f00aa04140898ac71715066e0cd800883730c542a4419b85e6017c112821300aa041408981b903360cdc4a389230b42063464887811905066e1798213044a017c0dc83190576066a0dcc11311b6248c4b882ed0a86168418a809d07f21aec36086bf0dc2151c3b5854501ca06b40d381b303f62df42e8419b8a96017c0898055020a084c46d8971130602745ff81e31c4e19c411b85ff0c31044e5a388da817336441eb400980aa002419680b916d103fe0bf8a2881730024172830b0d1628a40bf82b5065e1c1435886d70dda02e419e889f0bfe15f407dc259059208fa05cc68b14520cb42658b3301361d043088b19039d02de3a38c790ce1002602a89370eb2263c0048956807b0a6401e8017020d00264df831b0012243417a812d00aa0bac25d833d113e17fc2be817f0c8602dc04c814501ee01e412f82e10de206d436d81cc816f0154321817f05d6073c36c854516c1002648682f50576057465189bf063604b402a82eb02fe12ec19e889f00be356c2ff860f0c0e15f40cd82370482002404c809f028a03dc083825d00261bac3788d4d0db6073416388f512e213440a5810d16cd00260bf82eb04fa19a40e786d50db21b7436b8d4d0a8a170c34e876904ba09643f087e50fce23d44c1812b062e1344350814b01f603fc63f80b9016e04340dc836d00122d9c70a897102260fe45a48415075a06cc1a583a70ba1066e6ad8de705c2365c21c819b1c02006c012863b023d26fe17a8055045e05746518a89067a227c3a3857d137e27d45018a83138926fe4ef8a890cd20bac0bf8b3f18fe06dc491475994221d644df816e96cf0bdc15d8b6709f6064c1534ae3881a00024dfc2f700be24340bf88db1306026c13f86c10db6073c2be857f1b9225c23acc055137e29dc5558a2902fe28a404d805514ee0bb417b805f15c61d6407e86c10d7e1b6c2a281cf03962df62be82c916f9338617b8ca386322dd2644c2390c3131be17b805e9897078c0a24c3585ca096a0c8c10d0321307608d844098231a2c4c74c0b836e0bac1cf4a2b8b4a0f5a313c00d0c4d277e164823913be11c451544df89be12625fbc1b708e10d6e17f835a8a4b0abc2924bc585fe0b8237bcd4710a512c615786f6879312c420783c883db02640f6461985da18645344bbd803e0064065475b865604bc6ad875b0ce92eb62fb8b97803a005c0674b8b881a32223adc5870eb52d865b08258800b13743a485f900092e262fd841d04892e1e2c685c70ce12e1612182a2970708e412c4b818a2a00941224b7f8b42149c06880d318c12df63388b7b8bfe09722a1c2ed14d2150a59ec4c916792de63588a6896ef0bfc1094b7585760ce202fc4b300bd0f5e1cd83e107ad186607e861896e7033c0ad4b718b1619ba5b7c70316db0abc5af4b6b908a04ca1dfc33f06862d4c1df4845896e21125b4ca570d1629da5b3c63909f52d9617b8672908b16442cec60f0cdd13ee25b8dc90ce616142c884fa88e30c4c42243a78b3a19ec1d3847096c718443374b198afa19ba37cc00b019d0c8e1918b188997132c4df424b849e092c37c81ca95ef0bac57b4b4781fa260a19dcb470cd60cea544ca8914560c445244b618472251a4dcc5f913712d7e18282aa969b0b8410a873295ef1aec36081d70db62aee164824903950806100819a8def064437b832e94d30bb425280fd0271110e1878442935702f453441ed836a07b2265c68b13550a3608784cb051a1b2c0a54a1180aa24da4dcc00f04891d161148d7c8c87251c15889368c33359412d460d801e005c04045c783da07a40228710890b007c00880aa847f0b9c0e6423d983e2aec62a42058b6612120a9c2e703a10156415805502dd03ae4a3897b166e23d202ac2bd02a60c6c17d823f0a96171c19c8055047607c45a582051bce365c0b3867314220a8c3a2860d0c32190c075405582a60c6c17d85c706722d3411f882b0c360bec2a58d5b02ce137458f8b4b016608f4107815b0c2609a411089b900a9171e2e3823b047e054c57b84bb0c262d7617d8a3f0ced2bde18d854b05f608ec6f38d5b1676365c30d8a11054605f431c8af696b331bc61a80d717d505f66ea817c95ef0bec0098d8b15a709dc02482748e8b04fc3a245c7969a054c18d82fb047e186c19c8b5905b6184c339833d0ce212dc4cd80af081a2034617898f15ee16643af8d5d186e171c61d480d958e20345694af7881a059c4c78ac716ba000413c8af7035a2e525aec5710a0e1c640058db90446054460d8c0b0502251a5acc2fb047e184c51f867096ab026c59b42058636121c24682051b952d4e010801301512d466fa8b348d430c5c3504b4d82a62b7e18d82fb04522b0615e8338956b2b0456f83ff15692b061f68ac0969704bc10280b296930fe404f80e4968b0c141974b43815a0512576c4cf017a0fb45764ac187ce2b0210dc17902ee086a5a0c6cb051105f6139817d03092cf630f86208c1308ec30a860908712cde05e83ed0da62cda59dc2f11af92cde1878496966b087c10c85591b712cce3ac89be936b0bec3c4499b936a266c04e8a188e67024c39949e39ab62cca4e4c9c913c6035c06d8c24966712ec096889f0eb615c405941539056)) (q (ReplayFast.packedGroup 6 0x29da3f2c17f01fe11bc511436f859a0b3c1b7800705411f86294864b0e211da66668373199d1d760d08bc08eb32f241b98bca8e9f125c4be443789521ad421b474d8e8222b41f788b48e830ff41fb8ab08bf30bc42fc83388e6725cc48780a111b91c764c2898f08de259a38bc3fb080222a2388c2f70ce11c3e0eb87490b0a2daa37dc2f70e411526250849d10fe15244408c6f0d1e21da37cc3290d011526250849d10fe1524378c58b03ad1b662c287248d97030458646b788ee059a34ec2ed027101ae0358db48c5318a41c783831a190e861158a84826f129c09b436d85fe0db2084c6e70211086e18683a0811b086c046469386060b820cbc177032d190e5e681a319e50f0605d869285170f04145400380061172317c1a31a0518a668983771a3513fe5f084ff17e518365e88bc906ea2f2a2fcc2d5059a09d22e1c01d001e02b2291c1750a45165625d86768127024c17045498942127c43d454389421a52295c7a307de1e82293c2e9027513de27b8d3506ee3502291c17903d113fe1ba8be689ef0e0c1c78d2a8973127c24e8a948927127c24e8a34879714ac29782748793254c2358954874f128424f849d13650b7e17782de8697003400580ca867734ec6a1838317d50a462998216851714cc291414b8d8e052a144c28905220a2c0d281b115f10a4614481b303522be2145cbb1035632c2144c289051606840d68af8851733fc0d18bd88513335465c81a71771097e12f8cf119ea06cc5dd425f84be2f440d48bc684bf06ac0d38d0884030c3414541f594d238d4221403f862604ac01f41f186560a420ebc4b316c50606050857f15ea0d8a0a4c0a10afe0cea075c12f04be056a06ec5310b31018e259860b0ce500fe6a6851d03ae05240fa8288807308e46054031821e311a004c17f14ad001627b805500120c7c00282f5092604b401c803f00c60884090859501ba263c0c08c430a4e06ec1d9821900622ea406b80ea8303001417a8039007e018c004831f044203740e382ad092604b406881bb0b86150c34040dd89261654090890d126e05fc05b8c9e80c70cdc01fc03900120c7c00282f5092604b419c898f00c6088432181210b2a31142938549044a18a40bf8ca118f21d747058181007e0e9a031c0d10e1e080c6d78dfb0d0100e615d800505ea002418f833900c607c409684930c6a383410085b30b6a082c17082a7170a090408f8039113e14a4298866080c7001424982f5001207c418f8339045e149c06886350a723834708849101ba0d2c15382a301e2047c005806307921af42b88e39028a199437d8660879300141e4880d081a2e6c0d38c528793029c25c83c9020d0d2e11786a300e6022c2ac800b00de16e427f8579030e07bc053880d081a31d462389eb18d903760048539092218d47088e0d000a0bd418f8339045e124c29380d103e20d2c05384b917f20f2c15386b7173203742078c6487971a8c0458017079236a41e545cd8e9e0b822e1c61d063e36bc14682e1042a06ec6e58a0313fe271426c823904fa28922cac62f128d15b60688c5a8a9326ac4ec4543865204b4180833d0c1e181c6ad82e11702081212fc25f05c114ee17e84bb1896227a29ac19f166113de249816c89970074120874c89630cac096830113c5124e0028301000a0024195812d13c50a6e19589810442048a12fc29b04bd0e9e1d384930b9a2f6c06b8c6889272f6406b8c66874f30cc2e68c3084bb0c1425841bd8e22061c29a8670800b00140b74113801a1be2064c00d00160332002c11300120c7c12e82f30672015415d822102ce152c3a480b31ab618c432a864f000a06f438e81bb09260b8410c8b81051a097c064813301da18346bd853b087a223c2078ab5174e2fac5f28bab0e2e2f7a0dec4ff0dde26e40c34005822609741798009063e0ce40b387490ca618c42a58d5b04420aec02a81bd037607a40f3849305c208645c0828d000a003c2ca8df8837b002405982f3063e26c43bd84f70c1a15b40de8110833f007400b80ca822705bc19b811304ba0bcc004831f00aa067c1b683a703be07540c38cd10ce2003c246873e874f0974112811316ee02241d3852701a210344068001035a2e6a1d3c0d106950db62c9860f0ce10d2e293840d101a31920cfcb770012089431a8e0d1c22334429380d1081a203404581df18ca00040d08c5282270cdc004898104ba08940cf82f300aa017c32181051422044c6418a4b128d0a5e3a38c790cdd097612e816e852304bc6ad8b1e84bb09740b3425f81e20a3212ec2f7025e002418f8d5b163e02bc4cd874900aa02dc12e8339181a193c02f8c2d020a24dc12a8bfc84bb002412e8337101a10343218c2e84bb02cc3a4812f063e0a4419c825f04b90a4626e80b30e9208bc1078b4b0536056a146c5f9048909f6187828c84bf0a4414b82e1042a044212ec291052e0b8439981108497133405f8a2a829f08e415884d1062a187c087828b0d96053a11bc12915ee092c09e421385fa12e2004c99100aa24dc608898f0012255a0ffc145089e079a0cdc311167900260cd812d00120bcc02a81ff02ba328c25d833d042606ec18d82e100f217dc0a2801716a1084e0ae8b7f124507fe0048225033604b4179821309760cf444f85ff0b0e078c0ae83330d32051411b80f704be248c47a83150a92) (q (ReplayFast.packedGroup 6 0x1e4c14d84ff0f6a10cc010801b019a142c2818013010e08ac11481851b4e08a40a780bd00ee038c18987bc80ef01dc0d58c53066e179414441ab834606ac00085e51899053e40e80bb0626038c03e883e810f10cc010801b019a021c29f881d01760c4c0718077029d14fe00d8021019a021c00980bd01021ef40a7c50b0036021c6d38503002601746288187031a053c3e24087863e16c40b8883b043a021c1688b048a77061435185db01020cdc14444ff89c205b414dc0250036008426e826b06560a6c5b944338982131440143358a22140c01280130a2a00840c3824505c207142c6811484cf1b1c27342598fae0fac3c9414f856e183209fc355073603041ee876c811f128424f87fa80a3206c047805081870c4c12c408f804214445bb81c5045e023c0618ce1027d030e19e8301025a098c061413f860204b40128515048a030e19882e0811f006c44f801316ee08bc040850b1b4e0cd412f40519036227c19e84bb060204b43f385110a16140c012801b002614542cc815d04ce04fc0a2808f03ca01446378ca3048a3614170831f066202043bd801b00260204012811d0042032c1a086570c96118c0a7879b01861e7c1588d06829f10cc29f8805105e215c4108829029e2142219cafb0d1213fa028c89f060212ec0a281e5025a10cc198805088671c0419c413f827e206c44f85110a061664133801b00420574065833d004a004c2088083086627243d0426786020094009853b0666099c412c05f020d206e19e889f0b1a0c0425d8825028a057437d89a70e8a1fdc25e87e7004a004c40d8433855210cc4d5c82b020d206e3d08813107a2004201881a934f0cf432d8758934b162c44f499b85fe1634338476f85fe1dba4c7c17f19750efe5bb83be8fcb12dc3f2473d94d21cf421748a98e0a0aaa447c245169922060db85c5818217123c6c3df0f1921fe259887b8b1a334241dc5b1043d20de18f8220904b004c01086fb0ee202b2406c301028909de1788276901312dc4da47f7825a12ec6a8427784760adc13b42a184760adc18c82a08fe71fdc41e80a110250f5e1eb8d730d751eb63d683eb10951fae3c187f28fcb0d0c19f8cea86e712b41a1834506e500ce00d80131bee00ca3f0c34702c91e261128d588eb30aa43e6471f895a1aba1b9c12f06e514fe40280bb104113fe40480bb10490e2e29f8d18870b0c6c6f1437389ae1262154c6d10a16140c1a0833f070a0dcc1c5856b0bca0aa41b98341067e34441bb8d1889ef1fbc34487ea89df13bc41b868d10ad13be34784ee85530aa41b9838d07020cfc1a0838b070a1794686438b89ee0e041cb838d1a590dce154838506e613fc2f28bce86e70d0419f82a9070a0dcc2f2875886e70d0419f838b06e60dfc5f1460d85e22c121c2c3850e3d13fe1a0833f09fd13be344883a85530aa4277840f0e3d13be1c2840f05530cfc306838505520dcc1c08afd09dd0e2e5ee838b17d10aa6306838506820aa457f84ee855318341c2833f06820aa4277460d8c1a1c7c277c343068a13ba38fc341067e1c7c5f08be706e22faa38fc341067e1c7c1be83891a551c7e1a0833f1a5e0ddc69d460d86820cfc1548b02878712ac1e144ef89de13ac24c43858c1a0d0419f8384871f0e3c50f4385870a2f741bc8bde870b0e141b98be48c1b0e3430646d18036004c0414651817a1a82314c4d51aa118361a0833f07260e04694453f9a46112c655451f8a7e0e2c28f86d08a8313f428385988a5f18a4306452d851601c40a241af9a3e06bc6824529895a2d92203c15b02cd0dbe1b785a30b4a2b0a1b7cab90b422ada0f0ca330b3e28c203ac075080a02bc2ee8089172101d620280af0bb2177403a8c290356306203ac405015e17642ee85c11c4630a40d881b3183e3034611835f03c215046168c2100ea13c4613403f86120b9411c832f007e1c0a128c0c1148503fe17d84ad0f11010e18f86828013010c07f87e10a5a14a42b4852f0ca6192c328889f04d2075c1b688450cde12b40048251080e1a3c38f82b506dd1c7e53083f1069215fc699871f1a29101e203868f14d9101e15a817f19ae15fc3478aca84a309443478a2084a309443478a1884a3094415a868f13fd09461a483f1080e3492004c00913ee28245068a0708de0d2469c8d2704a23372004c00914a62a544d3876982fe0602004c0090afe294454c817f07f62b8a004c0090692294454c817f08de33ba004cd3719be11bc004404381fe1f84294852f0c961da444f826903ae0db43388845134a293c5468a05151603f40bf80a10afe32040218c128ed3194432586530a5e14a429680ff0ed21a3c15a81d706da19bc2568abd14260dbe0bf836e8ed31a3c13486b914b50dbe66c8ccd084a334a07fc6510c96194c29785690a5214b43f0889f04d2075c1b68671108a19bc25680ff15562a6c52c8a0f15222a8c1a4817f08de337207fc0ff135e297455f8a1515620ad407e817f014231f40218c0e81ff03fc15a82b314ee293431a868d14f103fe1b783050ed220343f280ff08de29ba406ccd9199a10944dd8a2305be2b323b4cd2719a61da40bf8a230692286a3b4ca6f0692298a1b7c36f1a4e334c3b48635101a1a3407fc0ff14ed203656a834915c91da6540834914f90dbe1b78a8108de2a1a1b7c63b06de1da43f28a7308da) (ReplayFast.packedGroup 6 0xcfc0eb44918b02131c3428487092219d4168857a898f0b3416b86750917122c2bd43e786e636fa1ecc2af1911087e1ef87728433027c04e899c8157087c0208218805f1a5c0174015802a002c05543d787ae05ca1aec4c707ce0d741ec443188621aea277cc8b18ee111c64341c383861b62276c49707d61ea21d8c4a306920ec225ac10b0d05045e20e811708c112ae320863d0391119626283c08873026c51c8d76886b11ac20a84e70a3610ba219c4d90cfd037625d889f067a0fec06e44319a9a0d52214c4d5095a1a0c0858684850b129407e873c85030a141408cf6850732b41418ca4881f00143d544078ce6121c24686831ab604ca1fdc2ff06b60db433a85870391042e2aa86750ae2042a16ec63505b90f3e2b8855703910f1e02f81d7059e0b3422d86810b5a0cfa0a5c4c50296139a023c04705160a7c29b8676812315cc048834e8027004c38740638026018a1e2c01309f50f0e0098608840b004c10243758026169a093c013024d0dce0098464811b004c0464133802604ca020c0130081035600980d486df004c21c4345802610a21a1c0130869046600981188683004c383433f8026363a19ac0131b150b66009877c85a7004c6f942cb802637aa154c0130c15078600986228217004c08541c980261462013c013004d061626c86330cfd047e08f8185148a167c52341858b4a168c575411f95ba28f42d08ada811f0dbc0f08a2e80a300a417040378a9e00242b5403382fe073a012c00f1c2d004e01987e7023e004c277802502dd00ce1b98759002613a43fb8164804b0c0439082d2804315f444f401b89aa19fa009c037004a004c019801b004203341d9805102cd004e019801309ba372a009c013006e13dc3f340778632072201dc31f0bc900be18d82251ac1004e00d80130102140c03b82bd030e0094115850b05e6328c01d8d85005e00dc010833110361bec055833480ef009411582f3006e1dc424d403b804a0bcc65180330a160c6c31f4025804a1ec401280370fce0b6437d807700760f6c1548185011e139c3a986b105961ee216cc0370fce047c27b42cb86c61f42154c4690eb1072615b8722804b12ec01b881b03920bd401d85110a06009400986750b320ef44d581448393072401d8037081d07260ae812d096a354425e803b006e1f9c03b83db0fde1f5c3c987cd0f6a01f418b858283571a9432281a1160d065e0958669062e0b2a058c6a905c1021618f8680807702c401d8841006e1f9c34484308077021425b80b10076065c15482f70391065e0cb81aa8077021405882d9003600ea16cc343067e0f1430683c6832f00dc3f383e307f6212a0c2c4c3068902c637d8085806e1f9c20383410036004c19f82d9016234fc699808517de0ddc1e740b1806e1f9c0cb85110a0616643af881b01620aa4234808f00260bdc0c2865718de19742fc8339063a10cc29540b18026008405887f31849065e01b85110a06009400d801300420dd42cc83c30452206c38c80ad010a065c00081ab0fe616fa1bac2d906820cfc69f8d331a8a0dd41e7c83d1026004c01080ad18721e8216cc0330afa12ac2f382d9079d12ae2be87110cae1d621e7c813107a15fc42043c3806617aa01bc75909da00da1dfc37b072a2f7201bc75909e205843ac84e91aa2008400d80cd00660d043688037100220fc1e787a0806f0d0419f80371602373c57e42158c860002019c3bf042a1f9c0198343067e145420284ab07860f142c78b528b7f306c0d28c368a2b14543c987d107e61f3229dc3a3084114560108013015608543f380330a2a14ec3d1879501421e0c3cb453b842a1f9c019853b0ff6026c3c188168a7708543f38033013a027c3f545158eb213c43ac8b1d09da13a46a84215842a1c6c1dfc3bf00660b4e012801300420c0425d882b0ee2017c0838b42842b138410a816709c2206c019421582ba145410a80330a76174c169453b85ee085427080330e2214ec11585be8a77085427080330a7616fe24d86590bd914ee01985030036004c29d452b89ce1d4c35887db0f6229a43e04515877e101e29583f707fa20f21a2c4c1109908560198077042a1f2434687ee842b00cc03b85110a1616fc01985d519a2123424382f70e22138440d85dd0682009400d8515068a0c6c3a28b7504d2193c32d824508ba0b840918215080d16de0bf8c0c877f00cc2db85d5113e0efa2dbc7e500650b6636881aa85a7006c009808103561f32019c0330b6e176c256862905a619d2019c7590b6e00cc306811f05b118362888503096e1662029c4c109cd00ce2db860d0eb20bfc2ed84ad0c5219d402980328bb7176c2db4629895a18a216cc7e709aa0b62306c5b70bb612ac014862882930bbc0a445e585ee0ce22edc11f0fcd14fe369814c89ff15fc1e94431823e210a1c2c2250709047e270811f065610c41108c6f08f61d62218c11f09c205bc26e87f684170bc4560411f80ee138420787b509fe10c43c980770042006c06680250f921f5c18f82f7017a088408f87df0416311c08787c489ff01dc3d683e908021e92105c5110a1618d470682bb19460a9c10585b885b3354416c82d30d061934339429b8e9a0fd438b41ab86820cfc0d58d3106ea09661c18bde83570d0419f8d29071e34f20a7c56f0ea9038e29083d0810f0cac110407784b2))))) (q (q (q (ReplayFast.packedGroup 6 0x79e0f384f2871f1c841808164870f0e1c05f80bb13d90e1e52080bd13950dce1858669036e0b9c28842278376089c2e3436f895a196c32a8673059a039a1b0c1b716150d16253869480f70c7c17b84b700f50d0e15e8c6f02090d061a08bd70346334a1a0c1a1034e2eda19fc92d11a203f44b040f98a6215cc0e44011802203e20f7c01103dd05e6008817880f7004403d433580220f9a190c011079d0c6600884aa8217004408542fd80220fea06ec01101b90b6600884288027004400940638022018a160c011078904f6008813c840b004410241278022049a154c01106e504ce008813282ab00440aa42a580220d12147c011068504660088118850f00441a0428180220cfa139c011066909b600882d884bb004415441e1802207820e4c0110391009e0088026849b19e433942378b4a2202028c2e500a107fe15a82de82b302843438362802300443c840038d2e000a07cc2f70789033e2f585710bd9024e13680f880d301a429a80cf02b2024a0f7c4b30c22075c2c485810ce6197c1678567083207220f3c4d702c906be180859482f706bc0004179898e18441e3413d857204f20bbc3eb02ed05d61c3838e822f136c08b417385e617ba048c3b9012105ae177823682131c2c084415586420dba0a2c1310995050617e81fe827b0c841e1410185ca0972066c2c1157502b604f877e81530bfc3ad407b896a372a02bc073054d014618485250885008e2ff83d8803f0abc11c8c3480330abc16f401180ae004417f80191ab604f41b040198032004417f805702ea007c066833106661d9c0f38101000a0c6404c80230fd21a24162880680470c6c4118689103d007e00c801105fe015c0bc817500a216340f7889f0909006600882ff049a015c00c831f02d9006600882ff049a015c03d401180ae004400f8019015205042818023015a09340b640ad8022007c00c80a90a06008c056814100ae1c84028c1550009008e19980228033014400c8057028a05ac207414582e605140bd8273064e140c1408145064e140c0b9826b0d1e1ff2139c14500a2006402b827302d705ac39042738a2614342dc80b302a905ee02b80511afd05ce02b805102e605ba0bbc0bf0a8505ce02b80511066051400c830109621c840aa414580ae01440b6407b8a06059a00cc5130a0a00640a2807b05ee03341998d5b091a33442cc85e304522ef42ef416b860205ba0aac27310721a2441a407b82f6051400c8057046a08b403d816b04d605cc143817702aa20c20bbc22d064e08d40bb8179093e0fdc14785dd044602d434a82810fe90a3e0bb8175172a2bc4000407b803208b402b807b0a0508f6175817f056a072c16382de82f7015c3f1417390221a3440c41558d1a2122040c4c50805017617681728033004400c80810046015c0bb817502de05b42818155054a1dec02e80d717762ebc0d0823d0cb20cf2028c17902f60bdc0f3833300a10a1e143828e87330fe43a1871480af03fc02b41e782f205d417b81e70045033609780cc86330fdc2008846858b119405d86d282730ba42538138850f026c04e881485071054142424d825e0932140c68d0ffd09d625b8b7084e71a3c3468854849b0cac6ad405387d6014a065c4bb1019008e162831d0632008c166817b02ea0af413a82730502032c0bb824d0c9606aa140c0191b05093612682810506329a140c287050233c2126cd0b050232b2065c2c506321f0a011c2c5063a1ecc01182c5063e1fb2011c2c507320b1400c831d0636007c0658011004602043db817702ea063402e8caf017605fc3cc4023858a0c6c00c801f063a032c18c8011004605d440788270f3a06dc63782eb0176065c6248107049a30fa212cc5118c60a1c621439986361eea162c17902f60bdc02842a582ee05d460c8b910346303213eccbb034e32ba0a2c0110032020209ec17902f60bcc02841018b2e0bfc29140cd863a0bdc6ad40838c3e09f202bc0570022006404180cd0a1a11dc6bd84790a0a14f4011810702ee05d427887bf0f96040407e87af067a196c32b82888203040409e8c970712324a09ec37706fa3252080cba517460dc45d340cd80ae11e43ec405780ae140c6ab8301095a0044011810702be051406687b301320c0c3c887e910161f52066c011003e1e0c39080ac80af1efc00880230202015c09e87af0fb2121407e81470032007c3c88a690d76353406687d5054a02f417f84f717e90a960bc817b017a125c5908692827b12b4308843b027a1ad202bc0570f5d0a3e3f8809f0ff1015e02b8790827b146c14740578046004408087bf0a0a121409e80570af60a7c3d982a5013a1f3a152c1750f7e008c00881010a320ab402b8129095a145c0bd84d702c2142c3ec87c301fa129453482dd054a2c446028c010d761fb414e87dd084612642648398827b12141768505002215ec147829f0f661f643e784a301fa0274602813d1802058435884250f8e1c1430c82c5065d0a3e28280110c220a3c21e457b890a12b45bb87b309ae13cc28d84f702ea1edc3ec854f81fa14ae0bf8bfa8a37075c30883bb08791216008801f01522ddc2424519961e093c58a4515867a14a40b24057895a075c3088479087a10ec02b86b48a230e7c348450b8f7e0abc3e34503825a0c046ad44fb89aa33a227bc7af01361eda263c6310c56) (ReplayFast.packedGroup 6 0xbf43188c5b010a0cdc045843f18ca314c0d48c7084d70074076873681c30574009401f89ea0fb45734013802603841c7801f0026038420284ad09ae13cc3c1858b0cde211430386570bda179c152822c81c3007c00980e112aa21bc3c1896f1216236438a86c10a8e02b44b14227816601d603a871f0e92049c32685890d71038600f801302be227c2c085890f0621bc161898d12de242c4bc88f3013e146a009c98b12aa089c135801301c22ddc29c886f0a860b8c04d868b15ba202c4f840e1802609ac4aa886f044e038400f42e98136202a070cb7709aa03fc42282dd05d214dc282839d07ae0cbc070805f03ae0b342c2842887af14141eb809b085a202c4eb82af13b910b653382af14fd0f5e4fe82af1401038638187050e123534358854707ae026c13f80e10af62b5a1ebc57313850e7628289990a7a26844d18d4d16dd004e4aa80130be90b8e3458a268027007c113826b0e9202cc2aa84ad0152135c09788450026182c31581331c760e7421684a5053a375c6b3426b92aa17d41358227003e2ddc44f85910b0a0b0e18083c30266006c4bc88f3121624842cd8880844f262c11385f512de007c437822705860b8c25685fd05ba03fc17483d711b224d44a2801912150f5e16383051346280438a866b0bb90b8e17185ef0d1626f45238add017e0e62171c96f05c613941cc899f136e131c4ca42e3895a02a446c89210292242a161c227003e0c0416183c30be90b0e4b7801f02be24844bc84c711e5089e00f886f154e2a5c11382c313c22a7405e80b9155213541e18ce505c60c042cd8533135102e605e84cf0ca2167c05c42c390de2a9c54b801f02be26a454e84a7013a12b407f8a5500ba1b042b784590afa15fc33a82ff1415089e5168227154e2a5c28c89e0844f28b44378a97154e007c1138aa90b422a7426680bf16160b0c1eb815f135109ae0af801e844f12b425880a913520524505401f803e26220a6c2ff0b1a089c4cd413b909e06e200fc5bf10de007c5bb8721134a0b8c17d813b029a09ac346849115ba26f4513853913e2026c276426b9352282c4f08a9d09420fac3b2414d8a06139429a8309098a053434686c91a9a149435887031aee0cbc4de89a1055e090c4d1413b8a1a09ac09d868d131904ee286826b0e420b8c4d28b771352282c6c38a9d0942026c09d83eb0d621d4c37884e7154211bc547450d934a2ddc29a868d108a049c28645359352282c3118a2c892316c42488ce9090e05c4318862b0c4e0a042ce401f8b7e007c0b7452386da04ca25ec6f70e29007e43784bb113e1dbc2be85890b022554346863d003e148c25e8ad10a7227c456e809f09d9148e51384bd826605c200fc513113e15f425d876f09ca14d441585250a46007c262853f013e2b4200fc82b050e0cf42ff889f0b02162409982430b5a19fc25e814d0a7e1b2404c809f0dda032c52f8a7b01ee007a291c9e7138e027c29186b30905149629a8a2713e628744e189fd04860d54172852514010eb624f846f0692139c0a783ac8c7b21bc2588ad1144e027c4158a7515ba18a61e8872b0dbe00ca313c1330df10ba617482e51341188e0bb8a9c8c1b02fc17683d68c1702cc3a488450bc917e61b680b30bca1d221bac5fd06520c04096882b0bf20cf444f86070c1e150410283751c1a01e412286098b86032a2fcc301067a211416086070bf117f61b682fd06b617e610286310df10fb61f68ad88beb1a2c4c645ef8d162b422f2c62b0409177e180882b1049177604f857f03a1176e2d18e048b27164c2c381c88b7f16e42df8aa515ce1a2c57445bf8b7216fc347868d15d516fe5538689155116e60b684b102dd087e26080bf0b46087a2aec55d0c9116a66af82448b4f0bb409d4015802a37d22cac52506a9163e26284c113d1146e1f080bd0a35160e04482888af702f44f74573892e28722a1c68b137914f64ca8497136d14e6185830913e1141618485048a6f0ffc1f68ab2894b129429e453586120c1c4e34533899e0f5a242c2f30909148e4e3885313d1146e36986a08a33131c54e44818176038435586ad1a9a148424083c083fb0c1c0db81fd0555080611c82008a2f13044bc448f844a123a289c3eb07ee2b12288c6ef01d62e5c122450d948e26f4513817715b9142e115820a8a0b0c144ee4503932a271c4e1817713d113de25d887a899715f40ac44c98c62006a263c4cf098d0f9e2ff857d04b60f9c24144c78b4603041aa8d91043d12d609381668957130c1ee84a987360d5406085a50ed91296007829c824703c40378122891f0af459d448d8aaa38ec13444858456328a148c2ff16ee085c14885370ce110ee2c48710848718d429c848f0486384470685ad0b520a042ce81c88487090c1d44437936a09a417d86130912121c2c48581080e04cc16a85fd0cfe16b4140442982661a0a0f7c1d708ea07bc2c48581083318dc31681c8881f150471d44038b5212421fdc5930ced0f9e04c80f70195046626d811902b50376180818505820a1c2b880dc84bb227c19e858104ba01ee2d681848097137403d4047860212ec02380cb009601c414f8533035d0f3e30382a4878f12a4279848f0c22075c21b86a708750f16257812d09a60cf444f85310b020c6400d85ad050209cc2fa8091069e189c06543c386520b621dcc4ad09e5)) (q (ReplayFast.packedGroup 6 0x16bc1a9402f8cfa09c2001c2f303760894651848f063604bc27c84db005e136c18d83850006056a017c67d005e117a02dc2f30376123c18d812f09f2136c1128837011e19f4138845f0c6e16ac6ae805b051a07a40078186806f003424682f309c20db4034849b045602941ac84e1091a003401b80a500e62ddc1798069093608ac14d8411011211d4148836d04b2045c0448105067e326464781b3174d029601b8b77091a1384179800d00d2126c115829b0822022405286570ce2077c08340a580d20db4052811784d2184c2c384190cc1029601b848d09c20bcc0068069093602240148289037a077c0ea86b70666003c3388bc500df30742fb4069806e1234006847516ee0bcc15d82bd0b7a196c1a180a30912121c4cd8671066e01a4039806f1b4101a614d84e10822022410a81e5179a01f44ae833f164e234201bc00d091a0bcc270803709360db401b848d05e60af4051806910f616344cd8489090e171c303865908ba06fc0e485570bd101a624682f3014601a432c86730912121c05282e280d3123417980a3057a0db401b8ca30cbe181c08b80d1172e044c097831d0bee01a43778bc508c607241b282d2822f123417980a30cbe2ddc270840d01ae00dc65181eb057a00340b3848d025e0c7408b85f7178a02244e481db0429028e31680a282830bcc09784db063a13d40528460814718dc32780a2820f03c40004037806e003436140f181e22f540d18cfa81e306b43ae40ed81da03c4282810703422e7c2138bbe820f2ecc2138b9c81e306b40d38cb70d8a32ca076c0ed01e20d040d18bd3084e2e82078ccfd01e2320a076c0ed18f903c62138cf881db334c2138ccc8187099417040a38b2619c201bc48d0a06136c115883706da034c06180370ad6198c2a8861308c6117408d80a281870db433285f30c6e10642c982fd037e122a052c72708b9028e18e812f05e6122427c81d919a1023e1128323069501b611281bb05e61de43c4402f80da00ba006c48d001a12ec19e889f16ee1dc417984e108220a6c047865b0cae0ce416b814103ca05ea047c48d05e60034651833d0c0e0f5c44f836d16ee20ac3b8815d025a023c0dd831b01562f1427c82451b8e03c4230408f81120a6c270841103d602943bb8214801b12344158c6f113e078c065800b06662ddc2c3833d025a1dc434c80ed0146003401e815d044a041c25d8047026a20dc19684e108220a6c0618657069e023c226825881872d64047850d09c601f4061819e8a2302ec05f88ee84cf131413384648a1b247c23789188a0b0d045e1434b86360bcc1d983850696357c6ae8de705950d2e18d81bb166a0ecc00b85a8833f35ac34488f6820f067c1a581068a070cdc24644f997120b8227ac41b17121bbc0e444e5924a249c471891d0172246a146c419051a1bba052c0a50696272225ac68914e1123625a848c89bf169430644b58ee21c6a0a1c39b017a050a060c39b0182050a246c4b5091a1dd2267c68912b512d6346868f13261236270808702d912060058d8280df01bc233447d916e0f7445e43e390f20f8c43e443f91360f8c44e442d8b1a075a214c9751276017446f441d915e1a24456413182622c5a1fdc2ff0c1e0fea01ac03510d90fa620e83e907ba22d220ec8bb07ea22c21f6c89306aa22921ebc4bb0c6e0bf21cec8b307ba22e21c7c6ff10d10b8e244870c81af10043a0408f81a6023c6398bf101ae30ea12ccd3102ea096469442a987d60fdc564428b87fa0fac1fb8aac84e3119c711806d1ac1028e08380270146032a00ec01d083a1d8a137c00d020e032a135c40114c5049624e812484370fac1fb8a9282e3127424f89e4824b127c567402b8b6200aa070c0e10026138400f886f06da12d40b3899b090a20b40a6822b0b1a2ddc17b831d0672171c32c81b50742166c46c898d0cd204a40b88a7b146e049452f4171924219a40948b0b14ce29fc092c2ed0435038616184e1003e059c4c08013063e0bdc09785f909ba1d2405986170a4612342bc8510812714fc23e848080e30cf414386590b5e17aa00fc071003e004c37d816310de144c4c440718026007c25d887b0df601c407081250125024604884de81270cf425d8cd105ee1d14049822918de338432c828b04d50386070801300e202640b1886f131223cc162892080f30aa40b840718026007c19e80cb05ee01e43a2826f045212ec43d82710df601c46378ce10cb200f4135c77b0d2e14bc4b14079819601e4009801f067a12ec43d827118de20ac1438ce1007a159c0058da10ef5002e00b800b020d047e09985ad010901e600982f7025a007c25d8cd10b0221ec199826b0df61d7c19b833d0b12058c637882b020e00340e282e100f20a3c23d8664803f004c0b1886f003e004c4378163000a0b8c08f80cb0586004c25d8cd101c221bc1ba84f909ca15b2171c86f0026058c00282c3023e032c00984bb19a2078c1ba822e823f047c009816305c621ba08fc11f06eb12ec1ba411f8026058c437811f063e0b8e00282c393161a244c6411f823e12ec096801305ee31bc4158cd116ee0cf42c2826b020e00340e282e10bee06a61178ce0823f0384068886f09ca004c0b1801f081a06a408f80d318e506a60b1801f067a183c25d8cd1105604b417b81a90a82166471d8575010a38342e641a999a2) (q (ReplayFast.packedGroup 6 0x31bc09f418b921e0d8c46e418988360ea20c3c17f126105a622c897e827f29a4484411b91121a34442409785ee059c3a2840900e1023e346887680d336cc6514039807220dc03440618e5e066201cc039123600e4030806f924e1a2449240618072249c034809718de00e4261800300c2217c47d891f013e01bc44f857d075a2462037cc6f123e244c47d82f7015e041446480b70a9d01861ee83f7112900e601c849d093e01a4637896c807301a441b803912ea00e4034806100de02046b4806102ee25fa037c03910e90186001891080af0d8c0508a38809b131409f40398d1201344b9804d00d2025c02b803900c20574476406180d2013404b805700de06dc18a866910d224fc49788d304720bac0304073813614aa01cc00300722412032c1470d8500e60958869127e24bc01c81b880af01a404b8c6f009a0c54261863b0576338403288ed09b6057408d8323054e015c05a818b040e01cc234866108ce17fc209806f036e07e437385f109ce0a2c1ce843f050a0f8a037c003120901960348ce1057618ec02684e1028e059c44f85e10cca11a40328169046e22c2032c28b04cd018609480651ae900e601c86c8809b01a402680030d1208bc037831d02ba02bc670806112921ccc138406f809a000c344887311ee0204487404d8112023c14386370ace227c2c4800300d220ac017833d05ea12ec637852d02ba130c27084090312000410981b7009a01bc332846909ce1d446a6817f042901be19b85bd03d601ba026c6370ace0aec67086650bae11a4132818703160c5426184e704b21d4437081fb03f2169402642659c4611542204213898609941f783f71115023e034809700061b0c26d808f10b2231c1b088d4811f000c2618129042606dc050836305de1aec36086b10c0a1e2c6b986db0ea6023c10d89308427241c47e84df10b9025e309860304d20af404b821284e3063460c40978502178404b4265920e12a447040978c6e198201cc3150cd200e204ac2f709b60c7409784170c3612cc33a8673093216041a78095012e0c8c39f408f898619a41cd83dd08ae139c2098469011d086e0bf81ca843331bc1d340578c760aec02b8624842b24c41aa88e484270bdc3098269105a082c15e82d5147d07a630982bd0cc507964b4846f130d076e270871c83b325a41a4898683ab086444180a1112106f618a88e2836725fc493835511f1069e1fa83f710e5069646b8985029224220cfc4bf033d028e05181ea834312441ba411f8a0e047a0a6c82d0299038600180e0807f0abc01f410985ce04220cfc49d086906761778438833312842734069833204d4034419980d206261f783dd12bd05a6001888c82831a34154847c826b25ac1f5886882270c1c1858a3a808b086c02240e385f609cc339407b87ba0fd454f406982261a3403d892702261a3c03d806909c2038c4924113922e01ee03481350d1e1a3403d88f90d1a1a3c4c9897512fe0d5436486cd0d62151c0a0877102250506346848d11be0d8c488407b82820884166805f0c66131426c816900f610dc14383a70312139c0cc896d018225da0ccc46f12be0d5406086c911a62de449741898ea21d4c6a686b106aa25dc4988a6911a905a631984d912e603044be414189c2038c47b413580d223a44a7813512b612ac4a8413591d236dc19e889f0a6204d44ac84c712a104d626c8403063203044a841158ee205a2071c07b050e05a2053c49f093a25b2034c069014e1a3449380690d1a029c4ba80690d1a029c38d848d113e15f44bf88751222044c04f80e30d59044e43a80a51221030e47d83631191029e258871a814b027c429408f862a169431083d50c3a1e1a046c1d100d735b4273406980d204d44a88917129e051c2588d6b000621941b0890080d3233c4a88917000621940bb8900809325041578930808b228c1ee88a4805f062402480450195000e001802f091a016e56f814c805f1234001822505e6328c246800309c2152c11282f306360ce40dd8837057a13e41a5802f1b5e0324036808d1abe09145e2402f8636089426d805b0caa00ba001c069105a000a034c4e100d2059c00184f7091901a6246800304560bcc18e8339194601a42b486530cba159c0a04069891a000c11584e116ee163420485ec80c332d4034402d814e2262007c061011d000e0018c6f0919000e0018b7707d21384206800f00e6123441b836d03320c74034802d022601ac14f82590839028e03982950526118a037c1150001003e001848d05e6138441b800f01a631bc5bb80a5081a0fa418e815d0672082c1a180350146327464d867b10e9003e246800305e61384199833716ee003c20683e90112041a007c54b03be07540618671113e09a45e2800f00de059a053c8bd06aa2222034c323155e01a2052c4e102ce066410980a7014906660cf819d03321a2445d84ab1169067e44386891111067644b86891131066646188bd1112131c45b41878c6e15820bdc85b098e21aa08cc1990f02154c2f440c383be07540de80c30ce1045e6248c5f034a314208accf3034a347a01bc193006d02962cb819d089e0452047c299079a09e2034c3231156046201bc647054d00360ae84810195000e24682f309c220dc00680370376123c112831b02e6328c0b3812f09b613e40018655005e0ecc1c2834b02b6) (ReplayFast.packedGroup 6 0x253c180815f078623a44ad80b912a1012607f8049120a24bc03488690152234c04d868b12ea0b7419480e7127e381c30e8305055e04040b2832f021a1c246aa811081530684054404981fe09b40fd868b0092231c42e88fd1222031c1cc82dd0652039c35d80b511fe085430e851d03220442024c1fb01fe15fc173816905ba339c10b859b04e60a04253836300ae1b04163856f065e0ebc1cd80488503232c5b688cc84e7085c2bf81fb0e0a1c2435886d70a8e1dac1b181cf0ba221640d880e482d315fc34581fb11be21d425383630d8215bc0b4426d8602057c1e1868b0466244443a8309013e202c4bf40c7894e149a060c6c1094e02841cd83df0ec100fe063803f12b2249418380ff0f0a184449c8985056a0b9419787030e0a35343588a6911ba057c060887311ee06e44c940c182be23dc43982ff095a19d42c383fb12e61354099897d1c0e030201fc0c701fe1e14308803f0bfe25b44a7891b125e09cc46980a902be23b407f892f05ca0c1c136893f0b2a25aa139c3d9127e0b74054426f82be238a063c2ff0786031c4b98959132621cc18580ff12720ad4172832f0e061c146a686b10e2a23740af88f70e2625f20d1c6c10ade054622c897c818f0bfc1e1803f129e02a63458974807f00fc06382ff00be011c25682fd0cea085c1378151069202a40ef826f0112158c20581a2846723a434588f8834700045ef827303461e9c68040a985fe017c02384ad05fa102c054421787be0fe443540c7895a0bf401f80c705fe19cc33a805f046614c410b828104de02a41a48150850303fc08284f101a6063c0a181511a42345c2138c8c82a3254c3458986818f059409784ad06b60bf417f805f01fe19d42c386730a6206ec1938bc5018e077c10b84ad0ce6102c0f385bd0cae022413783f104b2157c14440c7864e06ec26b812f0156031c0a8834f093203d4122829d051e064c23b84630aae3582139c25917da157c317426f929a1a2c4b4418f922e1a2c49341438b4616844bf40a99a1e172c2e78d170a9a344a01fc2ff078608cc01f407f895a02a40b2403f85fe12b433a85870ce614c405482d9078609b426a826f01fe017c17e8133008e01fc33f85590aae050c138818f098e00fc4a8418f90b623c44738e030a22315462b8c6318a231642de8349031e11cc62e403f898e21ac4a08511084a2c94086803e8287217c471891d07f2050a137c2ff095a19cc2ff80a9078609b407f805f04de09c413984c711d2231447883d911cd09ce4a888d512820f644bb427191ca131c498426f922e232448a891307b2247a132c45912f5095e0028870842b217448388e1166e23fa0fdc1fb0427027c04e88c6840f063447f41fb90b2028442e41f982c223b20f7c16111ed038e360856f08b22542049c0bb012501e60af88ec80c7227c2c487710976100c180812d064a038c03c806281c7100c07184fd0b5a0cd20e0c82d0269009e0e08026823f100c3b7899b06da148c243811e83b3353c0e2c2e7060e0cba0dfc0b30e92155426e82f7063a04bc4c080950a4617e471d81bf0dde1c445d680ea828b13842dc41418c1e10ea031c3350b5a051403182811b561ba413781c4826b0bec3098269057208ec51f4079880601e42c48674823f181c33f85ad0391025e44f84bb16ca14c408f8286812b0be4309826906da161c203407b85ca05fc11f82c904ad00e66378a6e805712fc2608adc803b00e400e802b129e1a34676897480d30b9c17289f8805700ac00e8973106e1a244ba402b803a04d401c802b045200744ba814d05ee31bc56f89050e8a24bc05b817f000201a419e889f0c9e1754665867b198d01a6497896d11a60414022c0fd18f5007600e8069008a00e467683f507ba01ec3468ae0808b01a400e8039005605040224069803a0a6c01c8069000600741fb815d015e0bdc3a28c6f01290076034801d012e021c0eac1d50d1e133a0eac9930d1a256204bc01d00d2000c0ae883702da31bc0a380970d1215fc6b483d312fd025e270840d015e127c4be89930e6623740c5898509820e6c3348b1b0d761b04358809682db243c3448910803b000c01c802b09c200740b6887512fe244404f816f1056227c49d857d0c5105b600e868d03de254c43280031202027c26184e102de227c2be83ad129900760018039005601a4193822902ba02bc00e82f7067202540b6897f1222237c0ea83630d8215bc0ec83aa82db08a417b8339055a127c33484c319c22b7c1a180b702da027c0d3812905de0d8c35d86c10d7e1ac42b785450ea607ac0cc839b07a60eac210857d08461c4449989430bfe23020d3c5b7119505b646388fd1212027407e8bfc812f10842b787530756108c0cc40958452217442c80a115be0d0c01a8bfc803b136c09784b3012a33442c0801c80d300e4034809711d21a3434788f9005623da04bc0690072138441b88f905ee1a2400188f711c207bc577822911e2239405b816702fe011c65e834911d501a601c8ced09c2000c04b887512220fdc03489930d1e256c17b8aef016e07e449d406989c205b404b88750006244404f803909c208a4034894b061e13b44bf4097800613843468689012e069c487895905ee2bbc49c80b703f305fc571409789c205b401c84e10452025a0f5c2ef128224c44bb823901fa330209fc8c711fa)))) (q (q (ReplayFast.packedGroup 6 0x8f2023c09f01fe13ec49d815f113e23e42be8309008b00cc15a86d7115100fe11c80828047006400a803f120a21a44a7891b004625d4089804511a6026c094866905ce06dc4b580bf0b4a2ca40fe874b0dc61b5c07f80cd125d0116434889f0afa01e4334890505ce06dc09580bb0372065c3648d4d0d9e1b5c3818109047e071449f8249026a24ba01fc023007e245c47d892710be19a4185809f008a030c46486c10c0a04a425382df0ade03fc48982af122a24741cd84cd07c2146c22c8457068a238c2be80b50646075c0098415123d011642f809f124e247428d826e807f008c01f895b10ca24041b08950807f00fc023803f03f6008c02481b7060e008c07f80450cd20d8446a8069126101164bf8045085101260db830710b221d425684a702b20b7c334857d02d619d417d8860807f057c011803f1222238442e81b90d9a1a6c1258906807f008c0db803f009223e458588ee8093027c44f857d09061b546a681b9036500fe011887510b608dc4354023807e253c48288690046234c04d8048804712c4031802311da24fc00f805101fe24ba024c22702c900fe01f80b302be07ec03a404783f6217448384bd118d01166a380a4807f059414385ad0991008e12e83c48033005400c802300b6248c00c8015004608ac17984f710fe236c4cd89830bfe00fc18e833910e20ab402a89370c3208e42428946807f23d401f882d126d00fe43f898309ee236c53480490d75008e011803f0032005417b8745048e08a448689710b8231bc65180b7128e05fc02282870976227c19e804710e2159c2de857d0c9e027c6628cc30fa6332c28f8cbc808b31bc4c188db0686011201fc023121a248c0db803f11ea0064175897102fe00840ae88da807f2434491801912e2005401182eb036e00fc4a3823900b226440cb887080b331bc4c18837012e26240fa88da807f0bac0db803f132205fc01088db113e15f4438813b039900860508b0906c5006600a8019029a00844a3895712e2243402c8937105609a430d88db0afa260c05083630d8225ec2b7839b0762259202cc2af060a21c404f8b5f05be1c1446d8521113e355c2be898309460992010c01912ae25c400a814d121a008409a893680430b9c3c7899106160ad416f832f11b61c1436b8871013e008401940198032248a011c93700aa21c200cc95712e2005402c806d128e008c1838019132219a403981b705ce0c1c157823900d2071446d8705113e0cf436b86ed07cd0066258843711b6006449b406d80da1dc40b7406d84862644486887106c225ea034c4a7014205ac16f4059802a255c4b888f500b2251c0348023921a20b43b8842d133624dc46d8023130501a60958069132201b4039c937105609a426588da80db0abc11c837280d310dc4bd893706aa0abc0ec4059802a23d408a82431322243411b897a809335341aa897a807f018c46d897b08620d8a00ac257007e012400a816300b225cc46e892503c2264c25383470afa058447b887303720274364852102a101660b18049002a078407f8c6f00b2246c4ba88d310d224bc4b68a690d76353402fc1b903f10166637816301fe04140248015068e07840b0805901a6034427281430a2209c46208c6103be0cdc627824f18d501660bd885e802b14a41a3853105ee12b418d8225037605cc0148bc5049a05840b1826301560054064806c809301244878973068e15f4439809f02c623740c584a7034501261a385290a6216642ba857103c20bdc07f8c6f0092058c0828059120a246c4ba88d3125e25b40db85a1062a19a409482ef14d203f464686bb16720ccc058405981fe31bc08281e1015e07ec02c88fb1222231c47e89090b4203f46044059818205240db88d50d9635e2024cc6f01fe14a41a385310306058c08280af00922414469892f12da21a407e807280930d1c2a085290a6216642b8857500b2058c05780ff030631bc0f0805f0092237c3b4893a80bf07ec08288c710ba04fc47e890907f21b0407e854717f6039419b81ad17fd016618d8ce10b5501260b181fb01fe0d1c2be804900b235e2024c57d00920166253836303021b042b7878d030d012642c80b911a900fe01f804912e62564487805901fe0b7449c8949060a0abc02f82df11b9017e16e894901fe24e40af889f11ee150406e805113150166024890f12b225cc4c9805903161ac438280ff12720c2c15a82aa80b3243c4b9815f11ee21cc04f851b12f901260248059129e245c48081490afe233c180805f09620b64474830310ca0fe404f809280bf253c48b8149119e06dc4ad815f11d211c4432405980920164482891b01fe24bc345897505ba24fc15781c50e061c146a686b100d2234c534896d00be075c207835680d30b7449f815f113e23b42a080dd088625ba02cc04901fe02a447d88fd060e0b9403488c71b360b7447f82af065e1c14358813914d203dc0d2805f0c22075c23c843d06ae016438f406982be01a2054c0490afe02a4063823103f602bc61581650a8238ec05940c18afe247446480c10185031e0548049031e052434588de81530124256812d02be355c19e889f0c0e150407c80a909aa037424c829d01de1822054c18f028606dc34582330b8a25fa034c8e1098e241a024c049129e24042bf8865013e01a446784a701c60d8a034c04910ca) (q (ReplayFast.packedGroup 6 0x861778020818f1bc406340d785360052053c0a70029034e17b8744819b18b40c44083848e020a055c0f50155032617f8b86818f11e41e340c3836e1d443a984210dae07341d28b2c81830bac0bf82b1170502d615a898e812b300c12a8c3c812702cc24a857103ad01ee287888e80e702844c6406391e211ac4794009801201ca02cc68f129e240446784ff12a1010e25f858e8013091c0418009029a091c0418009091e0c9c04a81d48013186c004400f81260662004c82b09c205bc123808300122024061801d00f60e9c1938147025e13841968adf05e20af419c840d0412080c10780c102ae1594059861304d2003c2a080f10c9207a423484e70ea61ac403186891ad625d40c089108013091c0418809105613840b7801d09c20af400484e1025e0c9c15e82f101822b7c00e86130ce609a402c80b5090e15046c682230246056a004c4dd0086185c05985b302660024063847b0ccd00ae261802a816b180406480b50b91031e30a80cc80b3184c16882db147e06bc5ae80c700b1033610280b2818b0df46a040c1857208ec062816f05e20ce46f3813d018e0302064c3cb0c01031e569817c804f009c59a40c385160e3a060c23b05e2365c15040bd825e03ca05cc9490d12252a05ac50109fa1922011c0230ead02c639281c8815b0ff413340a59226020e023807389c22bba023c047122601cc023806f00e6020a049c72f1aed01ce0398047086e244a039c04700e6244c37d801d1236217c493849f07ee130c0ae861b0126139c05287530d62030a039c04700e6245a055c5fb048901861fb826a808f02ac023807300c224ac08f81be8157011c4308073008e02ac47e88cb02ee24c2055c15d125501860238061015101e62008078815324ec3448938813b06ac37e825e80c301cc023892b00c20bcc11586fb170e24bc0da886112762c2c498406180e6011c4958c6f0df60074497815d074e24d443088fd119624cc1fb84bf1aea11ac0304077894a03a202bc30d00ad018e0c5897280af06dc26080bf07d6381434f86e708fe17c40294047808e10dc0414047808e015c18e82f10c36057446f88590d1223743098269057a082c37d80a500c6178c2f088d3015e233433083f703f6063466d8c1a80af01cc023882b119d011e250812900e6011c2608809003a186c03b886910de21d4436839b0d12169402b88730382218a03bc61b003a1304250812902ee0fac05480770cd220b41348905121624242be809d07361ca203bc177122202944ad4047901201dc43488750d1221cc4168269008e217203bc0a9105a09a42be8077120d02a630d801d0942035c0ea861304d20c7415e857d041601dc05684c30d1225cc4c5890f015202aa056c01d094225d44c68911097e0284055c1df09ce09e43a980f70d6204da054c46b0d122612052c31d0a15028623589868127247c235892081070bec1958613012a19c405981f1081d01ee25f851680f30fac5354077836e067203ac0530e5a0d72039c68f065a01cc49c892505f6184c0ea8269067a0cac0f880950afa23744b98159121d01ce19684e10d1a01cc2dc893a80e710dc415882d101209a4493891111be132c4ba406d84720634221810f168101a65f6833b06fe2f92031c2b7047609dc5698dd502060a8403b80170de5017e194884500be0b041678063040a070c0e440638c0e116a02fc5070b6a189a02cc48702b500be18084bb176a00ba02bc669082a107c0cd405188c60b8c190867480930ca42fe848719ca1a0c2d985228047144448e80bd11c5006618b81bc802b005400c87830046006400a804915be058c057822905ee31bc1a3852919c21d142be85890bfe181c32c80b7055a0a942f583db00ae0144469892f12da322449f405183f6014202bc8c711fa242464488fe80a3069c25383630d821afc2b78545075e0e6c0f5404980b2058c024805702c2238402888e280af07ec07f83470afa015c47d80c3122619ac0194057862e13440fd8057027e2bcc42e4059920a246c0db886902c6234c02c897500c61b2402f406385de026c36b81d10afa0d1a02cc1b71b9a166c4b585c503f101461a3857d065a06dc02885ba80af06dc02b80bb07821b2436686d70a8e1b940e78b2301bd015e0db885900a30bbc02b404983c20d1c488892711be011e2be82ef036e015a022c2b3056a24a2011c019002a1e0c00c8015004613ec023894f120a25d41858049120a21a4469809b015e253c25680ff125e257404482b502fe011403e857d17262e3c1af866e8093253c27d897506160b9c07f889f125e15f415a8045065e026438280cb0dae1bb407b807a808f011c43289010092233c1b186c10a8e02b44a64049808e2404432809f09f6256c0af88e90a362542023c04710ba01240fd88c70e2a240c36083f30a8e074a024c0ff11fa0b9427d8911061621740af88e1056a0cbc3818d4d092e241a023c047009207ec057830b01fe014402c88cb125a0d8c6a380ac80b30c2c07f84ad008a15f4337860f0c0e1d1c152817f056a3054607867b0c9e305a028c0ff10b207fc430404981fe057c44f833d0afa17fc185804900a2027c02288e480a3012404f830b0a360114498404986160b9c4308049056a0cba024c2e70e0a1b5c37682b502fe03ea023c0ff09f621d449d809f008e237c21486c10db6) (ReplayFast.packedGroup 6 0x139c0b987510576353422180b8805b127400c8031003a035c06f802d058500ce01f849d0042227c2be833d0bfe00640188037003a035c161802b08d6067c27380f70ea6032c36b8099006500de0bf8023048e00840e3802f113e31bc01b840100020ef4065803d02fe091c01081c7005e008c344833d18de006401880cd12d201f42b18bb70cae2ee201bc02102ba006447b80310032264c0118021067a17fc18b8037057602e406086eb1a9a1d3a01bc0310032264c18b801102fe00fc24e8023048e00840e3802f113e15f419e85ff18de014c06580f7007a016c00f80cd12ce0ff4056807d029624945d8810d006e0ac405c405b893a11ac20a819f085e1cd439d8d4d0db61a8406c803280a70c5c04c84ed12f900d600c803100dd00860108019006200d4250803f14d21ac43a9804b000603845bb802b08d6035c273404b803200c40b6403f98de006401880f080430bac0118c6f003200c401a809b1aee1b0435f86db0a8a008407e80f0806b006401888dd0d12237a011c019006221cc3448874804305fc01981cb0afa0b245bd8710803300c400c8021006a05340114035804200c401f89a5113e15f46ab804b003a014c346897f12ea01cc01a4053803a25444a783c9006b027c01a403f80421c6a01ac49f07a2053c0294021803200c406986fb00b60ab400e802b18de0aec05380350042244447f89051216242401f83f708d62384273815d0ea6231c358805c804300d417b82470032016c06980b70df631bc05382bb0062007401584e10a960ab41148021067a227c0ae801f00e2181c1ed806d0ea6139c031846b014200fc4a1406d87b617fc00e801f09760bac27086ed00da03dc06585c3053a0242036c19f04b608e44a14021845202bc01088d3013e16da01ac01901a60aec37d801d055a00c443a8863006a21bc01f885a8043026c2db40198042038401880190d1a266c2c6876f0bfe227c25988df01ca261a00cc02101c200644cd858d0ede17fc44f84b3119e03944a9402d88d6099a010c031005a1a34010892680d70abc079404d897e0132016c0210032245a010c01900620084011c9010d1a2442010c021003200b401881b700461a346ab89a5113e049400e89750afa004c03983f7013e12fc0358152804706dc01682eb004200640188d57134a227c25c801d129e15f46c383c907ee027c04640218e360066010801910fe13dc4cd80e10bfe2324072891e8033008401886fb005a01b46378493003a249c48d891f003e130c1fb846b09ce1d440ae8d4d11c60064011845280db008401886fb005a31bc00e88c911f6249c48d891f1242130c07c402185ee00c437d802d048e0084115887f09ee266c2c680e1019217fc0da82d70672121432c81190742166c036807511be2c2c46a4075890a039407a80750c3e261a036c8d301ca25b2010c6fb005a31bc010889f0afa0074053801f00da0fdc03d890908d6099c0ae88e080f70fdc25f82eb036e020404f81d10dba17c4273815d00c501b648282eb036e05fc0e686d51a9a057423288ec804331bc17b8247016e00c437d802d043202bc00e8021118e237c46988d711b20bac04f817f0cd2130c1fb846b011d008600e805d0d761b0435f86b10db61ce43a9806d004204a44888909121619a426180fd00f500860db817f004101b6176806d1209017602e8d7701f5023e58984150186139a036c1b70136086a016c031005a01b401a804a80f711ac20a853b09cd00d60188c6f003a21a443a886d10de19a4261846b082a057443682470a92216401a812901c61a72036c4e100b3269437d816e809721943468874805b00c4016885f10b621a443a84ab10d500b601889a50df6162c08d81d70096016453486bb1a9a00b434683ec80b3023c441404b914e1a3445f403b8092068402f8058806305140188101037e00c426e861701660574080824709c200ec10282f718de012c3078105015e035c20680b7000202540fd817f120900ee0188981063e040412382f700750136235800e807702cc3a484dd025e12542bc80eb172e01ea018c8370d86007c026810109c200ec018840100da04840d084bb113e2ddc1b6835b01a2161c2068133010a0c8401180d598ea311c2258c6c806300ec41b86c3003e013408084e100da04844a481a116ee0e1c068829b081a00c447b406d80761b0c08082bb1c1a18d40b9850f067a227c06a802480771b0c080824700da068419e802f01a20c7c11789b100761964011811680db1b0c08081a1035101363618103106e21bc0d084bb067a227c5bb82fd06b618c4042859b01aa009442d806d10d2013442f4025906e0c7c67082bb0546078c1538241019600942ef41038d860684081885b10ba21ac128885e8207040443940578b46015a080c145012f025c0a0812681eb128411582f300ea0c3411c82ed025203d40c686f5169e040203ac4a1128202fc03a893c82031ac41cf81ed0b4d025e0a284e1012e059a07dca69142d01b644a806d114103e623583f7001d01d6236807481eb0ac410040f385ca2d12078c9850d12261a066c1db0d120792028c22105aa03341668633030a0144171860f0ce503a6004893881cb11ac141406d85620c4c03640e38d761afc35884210e721d4c1d184e681bf37fc47b40dd888624a2041c083008e2392049c1790125))) (q (ReplayFast.packedGroup 6 0xb40028b77108a060c0008009000e0afc16e8035001e2ddc002800d0006243a006c0031b3500260078845005a2ddc0c1800518de33840b08163001a00dc00a80090006231c48488ff03ea238200ac93911fa24a443088e511962d54498400d82c233840168005001a24e4494886111ca24c40208aec801b00a4000800f108a00b45bb81830a52196c3278659068e0eec044833105ee33841da84b709d6126405582e1077a058c1a1804f002214240b08c6f001a04c400d877a8017058c0058948801b048414e801706d20094004c003121500060078845005a2ddc0c18005000231bc29482f719c205840f08163067217fc18d8009129224e4005c98510e6008c46e4009820a002449d88fd10c223945fb89128013000c463890911fe03f41588c848003003c422802d16ee060c00280070016002400082dd001a0114021802b0e620634103817f1251002e49c80b5121d00260078845005a2ddc0c180010d1624440bf893a800f2404495800382fe00060008089175e330c0178cc5001632f40018cbf000a0d42001c089175e000401c8cc280030224000877b000233140448baf0076388c65f4001800202245d740018cae00040018cc9000e32fc0188cbd041a31ec129865d197500060008007006632fa003c067175e002423b865d000e09f2000c4f100010026033827b189200240008baf01b60062004c0210aa209ec2ec8cc718920d347118ccb003e32bc10e867b03ee0052001c0090005002e1c6800a8087158c005404180fa002a01fc3e5001500f61ff800a80770e0c00540398702002a019c37d001500c61bb800a805f0e5c005402d81fe0022015c8fb122602d448b4025804a0e2c223844519590096654838b0892347200ec55f0aa600940054013805a0082005c00b005624b400988d1003a29a463789608057186c00e801311a2003c4b0886716ee09fc481401d803a078400e86bb1a9a0584475896910ce19444af4027862e0ba2009c00b02c60072005c94d004e25a401785c1003a00ac00580128057007407f82dd127a00c41b78307005e00ac2e0832d001e24b45bb806b055e08e411889030e0a2d5c5ad8c0a806300ac48c402f800a259a015c02712d2017c0074027800a1a2c4b3401b814608440ca8026800b00142c5800e800b227c002800f0df6006c2f3840502dd006e2b38569000a09d4390860705a202c2002c5c1000a00ec2eb858b0b1200e4019801b095a00dc3c180ff018e0dac044802b007a181c336804102161994017816306860cfc63c8030805f12b427984d701fe0594017877a807b12b427984d70a2900ee2568347113e00cc00d81e6807300cc256801b09e6135c2b385d3050e1f8200dc01b0ba6195c35c4031806202bc0448b8d180e06c45fd401b803609d4007401b803600e42eb83470f0608b201cc0330c0e183c32d878301fe033c165809c806717040028405001d00c601c89968037183c1e7400b895e1abc0af812d05ba135407f833d1aae227c303840b076a0ef424c80cb01de002c14e811d00a1004e25681e10e3e03fc01881f30066003c20281650462021c0598093092a006c009833f020a15c42bb84ef017a1ae2019c1e100fd00c638f891909f6017c2054005800a00b602c800e800b0014439402b805600c4016803317cd00e60e380390856026c4d64039842610aa01bc4d308ee0ee201ac9390d1624ea019c03106f62fca018c02b005a0e441bc8be8805b0e541c980c4805701a419d8397070234f2012c02504b205d41df402584b200941c4837117d100965f1837d1a59006e1b3855b0aae006a011ca6907b21aec6a68023131607d40f74023800a256441b8993062225f40b0849711ed008600280188013002400c401f88660d9a001c003126d007600189648033000c438401580062922007c00300290036006832901cd00362f28ce68013000c02a4005800a000e007800303aa0024347800f003203a2004c009001e0034001801914b2273c01d8046801f00240808019001e1a3449d400f8032000c495400d828e0774001c009001e00640548019001e008400e8b7700c2000c00684e118de01240df8171014a03444e98043081a276c4ea89d713a202fc1cd821f082a2cac5978450803b003c00e8019015100766378021001e006441b801d034201e447e8933126a0134465401d906e31bc010800d001e006402380a513b627544e089d708d606a44e98057139900360078019098a008400e8b7701c200342358061093a099c27380a50ea208946a68ce101b900360068c6f001e006425a8038801b008400e80e106da2ddc6378147001e00642708049014a034403c840d0176019425d889f05fa0d6c318808518b60c8404586bd01aa0094006401d8032007c00e814709c206840b3401d8032007400fc01f001e006449c401f8d1224ea00ec065067a17fc0108019014a119436686e5001e02ec1898c6f106e007c03c82c50132032c07b819f007227ec2ed8a64801f002401180970df60064637802111ca00744978083126600ac49a83f7029a057423588fd001e232a011c009012e1bec00c8021003a24ec4978935062e0fdc24f8c6f126611ac133814b014a043c1148ce1125100864308019806200640ea8033004200640188023007e012c24e800316ee0574161802b01ae037c016846b006a) (q (ReplayFast.packedGroup 3 0x26c40589308003004c016800f096e2ddc14b8845000200140018347002231bc0b081e102c616140828007077613c413080890012154c076886d130e23c446b89851212009c4bb40098a1219942c1828f0c6e1572003c00f00060044284801300520bdc2948c6f068e00b425b8b77052e211401b80070b7a195c2c18089003a13a403b4007802600dc00180050002003c5bb822f063614a42ff80110a120d1c2c281e118de00b425b8297108a0cdc003800b001219942ae85828013154c0448107007a00fc43540078a12055431c819305b6090433282a70a9a0edc1114003801e2ddc0008005046900060028021001e) (ReplayFast.packedGroup 1 0x1e00b4002801316ee000449c88fd000605840f0816311ca24ec43088cb062e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21642 : (runProg 6 (evenMask 217) (s21642,get4 s21642 0) p21642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h12 h20 h24 h64 h72 h76 h80 h84 h100 h103 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21642 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4216 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1175,Z5448,Z1175,Z1175⟩,⟨Z2050,Z6907,Z2050,Z2050⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4764 u72 72),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1368,Z5689,Z1368,Z1368⟩,⟨(R u45 Z2303 45),Z7210,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z506 u76 76),(R (R Z4955 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5998,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2508 113),Z7589,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3613⟩,⟨⟨(R Z930 u84 84),(R (R Z5036 u12 12) u76 76),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1827,Z6574,Z1827,Z1827⟩,(R u126 Z2762 126),Z3857⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4408,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1199,Z5489,Z1199,Z1199⟩,⟨Z2136,(R Z6972 u24 24),Z2136,Z2136⟩,(R Z3020 u60 60)⟩,⟨⟨Z267,(R (R Z4841 u72 72) u103 103),Z267,Z267⟩,⟨Z1407,Z5732,Z1407,Z1407⟩,⟨(R u45 Z2333 45),Z7309,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3351⟩,⟨⟨(R Z561 u76 76),(R (R Z4973 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1590 93),Z6102,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),(R Z7669 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3647⟩,⟨⟨(R u20 Z991 20),Z5121,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1924,Z6753,Z1924,Z1924⟩,Z2796,(R (R Z4012 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4576 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1292 93),(R Z5562 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2188,Z7049,Z2188,Z2188⟩,Z3042⟩,⟨⟨Z320,(R Z4890 u72 72),Z320,Z320⟩,⟨(R u29 Z1469 29),(R Z5779 u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2384 45),(R Z7504 u24 24),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3455⟩,⟨⟨(R u80 Z711 80),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6354 u24 24),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),Z7776,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3726⟩,⟨⟨(R u93 Z1082 93),Z5209,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1969,Z6810,Z1969,Z1969⟩,Z2840,(R (R Z4072 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4738 u12 12) u72 72) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1336,Z5620,Z1336,Z1336⟩,⟨Z2238,(R Z7114 u24 24),Z2238,Z2238⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4922 u12 12) u76 76),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5834 u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2435,Z7531,Z2435,Z2435⟩,Z3536⟩,⟨⟨(R u80 Z813 80),(R (R (R Z5014 u12 12) u76 76) u100 100),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1789,(R Z6462 u24 24),Z1789,Z1789⟩,Z2626,Z3794⟩,⟨⟨Z1135,Z5262,Z1135,Z1135⟩,⟨Z2034,Z6841,Z2034,Z2034⟩,Z2879,(R (R Z4101 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4252,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1180,Z5457,Z1180,Z1180⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6913,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,(R u124 Z2976 124)⟩,⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R Z4783 u72 72),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1381,Z5701,Z1381,Z1381⟩,⟨(R u109 Z2314 109),(R Z7230 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 Z3272 64)⟩,⟨⟨Z510,(R (R Z4959 u12 12) u76 76),Z510,Z510⟩,⟨(R u29 Z1556 29),Z6018,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),(R Z7637 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3617⟩,⟨⟨Z934,(R (R Z5042 u12 12) u76 76),Z934,Z934⟩,⟨Z1831,Z6690,Z1831,Z1831⟩,(R u126 Z2771 126),Z3875⟩⟩,⟨⟨⟨Z35,Z4456,Z35,Z35⟩,⟨Z1236,Z5499,Z1236,Z1236⟩,⟨Z2152,(R Z6976 u24 24),Z2152,Z2152⟩,(R Z3024 u60 60)⟩,⟨⟨(R Z294 u72 72),(R (R Z4859 u72 72) u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1411,Z5742,Z1411,Z1411⟩,⟨(R u109 Z2356 109),(R Z7334 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3385⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4979 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1594 93),Z6134,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),Z7733,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3677⟩,⟨⟨(R u20 Z998 20),Z5142,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1943,(R Z6767 u24 24),Z1943,Z1943⟩,Z2815,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4618,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1309,Z5580,Z1309,Z1309⟩,⟨Z2199,(R Z7083 u24 24),Z2199,Z2199⟩,Z3051⟩,⟨⟨Z343,(R (R Z4907 u12 12) u76 76),Z343,Z343⟩,⟨(R u29 Z1477 29),(R Z5795 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2394 45),(R Z7509 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3462⟩,⟨⟨(R Z745 u16 16),(R (R Z4998 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1723,Z6378,Z1723,Z1723⟩,(R u49 Z2590 49),Z3738⟩,⟨⟨Z1114,Z5230,Z1114,Z1114⟩,⟨Z1974,(R Z6819 u24 24),Z1974,Z1974⟩,Z2846,(R (R Z4080 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4742 u12 12) u72 72) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1345,(R Z5627 u103 103),Z1345,Z1345⟩,⟨Z2242,Z7123,Z2242,Z2242⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u1 Z408 1),(R (R Z4926 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1503 29),Z5856,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u80 Z2468 80),Z7542,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3543⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R (R Z5020 u12 12) u76 76) u100 100),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6478 u24 24),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u124 Z2665 124),Z3827⟩,⟨⟨Z1143,(R Z5286 u103 103),Z1143,Z1143⟩,⟨Z2038,Z6850,Z2038,Z2038⟩,(R Z2888 u128 128),(R (R Z4106 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4326,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1186,(R Z5464 u100 100),Z1186,Z1186⟩,⟨(R (R Z2082 u72 72) u100 100),Z6951,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,(R u126 (R u124 Z2984 124) 126)⟩,⟨⟨(R u65 Z227 65),(R Z4812 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1390,(R Z5713 u100 100),Z1390,Z1390⟩,⟨(R u109 Z2319 109),Z7244,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3319⟩,⟨⟨(R Z534 u12 12),(R (R Z4965 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1566 29),Z6035,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),(R Z7645 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3633⟩,⟨⟨Z962,(R (R Z5050 u12 12) u76 76),Z962,Z962⟩,⟨Z1835,(R Z6719 u24 24),Z1835,Z1835⟩,(R u126 Z2777 126),(R (R (R Z3974 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4518,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1251 u72 72),(R Z5547 u100 100),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2177,Z6986,Z2177,Z2177⟩,(R u124 Z3030 124)⟩,⟨⟨Z298,(R (R Z4868 u72 72) u103 103),Z298,Z298⟩,⟨(R u20 Z1415 20),(R Z5757 u100 100),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2360 109),Z7490,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3397⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1638 80),Z6146,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2553 113),Z7742,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3688⟩,⟨⟨(R u20 Z1005 20),(R Z5157 u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1949,Z6795,Z1949,Z1949⟩,Z2822,(R (R Z4052 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,Z4680,Z88,Z88⟩,⟨Z1322,Z5599,Z1322,Z1322⟩,⟨Z2222,(R Z7095 u24 24),Z2222,Z2222⟩,(R u124 Z3086 124)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z4911 u12 12) u76 76) u100 100),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1486 93),Z5806,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),Z7514,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3503⟩,⟨⟨(R u80 Z755 80),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1736,Z6406,Z1736,Z1736⟩,(R u113 Z2604 113),Z3758⟩,⟨⟨(R Z1119 u24 24),Z5238,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1987,(R Z6823 u24 24),Z1987,Z1987⟩,(R Z2863 u24 24),(R (R Z4088 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4746 u12 12) u72 72) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1353,Z5637,Z1353,Z1353⟩,⟨(R (R Z2266 u12 12) u60 60),Z7146,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z446 65),(R (R Z4930 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1527 93),Z5962,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2479 80),(R Z7567 u24 24),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3568⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5024 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1819,Z6510,Z1819,Z1819⟩,(R u113 Z2708 113),Z3843⟩,⟨⟨Z1147,Z5302,Z1147,Z1147⟩,⟨Z2042,Z6859,Z2042,Z2042⟩,Z2916,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4366,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1195,Z5476,Z1195,Z1195⟩,⟨(R u109 Z2115 109),(R Z6959 u24 24),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u126 Z2990 126)⟩,⟨⟨Z247,(R Z4825 u72 72),Z247,Z247⟩,⟨Z1401,Z5720,Z1401,Z1401⟩,⟨(R (R u109 Z2328 109) u125 125),Z7266,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3327⟩,⟨⟨Z556,(R (R (R Z4969 u12 12) u76 76) u100 100),Z556,Z556⟩,⟨(R u93 Z1580 93),Z6058,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),(R Z7653 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3641⟩,⟨⟨(R Z984 u84 84),Z5096,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1871,Z6737,Z1871,Z1871⟩,Z2783,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4550,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1255 29),Z5554,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2184,Z7011,Z2184,Z2184⟩,(R u124 Z3034 124)⟩,⟨⟨Z305,(R (R Z4876 u72 72) u103 103),Z305,Z305⟩,⟨(R u124 Z1443 124),(R (R Z5767 u100 100) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2364 109),Z7495,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3430⟩,⟨⟨(R Z694 u16 16),(R (R Z4987 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1654 u128 128),Z6218,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2557 113),Z7751,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3710⟩,⟨⟨(R u29 Z1051 29),Z5173,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1960,Z6800,Z1960,Z1960⟩,(R Z2836 u103 103),(R (R Z4064 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4733 u12 12) u72 72) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1329,Z5604,Z1329,Z1329⟩,⟨Z2233,(R Z7109 u24 24),Z2233,Z2233⟩,(R u124 Z3093 124)⟩,⟨⟨Z357,(R (R Z4915 u12 12) u76 76),Z357,Z357⟩,⟨(R u93 Z1491 93),(R Z5823 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2420 109),Z7519,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3530⟩,⟨⟨Z767,(R (R Z5008 u12 12) u76 76),Z767,Z767⟩,⟨Z1763,(R Z6450 u24 24),Z1763,Z1763⟩,(R u113 Z2614 113),Z3763⟩,⟨⟨Z1125,Z5242,Z1125,Z1125⟩,⟨Z2002,Z6833,Z2002,Z2002⟩,Z2872,(R (R Z4094 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R Z4758 u72 72) u100 100),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1357,Z5649,Z1357,Z1357⟩,⟨(R u124 Z2280 124),Z7202,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3211⟩,⟨⟨Z466,(R (R Z4936 u12 12) u76 76),Z466,Z466⟩,⟨(R u93 Z1531 93),(R Z5982 u24 24),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2496 49),Z7578,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1823,Z6542,Z1823,Z1823⟩,(R u113 Z2720 113),Z3852⟩,⟨⟨(R Z1169 u24 24),Z5434,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2046,Z6890,Z2046,Z2046⟩,(R u113 Z2934 113),Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4224 u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1177,Z5449,Z1177,Z1177⟩,⟨Z2053,Z6909,Z2053,Z2053⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4767 u72 72),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1369,Z5694,Z1369,Z1369⟩,⟨(R u45 Z2306 45),Z7216,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4956 u12 12) u76 76) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1553,Z6002,Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z7606,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3614⟩,⟨⟨(R Z931 u84 84),(R (R Z5037 u12 12) u76 76),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1828,Z6606,Z1828,Z1828⟩,Z2764,Z3861⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4418,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1200,Z5490,Z1200,Z1200⟩,⟨Z2138,(R Z6973 u24 24),Z2138,Z2138⟩,(R Z3021 u60 60)⟩,⟨⟨Z281,(R Z4850 u72 72),Z281,Z281⟩,⟨Z1408,Z5734,Z1408,Z1408⟩,⟨(R u45 Z2334 45),Z7312,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3352⟩,⟨⟨(R Z562 u76 76),(R (R Z4974 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1591 93),(R Z6122 u24 24),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),(R Z7671 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3649⟩,⟨⟨(R u20 Z992 20),Z5132,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1925,Z6754,Z1925,Z1925⟩,Z2797,(R Z4016 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4588 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1293 93),Z5567,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,(R Z7056 u24 24),Z2189,Z2189⟩,Z3043⟩,⟨⟨Z323,(R Z4900 u72 72),Z323,Z323⟩,⟨(R u29 Z1470 29),(R Z5785 u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2385 45),(R Z7505 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3456⟩,⟨⟨Z714,(R (R Z4995 u12 12) u76 76),Z714,Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6358,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),Z7797,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3729⟩,⟨⟨(R u93 Z1083 93),Z5216,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1971,Z6811,Z1971,Z1971⟩,Z2841,(R (R Z4074 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4739 u12 12) u72 72) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1337,Z5621,Z1337,Z1337⟩,⟨Z2239,(R Z7116 u24 24),Z2239,Z2239⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4923 u12 12) u76 76),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1500,Z5843,Z1500,Z1500⟩,⟨(R u64 Z2441 64),Z7539,(R u64 Z2441 64),(R u64 Z2441 64)⟩,Z3538⟩,⟨⟨(R u80 Z819 80),(R (R (R Z5015 u12 12) u76 76) u100 100),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1791,(R Z6466 u24 24),Z1791,Z1791⟩,(R u20 Z2647 20),Z3799⟩,⟨⟨Z1137,(R (R Z5269 u100 100) u103 103),Z1137,Z1137⟩,⟨Z2035,Z6842,Z2035,Z2035⟩,Z2882,(R (R Z4102 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4314,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1181,Z5458,Z1181,Z1181⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z6924,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,(R u126 Z2978 126)⟩,⟨⟨(R u1 Z195 1),(R (R Z4803 u72 72) u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1382,(R Z5708 u100 100),Z1382,Z1382⟩,⟨(R u109 Z2315 109),(R Z7231 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 Z3273 64)⟩,⟨⟨(R Z511 u76 76),(R (R Z4960 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1557 29),Z6022,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),(R Z7641 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3618⟩,⟨⟨Z936,(R (R Z5043 u12 12) u76 76),Z936,Z936⟩,⟨Z1832,Z6694,Z1832,Z1832⟩,(R u126 Z2774 126),Z3880⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4490,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1242,Z5527,Z1242,Z1242⟩,⟨Z2156,(R Z6977 u24 24),Z2156,Z2156⟩,(R u124 Z3026 124)⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4860 u72 72) u100 100) u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1412,Z5743,Z1412,Z1412⟩,⟨(R u109 Z2357 109),(R Z7336 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3392⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4980 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1595 93),Z6137,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2550 113),Z7734,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3679⟩,⟨⟨(R u20 Z999 20),Z5143,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1946,Z6771,Z1946,Z1946⟩,Z2817,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4636 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1310,Z5589,Z1310,Z1310⟩,⟨Z2209,Z7087,Z2209,Z2209⟩,(R u124 Z3080 124)⟩,⟨⟨(R Z347 u72 72),(R (R Z4908 u12 12) u76 76),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1483 29),Z5797,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),(R Z7510 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3463⟩,⟨⟨(R Z747 u16 16),(R (R Z5001 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1729,Z6386,Z1729,Z1729⟩,(R u49 Z2591 49),Z3739⟩,⟨⟨(R Z1116 u24 24),Z5231,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1975,(R Z6820 u24 24),Z1975,Z1975⟩,(R u64 Z2848 64),(R (R (R Z4082 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z4743 u12 12) u72 72) u76 76) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1347,(R Z5628 u103 103),Z1347,Z1347⟩,⟨Z2243,Z7124,Z2243,Z2243⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4927 u12 12) u76 76) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1505 29),Z5859,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2470 80),Z7543,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3563⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6482 u24 24),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R (R Z2677 u84 84) u100 100),Z3829⟩,⟨⟨Z1144,(R Z5287 u103 103),Z1144,Z1144⟩,⟨Z2039,Z6856,Z2039,Z2039⟩,(R Z2891 u128 128),(R (R Z4108 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4332 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1187,(R Z5468 u100 100),Z1187,Z1187⟩,⟨Z2083,Z6954,Z2083,Z2083⟩,(R u126 (R u124 Z2985 124) 126)⟩,⟨⟨(R u65 Z232 65),(R Z4815 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1394,(R Z5717 u103 103),Z1394,Z1394⟩,⟨(R u109 Z2321 109),Z7248,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3320⟩,⟨⟨(R Z536 u12 12),(R (R Z4966 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1567 29),Z6045,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),(R Z7646 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3635⟩,⟨⟨Z980,(R (R Z5053 u12 12) u76 76),Z980,Z980⟩,⟨Z1836,Z6720,Z1836,Z1836⟩,(R u126 Z2778 126),(R (R (R Z3976 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4534,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5550 u100 100),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2178,Z6987,Z2178,Z2178⟩,(R u124 Z3031 124)⟩,⟨⟨(R Z299 u72 72),(R Z4869 u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u20 Z1418 20),(R (R Z5762 u100 100) u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7491,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3422⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4984 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1640 80),Z6154,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2554 113),Z7743,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3691⟩,⟨⟨(R u20 Z1009 20),Z5158,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1950,Z6796,Z1950,Z1950⟩,Z2828,(R (R Z4054 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4692,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1323,Z5601,Z1323,Z1323⟩,⟨Z2223,Z7099,Z2223,Z2223⟩,(R u124 Z3087 124)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4912 u12 12) u76 76),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1487 93),Z5807,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),Z7515,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3505⟩,⟨⟨(R u80 Z757 80),(R (R Z5005 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1759 u100 100),Z6426,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u113 Z2605 113),Z3759⟩,⟨⟨(R Z1121 u24 24),(R Z5239 u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1996,Z6829,Z1996,Z1996⟩,Z2867,(R (R (R Z4089 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4747 u12 12) u72 72) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1354,Z5639,Z1354,Z1354⟩,⟨(R (R Z2267 u12 12) u60 60),Z7148,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z447 65),(R (R Z4931 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1528 93),Z5966,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u128 128),(R Z7570 u24 24),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5025 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1820,Z6518,Z1820,Z1820⟩,(R u113 Z2713 113),Z3847⟩,⟨⟨Z1148,Z5425,Z1148,Z1148⟩,⟨Z2043,Z6863,Z2043,Z2043⟩,(R u113 Z2921 113),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4384 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1196,Z5477,Z1196,Z1196⟩,⟨(R u109 Z2121 109),Z6963,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u126 Z2991 126)⟩,⟨⟨Z261,(R (R Z4828 u72 72) u100 100),Z261,Z261⟩,⟨Z1402,Z5721,Z1402,Z1402⟩,⟨Z2329,Z7268,Z2329,Z2329⟩,Z3335⟩,⟨⟨Z557,(R (R Z4970 u12 12) u76 76),Z557,Z557⟩,⟨(R u93 Z1581 93),Z6069,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,(R Z7654 u24 24),Z2522,Z2522⟩,Z3642⟩,⟨⟨(R Z985 u84 84),Z5097,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u45 Z1873 45),Z6740,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2787,(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4552,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1281 93),Z5558,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2185,Z7012,Z2185,Z2185⟩,(R u124 Z3035 124)⟩,⟨⟨Z308,(R (R Z4879 u72 72) u103 103),Z308,Z308⟩,⟨(R u124 Z1446 124),(R Z5768 u100 100),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z7501 u24 24),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3451⟩,⟨⟨(R Z695 u16 16),(R (R Z4990 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6246 u24 24),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),Z7769,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3712⟩,⟨⟨(R u93 Z1070 93),Z5174,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1962,(R Z6806 u24 24),Z1962,Z1962⟩,(R Z2837 u103 103),(R (R Z4066 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4734 u12 12) u72 72) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1330,(R Z5612 u100 100),Z1330,Z1330⟩,⟨Z2235,(R Z7110 u24 24),Z2235,Z2235⟩,(R u124 Z3094 124)⟩,⟨⟨Z360,(R (R Z4916 u12 12) u76 76),Z360,Z360⟩,⟨(R u93 Z1493 93),(R Z5824 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),Z7523,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3531⟩,⟨⟨Z776,(R (R Z5011 u12 12) u76 76),Z776,Z776⟩,⟨Z1765,(R Z6451 u24 24),Z1765,Z1765⟩,(R u113 Z2615 113),Z3767⟩,⟨⟨Z1127,Z5243,Z1127,Z1127⟩,⟨Z2030,Z6834,Z2030,Z2030⟩,Z2873,(R (R Z4096 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4759 u72 72),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1359,Z5674,Z1359,Z1359⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z7203 u24 24),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R u64 Z3216 64)⟩,⟨⟨Z469,(R (R Z4952 u12 12) u76 76),Z469,Z469⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5986,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u49 Z2505 49),Z7580,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3591⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1824,Z6546,Z1824,Z1824⟩,(R Z2731 u125 125),Z3854⟩,⟨⟨(R Z1170 u24 24),Z5436,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2047,Z6903,Z2047,Z2047⟩,(R u113 Z2939 113),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4240,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1178,(R Z5454 u100 100),Z1178,Z1178⟩,⟨Z2070,Z6910,Z2070,Z2070⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4773 u72 72),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1370,Z5697,Z1370,Z1370⟩,⟨(R u45 Z2312 45),(R Z7227 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z508 u76 76),(R (R Z4957 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1554 29),Z6006,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),(R Z7635 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3615⟩,⟨⟨(R Z932 u84 84),(R (R Z5038 u12 12) u76 76),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1829,Z6638,Z1829,Z1829⟩,(R u126 Z2768 126),Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4420,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1229,Z5494,Z1229,Z1229⟩,⟨Z2150,(R Z6974 u24 24),Z2150,Z2150⟩,(R Z3022 u60 60)⟩,⟨⟨Z290,(R (R Z4851 u72 72) u103 103),Z290,Z290⟩,⟨Z1409,Z5738,Z1409,Z1409⟩,⟨(R u45 Z2336 45),(R Z7320 u24 24),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3355⟩,⟨⟨(R Z563 u76 76),(R (R Z4975 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1592 93),(R Z6123 u24 24),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),Z7689,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3672⟩,⟨⟨(R u20 Z993 20),(R Z5138 u100 100),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1934,Z6755,Z1934,Z1934⟩,Z2807,(R (R Z4020 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4589 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1304,Z5573,Z1304,Z1304⟩,⟨Z2197,Z7057,Z2197,Z2197⟩,Z3044⟩,⟨⟨Z325,(R (R Z4904 u12 12) u76 76),Z325,Z325⟩,⟨(R u29 Z1473 29),(R Z5790 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),(R Z7506 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3458⟩,⟨⟨Z722,(R (R Z4996 u12 12) u76 76),Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6362,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),Z7803,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3730⟩,⟨⟨Z1091,Z5217,Z1091,Z1091⟩,⟨Z1972,Z6812,Z1972,Z1972⟩,(R u64 Z2842 64),(R (R Z4076 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4740 u12 12) u72 72) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1342,(R Z5625 u103 103),Z1342,Z1342⟩,⟨Z2240,Z7120,Z2240,Z2240⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4924 u12 12) u76 76),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1501 29),Z5849,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u64 Z2452 64),Z7540,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3540⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R (R Z5016 u12 12) u76 76) u100 100),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1811,(R Z6470 u24 24),Z1811,Z1811⟩,(R Z2649 u60 60),Z3823⟩,⟨⟨Z1140,Z5278,Z1140,Z1140⟩,⟨Z2036,Z6848,Z2036,Z2036⟩,Z2885,(R (R Z4103 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4316,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1183,Z5459,Z1183,Z1183⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z6947 u24 24),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u126 Z2979 126)⟩,⟨⟨(R u65 Z221 65),(R Z4804 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1383,(R Z5710 u100 100),Z1383,Z1383⟩,⟨(R u109 Z2317 109),(R Z7234 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u64 Z3274 64)⟩,⟨⟨Z512,(R (R Z4961 u12 12) u76 76),Z512,Z512⟩,⟨(R u29 Z1564 29),Z6030,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),(R Z7643 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3620⟩,⟨⟨(R u20 Z941 20),(R (R Z5046 u12 12) u76 76),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1833,Z6714,Z1833,Z1833⟩,(R u126 Z2775 126),Z3881⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4492,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5536,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2158,(R Z6979 u24 24),Z2158,Z2158⟩,(R u124 Z3028 124)⟩,⟨⟨(R Z296 u72 72),(R (R Z4864 u72 72) u100 100),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1413,(R (R Z5753 u100 100) u103 103),Z1413,Z1413⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7341 u24 24),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3393⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4981 u12 12) u76 76) u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1606,Z6138,Z1606,Z1606⟩,⟨(R u113 Z2551 113),Z7735,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3680⟩,⟨⟨(R u20 Z1003 20),(R Z5148 u100 100),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1947,Z6793,Z1947,Z1947⟩,Z2818,(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4648 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1315,Z5594,Z1315,Z1315⟩,⟨Z2217,Z7089,Z2217,Z2217⟩,(R u124 Z3081 124)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4909 u12 12) u76 76),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1484 93),Z5798,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2396 45),Z7512,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3464⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5002 u12 12) u76 76) u100 100),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1734,(R Z6402 u24 24),Z1734,Z1734⟩,(R u113 Z2602 113),Z3741⟩,⟨⟨(R Z1117 u24 24),Z5235,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1976,(R Z6821 u24 24),Z1976,Z1976⟩,(R u64 Z2851 64),(R (R (R Z4084 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4744 u12 12) u72 72) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1348,Z5633,Z1348,Z1348⟩,⟨Z2247,Z7137,Z2247,Z2247⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z440 65),(R (R Z4928 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1506 29),Z5954,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2474 80),Z7544,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3564⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z5022 u12 12) u76 76),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R Z1815 u100 100),(R Z6486 u24 24),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2681,Z3830⟩,⟨⟨Z1145,(R Z5288 u103 103),Z1145,Z1145⟩,⟨Z2040,Z6857,Z2040,Z2040⟩,(R Z2892 u128 128),(R (R Z4118 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4334,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1190,(R Z5469 u100 100),Z1190,Z1190⟩,⟨(R u45 Z2084 45),Z6955,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u65 Z233 65),(R (R Z4818 u72 72) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1395,Z5718,Z1395,Z1395⟩,⟨(R u109 Z2324 109),Z7249,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3323⟩,⟨⟨(R Z537 u12 12),(R (R Z4967 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1568 29),Z6046,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2518 113),(R Z7647 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3637⟩,⟨⟨Z981,Z5067,Z981,Z981⟩,⟨Z1837,Z6723,Z1837,Z1837⟩,Z2779,(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4538,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5552,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2182,Z7009,Z2182,Z2182⟩,(R u124 Z3032 124)⟩,⟨⟨Z300,(R Z4872 u72 72),Z300,Z300⟩,⟨(R u20 Z1424 20),(R (R Z5763 u100 100) u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2362 109),Z7493,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3427⟩,⟨⟨Z671,(R (R Z4985 u12 12) u76 76),Z671,Z671⟩,⟨(R u80 Z1646 80),(R Z6186 u24 24),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2555 113),Z7748,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3707⟩,⟨⟨Z1042,Z5160,Z1042,Z1042⟩,⟨Z1953,Z6798,Z1953,Z1953⟩,Z2831,(R (R Z4056 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4718,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1327,Z5602,Z1327,Z1327⟩,⟨Z2224,(R Z7107 u24 24),Z2224,Z2224⟩,(R u124 Z3088 124)⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4913 u12 12) u76 76) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1489 93),Z5813,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),Z7516,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3527⟩,⟨⟨(R u80 Z758 80),(R (R Z5006 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1761 u100 100),Z6434,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u113 Z2612 113),Z3761⟩,⟨⟨Z1122,Z5240,Z1122,Z1122⟩,⟨Z1998,Z6831,Z1998,Z1998⟩,Z2869,(R (R (R Z4090 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨Z139,(R (R (R Z4750 u12 12) u72 72) u76 76),Z139,Z139⟩,⟨Z1355,Z5642,Z1355,Z1355⟩,⟨(R u124 Z2271 124),Z7150,(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z452 65),(R (R Z4932 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1529 93),Z5974,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2490 49),(R Z7572 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3574⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5028 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1821,Z6534,Z1821,Z1821⟩,(R u113 Z2714 113),Z3848⟩,⟨⟨Z1160,Z5426,Z1160,Z1160⟩,⟨Z2044,Z6884,Z2044,Z2044⟩,(R u113 Z2927 113),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4392 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1197,(R Z5482 u103 103),Z1197,Z1197⟩,⟨(R u109 Z2122 109),Z6967,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2999⟩,⟨⟨Z262,(R (R Z4830 u72 72) u103 103),Z262,Z262⟩,⟨Z1404,(R Z5726 u103 103),Z1404,Z1404⟩,⟨(R u45 Z2330 45),Z7270,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3337⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4971 u12 12) u76 76) u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1582 93),Z6070,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2523 49),(R Z7658 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3644⟩,⟨⟨(R Z986 u84 84),Z5101,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u109 Z1905 109),Z6750,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2792,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4556 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1286 93),(R Z5560 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2186,Z7013,Z2186,Z2186⟩,Z3037⟩,⟨⟨Z309,(R (R Z4882 u72 72) u103 103),Z309,Z309⟩,⟨(R u124 Z1452 124),(R Z5769 u100 100),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2382,(R Z7502 u24 24),Z2382,Z2382⟩,Z3452⟩,⟨⟨Z696,(R (R (R Z4992 u12 12) u76 76) u100 100),Z696,Z696⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6350,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z7770,Z2575,Z2575⟩,Z3715⟩,⟨⟨(R u93 Z1076 93),Z5182,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1966,Z6807,Z1966,Z1966⟩,(R Z2838 u103 103),(R (R Z4068 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4736 u12 12) u72 72) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1332,(R Z5613 u100 100),Z1332,Z1332⟩,⟨Z2236,(R Z7111 u24 24),Z2236,Z2236⟩,(R u124 Z3098 124)⟩,⟨⟨Z366,(R (R Z4917 u12 12) u76 76),Z366,Z366⟩,⟨(R u93 Z1494 93),(R Z5827 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2424 109),Z7524,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3533⟩,⟨⟨(R u80 Z806 80),(R (R (R Z5012 u12 12) u76 76) u100 100),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1770,(R Z6454 u24 24),Z1770,Z1770⟩,(R u113 Z2616 113),Z3774⟩,⟨⟨Z1131,Z5252,Z1131,Z1131⟩,⟨Z2032,Z6839,Z2032,Z2032⟩,Z2876,(R (R Z4098 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4760 u72 72) u103 103),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1360,Z5676,Z1360,Z1360⟩,⟨(R u45 Z2297 45),Z7204,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3237⟩,⟨⟨Z478,(R (R Z4953 u12 12) u76 76),Z478,Z478⟩,⟨(R u93 Z1534 93),Z5990,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),Z7581,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3594⟩,⟨⟨Z883,(R (R (R Z5032 u12 12) u76 76) u103 103),Z883,Z883⟩,⟨Z1825,Z6554,Z1825,Z1825⟩,Z2734,Z3855⟩,⟨⟨(R Z1172 u24 24),Z5437,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2048,(R Z6905 u24 24),Z2048,Z2048⟩,(R Z2942 u125 125),Z4174⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4250,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1179,Z5455,Z1179,Z1179⟩,⟨(R (R Z2077 u100 100) u103 103),Z6911,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z4780 u72 72),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1380,Z5698,Z1380,Z1380⟩,⟨(R u109 Z2313 109),(R Z7229 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4958 u12 12) u76 76) u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1555 29),Z6014,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),(R Z7636 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3616⟩,⟨⟨(R Z933 u84 84),(R (R Z5041 u12 12) u76 76),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1830,Z6658,Z1830,Z1830⟩,(R u126 Z2769 126),Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4422,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1231,Z5498,Z1231,Z1231⟩,⟨Z2151,(R Z6975 u24 24),Z2151,Z2151⟩,(R Z3023 u60 60)⟩,⟨⟨Z293,(R Z4852 u72 72),Z293,Z293⟩,⟨Z1410,Z5739,Z1410,Z1410⟩,⟨(R u45 Z2338 45),(R Z7332 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3359⟩,⟨⟨Z564,(R (R Z4978 u12 12) u76 76),Z564,Z564⟩,⟨(R u93 Z1593 93),Z6126,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),Z7690,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3675⟩,⟨⟨(R u20 Z997 20),Z5141,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1937,Z6756,Z1937,Z1937⟩,Z2810,(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4606,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1307,Z5576,Z1307,Z1307⟩,⟨Z2198,Z7060,Z2198,Z2198⟩,Z3045⟩,⟨⟨Z340,(R (R Z4906 u12 12) u76 76),Z340,Z340⟩,⟨(R u29 Z1474 29),(R Z5791 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2393 45),(R Z7508 u24 24),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3460⟩,⟨⟨Z724,(R (R Z4997 u12 12) u76 76),Z724,Z724⟩,⟨Z1712,Z6370,Z1712,Z1712⟩,(R u49 Z2589 49),Z3733⟩,⟨⟨Z1095,Z5229,Z1095,Z1095⟩,⟨Z1973,(R Z6818 u24 24),Z1973,Z1973⟩,(R u64 Z2845 64),(R (R Z4078 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z4741 u12 12) u72 72) u76 76) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1343,(R Z5626 u103 103),Z1343,Z1343⟩,⟨Z2241,Z7122,Z2241,Z2241⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨Z406,(R (R Z4925 u12 12) u76 76),Z406,Z406⟩,⟨(R u29 Z1502 29),Z5853,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2457 u16 16),Z7541,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3542⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R (R Z5017 u12 12) u76 76) u100 100),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6474 u24 24),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u124 Z2659 124),Z3824⟩,⟨⟨Z1142,Z5279,Z1142,Z1142⟩,⟨Z2037,Z6849,Z2037,Z2037⟩,(R Z2887 u128 128),(R (R Z4104 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4322,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1184,Z5460,Z1184,Z1184⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6948,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨(R u65 Z226 65),(R (R Z4805 u72 72) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1388,(R Z5711 u100 100),Z1388,Z1388⟩,⟨(R u109 Z2318 109),Z7240,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u64 Z3284 64)⟩,⟨⟨Z531,(R (R Z4962 u12 12) u76 76),Z531,Z531⟩,⟨(R u29 Z1565 29),Z6034,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),(R Z7644 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3632⟩,⟨⟨Z953,(R (R Z5047 u12 12) u76 76),Z953,Z953⟩,⟨Z1834,Z6717,Z1834,Z1834⟩,Z2776,Z3885⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4500,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5543 u100 100) u103 103),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2159,Z6984,Z2159,Z2159⟩,(R u124 Z3029 124)⟩,⟨⟨(R Z297 u72 72),(R (R Z4867 u72 72) u100 100),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1414,(R Z5756 u100 100),Z1414,Z1414⟩,⟨(R u109 Z2359 109),(R Z7489 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3395⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4982 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6139,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2552 113),Z7741,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3684⟩,⟨⟨(R u20 Z1004 20),(R Z5153 u100 100),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1948,(R Z6794 u24 24),Z1948,Z1948⟩,Z2820,(R (R Z4050 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,Z4652,Z87,Z87⟩,⟨Z1321,(R Z5598 u100 100),Z1321,Z1321⟩,⟨Z2220,Z7091,Z2220,Z2220⟩,(R u124 Z3082 124)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4910 u12 12) u76 76),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1485 93),Z5801,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2397 45),Z7513,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3465⟩,⟨⟨Z750,(R (R Z5003 u12 12) u76 76),Z750,Z750⟩,⟨Z1735,(R Z6403 u24 24),Z1735,Z1735⟩,(R u113 Z2603 113),Z3756⟩,⟨⟨(R Z1118 u24 24),Z5236,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1983,(R Z6822 u24 24),Z1983,Z1983⟩,(R u64 Z2857 64),(R (R Z4086 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4745 u12 12) u72 72) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1349,Z5634,Z1349,Z1349⟩,⟨Z2253,Z7145,Z2253,Z2253⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1508 29),Z5958,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2476 80),Z7547,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3566⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z5023 u12 12) u76 76),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R Z1817 u103 103),Z6502,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u49 Z2682 49),Z3833⟩,⟨⟨Z1146,Z5292,Z1146,Z1146⟩,⟨Z2041,Z6858,Z2041,Z2041⟩,(R u49 Z2895 49),(R (R Z4120 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4336,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1192,Z5474,Z1192,Z1192⟩,⟨(R u109 Z2110 109),Z6957,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u126 Z2989 126)⟩,⟨⟨(R u65 Z239 65),(R Z4822 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1396,Z5719,Z1396,Z1396⟩,⟨(R u109 Z2326 109),Z7257,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3326⟩,⟨⟨Z551,(R (R Z4968 u12 12) u76 76),Z551,Z551⟩,⟨(R u29 Z1569 29),(R Z6054 u24 24),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2519 113),(R Z7648 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3639⟩,⟨⟨(R Z983 u84 84),(R Z5092 u100 100),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1838,(R Z6736 u24 24),Z1838,Z1838⟩,(R u126 Z2780 126),(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4540,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1254,Z5553,Z1254,Z1254⟩,⟨Z2183,Z7010,Z2183,Z2183⟩,(R u124 Z3033 124)⟩,⟨⟨Z302,(R Z4875 u72 72),Z302,Z302⟩,⟨Z1440,(R (R Z5764 u100 100) u103 103),Z1440,Z1440⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7494,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3428⟩,⟨⟨(R Z693 u16 16),(R (R Z4986 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u80 Z1649 80),Z6210,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2556 113),Z7749,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3708⟩,⟨⟨(R u29 Z1044 29),(R Z5166 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1956,Z6799,Z1956,Z1956⟩,(R Z2834 u103 103),(R (R Z4062 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4720,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1328,Z5603,Z1328,Z1328⟩,⟨Z2225,(R Z7108 u24 24),Z2225,Z2225⟩,(R u124 Z3092 124)⟩,⟨⟨Z354,(R (R Z4914 u12 12) u76 76),Z354,Z354⟩,⟨(R u93 Z1490 93),(R Z5817 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),Z7517,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3528⟩,⟨⟨(R u80 Z759 80),(R (R Z5007 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1762 u100 100),(R Z6449 u24 24),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u113 Z2613 113),Z3762⟩,⟨⟨Z1124,Z5241,Z1124,Z1124⟩,⟨Z2001,Z6832,Z2001,Z2001⟩,Z2870,(R (R (R Z4092 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨Z141,(R Z4757 u72 72),Z141,Z141⟩,⟨Z1356,Z5643,Z1356,Z1356⟩,⟨(R u124 Z2274 124),(R Z7176 u24 24),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z459,(R (R Z4933 u12 12) u76 76),Z459,Z459⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5978,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u49 Z2492 49),(R Z7576 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1822,Z6538,Z1822,Z1822⟩,(R u113 Z2719 113),Z3850⟩,⟨⟨Z1167,Z5432,Z1167,Z1167⟩,⟨Z2045,(R Z6889 u24 24),Z2045,Z2045⟩,(R u113 Z2928 113),(R Z4152 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4406,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1198,(R Z5483 u103 103),Z1198,Z1198⟩,⟨Z2133,(R Z6971 u24 24),Z2133,Z2133⟩,Z3018⟩,⟨⟨Z263,(R Z4837 u72 72),Z263,Z263⟩,⟨Z1406,(R Z5728 u103 103),Z1406,Z1406⟩,⟨(R u45 Z2331 45),(R Z7308 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3339⟩,⟨⟨(R Z560 u76 76),(R (R Z4972 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1583 93),Z6078,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2525 49),(R Z7661 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3645⟩,⟨⟨Z988,Z5109,Z988,Z988⟩,⟨(R Z1920 u103 103),Z6751,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2795,(R Z4004 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4560 u100 100) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1287 93),(R Z5561 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2187,(R Z7041 u24 24),Z2187,Z2187⟩,Z3038⟩,⟨⟨Z310,(R Z4888 u72 72),Z310,Z310⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5770 u100 100),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2383 45),(R Z7503 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3454⟩,⟨⟨(R u80 Z708 80),(R (R Z4993 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6353 u24 24),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),Z7771,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3725⟩,⟨⟨(R u93 Z1077 93),Z5183,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1967,Z6808,Z1967,Z1967⟩,(R Z2839 u103 103),(R (R Z4070 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4737 u12 12) u72 72) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1333,Z5619,Z1333,Z1333⟩,⟨Z2237,(R Z7112 u24 24),Z2237,Z2237⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4920 u12 12) u76 76),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1496 93),(R Z5828 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2433 u103 103),Z7526,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3534⟩,⟨⟨(R u80 Z807 80),(R (R (R (R Z5013 u12 12) u76 76) u100 100) u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1788,(R Z6458 u24 24),Z1788,Z1788⟩,(R u113 Z2617 113),Z3793⟩,⟨⟨Z1134,Z5253,Z1134,Z1134⟩,⟨Z2033,Z6840,Z2033,Z2033⟩,Z2878,(R (R Z4100 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4761 u72 72),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1362,(R Z5681 u103 103),Z1362,Z1362⟩,⟨(R u45 Z2299 45),Z7207,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z479,(R (R Z4954 u12 12) u76 76),Z479,Z479⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5994,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2507 113),Z7582,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3595⟩,⟨⟨(R u20 Z894 20),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1826,Z6570,Z1826,Z1826⟩,Z2750,Z3856⟩,⟨⟨(R Z1173 u24 24),Z5438,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2049,Z6906,Z2049,Z2049⟩,Z2946,Z4186⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21642 ok21642)
