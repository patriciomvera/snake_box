import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s24339 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 57349) (lf 57349)) (node (lf 11142328850567594852366) (lf 7527172407557188288576) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7449665551) (lf 134152767569976) (lf 7449665551) (lf 7449665551)) (lf 1071986469458493610)) (node (node (lf 7379454313395251101828) (lf 7084306408210998558736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7010591510958326464662) (lf 8707745983091911983112) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406036) (lf 135252279214136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507124990160)) (node (node (lf 14161436819) (lf 116559910174766) (lf 14161436819) (lf 14161436819)) (node (lf 8523358271) (lf 8560036925811680657422) (lf 8523358271) (lf 8523358271)) (lf 1827019) (lf 135805995245751)) (node (node (lf 127005338427527) (lf 136350985551916) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333810761) (lf 107762206408726) (lf 57730333810761) (lf 57730333810761)) (lf 16443580645) (lf 3482023))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 12282405043) (lf 78074452492296) (lf 12282405043) (lf 12282405043)) (node (lf 44535388905489) (lf 134153707094086) (lf 44535388905489) (lf 44535388905489)) (lf 139104396091621)) (node (node (lf 95117487743115) (lf 8855355968876922372112) (lf 95117487743115) (lf 95117487743115)) (node (lf 66524816023593) (lf 9076734907762302648328) (lf 66524816023593) (lf 66524816023593)) (node (lf 118211661586583) (lf 127556503011396) (lf 118211661586583) (lf 118211661586583)) (lf 68727597867061)) (node (node (lf 1252047979033059334) (lf 131953610063926) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 175926223028280) (lf 7674737325460087685134) (lf 175926223028280) (lf 175926223028280)) (lf 16980353229) (lf 66528440295481)) (node (node (lf 57727112224777) (lf 131954281152576) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 135250937036836) (lf 114912455598217) (lf 114912455598217)) (lf 7986798631) (lf 3195173))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 134702322573461) (lf 7305649318299359805448) (lf 134702322573461) (lf 134702322573461)) (node (lf 1080978823225868432) (lf 130857453863016) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 69826572574823)) (node (node (lf 1171471) (lf 1966192) (lf 1171471) (lf 1171471)) (node (lf 1116998273120764072) (lf 81373255860236) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 66526426882121) (lf 8560262142076933308496) (lf 66526426882121) (lf 66526426882121)) (lf 139104933028053)) (node (node (lf 1843393) (lf 131954818023496) (lf 1843393) (lf 1843393)) (node (lf 1026932878649892996) (lf 82473304375316) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 12986944728738600517712) (lf 136904835801273)) (node (node (lf 1044936279962468488) (lf 7379517376979811090472) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15772262603) (lf 134151425392676) (lf 15772262603) (lf 15772262603)) (lf 66528037642341) (lf 3424565))) (node (node (node (lf 1122313) (lf 92368640737296) (lf 1122313) (lf 1122313)) (node (lf 65424767508519) (lf 118756383326216) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 9076689898154307928120) (lf 64327135043605) (lf 64327135043605)) (lf 1144045712696983726)) (node (node (lf 1225023080250851336) (lf 95669054717996) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 4094074925) (lf 8560226075896518934540) (lf 4094074925) (lf 4094074925)) (node (lf 136904298930389) (lf 129756868477016) (lf 136904298930389) (lf 136904298930389)) (lf 69827109511255)) (node (node (lf 1026915284316102788) (lf 136353804124246) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 44535120453701) (lf 9076536757075279380502) (lf 44535120453701) (lf 44535120453701)) (lf 1925349) (lf 2089087)) (node (node (lf 11068532865973856010252) (lf 9298113871936450363438) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912724033677) (lf 8560226090190170095654) (lf 114912724033677) (lf 114912724033677)) (lf 128108474212521) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (node (lf 131403384971407) (lf 8855355999663247949896) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712209) (lf 114362363281476) (lf 1712209) (lf 1712209)) (lf 68727060930637)) (node (node (lf 1138699) (lf 9297915697060171284496) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651826838) (lf 107761266884616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 108864805060676) (lf 1761367) (lf 1761367)) (lf 7986913395)) (node (node (lf 1243039678052057092) (lf 100067638165556) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953575607) (lf 108861181181966) (lf 12953575607) (lf 12953575607)) (lf 6510321741) (lf 135805189939383)) (node (node (lf 1035923583082487942) (lf 100067235512366) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912455614661) (lf 114359276273686) (lf 114912455614661) (lf 114912455614661)) (lf 15906676933) (lf 3211529))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 16308953267) (lf 78074452492296) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192777) (lf 127557308317776) (lf 62128917192777) (lf 62128917192777)) (lf 139104396091565)) (node (node (lf 112711552835723) (lf 9372062961325334003728) (lf 112711552835723) (lf 112711552835723)) (node (lf 136901614297269) (lf 118756383326216) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076798002144061571270) (lf 7969930297422576746566) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 112434676557187077582389332)) (node (node (lf 117657878806662) (lf 109964048269376) (lf 117657878806662) (lf 117657878806662)) (node (lf 1613893) (lf 108861181181966) (lf 1613893) (lf 1613893)) (lf 6510338135) (lf 66528305946681)) (node (node (lf 128104447402149) (lf 136353133035596) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668971721) (lf 7969885242734605287460) (lf 128107668971721) (lf 128107668971721)) (lf 15638257863) (lf 3162407))) (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025301) (lf 9002749773083725561864) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 135255903092846) (lf 5839167571) (lf 5839167571)) (lf 8523735087)) (node (node (lf 783705509597364358) (lf 94569274638376) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 516139) (lf 91268860657676) (lf 516139) (lf 516139)) (node (lf 66526963769417) (lf 9076843033735778336848) (lf 66526963769417) (lf 66526963769417)) (lf 136905641074869)) (node (node (lf 29140078370853) (lf 116561923440716) (lf 29140078370853) (lf 29140078370853)) (node (lf 5839069255) (lf 118757188632596) (lf 5839069255) (lf 5839069255)) (lf 1585320401323098192) (lf 9187586568371679461560)) (node (node (lf 11611234443) (lf 7896107275837910876200) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 114360350015526) (lf 1679437) (lf 1679437)) (lf 108807751456828358694338600) (lf 3506491))) (node (node (node (lf 40134926016521) (lf 100065222246416) (lf 40134926016521) (lf 40134926016521)) (node (lf 135802102669491) (lf 134149546344456) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319301) (lf 114361557975096) (lf 134704470319301) (lf 134704470319301)) (lf 62129856913489)) (node (node (lf 14026940559) (lf 109962706092076) (lf 14026940559) (lf 14026940559)) (node (lf 12953559213) (lf 127552744914956) (lf 12953559213) (lf 12953559213)) (node (lf 1117015867454570708) (lf 135254426697816) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 113038991888536552793096246)) (node (node (lf 30239724216359) (lf 136354475212896) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852103) (lf 108861718052886) (lf 48933703852103) (lf 48933703852103)) (lf 1990891) (lf 1720444884026638398)) (node (node (lf 130304812884133) (lf 9150666020136072118318) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 118758396592166) (lf 121509793800333) (lf 121509793800333)) (lf 136904835670185) (lf 3391821)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 131404458745999) (lf 9372026976508780085344) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510223433) (lf 130855037943876) (lf 6510223433) (lf 6510223433)) (lf 110016382146554406048989228)) (node (node (lf 13624254603) (lf 9371729694952907980816) (lf 13624254603) (lf 13624254603)) (node (lf 31339772813353) (lf 8707754990291166740488) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426780905495) (lf 9002947964452679057476) (lf 65426780905495) (lf 65426780905495)) (lf 16577880243)) (node (node (lf 12147925139) (lf 131953475846196) (lf 12147925139) (lf 12147925139)) (node (lf 17114325175) (lf 129751902421006) (lf 17114325175) (lf 17114325175)) (lf 8389369933) (lf 9150697582724241866934)) (node (node (lf 31338833174565) (lf 139649654702126) (lf 31338833174565) (lf 31338833174565)) (node (lf 119311039013063) (lf 7305658340891777351716) (lf 119311039013063) (lf 119311039013063)) (lf 15369543845) (lf 3490065))) (node (node (node (lf 11074117765) (lf 3277173) (lf 11074117765) (lf 11074117765)) (node (lf 31339638464533) (lf 82472499068936) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 135253889826896) (lf 123709085556937) (lf 123709085556937)) (lf 130307497500845)) (node (node (lf 11611021453) (lf 1474612) (lf 11611021453) (lf 11611021453)) (node (lf 106115288703145) (lf 127552476479496) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798002144061472918) (lf 8560262136579375169606) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 112434676557187076642734132)) (node (node (lf 1810581) (lf 123158187999296) (lf 1810581) (lf 1810581)) (node (lf 11953940565911115702276) (lf 8781587005880947834894) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 8523604055) (lf 136905775554793)) (node (node (lf 101716168319113) (lf 139652339056726) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443769540) (lf 114360215797796) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040911015) (lf 3326247))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (node (lf 6936804533563976614036) (lf 7674593206973476683784) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 7305793459875714990136) (lf 16309215443) (lf 16309215443)) (lf 132507192058031)) (node (node (lf 95667176464518) (lf 105564391079976) (lf 95667176464518) (lf 95667176464518)) (node (lf 1548459) (lf 114358605185036) (lf 1548459) (lf 1548459)) (node (lf 12691900407449987481672) (lf 129756331606096) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 134705544077493)) (node (node (lf 10773348927599370608644) (lf 138552156323916) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 127007083520135) (lf 114359142055956) (lf 127007083520135) (lf 127007083520135)) (lf 15101305041) (lf 1711436585663037500)) (node (node (lf 15771984011) (lf 7379508371979579588652) (lf 15771984011) (lf 15771984011)) (node (lf 114912724082885) (lf 130853024677926) (lf 114912724082885) (lf 114912724082885)) (lf 136904835915977) (lf 3473729))) (node (node (node (lf 110510650499207) (lf 131951059927056) (lf 110510650499207) (lf 110510650499207)) (node (lf 101717107859607) (lf 7305739390291907379208) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771141) (lf 118759604551736) (lf 134704738771141) (lf 134704738771141)) (lf 1657386792527921232)) (node (node (lf 936828446616682632) (lf 123156845821996) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1548469) (lf 7969669057857863204878) (lf 1548469) (lf 1548469)) (node (lf 778333) (lf 9076897090125446414440) (lf 778333) (lf 778333)) (lf 140204444672231)) (node (node (lf 10847144912193109417990) (lf 138555109113976) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166964745) (lf 134150485868566) (lf 48933166964745) (lf 48933166964745)) (lf 7852597349) (lf 140203706269886)) (node (node (lf 1062944631225090188) (lf 7379562419573154644020) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707800064226900869260) (lf 134151559610406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9150634525732254580904) (lf 3457359)))) (node (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 1071961176664260750) (lf 8707493781512778776584) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223377) (lf 114362497499206) (lf 6510223377) (lf 6510223377)) (lf 132507057873069)) (node (node (lf 1155085) (lf 9150404794865009737744) (lf 1155085) (lf 1155085)) (node (lf 66524279136297) (lf 8560226073697495678984) (lf 66524279136297) (lf 66524279136297)) (node (lf 122610110881991) (lf 8707836088069808390212) (lf 122610110881991) (lf 122610110881991)) (lf 66528306159669)) (node (node (lf 14295670933) (lf 105565330604086) (lf 14295670933) (lf 14295670933)) (node (lf 1441187619047702584) (lf 7305739393590442262542) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1843421) (lf 66528440393833)) (node (node (lf 57728185999399) (lf 138550679928886) (lf 57728185999399) (lf 57728185999399)) (node (lf 119310502125705) (lf 108862657576996) (lf 119310502125705) (lf 119310502125705)) (lf 7047274535) (lf 3293461))) (node (node (node (lf 13221798021) (lf 3277175) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025198314593337364) (lf 8707538817509052563464) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556881) (lf 134154915053656) (lf 123709085556881) (lf 123709085556881)) (lf 8855504637150434525356)) (node (node (lf 13758472325) (lf 1671244) (lf 13758472325) (lf 13758472325)) (node (lf 864792845495992488) (lf 130851011411976) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 48934106603593) (lf 129755660517446) (lf 48934106603593) (lf 48934106603593)) (lf 139104664576213)) (node (node (lf 14832279693) (lf 139650862661696) (lf 14832279693) (lf 14832279693)) (node (lf 125908377215173) (lf 9076770939857856561166) (lf 125908377215173) (lf 125908377215173)) (lf 17114587351) (lf 136905775325369)) (node (node (lf 828755251310133384) (lf 139654620758136) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8560262142083443769480) (lf 8707908128071660404772) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9076870068535266164902) (lf 3522861))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (node (lf 9002857884217955877012) (lf 101164197019656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 7674737348549831868472) (lf 1744981) (lf 1744981)) (lf 1144046262788374758)) (node (node (lf 44531361898509) (lf 131952670539816) (lf 44531361898509) (lf 44531361898509)) (node (lf 104466222563498) (lf 1146892) (lf 104466222563498) (lf 104466222563498)) (node (lf 123709622509769) (lf 8707908156658962727000) (lf 123709622509769) (lf 123709622509769)) (lf 9150688575524852891828)) (node (node (lf 99517413499013) (lf 136353669906516) (lf 99517413499013) (lf 99517413499013)) (node (lf 126457260597382) (lf 130851816718356) (lf 126457260597382) (lf 126457260597382)) (lf 942181) (lf 139104597409980)) (node (node (lf 59926403915789) (lf 9150539918246993887276) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 7674728331454972461094) (lf 112713566560397) (lf 112713566560397)) (lf 132506789388489) (lf 3178821))) (node (node (node (lf 110512261111941) (lf 92368640737296) (lf 110512261111941) (lf 110512261111941)) (node (lf 135801968418967) (lf 7305793433487435923464) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510330671253) (lf 129754720993336) (lf 121510330671253) (lf 121510330671253)) (lf 132507057856721)) (node (node (lf 12013707411) (lf 139649520484396) (lf 12013707411) (lf 12013707411)) (node (lf 2072765) (lf 90169483231246) (lf 2072765) (lf 2072765)) (node (lf 1827037) (lf 134156257230956) (lf 1827037) (lf 1827037)) (lf 136905775440055)) (node (node (lf 127005875314855) (lf 105564391079976) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120437257) (lf 7969822184643240591382) (lf 44535120437257) (lf 44535120437257)) (lf 7852564549) (lf 3293443)) (node (node (lf 1433647) (lf 9298059832039456702516) (lf 1433647) (lf 1433647)) (node (lf 7449747527) (lf 118759604551736) (lf 7449747527) (lf 7449747527)) (lf 16040960235) (lf 3178841))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 11142328850567594819598) (lf 7822320312737077985344) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920488879407054918) (lf 135252279214136) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 1941613)) (node (node (lf 900812293645844612) (lf 7822176171160722800656) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9076653869361651925158) (lf 8781532959386884407304) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9002984002601856041108) (lf 7674737355146901635140) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 132507124957392)) (node (node (lf 945853788350218387) (lf 136351119769646) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4228309039) (lf 91268994875406) (lf 4228309039) (lf 4228309039)) (lf 1728715) (lf 140204310323415)) (node (node (lf 127005875298439) (lf 138550008840236) (lf 127005875298439) (lf 127005875298439)) (node (lf 48933703852041) (lf 108861718052886) (lf 48933703852041) (lf 48933703852041)) (lf 15638241477) (lf 3514795))) (node (node (node (lf 2483200005) (lf 3375473) (lf 2483200005) (lf 2483200005)) (node (lf 12148170899) (lf 7674485120582419595272) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 135253218738246) (lf 62128917192781) (lf 62128917192781)) (lf 132507057823949)) (node (node (lf 112709673787531) (lf 9150539902853831098384) (lf 112709673787531) (lf 112709673787531)) (node (lf 11511308765289750364200) (lf 114358336749576) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 135804653068487) (lf 129755526299716) (lf 135804653068487) (lf 135804653068487)) (lf 66528306044981)) (node (node (lf 118209782145171) (lf 136351656640566) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926223011896) (lf 7969885230639977381902) (lf 175926223011896) (lf 175926223011896)) (lf 1810637) (lf 66528440164409)) (node (node (lf 57728185999369) (lf 136352327729216) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668906181) (lf 1343524) (lf 128107668906181) (lf 128107668906181)) (lf 6912794663) (lf 3227941))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (node (lf 103916265447589) (lf 7969732104954111623176) (lf 103916265447589) (lf 103916265447589)) (node (lf 1080987069898653840) (lf 1900648) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 8523751535)) (node (node (lf 3154255887) (lf 2031736) (lf 3154255887) (lf 3154255887)) (node (lf 516157) (lf 82472767504396) (lf 516157) (lf 516157)) (node (lf 53332287332425) (lf 8707836094666878156880) (lf 53332287332425) (lf 53332287332425)) (lf 139104933028021)) (node (node (lf 15101075601) (lf 136352864600136) (lf 15101075601) (lf 15101075601)) (node (lf 1026937276696404100) (lf 91269397528596) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1585320401457348696) (lf 1121531563521933528)) (node (node (lf 1044936279962452104) (lf 7379562412976084877352) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13758980235) (lf 101166210285606) (lf 13758980235) (lf 13758980235)) (lf 66528037642313) (lf 3178809))) (node (node (node (lf 22541129293831) (lf 94567664025616) (lf 22541129293831) (lf 22541129293831)) (node (lf 34638307581975) (lf 127552476479496) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400632900) (lf 108863999754296) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1974385)) (node (node (lf 79724190736521) (lf 98967589650476) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107765) (lf 114358605185036) (lf 8389107765) (lf 8389107765)) (node (lf 136903762026697) (lf 130856380121176) (lf 136903762026697) (lf 136903762026697)) (lf 69827109511223)) (node (node (lf 1026919682362613892) (lf 138552827412566) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 48933166964805) (lf 90170020102166) (lf 48933166964805) (lf 48933166964805)) (lf 1990885) (lf 1720444884563640414)) (node (node (lf 95119232770189) (lf 8855446057362144362542) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 8707800042780114944038) (lf 121510062301325) (lf 121510062301325)) (lf 136905372803273) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 1138821) (lf 1138821)) (node (lf 105015105872015) (lf 8855392028460266979400) (lf 105015105872015) (lf 105015105872015)) (node (lf 6510223437) (lf 118760409858116) (lf 6510223437) (lf 6510223437)) (lf 68727060930605)) (node (node (lf 1006739467) (lf 9371702673355143708688) (lf 1006739467) (lf 1006739467)) (node (lf 9076653868811560468630) (lf 7674737322161552801800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254343) (lf 7969930296323065118788) (lf 65426915254343) (lf 65426915254343)) (lf 16577896691)) (node (node (lf 1243039680132456466) (lf 105565196386356) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 12953575599) (lf 114358739402766) (lf 12953575599) (lf 12953575599)) (lf 8389402717) (lf 9372063017957968363734)) (node (node (lf 1035927981128999046) (lf 105564793733166) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 119310502125765) (lf 8707836062781040951318) (lf 119310502125765) (lf 119310502125765)) (lf 15906676901) (lf 3293449))) (node (node (node (lf 10000343173) (lf 3506545) (lf 10000343173) (lf 10000343173)) (node (lf 16308920467) (lf 81372987424776) (lf 16308920467) (lf 16308920467)) (node (lf 53331750363153) (lf 129756331606096) (lf 53331750363153) (lf 53331750363153)) (lf 132507057627309)) (node (node (lf 9731940485) (lf 1376296) (lf 9731940485) (lf 9731940485)) (node (lf 106115288719529) (lf 8707908112678497615880) (lf 106115288719529) (lf 106115288719529)) (node (lf 8191327264458147414166) (lf 8560226107782356140102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 112434676557187077582389300)) (node (node (lf 117659959222418) (lf 112163071557696) (lf 117659959222418) (lf 117659959222418)) (node (lf 46734412161093) (lf 7969930266636251168782) (lf 46734412161093) (lf 46734412161093)) (lf 794719) (lf 66527500640313)) (node (node (lf 101716168335497) (lf 131955623329876) (lf 101716168335497) (lf 101716168335497)) (node (lf 119311039013001) (lf 8560181053094384680996) (lf 119311039013001) (lf 119311039013001)) (lf 15638257831) (lf 3211559))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9597689991) (lf 9597689991)) (node (lf 103915996881045) (lf 90169080578056) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150867) (lf 1949806) (lf 14430150867) (lf 14430150867)) (lf 140203907735787)) (node (node (lf 79174434898054) (lf 95668786282536) (lf 79174434898054) (lf 79174434898054)) (node (lf 1414164371881738282) (lf 101164465455116) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 12691900407449987498068) (lf 127557308317776) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 139104664461525)) (node (node (lf 24741763391493) (lf 117661435084876) (lf 24741763391493) (lf 24741763391493)) (node (lf 12027736550504451858438) (lf 1212436) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 15101321433) (lf 1121531562716496056)) (node (node (lf 15772000427) (lf 9298059825442386935848) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 118758396592166) (lf 44535388872717) (lf 44535388872717)) (lf 136905372803303) (lf 3350935))) (node (node (node (lf 9740061023700435124228) (lf 105562780467216) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 105015777091751) (lf 135249057988616) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 8560262128882793775160) (lf 117112149942421) (lf 117112149942421)) (lf 62129722695761)) (node (node (lf 9731940489) (lf 112161729380396) (lf 9731940489) (lf 9731940489)) (node (lf 1581245) (lf 81373390077966) (lf 1581245) (lf 1581245)) (node (lf 1117012018962530504) (lf 129757942218856) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 140204444672243)) (node (node (lf 30239724199943) (lf 138553498501216) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874311) (lf 114359276273686) (lf 57729796874311) (lf 57729796874311)) (lf 133056612319460) (lf 140204243271902)) (node (node (lf 130303739076749) (lf 9372062977818008420398) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 8707908129171172032550) (lf 130305886822541) (lf 130305886822541)) (lf 9150666052579048063176) (lf 3457357)))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 1204363) (lf 1204363)) (node (lf 855780147877691534) (lf 9372081028500401651824) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7583965257) (lf 134153572876356) (lf 7583965257) (lf 7583965257)) (lf 110016824868412175078228012)) (node (node (lf 11476787339) (lf 7822230214356251344912) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136309) (lf 8781541966586139164680) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441748167) (lf 9076734940747651481668) (lf 119311441748167) (lf 119311441748167)) (lf 16309182643)) (node (node (lf 14295408787) (lf 136351522422836) (lf 14295408787) (lf 14295408787)) (node (lf 17114325167) (lf 134149948997646) (lf 17114325167) (lf 17114325167)) (lf 15101305045) (lf 9372063017957162926262)) (node (node (lf 22542605918217) (lf 139650057355316) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 8707610890496253411364) (lf 128107132035271) (lf 128107132035271)) (lf 9003074085041038983332) (lf 3522833))) (node (node (node (lf 13221601413) (lf 3309941) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864357) (lf 7231799291609604079624) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178579145) (lf 1704016) (lf 132505178579145) (lf 132505178579145)) (lf 139104127393965)) (node (node (lf 13758505101) (lf 1490998) (lf 13758505101) (lf 13758505101)) (node (lf 136902151184565) (lf 8781713103371979554824) (lf 136902151184565) (lf 136902151184565)) (node (lf 9076798001593970114710) (lf 118760544075846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104933028083)) (node (node (lf 1548429) (lf 131954281152576) (lf 1548429) (lf 1548429)) (node (lf 117111747322053) (lf 114358739402766) (lf 117111747322053) (lf 117111747322053)) (lf 1040479) (lf 136905775554745)) (node (node (lf 128105521160357) (lf 136355548954736) (lf 128105521160357) (lf 128105521160357)) (node (lf 7969930299079227113608) (lf 8707836070477622345764) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16577781959) (lf 3391789))) (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759972) (lf 8707610875103090622472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 7674728341350577111096) (lf 14430134419) (lf 14430134419)) (lf 140203907735727)) (node (node (lf 95667109314694) (lf 109962437656616) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564851) (lf 118756651761676) (lf 1564851) (lf 1564851)) (node (lf 123709622509781) (lf 130855843250256) (lf 123709622509781) (lf 123709622509781)) (lf 9298276040563618513108)) (node (node (lf 99517413531813) (lf 139651667968076) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023044231) (lf 8707836061681529323540) (lf 127008023044231) (lf 127008023044231)) (lf 15101272273) (lf 1711436585662906428)) (node (node (lf 1053937981860438154) (lf 9297969755648862617644) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 130306155323595) (lf 135251071254566) (lf 130306155323595) (lf 130306155323595)) (lf 136904835915945) (lf 3506497))) (node (node (node (lf 110512261111943) (lf 136349106503696) (lf 110512261111943) (lf 110512261111943)) (node (lf 135802102669479) (lf 7674674271766769500168) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307415701) (lf 9003056044246666379320) (lf 119311307415701) (lf 119311307415701)) (lf 132507192107241)) (node (node (lf 1204243) (lf 131952938975276) (lf 1204243) (lf 1204243)) (node (lf 16980091061) (lf 9076473702282449567758) (lf 16980091061) (lf 16980091061)) (node (lf 761931) (lf 134155988795496) (lf 761931) (lf 761931)) (lf 140204444672215)) (node (node (lf 100617059377319) (lf 139654620758136) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259986953) (lf 135249997512726) (lf 57729259986953) (lf 57729259986953)) (lf 7047258181) (lf 1148553160883421374)) (node (node (lf 1062952877763674252) (lf 7527172400960118521908) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898132620) (lf 107764488110136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9150666052579047833768) (lf 3539279)))) (node (node (node (node (lf 2483101701) (lf 3211625) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664227982) (lf 76974940848136) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965201) (lf 118760544075846) (lf 7583965201) (lf 7583965201)) (lf 139104127639757)) (node (node (lf 42334217707533) (lf 9371765723749927010320) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737953542185) (lf 8707800026287440527368) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804250415303) (lf 118760409858116) (lf 135804250415303) (lf 135804250415303)) (lf 68727329415253)) (node (node (lf 954862087049461892) (lf 109963377180726) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1441187619047702584) (lf 7674674275065304383502) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 14832804045) (lf 66528440393817)) (node (node (lf 57727112241161) (lf 109964048269376) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 118758262374436) (lf 128106595147913) (lf 128106595147913)) (lf 7449927751) (lf 3162391))) (node (node (node (lf 1105927) (lf 3342711) (lf 1105927) (lf 1105927)) (node (lf 101716973740197) (lf 82472499068936) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178579089) (lf 135254426697816) (lf 132505178579089) (lf 132505178579089)) (lf 9298226494919463764140)) (node (node (lf 112711552835717) (lf 1736788) (lf 112711552835717) (lf 112711552835717)) (node (lf 1116998273120780468) (lf 134149546344456) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 66526426882133) (lf 130855172161606) (lf 66526426882133) (lf 66526426882133)) (lf 139104664576181)) (node (node (lf 120958896734348) (lf 112163608428616) (lf 120958896734348) (lf 120958896734348)) (node (lf 125908377247941) (lf 118756785979406) (lf 125908377247941) (lf 125908377247941)) (lf 139653010940118) (lf 136905641238745)) (node (node (lf 1044936279962468516) (lf 139654889193596) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8560262142083443753096) (lf 127554355527716) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1908841) (lf 3359023))) (node (node (node (lf 13355901063) (lf 3473791) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424645268) (lf 107761266884616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327403610181) (lf 7969885253729721565240) (lf 64327403610181) (lf 64327403610181)) (lf 1080995317913796782)) (node (node (lf 44531361898505) (lf 136350717116456) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362575925) (lf 101164465455116) (lf 4362575925) (lf 4362575925)) (node (lf 136904298930391) (lf 9003056061838852423768) (lf 136904298930391) (lf 136904298930391)) (lf 9298262528114529304756)) (node (node (lf 125906229502117) (lf 138552693194836) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789254) (lf 135249863294996) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 942183) (lf 139104597278908)) (node (node (lf 11068532865973856059428) (lf 6715425586424339398702) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130305886871693) (lf 107763280150566) (lf 130305886871693) (lf 130305886871693)) (lf 132506789388457) (lf 3195205))) (node (node (node (lf 110512261177481) (lf 112159850332176) (lf 110512261177481) (lf 110512261177481)) (node (lf 105015642742935) (lf 7674728314962298044424) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 130854232637496) (lf 134704470204565) (lf 134704470204565)) (lf 1085498367919587536)) (node (node (lf 14161191059) (lf 98967723868206) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 8560027918612425900046) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 135255768875116) (lf 1810643) (lf 1810643)) (lf 136905775308983)) (node (node (lf 127004935774343) (lf 131952670539816) (lf 127004935774343) (lf 127004935774343)) (node (lf 57730333745221) (lf 9076626829067826954262) (lf 57730333745221) (lf 57730333745221)) (lf 7852564517) (lf 3318163)) (node (node (lf 61026049777679) (lf 9371846808334429126708) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436399631) (lf 127555697705016) (lf 5436399631) (lf 5436399631)) (lf 15906726091) (lf 3211609))))) (node (node (node (node (node (lf 155655) (lf 3375457) (lf 155655) (lf 155655)) (node (lf 96218744414351) (lf 9298059838636526469184) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920488879407054862) (lf 1507384) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 68727060930667)) (node (node (lf 900812294115631238) (lf 8855193839290336739344) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 9076653869361651925142) (lf 9002893888271801679880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 7969885260326791331908) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132506990739664)) (node (node (lf 1220629) (lf 138550143057966) (lf 1220629) (lf 1220629)) (node (lf 8523341879) (lf 101164599672846) (lf 8523341879) (lf 8523341879)) (lf 122060556353738) (lf 140204310323383)) (node (node (lf 819750800968704134) (lf 139649520484396) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57729796874249) (lf 8560226081394077073430) (lf 57729796874249) (lf 57729796874249)) (lf 15638241445) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3408241) (lf 4630683653) (lf 4630683653)) (node (lf 16308936883) (lf 8559928836122088685576) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395921) (lf 1622086) (lf 53331750395921) (lf 53331750395921)) (lf 132507057823917)) (node (node (lf 11610988683) (lf 9298113855443775946768) (lf 11610988683) (lf 11610988683)) (node (lf 106115288719541) (lf 8560262102494514708488) (lf 106115288719541) (lf 106115288719541)) (node (lf 122609976533143) (lf 134153572876356) (lf 122609976533143) (lf 122609976533143)) (lf 66528305913909)) (node (node (lf 118209782145159) (lf 138550679928886) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575609) (lf 8560181040999756775438) (lf 12953575609) (lf 12953575609)) (lf 2072797) (lf 66528306077785)) (node (node (lf 101716168335525) (lf 117661166649416) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502109321) (lf 101166076067876) (lf 119310502109321) (lf 119310502109321)) (lf 16040927463) (lf 3260709))) (node (node (node (lf 2617368583) (lf 3375485) (lf 2617368583) (lf 2617368583)) (node (lf 101716973625493) (lf 8707601867903835865096) (lf 101716973625493) (lf 101716973625493)) (node (lf 1080987069898621072) (lf 130857722298476) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 69826572574767)) (node (node (lf 96216999387275) (lf 2064508) (lf 96216999387275) (lf 96216999387275)) (node (lf 499755) (lf 90169349013516) (lf 499755) (lf 499755)) (node (lf 66526963769429) (lf 118761215164496) (lf 66526963769429) (lf 66526963769429)) (lf 136905641205973)) (node (node (lf 15033958544) (lf 138551887888456) (lf 15033958544) (lf 15033958544)) (node (lf 1026937276964839556) (lf 108861583835156) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1585320401457348688) (lf 1121531563521933496)) (node (node (lf 3154485291) (lf 7527172394363048755240) (lf 3154485291) (lf 3154485291)) (node (lf 15772246155) (lf 107763280150566) (lf 15772246155) (lf 15772246155)) (lf 66528037642281) (lf 3211577))) (node (node (node (lf 40133315338247) (lf 95667175669776) (lf 40133315338247) (lf 40133315338247)) (node (lf 65424633159703) (lf 129751499767816) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 8560226100085774745656) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 62129856946281)) (node (node (lf 9731956877) (lf 100067101294636) (lf 9731956877) (lf 9731956877)) (node (lf 8389107757) (lf 8707836057283482812428) (lf 8389107757) (lf 8389107757)) (node (lf 136904298930377) (lf 9076897081329353392216) (lf 136904298930377) (lf 136904298930377)) (lf 66528440148023)) (node (node (lf 1026919682631049348) (lf 139652339056726) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259987013) (lf 101165136543766) (lf 57729259987013) (lf 57729259987013)) (lf 1925351) (lf 1720444884563640382)) (node (node (lf 130303739125925) (lf 9150593962542034059310) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 114360350015526) (lf 130306155323533) (lf 130306155323533)) (lf 136905372803241) (lf 3260743)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 131404458746023) (lf 9298113888429124780108) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583965261) (lf 127556503011396) (lf 7583965261) (lf 7583965261)) (lf 62129722466349)) (node (node (lf 9597722763) (lf 6641602564839673528336) (lf 9597722763) (lf 9597722763)) (node (lf 1515577) (lf 7969885227341442498568) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 8560226106682844512324) (lf 48934106488855) (lf 48934106488855)) (lf 16443662547)) (node (node (lf 10182981059645083369476) (lf 109963242962996) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 17114341567) (lf 118756785979406) (lf 17114341567) (lf 17114341567)) (lf 6241820749) (lf 9372063017957968363702)) (node (node (lf 1035927981531652230) (lf 131953073193006) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595147973) (lf 118757322850326) (lf 128106595147973) (lf 128106595147973)) (lf 16443547845) (lf 3244301))) (node (node (node (lf 11074084997) (lf 3539313) (lf 11074084997) (lf 11074084997)) (node (lf 1089971177462849682) (lf 8707529810309797806088) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 62127843385361) (lf 130855843250256) (lf 62127843385361) (lf 62127843385361)) (lf 139104127590605)) (node (node (lf 95117487743109) (lf 1409068) (lf 95117487743109) (lf 95117487743109)) (node (lf 136902151184567) (lf 9003056017858387312648) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798002144061571222) (lf 8707800060372300988486) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 112434676557187077582258228)) (node (node (lf 117659959222406) (lf 116561118134336) (lf 117659959222406) (lf 117659959222406)) (node (lf 11953940561512800755716) (lf 8560226076996030562318) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 8523620447) (lf 13872496543863466164312)) (node (node (lf 128105521160359) (lf 138552693194836) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035209) (lf 9076689887159191650340) (lf 128107132035209) (lf 128107132035209)) (lf 16577847527) (lf 3260711))) (node (node (node (lf 10134560903) (lf 3473789) (lf 10134560903) (lf 10134560903)) (node (lf 134702859460773) (lf 91268592222216) (lf 134702859460773) (lf 134702859460773)) (node (lf 16309199059) (lf 1998964) (lf 16309199059) (lf 16309199059)) (lf 132507192090799)) (node (node (lf 783705509597364358) (lf 98967321215016) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1564861) (lf 107761535320076) (lf 1564861) (lf 1564861)) (node (lf 12691900403601495457864) (lf 8781713142954398154832) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 139104664461493)) (node (node (lf 10773348923201055662084) (lf 131955086458956) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 127008023060679) (lf 108861583835156) (lf 127008023060679) (lf 127008023060679)) (lf 15101321425) (lf 1121530463204868280)) (node (node (lf 11745452171) (lf 9371846801737359360040) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 127554489745446) (lf 59928551661581) (lf 59928551661581)) (lf 132506789404873) (lf 3375425))) (node (node (node (lf 9740205152082650513412) (lf 117657408552976) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015777091735) (lf 1114120) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470319253) (lf 9002983986652628320312) (lf 134704470319253) (lf 134704470319253)) (lf 1657386792662171728)) (node (node (lf 114908697043081) (lf 116559775957036) (lf 114908697043081) (lf 114908697043081)) (node (lf 16980123837) (lf 82472901722126) (lf 16980123837) (lf 16980123837)) (node (lf 1117015867454570696) (lf 9076870068527682142312) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905775538391)) (node (node (lf 10847144907794660253702) (lf 136355548954736) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 44535120453641) (lf 118757322850326) (lf 44535120453641) (lf 44535120453641)) (lf 1876069) (lf 140204243271870)) (node (node (lf 846771849111306380) (lf 7379517383576880857140) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854109071898132676) (lf 127554489745446) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9150666052579048063144) (lf 3539277)))) (node (node (node (node (lf 80273610948740) (lf 3195235) (lf 80273610948740) (lf 80273610948740)) (node (lf 1071961176664260774) (lf 76974940848136) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436416017) (lf 135253084520516) (lf 5436416017) (lf 5436416017)) (lf 139104396091627)) (node (node (lf 13624270987) (lf 9150395787665754980368) (lf 13624270987) (lf 13624270987)) (node (lf 35737953558569) (lf 108860778528776) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415315) (lf 114362363281476) (lf 135804250415315) (lf 135804250415315)) (lf 1108019665060905138)) (node (node (lf 12147925125) (lf 138550545711156) (lf 12147925125) (lf 12147925125)) (node (lf 1144019871287656622) (lf 135249460641806) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 15101305037) (lf 9372058511608756486326)) (node (node (lf 57727112241189) (lf 117659958689846) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614601) (lf 91270471270436) (lf 114912455614601) (lf 114912455614601)) (lf 1892455) (lf 3195157))) (node (node (node (lf 11074183301) (lf 3211639) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864341) (lf 7674521149379438624776) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912724066449) (lf 127557845188696) (lf 114912724066449) (lf 114912724066449)) (lf 9298240007368016167116)) (node (node (lf 112711552868493) (lf 1572928) (lf 112711552868493) (lf 112711552868493)) (node (lf 136901614280873) (lf 9003074032256896827400) (lf 136901614280873) (lf 136901614280873)) (node (lf 1777753) (lf 8707908146763358076998) (lf 1777753) (lf 1777753)) (lf 136905641320661)) (node (node (lf 1810573) (lf 136352327729216) (lf 1810573) (lf 1810573)) (node (lf 125907840344261) (lf 8560262105793049591822) (lf 125907840344261) (lf 125907840344261)) (lf 15101321431) (lf 136905775456473)) (node (node (lf 128104447385737) (lf 139654083887216) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560226109437932765320) (lf 9076770951952484466724) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577781927) (lf 3457325))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759956) (lf 8781397851398063046664) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309182611) (lf 8560172056890246201400) (lf 16309182611) (lf 16309182611)) (lf 140203773485231)) (node (node (lf 1187857) (lf 116559507521576) (lf 1187857) (lf 1187857)) (node (lf 1564843) (lf 134149814779916) (lf 1564843) (lf 1564843)) (node (lf 119311441764553) (lf 134154378182736) (lf 119311441764553) (lf 119311441764553)) (lf 9298276040563618513076)) (node (node (lf 95119098552453) (lf 117661971955796) (lf 95119098552453) (lf 95119098552453)) (node (lf 126458200129735) (lf 118757188632596) (lf 126458200129735) (lf 126458200129735)) (lf 1013431976714764496) (lf 1711436585126035516)) (node (node (lf 1417261) (lf 7379562415175108132908) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1359910) (lf 114912724082829) (lf 114912724082829)) (lf 128108608430249) (lf 3522881))) (node (node (node (lf 92918464454789) (lf 138548129792016) (lf 92918464454789) (lf 92918464454789)) (node (lf 100617327796375) (lf 8560117987306438590472) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771093) (lf 9076843020541638803512) (lf 134704738771093) (lf 134704738771093)) (lf 132507192107217)) (node (node (lf 1543675923) (lf 136350985551916) (lf 1543675923) (lf 1543675923)) (node (lf 1548461) (lf 82472901722126) (lf 1548461) (lf 1548461)) (node (lf 778315) (lf 135255500439656) (lf 778315) (lf 778315)) (lf 140204444672183)) (node (node (lf 96218610196615) (lf 139654889193596) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933703852101) (lf 1228822) (lf 48933703852101) (lf 48933703852101)) (lf 7047258149) (lf 3187075)) (node (node (lf 8707709974640019669132) (lf 7822320306140008218676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 108863999754296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9150666052578913616040) (lf 3391829)))) (node (node (node (node (lf 4630585349) (lf 3195245) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 6051171642093026263048) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395977) (lf 127556637229126) (lf 53331750395977) (lf 53331750395977)) (lf 139104127639725)) (node (node (lf 9887797121270128132100) (lf 7527172381168909221904) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 66524816023605) (lf 8781587002582412951560) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311441649815) (lf 8707908145663846449220) (lf 119311441649815) (lf 119311441649815)) (lf 68727329415221)) (node (node (lf 1252047979033059346) (lf 112162400469046) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1441187619047702584) (lf 8781478919489890746382) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16980353237) (lf 66528440393785)) (node (node (lf 31338833158153) (lf 116561118134336) (lf 31338833158153) (lf 31338833158153)) (node (lf 119311039013061) (lf 127554355527716) (lf 119311039013061) (lf 119311039013061)) (lf 7449927719) (lf 3277079))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 134702591025331) (lf 90169080578056) (lf 134702591025331) (lf 134702591025331)) (node (lf 132506252353737) (lf 1769560) (lf 132506252353737) (lf 132506252353737)) (lf 1957999)) (node (node (lf 13758734477) (lf 1753174) (lf 13758734477) (lf 13758734477)) (node (lf 1116994424628740264) (lf 135249057988616) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 53332287348809) (lf 134153707094086) (lf 53332287348809) (lf 53332287348809)) (lf 134706483601589)) (node (node (lf 1581201) (lf 116561655005256) (lf 1581201) (lf 1581201)) (node (lf 1026937276964864197) (lf 127552879132686) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1843297) (lf 136905641238713)) (node (node (lf 1044928033423917192) (lf 7379472340983537303592) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 630859) (lf 129753378816036) (lf 630859) (lf 630859)) (lf 66528037642343) (lf 3522863))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 108860778528776) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 8560181064089500958776) (lf 48933972254741) (lf 48933972254741)) (lf 1144046262788374702)) (node (node (lf 44531361882121) (lf 138549740404776) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362575917) (lf 108861046964236) (lf 4362575917) (lf 4362575917)) (node (lf 136903762043081) (lf 9076843038133824847960) (lf 136903762043081) (lf 136903762043081)) (lf 9298276040562678857908)) (node (node (lf 810742502202318980) (lf 139652204838996) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 126458200121478) (lf 7305649325995941199894) (lf 126458200121478) (lf 126458200121478)) (lf 1594336947366314084) (lf 139104060407996)) (node (node (lf 11068532857727317475340) (lf 9150503890549486485550) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510062301381) (lf 8560181054193896308774) (lf 121510062301381) (lf 121510062301381)) (lf 136904835899593) (lf 3260741))) (node (node (node (lf 756683911430455428) (lf 136349106503696) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 135802505322663) (lf 7969876220142187741192) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406084) (lf 9076897063737167347768) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132507124990184)) (node (node (lf 12013723795) (lf 105564793733166) (lf 12013723795) (lf 12013723795)) (node (lf 4362592311) (lf 90169483231246) (lf 4362592311) (lf 4362592311)) (node (lf 1810635) (lf 134156391448686) (lf 1810635) (lf 1810635)) (lf 140204310421719)) (node (node (lf 100617059360903) (lf 138549740404776) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166948361) (lf 7674728322658879438870) (lf 48933166948361) (lf 48933166948361)) (lf 6778560549) (lf 3416479)) (node (node (lf 11142328850567594852390) (lf 9298122882434240004148) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7449747471) (lf 129754720993336) (lf 7449747471) (lf 7449747471)) (lf 16040943819) (lf 3277145))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3408225) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 131403384971431) (lf 9371846814931498893376) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920488879407022094) (lf 108864805060676) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 68726792478797)) (node (node (lf 900812294115631236) (lf 9150341744470226436112) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 9076626847213796245654) (lf 9076680864566774104072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834291348) (lf 8560181070686570725444) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1990771)) (node (node (lf 1243022085866012676) (lf 139649654702126) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8523341871) (lf 107761669537806) (lf 8523341871) (lf 8523341871)) (lf 6510321749) (lf 140204310192311)) (node (node (lf 1035927981531660455) (lf 98967723868206) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57730333745161) (lf 8707800033984021921814) (lf 57730333745161) (lf 57730333745161)) (lf 16443613413) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 12282388627) (lf 8707502788712033533960) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418129) (lf 118761215164496) (lf 62127843418129) (lf 62127843418129)) (lf 139104396091597)) (node (node (lf 13758472331) (lf 9298275985030361579536) (lf 13758472331) (lf 13758472331)) (node (lf 101717107974313) (lf 8707836055084459556872) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116066455) (lf 135253084520516) (lf 135804116066455) (lf 135804116066455)) (lf 68727329169461)) (node (node (lf 100065692762246) (lf 139650191573046) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115624304824) (lf 9076689875064563744782) (lf 106115624304824) (lf 106115624304824)) (lf 1826911) (lf 66528306077753)) (node (node (lf 92919941079177) (lf 116561923440716) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 107763145932836) (lf 128106595131529) (lf 128106595131529)) (lf 16577798375) (lf 3309861))) (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (node (lf 134702591025317) (lf 8781388844198808289288) (lf 134702591025317) (lf 134702591025317)) (node (lf 8855446076609772716176) (lf 1933420) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 7584210991)) (node (node (lf 96216999387271) (lf 2080894) (lf 96216999387271) (lf 96216999387271)) (node (lf 516147) (lf 90169349013516) (lf 516147) (lf 516147)) (node (lf 66526426865737) (lf 8707908152260916215888) (lf 66526426865737) (lf 66526426865737)) (lf 136905641205941)) (node (node (lf 1351717) (lf 139651399532616) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 114359142055956) (lf 1630279) (lf 1630279)) (lf 1585320401457315920) (lf 1121531563521802424)) (node (node (lf 11745468587) (lf 7822320299542938452008) (lf 11745468587) (lf 11745468587)) (node (lf 128656552321162) (lf 108862791794726) (lf 128656552321162) (lf 128656552321162)) (lf 108807751488355205487820840) (lf 3391803))) (node (node (node (lf 40133315338245) (lf 98965710602256) (lf 40133315338245) (lf 40133315338245)) (node (lf 101717107957927) (lf 130851011411976) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307530389) (lf 8781587028970692018232) (lf 119311307530389) (lf 119311307530389)) (lf 62129856946257)) (node (node (lf 9731956873) (lf 105564659515436) (lf 9731956873) (lf 9731956873)) (node (lf 12953559221) (lf 118756651761676) (lf 12953559221) (lf 12953559221)) (node (lf 1008925627905638600) (lf 134154915053656) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 69826975031351)) (node (node (lf 1368103) (lf 131956428636256) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 107762206408726) (lf 40136939708425) (lf 40136939708425)) (lf 1990887) (lf 1720444884563509310)) (node (node (lf 130303739125901) (lf 9371954891426951331886) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629957) (lf 8707836071577133973542) (lf 130306960629957) (lf 130306960629957)) (lf 132506789159081) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 131403384938639) (lf 9298239993616737894484) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448785) (lf 129755526299716) (lf 5436448785) (lf 5436448785)) (lf 68726792233005)) (node (node (lf 11476770955) (lf 8855220860888101011472) (lf 11476770955) (lf 11476770955)) (node (lf 35737953558581) (lf 8560181037701221892104) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426915254295) (lf 8707800059272789360708) (lf 65426915254295) (lf 65426915254295)) (lf 16443662515)) (node (node (lf 1243039680132456452) (lf 116560312827956) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 12819292335) (lf 127552879132686) (lf 12819292335) (lf 12819292335)) (lf 8389369941) (lf 9372063017957968232630)) (node (node (lf 1384489) (lf 136351119769646) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 91270471270436) (lf 110514274869385) (lf 110514274869385)) (lf 16443547813) (lf 3457297))) (node (node (node (lf 13221568645) (lf 3195253) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 81372987424776) (lf 1482805) (lf 1482805)) (node (lf 62128917192721) (lf 134154378182736) (lf 62128917192721) (lf 62128917192721)) (lf 139104127590573)) (node (node (lf 112709673787525) (lf 1425454) (lf 112709673787525) (lf 112709673787525)) (node (lf 136901614297257) (lf 9076842994153359736840) (lf 136901614297257) (lf 136901614297257)) (node (lf 9076770979996205891734) (lf 114362497499206) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 112434528969722038816768052)) (node (node (lf 1220749) (lf 117660629778496) (lf 1220749) (lf 1220749)) (node (lf 11953940565910847266820) (lf 8707800029585975410702) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 778327) (lf 13872496543863466033208)) (node (node (lf 128104447402121) (lf 138552827412566) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906121) (lf 108862657576996) (lf 128107668906121) (lf 128107668906121)) (lf 16040911047) (lf 3309863))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 134702322458773) (lf 7305658325498614562824) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 2015350) (lf 14295916691) (lf 14295916691)) (lf 140203907735783)) (node (node (lf 95667176464522) (lf 100066832859176) (lf 95667176464522) (lf 95667176464522)) (node (lf 1548467) (lf 108861046964236) (lf 1548467) (lf 1548467)) (node (lf 12691900407449987498056) (lf 9003074071839315427408) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 139104664330421)) (node (node (lf 10773348927599102173188) (lf 136353133035596) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 118210990497927) (lf 8707800032884510294036) (lf 118210990497927) (lf 118210990497927)) (lf 15101305049) (lf 2072701)) (node (node (lf 15772016811) (lf 7822338313941447966760) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947084) (lf 129753513033766) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132506789404841) (lf 3408193))) (node (node (node (lf 92918464454791) (lf 123154966773776) (lf 92918464454791) (lf 92918464454791)) (node (lf 135802505339063) (lf 7231952413996934955016) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510599237781) (lf 9076770962947600744504) (lf 121510599237781) (lf 121510599237781)) (lf 1657386792662138960)) (node (node (lf 14026940553) (lf 117659287601196) (lf 14026940553) (lf 14026940553)) (node (lf 12685058221) (lf 7305586271203111387150) (lf 12685058221) (lf 12685058221)) (node (lf 1117015867454554312) (lf 130857453863016) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 136905775538359)) (node (node (lf 10847144912192706764806) (lf 138554572243056) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 57730333745223) (lf 129752439291926) (lf 57730333745223) (lf 57730333745223)) (lf 7315726437) (lf 140204243140798)) (node (node (lf 1062952877763674276) (lf 9297978767246163886132) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8117504253868195217548) (lf 129753513033766) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8855486620552901755048) (lf 3359055)))) (node (node (node (node (lf 1089541) (lf 3342691) (lf 1089541) (lf 1089541)) (node (lf 1071952929991475342) (lf 7674476113383164837896) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7584096337) (lf 1605700) (lf 7584096337) (lf 7584096337)) (lf 132507057873101)) (node (node (lf 909820592747806859) (lf 9297969740255699828752) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 66524816023607) (lf 7969930263337716285448) (lf 66524816023607) (lf 66524816023607)) (node (lf 119311441748119) (lf 8560262135479863541828) (lf 119311441748119) (lf 119311441748119)) (lf 2007157)) (node (node (lf 14295408773) (lf 139650057355316) (lf 14295408773) (lf 14295408773)) (node (lf 1581121) (lf 1163278) (lf 1581121) (lf 1581121)) (lf 16980386013) (lf 2039929)) (node (node (lf 31338833174537) (lf 136351656640566) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668906183) (lf 101166076067876) (lf 128107668906183) (lf 128107668906183)) (lf 7986815079) (lf 3277077))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 64324987297813) (lf 8559964864919107715080) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353741) (lf 129756868477016) (lf 132506252353741) (lf 132506252353741)) (lf 9298240007368016167084)) (node (node (lf 11610988677) (lf 1638472) (lf 11610988677) (lf 11610988677)) (node (lf 136902151184553) (lf 129751499767816) (lf 136902151184553) (lf 136902151184553)) (node (lf 53332287348821) (lf 127556637229126) (lf 53332287348821) (lf 53332287348821)) (lf 136905641320629)) (node (node (lf 1810621) (lf 138551351017536) (lf 1810621) (lf 1810621)) (node (lf 112713432342661) (lf 8707836058382994440206) (lf 112713432342661) (lf 112713432342661)) (lf 17114603743) (lf 136905775456441)) (node (node (lf 128105521160329) (lf 138555109113976) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262138234951729288) (lf 118758262374436) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15503777959) (lf 3506477))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 9002839869819446395028) (lf 91268592222216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1089988771796639890) (lf 107764488110136) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 140203773452463)) (node (node (lf 9346855575561) (lf 117659019165736) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466539) (lf 135249326424076) (lf 1466539) (lf 1466539)) (node (lf 136903762043093) (lf 135253889826896) (lf 136903762043093) (lf 136903762043093)) (lf 9298276040563618382004)) (node (node (lf 125905692598437) (lf 131955623329876) (lf 125905692598437) (lf 125905692598437)) (node (lf 117661167575174) (lf 127553281785876) (lf 117661167575174) (lf 117661167575174)) (lf 843877) (lf 139104597410012)) (node (node (lf 59926403964965) (lf 7822338316140471222316) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871749) (lf 101166210285606) (lf 130305886871749) (lf 130305886871749)) (lf 136905372803301) (lf 3547567))) (node (node (node (lf 110510650499205) (lf 139647641436176) (lf 110510650499205) (lf 110510650499205)) (node (lf 135801968418983) (lf 101164197019656) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206597) (lf 127555697705016) (lf 134705007206597) (lf 134705007206597)) (lf 132507192074449)) (node (node (lf 10134659219) (lf 138550008840236) (lf 10134659219) (lf 10134659219)) (node (lf 16980091053) (lf 6125057700878335901710) (lf 16980091053) (lf 16980091053)) (node (lf 1558297154291384394) (lf 130857722298476) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 136905775440087)) (node (node (lf 127005338443943) (lf 94569274638376) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874309) (lf 7305739397988488773654) (lf 57729796874309) (lf 57729796874309)) (lf 7315693605) (lf 3219847)) (node (node (lf 1062952877763625100) (lf 7896107282434980642868) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898083468) (lf 114361557975096) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7449976939) (lf 3424597)))) (node (node (node (node (lf 2483134469) (lf 3244397) (lf 2483134469) (lf 2483134469)) (node (lf 3691421747) (lf 6124958618387998687240) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 129755660517446) (lf 62127843418185) (lf 62127843418185)) (lf 130307900154029)) (node (node (lf 9731940491) (lf 8855337954478412857360) (lf 9731940491) (lf 9731940491)) (node (lf 66524279119913) (lf 9002947931467330224136) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116164807) (lf 9076843027138708570180) (lf 135804116164807) (lf 135804116164807)) (lf 68727597867093)) (node (node (lf 10256777044238822162438) (lf 116560447045686) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 175926223028284) (lf 101164599672846) (lf 175926223028284) (lf 175926223028284)) (lf 1810645) (lf 66528440295513)) (node (node (lf 57728185999397) (lf 117660629778496) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035269) (lf 129753378816036) (lf 128107132035269) (lf 128107132035269)) (lf 7986798663) (lf 3178789))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1543577607) (lf 1543577607)) (node (lf 99517816152213) (lf 6789140484234552836104) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229187940496) (lf 129757942218856) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 69826572574827)) (node (node (lf 7527046280383705464964) (lf 1835104) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1116998273120780456) (lf 78074720927756) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 66526963769431) (lf 135253218738246) (lf 66526963769431) (lf 66526963769431)) (lf 139104933028069)) (node (node (lf 1843345) (lf 117661166649416) (lf 1843345) (lf 1843345)) (node (lf 954875284611965060) (lf 135249460641806) (lf 954875284611965060) (lf 954875284611965060)) (lf 12986944728738600517712) (lf 136905641107641)) (node (node (lf 8560118005452542083208) (lf 7379508369780556333096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 876619) (lf 130852890460196) (lf 876619) (lf 876619)) (lf 62129454243913) (lf 3391797))) (node (node (node (lf 7305658333200028598407) (lf 1179664) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339772698647) (lf 114358336749576) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610133) (lf 8781541992974418231352) (lf 64327403610133) (lf 64327403610133)) (lf 1144046262788341934)) (node (node (lf 1225023080250851340) (lf 139649252048936) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8389140541) (lf 7969930265536739541004) (lf 8389140541) (lf 8389140541)) (node (lf 123709622493385) (lf 127557845188696) (lf 123709622493385) (lf 123709622493385)) (lf 2023543)) (node (node (lf 1026919682631073957) (lf 131955757547606) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1646665) (lf 7969732112650693017622) (lf 1646665) (lf 1646665)) (lf 1892581) (lf 1139544861982818492)) (node (node (lf 11068532865973856059404) (lf 9150539919346505515054) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306155323589) (lf 108862791794726) (lf 130306155323589) (lf 130306155323589)) (lf 136904835899561) (lf 3293509))) (node (node (node (lf 900799099506311300) (lf 139647641436176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 135801968320663) (lf 8560172030501967134728) (lf 135801968320663) (lf 135801968320663)) (node (lf 8117540287063797563540) (lf 134152767569976) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1085498367919587536)) (node (node (lf 14161207443) (lf 112161863598126) (lf 14161207443) (lf 14161207443)) (node (lf 4362592303) (lf 91268994875406) (lf 4362592303) (lf 4362592303)) (node (lf 1827027) (lf 135256305746036) (lf 1827027) (lf 1827027)) (lf 140204310421687)) (node (node (lf 127005875364007) (lf 105564659515436) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 8560172038198548529174) (lf 57729259970569) (lf 57729259970569)) (lf 15906709733) (lf 3449251)) (node (node (lf 11142328842320922066958) (lf 7379562420672666271798) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7449698319) (lf 130854232637496) (lf 7449698319) (lf 7449698319)) (lf 16040943787) (lf 3342681))))))
set_option maxRecDepth 524288 in
private def p24339 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc443b7412b825a00440954dfb8dea11a26fcc29b0db937de018815c9beb0a4414d89188dbb244c150890a8daf1b742b186d69be710c428a83f69be3144404d8db50c1e077c42687b590521ed23dcc7d70f7137be0e282009bdb16440b2446b88d614126f5c68b0da909be137826905b137a62c881650222046400a80a70689379e45a88b1051e22ca6f2c30f05012cc620d80c30c8e2cc26f1c01f03b205326f0c0f70235377e08c82548e27023405f470f8e1e159c3894ddd8b6a06326edc30b1ad5376628985150689375e37286e1124d37562268694905f210c4174dd3811a032a672c1c9002931f6130816e8e571cac393872518dd1cae63e872b19c93746024834a9b9f1e94418c821106131ae11082d8914b1c7438d8c6a912f16c42b548938cba1e1a425c0ff092e115a352c6a5112e1a7c44946a58d421a9445247a18f4220fe42187889033197440c47f7838e084a231c463109620fc3fb4dcd874a372e01783429b930e8c2f54dc78b4a17b2423cd5502a11df6423877d100e150a41ec72f0eff1dfc41e4dc585be1d423f0c8410fc1370e026807e9b8316942f5468d8d1a14123d4c2a30f5221043e14dbf8d9e1d6a6d8cdb10a8536f628d833307dd36ee29c87070edd36e62f184330d0930b617f8c2c9b6f1b2c35c856a9b6b0b9430787549b6715146d8c31f1b5f203440787d29b5b1d742fc8da09b5714dc6d44d0f8a2218246874da9861a1dc26d3c5210eb9369620b8da38c86334a6d0c75b0eba1a2c2c3856a810f00b42c782470362058a042c087001202126cfc037067d367600980110195366e2fe83c69687016c5a14d998dd61dbc27f86949b2f15146c4c76917a734244024b43894e16cc1ae479986261dca3bdc583067911de13881ad031511a6188876c872311d427441318f4e041c3bd87988003000401f8b7480c711a423b8504800301040218001178e0004021803d161200ec06a8063026104de0498205019104c6067885b02e622aa000c0dd008204dc0008bc880cb14640a24001826e010401e8aff026e0354020803b1af60e440658d79002604a425284a7094214145e58bcd17a61c7c01d80d50196004c0948489026e0194020803d02622d0c0008d889b2b08a416c4d938a360fca6c8c6c90e91363e11082829b0f00dc08d4c2d85be0c7a3bbcd7f0f8904de09b85b701ba018c06a803d00762c2c6168c090eee0d641c6838b019e309c1388bf718521cac13f81730e96236a616c0dd007a04dc58580d5019e0ca406e803d026e2c2c2db806300ca018401d820f04161ddc138827f02e62fdc61888d3185a361c1cb86829b0f309c1dd87230bc6236a616cc2d11b20d7425286430ee6237a3bbc13701ba00f401d8d868aa30b74682413781aa00f401d81370eee15445834777807a04dc2db806300ca00ec1ac835d094e1ddc58a41378b6e035401d80cf1af20d74102820b094a1284282885b04ea04da6c6c44b0a0915461c4835906ae157c2b284a50942154428283d1078e002c1a045518aa20f7421f4d8b871a353a6c4cbc515fe0e240658d7906b20d5c005855f094a12841a083430a3614126c3c0d510b62c2a6c2c1c703d920ce3bd88329b07164401c8340899b200c3ef400188ba001400084cc9b031fec6bfc8430f4104de09b82d89afb0a3c4664391893a0e441ab4d7b8726353e2d483589627117449e4aeb81f20b623bbc00107220e4c5868b0f0ae6165c6a7871f0136172440d87770f421f6c0a6832f15f2116422e845b15d62c4c07b8795806a093c08d44cd899a04263fd88430f2a04223fec8210ff935e604a80ca9aef055400a485b8196004c09347f190b61fc26bac5f90cb1353e38f85971a9d35ce2db83589ae316d40c54d6f81ee049a6b6c117022600526b5c1c7043135a628d847e9acf355c2a24d658b6e0d726b1c5b70319215628a843107dd20de0e3862903e51e3641b878c8fdf21543f7479790421e5a40fc837103d358634586d29abf14541f74d5d8a2e0bcc3ae4d5b90861f6a6acc5b703151ece42487b29aaf34344034d558fbe200c3d34d5385d234c26a8c2b70bd21d2a6a7c0010ae60cb42e487db1086206a6a6c6a105c61d4a6a5c5c502922e726a4c5f90c6d209e413866c8f831f0441f884a9a8f16b432c4d45838e08526a1c5a70bd51c360e3863102ae07ba2fac55f0e1917ce2f9855f0be935062b385690cb134fe2af85610cb134f62d6870c90a719bc413c85310aa208a3c0c781104d34ee68488449a7314cc32187629a6f0a2c69ac2d7043934ce29983010c8634be697831c9a63071c0f94d2f9a021da2682c6431a0934b63d488410fb134ae1e185049a530bdc319875e9a4f17143374d258016032a691c05301951e4668b831a8f071e0c3c84d2182a60bbc0f647bf90921efa68fc4bb0892119268ec60b03bd346e1108d19838e0bbc16c4d179a1a1f3a68ac58d0685197e3cf865d90821ea2068c65d0aca197a067c0cf001e0342409c85d0fab0c6c3c2c7850fa91ef63c287bc8eeb1dd4409855c90b720a442d47bb90aa1eea689c0f70029344622584809a1f19b43aa88251a1b21244234d0b8096032a684c85510a5341e17781ee9a0b0c0429987691a070c7c680c85310aa1f32191c417064314ac2a242c386460b0c19045498c8e19ba2a3c3c107d913c62a484f10a8d) (q (ReplayFast.packedGroup 6 0x3c5e23a87949e2b014c09440e5811a03940664f138a6e1dba788c0571ccd2d8602a8b609e1f159c72a4f0d80620582785c5851b8d3be62c88ef89bfb19dc6fe41b3806a06ca784c2d91e0f1a3c1164ebd8b2200e475e4f05806a163c12781629e07102c4b34f0180660cfa77fc59100720d1277ec0911b3517fe2ff81d29df715a42b086d89df300e41a14ef78932124c2824ef587a21412086c10d029d3bce0728dd29de30e24738439f8b060e7c7384e7d806e39f2738c0331ce13afe0d48ebe9dbf160c76f41b383661614777c24502c5362e02e8d8a9dd308cc7744eed80b6353a775c57d06593b862d48ee09dd315ec0a74ee787821802755c22105091dde3bb82a2821b3aac0864ee58e823b8e1d485f29dc30e4c12d4edf871a0d0276ec0eb01093b6e1d58ed981de021276bc5f10b4a1a02073c0e701091fee02387fa9dab163c0b14ed389f212b2768c55f06b13b3e01680829d9b0bbc6984ecb816a0fc2764c58502c13b1e0c780849d8b00a403f4ec3805a07c2760c57d029a35541974ebf8b56161475ec18b0312058c3e581609d7716440b14eb985aa07ca75bc59102c139460288e509d6b01446a74eb39afe053a758c05107360202757c02d00f93ab6025807e9d571e5c3d24ea9805e0e9c0404ea78026046a1fbc39500fd0fc61f884fd07ed3a96315867e831b083c2d8818c96c3083c68e4b5f96be12345b04ea38d6615aa750c8050a853a7e18483269d3b073c2b54e9b891e1ba274cc47b06892eb62b28634811f17fc04781d296bb2eb45ae4e9792da12fc4af4e959a7e371a749c5a50afe19cc2f64e918afe17b2747c5810b4e1cc42f6459f86220b62267c59f0916133a746c04d00f91f9628b8756899f1f943fe84ce8faf16bc1ae44d189a21f5a745c4bf10d93a26166828a9d0f00bc742c58306812ed62d387370be12d862488bb496bf2d7c2458b609d0706bc02780809d03089c0814dc99b922e5a73fc51b08fe140c1f74bad891a123c5d64e7d88f6345273dc05106ad39e6028885a9c3b0f0c04b4d37861e34da003c0070f5d24fe25f893e9c3716bc1ad47e78fce38b270bc74d0d161d2a6fcc589068137c62ef87350e761a542b5409f813e00526e0cd3f1b8137265ce8199171d34762d88188914b16dc1ad485b8b520d6a424c5ad1c3920e61728df09053014c42d482185ca34722abc0470aad205e0248e16901f0c5c6fc480d8e322292401c5831b9120060a088b48faf0dec70d47938fae1e4a27bc80f09ed1fae407880c800f200c00347e990521faa3c7c8290f1d0b2e42482ca8f8f21243f44779904220e22aec8170ab913de40084f685971f1c16540078ef2001a73bc5690c6d39d62d783549ce701347254e2d809238b26f1c5771bc504de02a81369ae301646b844a78b66129a23bc05908ed36ee1888dba9ac701746b14d298a4234a2738c3e1068139be16b82d5050507de22584a883e307c416881f69c070e3c1ac47c989ee0b2c3e488008b33011c7128e030b3139b6017838f010539ae02883589c37009470d4e6980a2399e2d783589a3717e431a47db8b121f6a3e5c30f1a351f2640787c88f631f2c3d84e6587860fca731c26705b1398603e8e5f80160332144c02f074a0a2270ec68b1c3a195438a472783321c9a6b8c27f1ae13496692807c9cbb09cc72dc5b5030d37fe2d98dfe9cb3201c3fac8490fe9386e2b98e1a9c13007403644798b6a09cc704446b88f211aa72bc1fb02d9377602c827f1bb9391623984ea9c6f015c1ae4e0f8b6a38da6b2c05d1ac9381e2518e448d53016c70744a780b6129c1ad46078c0e1aa26cbc0471c0d210e2968d96903b130c4ac47a990862072130c2610f5231f2702c04301ea09942488e051c5938ae2c184731c5538e62d48e389cab15a432d4e53805601fa728c5a907360d62419c6e910661ec2243c02b00f9120e24184fb090d393e2b0865a9c9b169c2f64e4b805203ac03e4e498b0217c2420c2d104251e6e420879a8aaf155c3fdc25f02dd1f6e0198e4889a31f6c22e88430ff61342712c0f5023d383e2d48e0e88df153c23784ee9c1f0e5c7074e1784ca385c71687e79c4a1f9a724c3eb0681391e01f806c87d30fa41ec85049c73160c71c4e45893e1412721c6eb0ad509f634782d884ef09dc13e82d890770e342f748338f9620ea40ac843102a15723efc8330fbd39062d4838d1c7f160c2f84e3d8006047a63ec5a118f938ee2fc86389c730e342f54e3784e6062a71ac6730b4a196a719c6731ae938c60e782d8907f20fc3ed4e2f8b4209940b74e2b806e38aa716c5a302dd11de2d584769c570e8c1a1459f8b3e122c1a5472784be1c9c11a87a90b3138a6004858d08e20d0a713c70f0e2216b46d54e2590061eba711c50107d938862d68715096315a433044af895e13fc2584d7380ba35ca70fc44b09593876345858d0ad5386e22e832e9c3316342388dcc9c2f167c248834a8f17200c3c54289809a020a143c28705a60a2270ac5810e7617c2709c02901c61c4a708c5810e7a17c2707c49d06b538360068009024d382e00481288b331664023816e9c131a2c39987109c0f03d412f816f1c0b047c701c7ad0f3b20843ce4e01875e021212dc05706b1095e12d82cf04ad356602e8d589bff126c1aa4dfd873e160c2f549d385be0b6c16e89d2825b) (ReplayFast.packedGroup 6 0xb5c1688252a127089434a5091806a05826ccc2250d6e36621cec3f5073a0fca847c22300293d3e7a787d0a11b1b1c3a2508b9a3208942b550898a360ccc821847ca10f05a457f50858a4604ea841c1191fb5414e3829052a1034194004802f06ba0ee283fc21520ea086283ec3c10786074a83dc033077541e674e82d8a0ef00c4764507580aa062a839c5e30d05164e11282d886730ce43688592a0e3158c2af8710a0df0b640e5856aa0db056c0f8506b9d1a0a2a834c0330689419e1f28442a0cb0eec1d8805106b9418e0278184a0c3036456c505f86660fb2820c51b2081417617781ef20b708ec16c5059823204ea82bc2ef0a4602f409d824503e1415632b856aa0a71bfc2b5503b8c1e40ea828c1cb1dcd413e17e8790a09b0bd405e81f2a0971954773504985ea02f469850478ca619f241cc2df1f1a20e442882c9208b1e1418f50438a060fb2820c2ef023202f409d4f998c123e6281fc56b0dde05fc141503d847e07d2377c6ef0df215aa81dc09b03bd40be0a981c2a04f0bbc0ad8fff838e07ba326c64d0ca215aa589c37d162513461bd84d09bd300dc6f44ff58d923fd27e4c58d1f913de61838f789fcb147c8174f8988163e227a8c2ef1ea13b060138ec0927f132449f4f2b860a3caa7bec2f3204d3c760288ffe9dd7009c7754c6d80923c722c7c58f1fc920ee2878f7c8e5716a441d47218e561c64390871f18d940762c5901ca02b090480a4e998b1a3a6275bc0391d6d3e462928f909d0f0e9c74348a580ba22926f6c0391bd940e6189865702ee351281bc5090846151281ac11702753fd611081191fe937960b98de49e5714c4795412d8a6e04b2819c515086e155218cc2dd06313f2619e85231f9140c62968542a05f04643648480a05b05dc3288d44a057150c814cbd30ecd3c8e1878f22a04f1b0c3ac4d0f842a08640468d0e9e6b0bbc79a8252a04b0b7c7974af189162bc2811c6331b4d408629e8144a03f0c4c329876c9c871bc4721501d806207ac0b2501b87ae0f9c28250198b0e3fca80bc313019d405607c8f069fff0e547ff4e99806e3a6275ac3a71d69404e2d387350be12c3e5108b0f03362bfa808caf915fe064c510500f8bf216bc32c500d80120d62805ce2906b1402602980d2a00f15f40139006829b009c2be814ca00f0cb46aa814ca00b07e40b64d679ace1d52801c0310b1607ac0b04e4d8e6e3932800c5ad0cb504362bd82370219197e32f814c9fff03b401480809ffb01540694ffb86323fe63da87d09fdb162401783a11fd938d62fc8e34835306a42f64ff78d661d6a7fac2a904a9010e021834a9fe717e444b4ff181de01fa2e4c5970e3e17227f7c15903d93fb61ef83409fd71b043ad4fe9908e0cb2712c03f1c4936fe28e82f31b7d3f9e2db805d1d793f96123815e9fc7185c311856a9fc316242c3847c9fbf0be42928f910eba1acc7ec4fdd8bfa14127edc44b09aa11fa7c4c5091f113f6631086150ad53f5e35d86cd0ad53f56296883d17a6150a7e9c5670abe1b6241ec30510793f462788fcf81be3f363c988109f9717341a683b09f93163473e83431f8f02e409d41e18a06140425641dd83c20b140ee4fc5888a0fc27e1cc8d15320d9c6554fc197e62fe41be8a589f7f0d841bc8a709f7b147c3608f9185f21d6a77ecefd0a093e3e2928f8e97730b747c84b93948a2ee40cd8b929f770c4c7dcc6f3043714e43b7421784360b5410b4db58a123d1c6da4fb782e60a1a7dac6531f593ece0b98fb19cde08527c2c40d1f093ebe29b8fad86261dc27d5cd010ecd3ea62c781609f4f142c6a64fa5838a20e27d1c45302053e86176875c9f3f13ec2564f9d8b8a310a7cdc5391b511ef62c58160840308043de84049f3314443aa4f978d223c6a7cac58b02bd3e4e37a876e9e4f163c2c5875e907b14b47934809907a20227c8c1c503bd3e3e17c875c9f1b14446da4f8b8ca637ea7c4c3bd079d3e1e361875a9c77161c71d4f858602190c413c533104d3e0e31286190ad53e061808f598a623d627bfc3010ecd3d6e2998f5a9efb0b8c35387529ebf145c17b853706221d743b787710c3a3d7a7a4c2f71e913dde0568f769ef7071c189821886370a6c18d4f798c8a1da27bbc0a100293dd611082549ee714041f94f7187de3dbe2c4834289ef13dc4274f6d8f221d4a7b5cd170ea93da628183f28f830b8c3e087529e93145c7a44f678b1a0d027b2c5b1030d3d8e3298313042a015410c4f61881a15227afc5ad1b413d760c98bcc9eb7190c3b44f598dc21d9a7abc1ed1eab162c0b14f538b8a19c27a8c15304a53d3e3c0866e9e9b112c2554f4b877a1012687c0550029109e2138d0e9e9318a43ae4f47909e1fac29f4f458c563d0e05a81f2904f209c3b44f41897e13c279fc5ad0e153cf62d983549e7714cc1de87f09e7319243b447c18f8208e23f8c7690fe2101279bc2591e6b0b5c0f74f33889611f2798c2d503dd3cbe287869f0ea539562998f289c4f389c2d68e549e5b34ec3a94f2b8dce1d9a794c3051e4f1b8c3b347f39a7e16942f747bd8f7a1fca792c3c70a091fa642687e9079d37e601b8df882bb00d40ae4f2382e6084a790c05b06ad3c7e01681609cf30e6c73c483b8b0620ea3bbcee904661dda689c0531a253c762d1816c9e3703e41164f198bfe0b620c6c0550319))) (q (ReplayFast.packedGroup 6 0x12fc477493f8a7a432a35ac93f12c212f44a146b18d6a1ac2409c30110263d628bdc51d22f538ee7c88e3b1f1d479e2c38638a3cb3adc7ca8df707e1478e28e8db70eb51a6617586989a9315fc6a451e1826e09da8efc2ab056208b272fc04b1cbe01fa737c2af02e639bc79151dd8b1605928edc5d30e9547662468b08a1a737b40b2858b07d93c6600982271e3105560aa90d2a3a319ac619472796a233545f28727199509e613c91d09a4b012c69251d78016002406551d58c5e1afc3ac51d38a723eb28e8c0fd239f1a44116508585ea42128e6c19b17a940d628f82f5016e40d28e5c2e91fd5472609d8f0503d9471e0ca8a98a38b05245d14487890e00ac008811aa3870bb47f551c185da28423a8c60b0ea146fe0fd8bd4a37b0aec60251bb806a07b28dcc2df0ea946de37686f71f051d463508750a36b18ac82651b38756394a8d8c56709613a9e0058ea69fd70c247f5453b8a761412811c2f7204546be0d281ec8177055405d4ff785ee3fda8d6c2f705b146ae1578282a347146c1fa91a307e546a60f685f90b1618d28d3c013002203328c8c6f3232146967ee9000a3470ccc22251a18a3614141ec84848d1f1a3c36a40bb817607b28cfc69308a608b28cec2290505466e0b99199861e3512697c3011a5d08ae5368ad901ba30ca090c22b05b1047609080050239465e2f3867ca32b03446254feb855a0c9a508c51d1fd5279e1de840f0809278e4f18a1113cd43ae0aa80bb03e1278e875864313c5464e1138284a323135c70f50cd860e43328c7c301231b0a7418e518b8c4e1d5a8c4c7cd1a123d628bfc52122fd461e21985e70d09461631e8214a3070c2c8c0c2b7064d45fe316917d8d7e1d5a862c31121893a8e2908da70eb6186c3168ea28d470c2434cc2ab064d157634c86a30ab928463238a10a2f71b043ab40078092001c63651798bd207028bad1751e4545de1648820a2eb0b5c6f245ff841217fa8b9c4e30e9945c60f682038b16080a8b7c22705b145b60e38d3122d707bc8b4c03122cf16140b151658452458e35a8dd4840700b40b141ff84060b240ff51618b0a07c2850c4332141457e6b485031b79043e183810ea2bb0bf418e515b80723aea8acc14917491b16006801100f91ac6362856a8d5b07cc0f780311da9156635885590d59455e1808f5a83b70b740ed50558caa41528aacdc70c86312a8a9cdd300ae012c1da515196562b7c06b8a96a29f199c5ff514d85e61b3c28e875ea297159c2f65149839a029c70e514787f630928a2c63d042d450e16f8d04a283073468547118ad21594388513f89aa112c6b4c3331ad144f62da8710a27714e43b951398432085402a8dd2a26f05dc10b51358c7a1d8a88dc30b2235209e321841b104d44ce22584d50a360ccc23e51318aca18da897c51b224143ce10c82130b62062a6c6c2f31f0d2b4628d8d8c8bff024c2ff4abfa1e62afc06b80db15a1045629182f1022944b62438b0b027544ae680912985ba0c7a6efc6c91bbd41f6364851f20f93e4e1888f9284030c1c06186490a66103c1de8200a24f08846ef507d82324482588d07d05b12be658881d915f1449629086270ebd448e180831ea243135c688511f809601f288ec2e72209446e1738326a233146c1f651178bca1a1288ac19f1799444e5108b05033a2be2877c64f0ed9185e32586169ebb13e423f4b9d8b4a43ba51eca3d173a3d745314b8f848a04ea51eca3d033606845c74f3b881e3cea3f8c5330fe14446025804f0425443e177824f03d604ea86dc2b1064e054c15882ef05a60b5486d4f319e620c9a886ca6d17aa442e0c98ba2a1ef0bbc11d90f6947b28f40ca8a4ca21318a47c7510786160c9a871c2ef02b2438a882c30d064d440e2d585eca203114437686b7212543fe2fc905ca1fb0d9454550fb94da012c58b50f982d2293287bc1e505b142fe85f8a6ca1eb21146848f2a961700a403e4abf94422afc06e8b0aa1e7288450a80d914bd049e0268126a1e3371c2f690ef8b4e1dca876c69f19cd43ae3228966a1d317b46e385a70ed9439e22b8504a1cb0c1c7ac423f847e0b625ebcbd714ae06745ca4e6180963982871c02903d943867b28e5b0ed9437e10c82130b624376027818aa1b709440978d20a1b32b4c53080d7161942e618990b8a08b411442850d788b6315a86ace0d1d19409e3129026a1a702dc0f650d185be0c04867c31f0f9a4336684810ea0b3147c82c41859cb6358c0c28059095d432e06a8144a193373c35750c785be1d4a862c7070ee5430e3618f90a18318a47be50bf95b2035c58b46178c2e3b9a85ec5ad0e2942ee0a981f0a173195c32a908aa16f18ac0f850a797720b743d990a69c27384c0e04f398c4e369a087c5331e71042e0348a6c8007043c001810aa16b13ec28183f4a167179433e50b1838e0c4c329901f20fe16d46a250af82fe35127b9c4f91ee542b60e582d8a1570bbc0ad86c704a542a631e867ea10b02f484250a78f9e0c7a852c67503dd1ede06f87830f6d3f1e1118d18822b04547e34ea588663a92836c62520d93bf609a80bd1df9428e02c8188a11b044408a8014912f0c4411085e31b3237ec37a908d0c96225c14150a186660fc284fc6971bbf0bc46ef509d8bf207ba84dc2ef05ae08fc0f65099819e2c5a727c55f1c9d425e19a9064a12b) (q (ReplayFast.packedGroup 6 0x24cc4e4829b0636315c63f8c79174a1f3434e86090c0a342477587650fb219043ba49338e6a169c39887370bba16142eb857f0b06177c21c828104a60a4436f8932923727ec49989f6852327c414886f50ac215b448d8a071a7e190c5df823319f9246e5038c5718fe31e45d2869d0c12181477587d90eea190432c8c7a8523270c4f889ff052231c463c90d70c12182c5018a0113aa49dc28d80bd07e9094e494822f0ada2504505891b04420bc41294a0b852a234a4a0cc5718f22e94304860b004e3fa2499c3010a623eac89142818bae17744a087350e621cdc2ee85850bae160c2ef828119362fbc4998a0b12be12f44ab808512ce03bc9324a0b8972257a499c5d70bbe10e450588d90df624cc14a892097df49c446c4a839966129c6ac8b8d04be2fa2140c5df0bae49ac1b188d90bae10e45058933052a248439887370bba161454186fb0442094c1408c249417291c39887370b061cd42ee85d718e22fbc50590d7a1ae31fa523c7370bba160c39a8a4697df2a0c39887370b0a046412b408380a2020a541c5d7122217742eb89410bae10e449987350e6e17742c18a830536291e63885a7148e315a549c5830b0a2edc5d3926106fa39e45254a838bbe175c46c4a4786c60df453b8e6b18c50a0616682cf094e229414044398afe175c398925f087225bc52387310afe10e409e925f10e9291e39a87310bba15fc2ef926908722fbc09e8069148e499a52acbdf06c62f6a523c7370bba16142eb85830bbe49a4398857f087204f45f7806924de497c0428d3f14ee291c3218974948f2a0c523836303222a4c6b98a54a4df1bcc0428f3d24fa296a5f7d25f128910e62eb85dd0e6a10e4937845924f2050c5f78c3ca4f31cd439887370bba16142c185df24d249bc042922524e2116c55d8bc1033a31fa937c43924d2160c2eb85850bba1cdc398873524de04f493c5271a4e22a2293cd22524f2255a93fd27f1496064453b527f97ae2a24452927d86c62a5293cd2791282257c25e927b828222fa93cc44b08fa144c28d88bf088e10ac4a0887100d22a8a937c13d24dd49de28184fd08f949d629a8f4ca4cb144c23e8a0989fe1552215c42b113e1074450442b885610945044cf9a4ca33e2937c5df0bba0212933c08515512fbe4ab8967098625025cfc19d173d10e693485df0b0615fc2c285dd0e6e2fbc21c926f156e021407780eb07e13cce01381911e662fc43d3845b2053133419844398e6a1cdc5f787310ada17742c2857f0b06177c934843924d53cce0a8819104662fc2798d26117be064463148e98a5a40a221cc60b1e62499c21c88e911e212f426188ef1e6623b2939c51b08f910e621c92629e63182c1e480851e6249cc431860b00d22a245258a771576211e013845b0466211a939c60b11d149c65d3819d18ad2fbe2bf85850e6e2fbc30586091e6223aa44ecbb1192a3354938802708b6211e4238330885310a4217889ca4e32ec466a823318d12fbe2bf8c46977b31e45de819117dd49be5de819d18f149b637d8d58a4d71cd461e52698bbe22aa798c2e91e61499e05a81f09aab3554198526599c2116c6514dcf9b9e1562931c5151c461552799c51b1e6549865d78363174d497e1768758a4bb146409d4d118a26134c68850318a5a0b7c1808545100a201c4088d091a1a1e147bf8753063a1b7c34b828d0e911c7616f90312056201c4088d0d0f0a431c38e831ca4b70b7c3058f6b2251496633687811015495e313917aa49b0a74926525585da3ce2929c3130ed949462d48354a49f186c773524da45e3d02925c62d0d961d7a8c6c2db2319492629484bf0a8548e691c837f06e6301a44bc2a9112d475617b91d4a097073c8254ff585e23fd2923c01b176137c62e98df09acf142c6b35245918e3f544594d898a5a36242a1524391aa130c469524194fa0ddc552481d8992207291fc2cd05092f2652f81931791489e2c19226936314b429489b0a47b16341a2523b80b216e2834c3eb20d12f860d0819317c1273e2848507139d07460e88600a47330341b38c1ca46f298c52d836514b940a68148544a46b14b47bf523385a60b3412952318a5a0c046d9522f9b5e0b0a05fc013001a02fa916c5250ebd48ae1808842a0b30bc482c522986fe322a913c033068548965fc8a61033a2e6a891c2df2245488e77c83f0a44301540e0521f94be065c5e4493b884a10ac49d521d8b021614129521b8b060d0a90cc2df05ba260a90bc301208948564ad84b712c5484e2848fd4a4230bcc7eb875ea05714b4815520f97362f2c0c98a60a1cf088c11290e684ab0bc4847908d04a90fb629183eca41b08841888280a417162c78f52099d6e11fc127847c8193002c00480c89d173a2c439520785de41ba902c2cd0ee5480e6548cc106e62a5a79bc2ef1e6d48062c4833ca0d3162483451f985a60b3412c505b86221bfc8ce4955a3f212fc26289548487090c82d459f8442167a8ffc8cf11b60a5c46851fd91a6132446d51fb8b1a1b4a8fcc961096e25628fbc2ff208947d616b82d104b12f368fa8bc3179a068c52651f5a3ea298c0cc8a58a3eb066c0cb8bfaa3e7423c16c51f18ace157c36951ef9186131445d504585be41148634791a04a0b7c3c851ed884a026c7e84a0d8a1614242838a0ca3d702c40a251e9925a131449a50cb91ea) (ReplayFast.packedGroup 6 0x2e043e1825f008e1e6c71e877687bb2f6c1ba8be8802f020c39a83dd002e155c2518be88aaf155c1b48559137a06bc5ef45599d6a0e0c6c58a568aaf2f94251c1af1b1626f200bc3dd18661cd461e873507ba005c4de83690d5d005e39a873107ba1f1400b835f094e1f7c041818f0b3600842d387170aae2edc77c8d8308b20a8c11a84a316a9155e39a873107ba1f1400b835f094e1f7c041818f0b3600842d387170aae0e0c5d88ef91b061164151823509462d422abceb50e6a1cc41ee87c5002e0d7c25387df0106063c2cd80210b4e1c5c5258ef91b0611641518235145e128e1aa86ed094619042b542a384be0a8c3e185590cba155a3e2cce719aa0e0c75a8aba802f166c39a83dd06be129c3ef825f0106063c0108717046615ec00b834308b20a8c2acc7c50f8620bc32e85588fbf2e245c683831d6a28ea320c3c108d5005e00b877687bb0d7c3ef83dd0fbe0d7c2d3900c87bb24cc01087310b4e0d0c1a083dd07a211ac320493389463cf23efc39f15b2020c39a87df17aa24cc04181b5137e007c5d149bf86be24cc01780830e62166c0c789bf189a1c5c3bb825f16ea27060268ff0937f020c0da8ba2926729b439a89be8fbf06bc4e040838e6a020c499802f00120d7c3ef89c194da26fe6128371187926f64de89bf19660db466249bf86e20e0c65749bd95522a8c1b48a9492832f5c0cb819114950a061408caf19120dd4659493381060d7c39a80090fbe246e61e8c2506c6305a3efc5a706b1020e39a80830fbe29b460b889d86fa30f2423cc8906fa32ca418c83115122aa41ba8aa2906320c41c1837d192920c664d837919891f7e39a8c3d06be1cd404187df14da0e0c01083430682146c61983d1184a1fee7038f3c8fbf30f41b88a6c8d571aac554836719351aae1b183711511020e39a80830d560a041af8ed885030a0464d836119890a061a3836905011f769308bb68fb302cc1f846ab984a169c1af8e6a81070d7c355808318491bee1e083f28d5f3ad461246ab8e6a30f41af8369186600841a080610b4e17bc33b843b1d5243ec2008c4a8c8344841aa459b8e6e301221cc5a31ba10a0664a8363195d008693582530b0615fc21c802119460d8c65c4021887249ac01082530502160c2c2856d0e6e1cc438b9261182e0d8c0138c63197a3ba42cd845b0f4e1824814455b98ae32945d38b8117b6097c11982a28ab31abc2ad87fa8873169c0b885dd1cd505c62c1873502e2326c39a817115521cd439b85dd04a605c463880210bbe1614398801d06ce1c5c5db8ce70eee097454141718042094c14085df0b0615fc2c285dd0ada1cdc398871702e210e42ac8abb149629dc2cdc02708b608cc6e78ee88ab31cc439b856d0bba16142c185df0502094c010857f02e22a2421cc37106fa2e9c6528c570e2e006c119814f0eee1e7c3d2825d0cba20c4355855b1912129c6ac8bdb0ff62e020b8c171156e0df465141718e2e05c41b8837d18ae32246528ba7094e006c5c0877704ba097c6ac8bda82e3182c3048a4b15762a2422d814d004e3552010c2530bbe160c2c285dd0e6e169c39a8439004249c4912837d06c649fc52586fb03222f5c54a805d0315008639a80211879052e2cd87748043160c60b814b0502156430586090872094c2ef85830b0a17742b687370e62169c39a837506c622743ec86fb21ba3cc47998b95094e014478e8ee11cce19045638afd16c6011c5df802104be07ec2ce83311a5a05c23ecc3630ada39e454988471979156612985df0b0615fc2c287370b4e328c5de8363009e062c65c86fb1cf110e652382528297052c18d8439126d052e18d814b11ee094c2ef85830afe161439b873503e21f642ac8fc117e62fe478e836317e915662bf87310b0a1cdc79a814b0636094c2c1856d0e6a1c5c14d829513de1bec4fe8ba3189a305c61e819d08b60d8c30284bd14da15643d247d9982e30f41ba8c328c0b009c0a845598ffa20c42658559091239e465e414b8b0a18145d182530502177c2c1857f0b0a17742b687370e621cd438b814b186e303c5fe8b9f06c606445328c1f179e49b473c414b8296052430681d90fbe1f643ee8c1706ea30f23eecc2f0fba30223efcfc1033a296c53487dd86621f7c2ac47d992360cc43ec87dd187220c42ac491b97e62b340c880ed00523a0c5e247d986c60cc43ee88310ab2308478e8ad48d3b01446bd4641974e2f0422d8bb68c0b160c3988735187a313422d8c16863715fc7c7429185364562129c4390afe177412982911f1e2812148c2530502177c2c1857f0bba1cc439a8291139645ec8ea917f138e26f418d89c485231cd439887370bba15fc2c1828104a6181414889f922f647548bf89f513a227cc18dc60d19f10a467be894484a70a0421c85df0b0615fc2eb85850bba15b439b87310b4e1cd41298291063619044df8941052a27b2320c31b0e6a169c39887370bba16142eb857f0b06177c21c828104a60a4432089c1051e315c63c8ba50c12182c803464185021cd42d387310e6e17742c285d70afe160c2ef843904a61814148431b85021cd42d387310e6e17742c285d70afe160c2ef843904a60a4436f86fb0dea246c18d89cd0c0b0a6c602431b8dbe1cc439b856d0bba16142bf85830bbe0a0439a85a70bae10e412982910df61bd448d82df0602)))) (q (q (ReplayFast.packedGroup 6 0x18cc7a1529b816a42da82fd05f10854a6618982d897fb0bd45fe52978a5636ca94ac30f05154a4e2858f6a949f293c0ca8a8e9f3f3e7c2aa52918a6e40ca947c28f209f0b7c8278752a51b355c92451b98c0646e2945c50918f1431e28590c6a31714848c55289898a40a2943c53509a61552942c50b0a854a0e3e987eb06414a0621b8684a4ff0bc492e4b998a4a2e6293ec6451895417e31e8e9e978710cc82f47698ed2199c2a24ac5959228540c98ac4972f2e5c52c8193178549e614782c2a0e710f483945e9855e17a43a452718a2613842aa4ba9886215525afc43d0aa92d765af8b5d1751464629c9190a4df142c924526d8a6e3ed2935c61524d61dc427c85010eba0b44300526b859a0b543ae84fd0c0111a68298468a4d31c0c89d5267861e071c10c82f505b2089c1148f1d24c3029405b80149e9710347a5525f8ca61dca92cc5a91c6d227e2088417113d3c0e20b841910e1253629e84171e062532927c2191fe6084a43dc40b10f548e62b5803d0b4a0ec25a4c63320992d1629784150692101a5a0cb49168212345a25237839e493a8f3c60f1ed53f367e680e0a37f36b43b7518f8a5240a28c4c7030dfa15aa7b5c2df1ed60c7a3bec52d0a0e1df441d4e59896e11242a084659cb2119278ec1c71e3945660e38d6b1e3b084c6988f1d03d9054629b8150a27714e43b551278a4a3e3c7c890dd23cd4476179875a8cbf14dc28b876f1b5a1dc20b7c01b0326010432f816ea23307940f482d8a22b14dc06850fd8eb613e4721876ea1f7393439b9070a1bb0bdc7fb91d50eba435e30e856a9b5b16b46d6483f8dea04b2197c57d1c8e20fc19749cd80ae0d5a01ec5f90b5e15aa00cc03d0032273283dc3f11bda2ec2818c4e50bc61d0a814c5070a85401e19b80b907dd07de29a81f68ebf00cc83483450b1a1d7a048c5fb01220f1a7f8c3590aca0f1a76fcd7b00123b7a7f4c5390de61daa701c0511c053f062398d869ba3142c2968dd09f5700bc19f4e478036391a7c4c02b1fe13e1e3c2828f22b93db62d581af21b903b60768ec49ebb00bc4e0432188320c8279ac44b09a611f2799c2f90a4a39f41eb875e9aef07cc0f7808d1aed3cc6186913a9d770b5c168825083bb00e475b8ecd1d7505c62f985a702e217ba055c14903b9027e055809e91b7234446d829d11993c762c58ff29c1700347054f1585360b0a777c2a105853b66180852d17e3142c5f84ecf90221e148944eb58a6e1daa754c3110ee133b62e28cec8ab70c1c2ad4e9f962e46fc6254e83861635125fec0b103d92e7e5fe8b9f14c937260d1819f149536be6e48daf0322445273cc5e30e95398e6a684bf1e8d38f6186876c9c13148c1f747f1860e192406187f09ba31df43aa4dcf86d60e1453c4bc997922ec26d7cbc3032a2fea6c8c11b0275362e16f8db2972b0b9c5ca4d55860a210a69dd05d064d34b692c84f097e30b7c6d84a0b85ce282a215c2f517e110a62158423085133e61b98a7a8f8f201c3e38f8898ff0a348934bbf86262efa63dcdaf063931e6205854498770b9c159910498730a9488e4c37864a0b625f8c0b11a611f563138f8e8f830bdc3148758858f0a7435082df1a9a1f0442882c70fa92fbe3e7831897af02cc82c4bc18c523e825dfc65304312ef629180b302752e960588d2096c70c045b14b9985f204ea5cac2a51d3d2e0e2908d8c96c70b6c8c4918e959f0b7c7b64ac78a3a11fa549c5e30d092a0e1838d8894ab0c048154a47900e343441d4a0b85660c9a29fcbd30a7d281e29b8554940b14d42544a039a764092500c6db0e9927564ea8c1a93ff14d425549fd983e2e640ec8ace8fef0c2c3fb49fb8a7214124fcc54d0a0927de1bf90fc8d3b0b9c34e49f58a56150a4f9c301063927c6281911893df118419849ed805241ea4eacc3b09222db2135c26b1cc527462af85650c71273606b806a9397112c7ae8f4c939348e491b49c785ca182c2858754938b11fc7b38480938730a40cf8bf6937f14dc222432f804e0cba4dec2a91b21246e26a8efe81c7038c585490f8b62198211ac235121d227601a8eee8c2317dc3328610908f014476748318a1640c23fec58b0d091f9e07488288fbf367478a44398fce10e23eec37f1c111f1624e8f208f8716b4330479b9df210c477f477785da1d6a38ec1b101091abe00783c68103013c01681a701011aae2c68d108d3b0acc8834641884618246b3459b8602142c38e455b8c8a210a2acc43b0c561a022abc2e50c16359a129c5f304a6169c2f743dd85e6145c7c34281852e45720a8c30d0edd020e011857b02a1005e2cd87370e621cd438b835f0106063c2f2801705020f742ab81b5035e2f945ed8bf117d22e542bc845b14aa009c7748e790f4a1e9c24487fd099a132c198853d079203bc22345578e6a005c2ab86ab108e2a522abc35f002e0f7439a8c17113a128e6b98a5687bb005c60b8735002e0d7c1ee84a712350f7639a8083187a0df425183dd036a29b2251c7170e6a1cc42cd8083002e1cdc1408c3d06c60df465e8cd50d3a2aea1eec7170e6a166c0418017187a0d8c0c7845b07ba1f745c182a384660a8a1eec7170e6a166c0418c3d08b60df40c783dd04660a8c5ba43dd86be169c7358a4a8503063c1af840910620a040da81af1cf2129c24483dd187a0dd46528ba70ab6) (q (ReplayFast.packedGroup 6 0x1f048ea86b30d5945f6329926b1f6a13e480f86f10dd64cb47ec917ca65b390c929532b85ba36c2994c22700294c0e981831305f2430c89e8f911f1e1acc35f89d120aa41e46fd9015264f08b405f8b98a27b0be47c8917f1d461acc89e5303a3aa43747fb913da0aa1bc492947ed8dd641523dcc44f26050f3e16e842f0a12026c3069327206e13d41e787ed0f0a1ee489e532785ba201c40887b30f0a44f60ef82c92251077e04d860d03bd37be3238deea1af142486350478c5e435a81cc95509d230f27c3c2db1ef13d2e3238f4a9cef20443b6c2db1f0d1a4681c865306261794823876d0dd63e0a13bc2770d2244f2129c5631ced005e3a3801704a61d3208ec79d0239355e28585451aae3e3258fd15b07e906665818b1f0332065c1d68a2883332c7c581819916794c962998d2ea647054c68350a9a1520d0a990c6830b9641fa503c51508621394503531f836e021298ec62b017a3dca98dc3b10b66419298cc5531551326e2a98c9a8b470ccc27185a2a62f18ac85050b7817a42da98ac09b214d4c4e219833326231a0c32890648c830b8c320530f883213ca81dd03b0ea54c363158db8932b1b8c4ca4bc18a4a2f02867c6f11d6942a600684569ef30c046818f789ba30c0416e90ce98f3142c63c4d898a1637448548d888ed31da4616530b9e5e355c944530985fe36ca915c40b0c9248aa863c4170c8648aa2abc4170aad0c763e68805108a0c749428729218d31e67c68d5718f14c1e73c85e30d0a385c34185ad1f054c1632691389e530b7c7948d0105012d260e38b48a607044c6b453018ed2448a97fc2b122354bf66d6803d095145962c6833ca1fb1b248994db78bb21a1228ec51d1b6e1d5a6c6c6b10e8a175c8b2856a8d8736347be82f30d8613ec27c86210c2a43f472182d30d2a1dac3278fd8a5f71bdc376856a9bab14743ad8757059e18b430d905308d2375482a46ff86221bfc3b952f98c9649aa97bc71b0ea54bd62988d2ea5e70bd4058813aa5df169c18d85eca24f3fa47c785af1f930be47f48ea31fbe17e48934ed585f23b547e492ef173102e605380b900294bc693b83ee8903147c2258480a5d749540a24ed5806e39f47b78ed48d9f112c28f92eb0d9e453408c90590fb61212977d0691da94bb63279268a5d7149422586cf0232120626a8480a5d3193c7f4528d977a05126a6c50b251a353223dc6331a5211ec765475f85f214943af8b99006e3a641a285891da94b9e39f875aa5cb00bc7b74ea18a0e3a822ccc2650b314b8e1e0856a973b2e742f552c98a6a4b22970c6810d661932932c0331a2945ee1aa83570abe00241a04df980b60d62360c5130aaa13fc360917b24ca37e42404ed1867e0cf40048ed0959f1a8417f8acea5af00bc967c05100fd46ee189865ea113145c2aa503b8d2e1d54301908888c71a7c2314fb386263dd617c865e9e1b151c2b54eeb823234425d4c5151751391e188865e931b030c4c6416f84ca05ba427c12f2376046a407c1e304851fc642787eb259d1f861108f7504b20a9c78647c9901e236a279d03b09e61fc2356c1c70c9a42cc35646b7861e3eca2d1c5e308660eea149c2970526242a197c913051e24d2131c6b70ad5010e2d1857d003a0cbc72387890f0e356c6bf865d0fc23bac0a6814f1c5a31b4021850d05c2071410f82630f9144d61ef92009bcb0c246f28fb702e60b5c36f913504293cb618082df0b36142c18e87230e523cb491a503b860e106432488428f6f026c0e287b7207546fe16e9230a1930c341768521237d2dde247848b16ed34d61698d348ed31f4c3f587cd1a120c04296850b0ed24a4a52ac6e714a92dee30492d696f32ddc5bd848b16f108de11b90c89d371a2438d8e9aa19343240a752df8d2a375427d850307e63bfa96ec5870bf615aa717d11902c1011e0238e2e84fb09f43ad50a98c0642a296dc45f245b008c91652d985b648c27a3c53506b92fae28584c90a5610447a38d4c97272e4c96c8beb03262aaa96cc1a1032a294a5cbcb3d032a2c0a4a0c941172d4b5e2888f6aa5ab286c0ec8ab6a5a714d426d903296bf144c5af52d18d424112967c50b06414b362178556a59712dc6d8459f85de167a964c44b09a612b2963c1571ffd4b1635892c38a3e35b489052c185da3a8a95fc6830bf21a1295ec1c1005a06ea13ac27b04ea0b6295dc38d1cf94ae61138fa28f93112429783bd0f914ade02e8ebea56b11ec3ca52b38b222272916c0f5021937f62d28dfc802f1d1c00b874c9dab0be49164b5f89be2d7a123c2471da94ac60e38f23115545be8ad83f09387270c5d85159861e071c109817d05ee45648b78f76a2b30bdc18781c71b2a4562957c3130edd4ab614e8c7aa54318cc9508d28a557189c3ecc43b0fb12f0e28d8bc2a00f148c80349ef804a27ba308c56f0c2127de1bb89f6a50f144c9434d498ce635220fbc4d303ed497e1749106a4970c4c92f4f358a263cd2302c52124950f6e2be8604810708dc041409187b60242828c61f20a139a61ca8e68a07f0c3c81f51c985ea4722853c2ff214d1d461708750a0770b9481d469986121a62952c53925494aa629c82ed061a46fa953c2290d2946fe8df8da8a54b46243b752a39a5218cc05e908525433c140f8529f8a1623727dcc30d1f714a760e391b498f731ec2a14f4385ee) (ReplayFast.packedGroup 6 0x1a48e090231f2214943af8f8f26e21acc86e861d022213749b28d51069a0edc9aa84ae82234084034852521ba3e449b88f8f2046430c8e091091f720ba429e84470852044439f873b24be0c9c16a817b239207ac4e189cf119505ee0aa817b234e397c910935082f703440bd807f0386407455f4111a04201a41748feb0a4a43747c886b326e23e3c8ea90232186470488481110e66071c185924f235a36741164733810a10a429e8447030a4e0c7aa8bc924863392088c2b723b501a681082e90222472c03484dd0bc61ccc34e9183127620a44a291b70e8612bc453932f069e374a4a2c30b038e0ba46a981ef016e4e3c6e9805722cd24ee18581c705d243cc6ed800922220d3c1dc916721491cce810811100d24c342f184dd1f721ccc83e82b3141628349838e7905f610248db867d0c7a2402399d021022201a498685e309ba3ee41748733064e4c1c73c82fb081246dc33e863d12a2240642188c68e67408408880cf00d24c342f184dd23963ee415b81851202147c81a81b30896178c26e8e8d00fa014425791b70e664d14342490189ba061406785e326e623342048a0d12ba0c844038d0d124e24049a588fa924f0c1c82f48cd8d064afc330474785ae079c769867c836722ac58780c9818622ba034d021022214f40348a0b05aa46d47e14069a04204441748069064e0b548da936680d3408408891cb0a7a0adc042806909ae40d40d9843f0192033c18588291e2212bc8db87370d0906ce81a851f017a421485b8b1f1e0a4acc93b40c98a3e135c225843f157e04bc23f8f67224101a68108111056e472c7dc8069253a4d9a034c0690c5642148da90b7113a072c0d9855f26d901a6042853d087e24ec9c1833f010a1d1c0648069119a358c0c385ab19f103260c780850191243670b8a0080d31d1c466806911ba43e44848925124e1df448f48dd920223ec483877d120923364868947128a1df449e4747919a235446f88dd24861df2064c747217e03249c9833f07251d1e0978f01072729b460b8b13169504468108fb90a7a0e4c34e9101056603443a380bd210a045482880cf0222426c05490ab25f615ac4da844526d126d61a984dd26ca48ec25747478a7a110c1c990210d3a3ee406889b48ba74bec3a54393a0420ba49c880bd210a0e4c0e3925f230616e60f6938d11390e4e9c89085017a14f4067839309ae4cdc7294393a0420ba47f593911f72034482880cf210a148c05e853d072640d4089935b015216e419387470e960b5435885d3239116e67dc80d120a24d6c9088501234618c417482b7064a061458f938503da2afc16b844522c60d3c2b593650b710e4e81082e91fd63ee406890510a7a4cdc6b792bb056e0c9c1c982d5271a4bea95dc0cf090e42fa1c9d35f03c21d1c3a584af07264aec1f75393a34e032408d53918a7a106499e538fa222392a9c6c1f30b1607b28b4c94122d22f32729c4dd1ca6111455f5381a53e232e9c088caa71704849b753898a5a231a9c3d19f05b126d606788af16624c3c4da53858022013402884af25f6473c8565383816e032455f538191b2156c46f52c78c4a15842af92c726d94dfe1c3837b14f54df699b8d6e9317030c4c5537b876200bc1dc50b98a723ed2317c5390c3a18bc85c91890f31410e27d90428673056c2ec83388c2f072c30b53798b66169c1dc53598da24d62908c44b0952016c70f50458b5212ba7c9c5212421279e34f9044932718f44f349878a723e4a279c99309e6261a4dcc9b909e6263a9adc4d70dee4d6a9bbc5850bd54dce2b3855f0dee1b6c3a1489598662c5c06d8a6c8d4b1a9444a48a3999619946684895912a228a672c53d26e502a667280a900294dd677c8f6f03e9228620b840b11414a660e39298a6e7111c2148cc4953b2a6454e86651535343e85c8d0e85274dcc1498918a6e70a4c491829d12114dc629286f721b94d569aa8e8c9da70bd416c90ad038e1982453c4fb1da5225645386a711290cbe300856a85270a4c197503d85ae40f29afc1e10e8e39f41f7935f07e94dbe318861f0ad533966728014963f3d5458f536d8cc219f29b5c3c31ad9459e8b3915b076d41868308c329f9b3f342785369883230ca9b3c53d1f8710fc49d8c3299f33f0c4fb8cf919052546285850912a1364627d84531b214d962e885dd0ad54d8e22884ac92bb14ac4ae53619fe214129afc62b08894d7605e8abe93c3142c28389e0a6b7112c35892fb26b30cec9394ce599ca38729abc1c702a93c466b98f111a894cc69988b98a6ab02dc9a9c02b173105ee1a9817b0b714d4608d8015014a2e62792c01308a63c929a7c00b02362e629a6c3c70d19055617a815493c34c3c4f05349844e46b24aeca0d12ea254c48b895d084a4d221fbc05107ed48c616f9230a69720ec48249a78a0e14244d35349948e15129a3cf651cb63cc29a2c3a108f94d0e1a783b2a683339416c49598d421a9c4ac533f8a7a40e299ec44318654cee7c88fdf0e7a1944341453b812214ea784c32505623c2299cd053203d4cde008800902354cd6721864f1c794cce2d28216a663071c42780f923594cbe0e391c8a65b099421c51df8a4a1ddc18582ed038e497c8d6827d01f2477a981c5252605477e29291ad23be472294ac64d0d0149ae0bf92948f8310c4356c33309be0eca314c2f70c52))) (q (q (ReplayFast.packedGroup 6 0x408402f82e90616497c0908183038e01a40d381c3057a09ac034902100be497c090818305d20c2c0e381a703860af40d980c11d0619443268f83271a45b404c8dd304de1a1402b8053081212bc25a8fd08387497c18581c705d2409c19c90f70c9a44e46c241b3a4be376c328830b038e0ba40d38f1d1f06417415e41a79b2a164c15e41218306017c94e902105d2017c92f82b10d46071c185938703062f0409087f71d0603046ce882926ce179c16c8f09239e070c0d384090cea354c6bb8099025e3bf402b84810a4e12bc50684b51f9e15020d3c1a70365070e0e3911103623bcc6c241a780ae3bcc6c281b10455048681681c7034a05d46c28fff24c204847c14183a042017c92f81c705d24e440c18199a10a02f42dc4185838e09aa0c1d3912042017c92f830b038e01a4174870d0d460ac484280bd209a361430f911912022bac82f41578a7a4cf209acf8f0a4a099a02fc0cf00be070c09a843302ad04d602f902100d2060c0d381c302ae102481182e90a4602f4896804f03ce0c9c16a830d0612472439991330332061409a41e7834e4084174818300d2017c291912d009e421401581c302ae0eb481181e7057a121c6dd91330e66091c49d41e7972a091410d893b1f361cca0e1c1a7030602120d3c0cf00be02f485f418593c226d20c1c05f2042060c0c281e7061a034417480bd05aa07b406790bf034e070a0f3c05f2042060c06782e9064e02f40c290bf213606ac0e1ce9f115d061631591868307017c0c180cf20420ba48da80bd216e0b5419381b1217d060e02f853d088a033c0abc0bd1b2104d64da852d124e15144028d091ca9017e02f81c300d2106409a808518663b6c1d090010a3e420a09ac0692042017c5ca81571f36106406781c30a7a225485f8443087e04bc09a8bc11156079c0c18185096a13545068d5083cf42fc44a839f07523f6c8004183979a0c9451e405f83ce070c810815700d20ba4067939100be060c1d68edb072a22ac33e862504060c84184832704fa12bc1388e8d138640d48f74321857a418c6d7418397823e6c6c886831ce604bc1d78e870736272c20c832080bf40840ab81c303ce4e445e080cf1f3601a41748895217e102425883091626397c193834f00be39741358183095e0ea43a344b191560af4190916909aa06120f3c1c3010a14f421f80cf1129070e81082e921b6408417481571f3601a49b393911782179c8cb8683258e033c20482e90d4612c4190844b0a3e13540e1807307423f6c23e8d6f1bd5070e17490bf025e079c0f5848103861a3c61b4321941a47bc19088dd100e343427944b19ac60e540de81eb217d09f63808709203909a6061898e84cf09f48234157819e055a0f7c5db0ad506ce1dc83b5123606f20abd02105d2055c71a85a503662e546dd86a30cc2072c4ae41b382ae169471a806920420ba429e81b30cee099c25886610ac2072c0f781f3006209a42f88895075e435475884ae86730ba469d4269a0420ba40f781b51129099e174830d220a192c95285db1f8616142c082bd025e3cda0d9c21b213642720abd02105d2055c6dd83090d46034419381b3010a43cc133867507563b0c257870904d23b4a133c1571b7603448108bc123622e540348685119a18942d686d5137106ce0ab8dbb01a2408429e82e906120c9c8d881b3087e42fc5898e5f069e017c2d882671da506ce3428abf0c4a3fcc01e8b131cbe017a0abc0692042055c10d8339096206cc879808500d240845e090d5095e0eac26a88cd23e226e620c89b91996335c38c8cd48367055c7b281b286734084034815704360ba429e8539061a44143b7864f0c964a9415e86fd1f06056c34281f1087e0ce48528efc84370ba4068830d064e086c15e81cb21fd240618692a482af408429e815721362f048558900a1e739a42d788cc920318f448050ab85d214e418691050ede193c32581b10dfa3e0c34281f1087e04d40398f2524c1426e17480d1061a0c9c10d81b12135055e810863d0a7a42745e08157120112c669e85ad0961240620c89511202231c1838d551311055e810853d213a01a429c830d0ede193c32586fd23123e0c0ab81f11dfa112c852c4952001427617480d1088614e41868abf064e086c77e82b1233e42b2192c325101d426e0e5909ca0df0c246ca5001a3de30f2706c07324c136468308b16800f03d4003421b81a2400410d40bb895e12a4706844b1b2102a60e380bb038e1c340ba9055024202a278ec30b05d2376c3fb8f1d02fa2c4a82fc30b038e0ba415e822d1a823a0c89c91aea03b09a48374ac788962b1a7e1c57f22c13d9e1a685a7095d388e27c8e229e9b14e48624f1187720ecc2c18dc69d8739cc7618e8c9e0f114480d45f58ac617d272ac9b9131239544c84f058346297a73cc44b1e0a39e403f4f05805e00ac23f4e79809a01447a64deb9bd612ba279c9b909e63e9c98789ba9cbf04945894e53a61e231a6a8d24513713396380856a940311445004bada6fa2e62589d261025e282e09192b894031c0495349cf83824ddc0dc49c397362f2c0ca8c34936b030c4c8495da2d607ca4a2d21f17ed24ee5ea8c43032a2e8a37bc6f7004217ba465ceed09510fd627c850107e91cce20c9380888f157c5d644298ac6159c2f7417b9e0e473c3a4411182a642546904069a042) (ReplayFast.packedGroup 6 0x113c9308181182e0c245d1830f1d824444886441f9392234a133c13f05ee145c3ae8603083d01b660b8c3d169601b422e8267127a0d8c612441f8882107c4948f85128d16e60e3830f269113465a58c17187a1344621441f883e30ca2bdc5af1ae6085a267c8fd1f0a241a1e5c3bb0b520eca14fc8db0b721b7414f8934872703443238c4a82d7154c2208f67069a0eda036c3931879001662b8adb079631a2001c32305ee145c3ae861d0eb6161c32f91bb1ebe14dc09f800307ba284486e8e430ebe405c3b585b10b5e22bc38b885f117622cc6f380c3160a2c1c58a8aff16124b9c195816b099e2c32001c2f70a2e197c16a82d31ebe0c2417b875d0eb608bc6df910f0ebe07b40978251057e063c0ea8c1717462d2c013814d0f4a1e9c3cb878b020e000c079800501ea0cac930806d16ea01345364323917e050419188c4869716f42e1834a86470c8c45f43a985fe479a191c3a90af604fc19188b8884f0bd494c432391820b7c7cc88510f0a30b41918801084e22ba400c85f107222b2213c83f10be071c16f8f9910a21e1421382c30c7a466c2cf85b886470c8c45943a9918e23141d4857b900224c21d4d1431181023e7c786212212149497c82f906220ea4482808e846f15ec11b43a9a5f20ea42af864f08d1225e1718d6683a7423409d408f88d2193c78c91e31fb23654047934f03a50a0e11083110dea37ec44b82a9203e192c3278d8d09ce0a0a48dc6c922e505e61888178920b4be499c86210eb924068f5905882f30bdc11090ad02f11a4632986911bf642c246ec0a1117922862958c788e0b3e3c29287770b0e183c7ef42a786263f1c0e382ef177e3d8c0628f771fde47ca0bcc22106220a9c7a88fd70e0a05e46c7488d8cae44e243fc3911731210e4c2832113211f1e6f0919302351506575811a83bf0b240ef43cf9e5626248728996850b01c407842838e960a1414185e50b96428a050c0a111710c7616f83010a5a166c796831d0f9e342468692f724690c8e17e8b7a84fb48bc19141fd85ba0b6c446415b85563792050c27d116a14240fe80a100be217c4568425237e0f3c46390b9118102860508541129a230413e88b50a1207f43e3815b115a0b74306852b0a8a36cc40582fd0f0222cc336863d1e99056e45a815b1b7622c4459852b1cee4a2a3e3c8c103fa231443f88428a83028485c81fc814307f413e80a1118222d486b88c68143102c3e388c70a5a22d42848545100a204468487850142230c2a088ad05ba27cc86180e91bcd0286180883d1166028444fd12911591f1e46388c5116a102c174427d83fa1f1c85c813d00be217c456889f1182026c211827c913f1bdc46248438aae22b23e3c8c70a5a04f402f885f115a109404d8509108623147c785450c061f1a04fc09f04a921fe8e986550c69210e2128d56906f194489b46bf93a21afc35990791e364c9a40ec30f18d51fde0bf817705791f2632887c88c6b0bd40588d310c6a0bd40e380b127191d8e0e38bfc81d33f7c32885cb02fe085c0748682822f0c3c17a81c7016234c49c68d951f0619348574113822e044c399c0c5018e0052317c2af02e601ec8bc45798af20be418780b10f964cc22bcc30f038e45648d69035018a031c994442b861e0bd40e380b1085636549c6924e82b70c4c7e38313038e18bc7668d07015a056c68740a1861e071c17b857922b202b405080c7002a2bac505453f8a5a14fc3b141fd83fa22e21cdc6490822210a0fec40b03f909f6284839a83fb1ccc3fb81fd00be09f20fec7f703fa14ac94588051a121fbc087881d10be14e46d480c313252076729887e8fef04f40fe47e9918a3e3445644c99186132445b47c98b9a1a0a399c7330f922014295928a8f9334244578759821e231a3a3c81d1286131449e473383fa1bde29292a88dab26d443f419985ea0662363d1df17311a3e2c58e2e890314a424046758dee17ca322c419113d092e20c88a0847f092c11f4629a2fa4c0a307c56526691826177903c8bcf12dc8c745578a56155a2dcc3170f9115e617b88368a834304314452780be22f227ac38f25ad038e02580e289e7071c791405380a63bca258c57913dd12062838e58887f17e491c410d80460432201c50726550f1697c83c483fb07f445c43c585e60ea47eb84fb0eb218847ec918921250ef616f8d8883fb102c0fe43a985e63f5c3ad41fd915e07f445a83a90a1222e21d4c8b92456231a0fec8b9115e22d40fe82ff0a120ce619c88c4864b0bfc19243a1a0b222c2162c609252507f645a81fd05fe142445682dd252d07f645a8539091244241d08987218a14ac31e825d0a121514408878510161e0440287ef0f760bfc46088c3077a3d8420193091dde170c162843903f90e8629585090a8a20443c2880b0f0222cc46092790c8e22c4161866d052e180c7be88c28737355c7c6860f09ea1fa219cc52b1b1509f6470827d12090c96307929286430bfc8944309852646f2174c50b246109f62958d5684df4404363856a83a30f140e8426b8a3e39e2133c029259d09568468b9883cf059401a8031173100a6014935280bf017c42f411182a640bc0f381bb009e0954052811084371c8466d41e780563aec87141c383422e8a0d9c02f0689069e7818c3283071914541416fa39e4d02090c701233901a62d0816e80bf)) (q (ReplayFast.packedGroup 6 0x4a6a03ac173061e0abc37a905b1cde3edc35b91ab20aa031406380fd0bbe005403a81c0899f147c890811322924b0a24fc43b23c911fe5d88f9520f511ee0cd8af688db0fc46c9833b25c5108621f8420889f0b3c744443f887e4dfc043443f86ea0e041c18a7e887b2a64901836f151510869208a96881f00dc1a0440d954e33640cd8be687bb016c094407780ee01c400a41c9a5461484979929b02a618cc21d8ecb05ee3d140e480b51a6234a423d93371cfa034c03d43db816214947c88d2123910f162d6856a814b4804052412583d616d410b409f824a048c04f43b78a42189c3ab86b31e720b348bf92f91c8643bc2b543a98af60d621cacbd51cb6313a1c9c5210c4e10ec8bf92e10ead01ee03d843501e10b7616e8dd50c3618b435c905508d10c8e0e78d4685bb412c6ea851d0d96195c234429b8a4236b491b9052852b186c316905283b70b64103828a838b07141908ff903b5079e17c85251e4e079a131c2d7044a493a0f5d2f9203e3ed427c8da083ab4bb41e24177a0aa3eb20b5c6e71245044622484f71e5d042e1808a031eb1041e179865e80db194c80f86f120fd000e93d88bf000601b40b588b51172041c09f811110be22ac2078c33087a021408588b68223075418081eb0a220a5429988b305360a342f281c724da0bd49638de72646054c088861902ee098a14dc2df22ba34bc3e7863d1a1a46e48594295838e466c791832310bd094612882951af90946467829b1211041e46182dd03d60754288830105be041c3c8921725a2204c12842dd827e07ac0ea885f0726230c16e88b287270c040e3919b1e460c8e31e80c11e75094634b825085bb14441808f29052e413c29887910d2e1a84128c251117905ae0b580aa84cf4334422425191623bac45d41eb9e9223120aac295124502ae457885f019e030c58b409ba0a604b2036c8bf0006055445c88b5115a07ac456813f00da07541ee8f8f1fbe180c31081e702ee0c0442f809b116202ac45541778ca2172c0bb883720e606f4100d1d71d5901b6456806d03d704fc93681eb060244a43e78d0d1f1a23120f5c877107225d2036c8ad03d6145c09f8f8f0c42217c04d8ad9025e080421e85531ce22b1c03642018a6a155461984d9084222da0f5c51724da22f40f588f911ea0c043708b631eb2238c42b885910ba0bcc6df87f50efe1e143ad875d11da3bbc34b86bb0a1a12ec68f88c90e5a3f6439781050b7605dc41b828d1c2649720f5c8bd03aa0c04461912b1eb102ae055829b0f662fba0ead26d118d0016002835482ab22fc001816b03d623ac49588ff02aa07520f5c8af115a05540e2885f0402231a0aac8b903d6055447e88e1107221920aac1eb02aa239c7d2886a82ab05540f5c8b5115e07ac1288fdf1189094632790ce83d722b416e82ff118a217c461808f1f1e026c4598603052e3fec5dc41d59ba2254a0aac155115905ae09f88be82ab14441d44025838e0bb42dc906f02fe05f493090471aa5000e45f81410646000c46088b5117222b40b581550a2e3ef47c88f8f0d66274496e80250a6e3f24282845701f62e6409f80be804b1834012416b915a055428b82f902d614dc7238f911f1e161c31c85f90bf63ad42828711093e04fc0678c4b184a100458b416b8c1a04fc2a88907262a21da0aac8b51f6605364638551115904c62468adc820f0a8445540039182000c45c40a59dfe07d2048c341001600247f84087991a33041be8a98800b27342bd40038646000c00282670a2e0bdc3ae840d0c0630cc01281c70a2e3fdc17b875d0c3a4d942728a110ebe437409f875b0b0e153404391c90122141405283b71ce61b1422b92fb095d02962d783510b6e3bcc10b4087838e145c7fb82f70eba18749b284e521ba28443af83dd0e2e04fc0aa8087076e01cc9a88013078e141407d84d0810f05dc0e381550b5e0d4410b8d9d26a1001617b80050a2e1d7430180258726133a002c2f70a2e1d743ad80050ebe3a645cc840d0122018c2a68c32800b099c0e38517010e00142a5855309b20bdc3ae861d0eb6161c2068c95004a04bc8e481ed1a423c5c36c80132699009617b875d0eb6161c0ea8b9916a207ac048802517621a3428286d908ae08bc079813107b500161338087038e0bdc28b875d0c3a1d6c052812f239207b46908795002603ec2dc83c70a0a0aec149854d0009029628b81c7027e0bdc3ae875b014a155427f8535020e3f4c09a830f0611041e5cc81eb038e18742c382f71fae207435d83cb025610fc89c82d304a2040c70682be814b0bdc28b875d173202440f580a5016e071c09f875b0b0e153434690470db208bc40e8107057e0944169908f21ce493c88887e702d5041e17b85170eba2e64048875b0a9a1a34823850503d60d7c30e81d5031e17540bb81bd00e60e547799261042e03cc79280ff1b5a22f45ae844f004e15f40a687a51afe1e5c40d810716ae2d542e48b5a889f326c653848f1701021e0e382f70a2e1d7430e875b0b0e36fc8f186b909be113c1e58555087e13fc23f812f239207b48cd808705260012227c4df05ee145c3ad86b90eba18748f18dbf038e161c2a6844f025e11b48e4850502ee0f1c007809524ce085c15d82931ade36b42d792fd18e232045bb88bc889f0bdc3ae861d23c636fc22c835f038e07545cc847f03d6) (ReplayFast.packedGroup 6 0x175461e8ee5186508f65ca82e700920c2c103882925fe045488f8523064e12246d3875b23de186c3de8249047a3f5c2778b9905b20d341af83eb07ca04dc8a992ef1e062f945e48caf19ae4cb45c446939a721d9c1828920840f012418582e7064e4bfc103821723de0454202885f115630f444a8ee511863e7446044ef8a7a13bc1e7420785ce0124185811525fe2e541938693040e437c1218e95038622aa349ce951a7e058449d88aa890b0ccc21a83b0848b146c11d82450d1e3adc4f884848c8b11143228c328caf33145c4848d195d055e12581568c9735945e6461786da32c2309c64d0d05183627d8f688c131cec12b45fb838e06620e1cc43038629b22eaca6d239a310a2e9c2170426169474e4169980a372462140eb882e106444240af81de03ac7b880af01de05a22e0c8e51e5623e22adc60d12711446244870f02d614422accc33228e2c5a288c53d09d22554674416b9bae05ac4b9450d88661f247f186b72529130e20c887a880b013c03e44039712124465743cf888a191466242f388760bcc31391250d9a1aec3269237042e19fc2d58fd6877f071c1778fee82f32cec65983fb198905a601783ee8187073470e404982d201240618c3b02f10e562b1855f0e2905e60bc82e71fd622ec2f388051a1222cc79588c6864b2304087c10f1159030e0b48b9501850a0e2a192491d2e40dc4a740c382d204f402480c3064a201414188c324de2312192cd09079e231a141c4891b7e0a0a061c0c3027a05a2159cdbf267d030e0b4830d115e072c06790e101850a0e067853d09d2255459d80c98192217a0bcc2b305ce377c169832682d30efc45788b502f2012429e8169118e0a0c45d8dbf118a3b6425a84bd116e178c4188409064a2404456432585be142c19083250f9e17ec45c42838bce12dc4088785064222b48608ed9118905a61df88b502f2012429488af0a7a1b0c14188c51166101445d86c9080612d425e88b70bc6246c3a182b50dbe22ac0b48394880b0b7c28582ff0a524b2a1dfc8b502f201244578529118612fc20188c51b7e0efa201c2ff17e10efe46188bb0bce201c4088d0d0f0a409419088c5221222b219cc2f12519060e21c899c82f30124457833902f222d429e890105fe14a428f88c511760b7c965417986720124457853d120222d446088bb0a0e179c25b881103061e1446382c32186230c1508297115605e44594339915e0ce445a88ad118214444624339809222bc8618339229a41643018099116a429c4564339891214a44aa88b5115a22ec17f8402862b02d498b4049809222f2158cee70ad5090634086830b963f8a024c049027a0902137c0a1096a47bc20284c884ab3f8c2a34241848222ba127c8ad118a22ec1df88c684830904729885e8483033c6dd81cb268e030e455885f0186075684388b283970b9c158410f8aae231204fc9c712f9012645e80a1009222bc04f810f133e2e0c4d782ff0a163dac30182df0a5636cc2088db91349043e4578049013e41f402488af021e027a0e4c8b7098622ea087c8af116a40840e5810f096a072445683210f9a34243ac41c9a2021bcc9748fe90c9609bc2b585d70e85043e81081cb116a2e0c28f81c92712150c40288111a121e1408741cb81660bc45de843b0c563d1483685d503e2072c82b84dd0bc6093c97d8748821f043c42141c9887644049748fe91fc6192c2b585d70d09027e45e809f0a7a10e204fc2f1116a027c810843b039218ac7a281d50ab107268f7851f05fe07244c0852b136e0b946d841c98a3e072445d41d58a720bc45de80b30876185c3158f4525363b2c836860923120b5412792df240e193c3b941c993ea201c4088d0d0f0a40941908982813f14f40a282f3224a0754290862708764aac0e480b3177a39f47b983f30482140c1e183c1162209547c98315069e1c2404f84b2809322f44608049115e22d40508b8306724e2428684170ab64c2416f89ba8a1b14f421c851e86732e0c28684170a3e0bfc19c451f8a16141c4d6450d8a721bcc8c890fd0896135c2869211095235bc6a789bc809322bc81088bd009214f4050843923de22d428f8c2d1189147e3e987eb09e214ac20b9029250a283a024c2f101422ef405980490c66147a024c0a10d9e47bc02485d30b821f4c3f58613082e26aa309c52b2051174e20b89a0809302cc8f7874f09e2202c40887810f0a01242e0c2ff113d01264d189a1133a191c024866f1a4e03042e1897900f6266a21ccbd702890a0e6dd828285630ac4882440785e63ce2202c51b0666112c8998fcb26b21af47f18f0c877f0b9432b422d8d2608b21a5c1bb257a4772181c4dd0ba507fe5ba8c250922313a024c4170c8e14ac2629289100a202c3dd87ef0f023d2c2038d2d03fe349c3378405009217042e1834b077e10e43f183030f5237bc30946cb8bb2425a35bc4331b6d1a3629e84ef0e8e30f2330c6e5113514ce25f85328cbf4de438a46578a5a4c2a30ec6e110e5186637086e71131183679589188bf734342de453f897e1b8429f45d5816a18ac911929a8b93191c50945598396156433085a50d0916f6271903a8b73142c18e45b58a5615ee20b93088a671b84815451fa1764a8228ec6e711d114464e38d1706411436364912e89ef0b7c285928322b91346315911681fb10ec05a862b22de))))) (q (q (q (ReplayFast.packedGroup 6 0x230c34888a11159045e00b88b105b645f404788c311660bf414140e9879e22bc00b88b1116a028445e88b9024a2d8c45988c3022e03a445681ff118a21441528785116e3c5431788aa879f028445e88b90a12005c45888b505b60bfc294840b1b650efe02488b0877b463468b8fa6854b14a415240a59e0202921d5c30f1f6104d617a8134846f495c11b439d8496000a1cdc6230d6d0ce625a843e864f03f424f43078986000a056c0ad077d0c0e4d3800285e70bb488342e792a2000a116c55f0c1d0406080822c85cb0c041de40a9841e02a2021c36700850b1628789e684ef0b5c13b423789c21b02011c023046d0ace17692c122fe369c30d85d106050a9e0a48b9a854b107425e8db4850714a414142858a52142481b924913650a0e25f92ac84df0c04767424f85f23e3c30d91e28487291c2f342418876194c80f86eb048107ce183839a821f2efc168810e834f052423f41998b6638da0abc6490c86223a0a2c55f0d9504967958d0124f1046674e8600821f194c0929252818f012c779409f9e0a30a200bc09f00921f2c062809f05de01240e3853d02ae090c00b8f45054e254448080a1117a22d40c18144816325844ca8964802f090c0ab809f0092031417781c7002e02c431a8d2103e615942fc907f05f622e446088c5058a22d200bc53d02ae046404f8049018a0bbc0e380b5012e34840f9938d0c3e41042919085034e06648e4908d002e031c273910125f6043c9b741198486027c02480c5038e093c1898119016218d469085650caa41fa127c1570a7a027c13780a11362093c480851084df055c29e809f0092031482081a70d19093e0508157013e012406281c712962584497895f206e20443c28eef174a235a121c09f009203140e383da82af04f40624145918e295445940c58a7a051404f82ef0092071c185911b0b26090c0f680c5204e4c12062c1570a7a051404f80c50091072e46186e5116504661898fc705de4a6417781c7016a025c1df81f3271a046400a410f8e8a060499940c5a2364bfc2fd409f813e0314024810f039636fc13784b5049e3ed427f8fe484df03140878dbf12a20912127c24f014214ac86584bf129e31e44b8424f8142093c4b142078142230c25f88bc8397043c0e58ff5021e36fc06288dd03fe231c87a88b28397072c1038263897e230a103c0c511b9072e06280a11362043c6df8951040d043e04f80c5014201244d3810f0a56072c8be8245242a093c25b894918f223b2127c0a10a56252c63c88ee848b14ac103c2070a85072e06280a1267d043e08780c50142269c0c180c5014226c42a188071a1a430c0ff410f918e031408788b50602028446188bd134e14ca087c0c5172a144446e40c5813e0314024810f0626194c6cc901f0de23f8c8258e430bae19f2087c049018a1a7429e8439021d072645e84bd116d060e45d84b71179043e0e580c5021e12d404f80490d3a14f40e488c7116a178c4188419034e217a087c09f0092031434e853d021e0124062869d0306072e0628b831189060e4638ed911690316461809f030612fc06288bc834f025c19c80b3211a031c05141838a7a027c0d38dbf0092230c46288ad0a160b940c188c70a56150c4038d0d0eaa180c21c865305ce42e40e58da918724414280901f0cfa2f0c8388bb4830722b446282e50a1614b47ea81830a8622cc4038221054a343484f8752834f4cfc04f80492172069c12788c2834f027c02492550a7a0ce40d3853d25d5043e1898653021e05120c1c50b0a5a150c4038d0d0a7a166c4bf82e51e5e060a0d3c09705e6031c846410f9b3210ec12040c5899210cc137409f9182043c861809f018a254446e81a7040f201c68681ff8fd222e20d3c52901420a0a062c09f01420aca04fc09f17ae012404f809705e22ef484680c701661a34051c4350509025e0e680c50786028c04b4177886a36f208cc0c704c503ae2a38658813f03ac29e811920b205140248207034e027c25a81770d69027e29e811501d641640a28b950092046410381a7025622f497f8dbf013e07fc1e78177866635a424184ff089a1b440bb41ff86160b9c1938b9525fe13b4199839d03fe101476d893b1f5209120ffcb9525fe17540e1816120e207fa1ced0e921f63b942bf8e230edd081e024853d028a4bfc0758dbf02320e741d589b1040e22f21d5c4b50a36112c89f9209010a17cc0e191fc873b14f40a28b9501d6045408c839d117a1c3c095804906160b9c19392ff1b7e027c0ff83ab187907fe5ca92ff1ab207fa1d5c3ab0092085c88f85d51d923b947818bc887573a5469f8161127610140e1439d8a7a44fc32242079d16432c74b84bf259a25c20d3c51b089614e44fd91a107821b4435e918920aa3cc2075d1ef0a7a40e429e8049040e051418982e7064e13bc1ce852325fe14e4075876f187a12544fd81a70a463b941d583d5171e070a1ced2ff05ce0c4c6d386f71f2218b427486bb049243a482a8b9924a60f941f5931a813f14a494f809f0a8508f65fa8a5d03463072075c0eb09e2027e4038d0d12f6027c4bb42078a7a05145ca8207117a26c44aa88bb02d63a846848693118d081e17380490616045497f8b95064e081c414823d23de447c29184ef0d8604dc83a820f1ab20154707855f0aca44e46bc84af0c6e0e72361cf031156) (q (ReplayFast.packedGroup 6 0x2442062c0c5012f0be4024805f10be01d404b813d177a0a0c9c480af026a072c0898d6d049e22d40de82db0092060414e91451a5d04d603a87d5015e017c03a938900920a0c09e822f1f223f4c77d8659116a04d40dec96d0aa223d209ac301231a1f4c3f59289026a36944ab413580ea102421a81bc809322bc09a80af009222c40e781eb118a142c03a813d116a1da418e88c111860b940f988b683d714b403a813d039622d47c388c0839f22c445d81cf118a099c41d41cf916214b403a813d116a0b6c7bc87d51181072e21d80b30c4e4aac5cc90a11e66364a0bbc0b3086a05da09ac8af10be4c3c05740bb9176090c45840af918e017e00b805f1161023e1428f411351017e047807500be02bc0e480bb00be04d40478075015e09041db88c50a3e22ec45786a723ed02be047807500be072c05780bb839e22f2057c0af0e9e023c03a8523026a08bc0f5831301760c920f5c8c10a160b6c2da88ae839702bc3a7808f00ea08bc0e581eb064a0c4c29180b305ea4bcc81a8763038e34c40898f55042602a47bd41eb815e2304294850b026a0b6c2bd88ae839702bc12188ba81770bd40e592f2815f017c0578fbd118902be0ff81eb118a023c03a85230166017c11782f9227a3a8c3ae81e717321bc499b88bd0a72261c7f491271ade38d42d880bb0966137497385031daa02bc6d781bf083d07fe462808f00ea148c05982f90eb62e6434b81051176141c2f38449096e11920f5c08f00ea075681188c4839f1bcc29c844b15a2135c25483c1078648449628d6d0b5e48145de41cb838e2bac427405f80be230a0dec74709e1017e0e58135053a023c03a805f0faa22f446085390586105c13e87d30a0e1fac45d84f115a213241e18435037905de0bb83c30379072e04781c9026a0a9446041bda27e135419987b900ee4d0c6b640fda5e6044c215405f80be2314047813500ea142c17a8bbd020a0b1c461405f80be2314285808f00ea02cc0de893511ea09bc2ab896d087603f44b085391b76492c49186fd0e064a3c7f1846d12b106f6462850b1a9a1a8409a928f117a36ec459413580be22d2047d02100bf04f402f406d8292352c1538ee31761017e20e805f061a023c03681c7026a1b1a036c08f1f223e3c2c386f7117a017c31482eb045e01b4186853d1e0606f422186391c762744718925304ee09e471b91d70cae1c4c43f41bd80be023c0368f031f221a5c37b88bd0c520bac117885f037a441c14688c3039612fc4048f40837b3e3c30d8f910b0e1bdc02f862905d601b4186853d05360b7423489550db213a414a8229198a03040ed83e521b21a8c7058e8c811f01b429e808f073a4cf2047c05f00da023c05e852b1aa63c0c30188971189043e0ff896e80bf0efc117806d0a7a04f4087805f049606f202fc05f23820bb4036853d20464b042908da70ace1bc43bb80cf1e0603240f38e3d167e2ccc8e18afd1c6a40642d7844507ca2eb45818b9716520d7c40b8af4821f043c46e805f219214e445e410f80da14f4087839d037b110c06780c91665043e244805f05da01b429e85211b4e1ddc0678f0301922ccc1f28b990722098c59d405f811e04f402f88bd0a52012403688c50a162304087842f1162151473182430c820b8c40388c3117622e46b38d0d017a180c3a986970a7a033c06491a306420f44599410f827a217a047c32500db0c3409e82eb011e460403686912396438406780c903a901b60478fb905d60c348c08705045a043c80f86531f6a3e2c883806d0dd61ce439b84ff09f2073c2b5867d0c463f8417381830489043e09e80170192033c04782eb061a4604382885f060e148c0ae82f715f9023e175813d002e0c34205910903ce1bdc7c8808f0846407c32982f303d6043c23c82bd0b4e08548a081bc884704f4055441d802e22c2205c017116204f442f88c50fe20f6e7d388c284ef09dc69a42399fc610cc1f940c5818a219a05fc4090d2e028445e852505c214f43df8239020a2e6405f84570a7508e62408239043e247a1e7c5e30866168c19984e30f720ec402880b91b7a4dac8af415d9bee057409d43278cc222a2190d1a31f8a138c93b4129809a04a209ac88d02690a567c88f8f0b0e36ec16e861b052a1b642748469045236540ed85ff1c163784595906717310c1e18380c9064222ba0eac1d5115d0c8646288b90f6e22b20eac1d511550c56167923e85ef0efc456814911550b962f1843b0166168c19984e31b7a1214028936b1cfd0a9620b924c850702d431982f71a61072609e80fd802e22c445a8075002e0a9414180fd048210ec16d82e50486142c294848900ea22bc45d88ad05fe0c843e78db11a1a16f40e440fd887618ac88b80fc85cb0edc4624283916a0a0c15282e5118e049403a929d002e22cc4568315064e0d2e8e288aa862b4a742f28173055e06ec1a58ded0fb10b9646288c70486122445788bb05ca374445642e5802e01d421d80fd062a17940e482e4854b0a0c4628d4d11850a0e3ea807484df22bc46188b5053a2b3a0ffcd4d12d9045e4889301122903a6980892080eb04f400b80a1117222f445a88b10a520f3c45780e91182108c3209037118a20443c29279116615e4456826f1e2a493446388ab00ea230a074c3cf115e22e42848017116222d405088bd01d2231c08b88c51a9a) (ReplayFast.packedGroup 6 0x2fd42468b64843f087c1168227048a2a32141ccfb1892199c618427d84260c8c10b42798b3a395a13bcab70cca2ae20e7c1cf1146199c3348cea83df173c0f7426f98a631641b38a7284cf179404242638cc6005c8ca42358bda0f2c2f9410594921a5c0828257148628fc22f8234848718c4121425984b22894580819315f5096612c8a1f032a287212cc1a108f5093e1278bdd03262eaa127c1a103362e42125c5fd07e50916116836b1549090e19a8df284832ec45f091c714a108b610f822707020da45474227870a0e0c30b421f887a480c1c383711955086e1cc8e7a840f096411082be83ff0afc2cf82c083e709446fa890a83d72ddc63041e7874617ca0ebc1d719f227dc6e741df8c8627aa0ebccf903ae0de41b08a8e83af29fc1b68c86839f33dc677866b19a5072e1aa8f3d0b5e3ad20e4c44b08a6046a0dec517223906ae62391d1188506a66d58e2702a1069e2af913081d735d4075418380aa032a0c0c2bf180905de2c185890d0905761d38dca8107117c0418d810279056e0d58404821b117c0864017802e278a0a4c01711e104f600b84ca826b005c4b34121802e25aa08bc01712d1044e00b886e8223005c4f2410f84ee1e6207ed065069e0ec2074c1c7235234c206ece9d0431000e00b8002817f02fc06240db802e281c00140c586263c4a05fc7ed1f5d02ee2c281a8815f0b3475c40a18c5643aa04bc6272316388c9328f72811f023c10d872118e61c8c678408f8d2e20343908cdd0e5231d2043cf5b10ba1e1418c407587c23c02037c421067201bc0438379192d01be1c2922880db29645fb80dd1595017e06d8b048093143c0884043802e22fa014c1930085009630c8326802f005c4588025015e01bc024805f005202ec285806d253a10642968545237e20443b688e480db02bc01480bb00be01bc05088bd024a247421282e8805301bc20c80bb0a1602bc296801700de0354024854500da149c45e80a10a4622d418582eb005222b48c08075115501b64028d0900be02bc79588b280bf02bc037805f0176142c20c92d880bf02bc03780bb116a0bac7f584190053142c2968545100e34341ed4025804a02bc037802900be023c04b828f00da13dc4b7409781d2249202fc8c100be00a4057852d00de10bc05d850b259a23943218d5480bf00a401280af002e01bc06a8527118210bc02f89151212142c182851c80bf01bc06a8527004a02bc296804900be10bc04b80bd0176142c1718d670a8a180c4028d531a12156a05dc0251189025e29682e70a8a20146848f2b124a190448e408f802e045a036c2db1a0a02ba014c025064a00a400b8049011e0bd40e39085017a07b49c680350d32058a014c01711620094057852d1182231432088b8804b009418b808e804b00943ea802505f202bc296801700de0354024805f014222f445a8bc105e63e447c7828d0c4218540148fbd055a4cec35983030812151440288071a123cac2e080bf121100a602482f31782028400b933f0d72478c32687f7042e030445c820723da22b2012c8c10052009417c8017009201b404791831162005c0248b4903ce0d2c456406d802e22c4024806f002e2d240f380af00be230c45988ad060a1b8c10f883d05c2190c4138c4b10ae350469e82cb03ae2e82014c017116200940478017009201bc06a8b4903ce0be4292802923823e848c182ad258245fc30d85670df205fc81f822700da0acc0428941115501b6143830f0a4a017c29e8e0b08ae1f1c29d8b98805301bc04b88bd085e00a40578049169222b400b81e705f201b430288c3115645546a5406d80de10bc00b80491692079c46188ab23de01b2014c049061e005c03780d51692079c1558173037206ec090806100520c6c2e980c1009635e47e68ef300fe47bc1d68dbc812f01bc217801700922d240f388ad012e10bc45581491762230c1318d4b1dc60a9a04bc0af00de035402482ab02e606e446180291e822f4c244852d0092056c1558173037206ec131804d012e0ebc03f409782b60aac0b981b9184e382c4e083ad0375009600b88b1004a025c03780d501420be42928017009222d41858fa11f221afc8e0804905f2149492f92e7030630f204bc0252386023e49f806e804b023c01288c0811f028445e80af1172230c13192131165009603780d5014222f41ce80af004a023c45c88c3115a201c284853305c21ecc0ef402580920c3c05088bd015e071c45a88b91186009428491850a7d01d60ae91c480df0314037850b118901be024885f017601d407e80c5015e148c00b80b3012e431c460843b253a22b445888bd118a485c34b86a711760f3c89084cf116e044c20880f1021e01bc455410f831e069a062c0af10be01d404b804907260a0c06280fd90be04f445a40bb815e217c03a8523002e04f402481c9021e22c445a88c1118a0494180850b017622cc92d80fd1159043e42f81c9015e01d409e8049050622d4062c8ad0aa2230204bc05f012e217c09e8017018a245448b89130b72242a062c8c3027a02bc062810f026a0c041de88c4826b04f403a8937125e05dc5f58928821f14b428f810f05b60c0414e831d18f613144ad410f926e47a43be892c818b072408780c5126a4c044b840c59a9a2d8c49b40978092017c04b80c500ea04f400b89170506242c47185510faa))) (q (q (ReplayFast.packedGroup 6 0x30542bb819304ca168402387ab0f5a35fc3bc814f1d361ba41178c130d0e160439e86d880d70dbc2d48359007635cc77683751dc20dc41b6844b14da07bc45392c900d60e7c23e873d022d01ae9648459091207c417081491746006c0ec8af9179e33ec5b780d7032601ac449804685c32b145648ad706e62b0a0f7c36f06ea16a449982e100061cdc225927315a238442c0868b078207bc6a142e185c23b7a1b9c13d008e1ec43ff437186de16a41b8925106f21f6c1b9437986f20c1c0918a5a86f3297c1938c0886e70de412d837286f34a1c11b8535203648021b8ca6d064e000c1ef8c1686db0db41b881b706dd0dde1bb8a5f05ca30621bbc263060e29721baca6d060e30ca1b9cabf01e2044a1b8c36f010a1c5c2f98003087630941318c3286df29b41728c2486db1c5c2d4836d1c8239ac5368327182d0db60db836d14d906962ce81a50bee1eac3d8855d1d650db60d6818f064e0c1c38b8ba3182e30cc5ea8e39073e3b846fe867915b22c5c00c87890f0e35fc32e8de3034a31121b5c0511c950da629a8ad0865708dc4ff401d803a15cc3ee80030f120f2419543678866000a1b2c04704ca20ca195cd5b065507ae004834282d72de40b58c5b092231ba0b5c48d03d502b611082ef038e02b4766830f0d1e07b2058c16b01610d8e69290de86971d343a5834b0d050d860a0804286bf13945d4434f886236f21a5c68b07890b562319024815f0b548b880ae869300bc19f83398a262712098cad302622b0a197cc0d183a08fc61a432d981609ec603432b86be0cb2193c37d116d0c961bf88b686470dec45b406780ce22da190c415116d0c7620988b68637131c45b4319885a22da186c379116d0c2e1bb88b6860f0e0c45b4305898222da181c4b9116d0bde1b988b685cb0dc445b427b86de22da13cc36d116d09d61b588b684c70da445b425186ce22da126c365116d08fe1b188b684170d8445b4205870e22da0f9c385116d07a61c088b683b716fc45b41d18b8622da0e5c2e517f5021e1808086828b10cc0a241c58c9217220dec0ab039506960228278817716ac05d415d8b0605720b2c1bd0085041e083804282af0c3c0ed40a9862602a20a9c25103e623420a3c8e111f60a4447e413b9cf6494403741378b06103a09acb0d23b22bb2055c0431f7604fc055412386ea22da072ce1f0896232a069cf4f185902ce376936281271614848408f93aa12342458b72811b2da44ea848f184501760ab887080a72d1445b40139ae60e2402985b71c06004c07880b30005004e009808d0225014e01c8d7307124adc029820f00ba19fc0e78135011b164401c8d7307160e246ec80d280bb16dc71b82f71dfe0f9c8348053040a082c00980390b2216dc0e2805d09fe04dc046816503d24e2a046c223047e3e8a02ec3e707ae1414228936f060637b2029c0391ae6023c17b8eff00ba164495b8fe7034a014c0468d63071616dc0678ffd012603940a98f4326de280448686d681cb3f9c01c8d731dfe0f5c7038d6307120e2c0d292b71bda3aac18880e50b6e2332072c8c104c6034e17c8554811f16dc71b405d8b2200e495b8d7305ee3bfc029808d07120e2c2db8e371ac616dc02e80e50c1a3dcc1f984ad07823392046cd6307120e2c2db805d07ce38dc45387070e0215ac046868501a102360e880d280a7358c2db8053024638da029c03905ee358c029813b1bba3bfc6b9838907163f9c0d285b700ba4adc00a808d012609d48428ded049a1d2404781471cca38dc0e2c4a1094a406a0a3c515022d04ee01c85911a26024c13a823f05ea059209bc05d002a1ccc04a811305f21412009c0130005014e105827b1ac5004e01c85b71c0635cc1c48053157e03541c58fe7034a017495b81470a4604dc81781d305e2010c00980931cca04ec0a083030c064ad41058d6323c217a4047893511ea07144814137807235cc199859100a6059409b8ea721090c0e178823f027504de2db8e0307122afc06a805d0195014e01c830300060f641f5805d011a005406a85b70b2202f46f48ded211e014c7d18103050a115409b832e860735cc1c485b71c06225217cc5b700ba3d1a17bcd730666000a02fcbf700be29620abc1570c8e2242179c26910f90bb67e98358846b08d403742eb8b6e16ac0eb426f84de22da174c0130022034a037c06f077622da172c2e517ed0b9e533819317a10b963348bfe85c7360c77c82e187a22b4216ec9c9116d0b2e2c48dcc858f0d2445b4025804a21b2150cf071fc50a66445888311122204085888682ab47fc14c815512690a661508299123109be1378fbf14de0db4628421f8772087c45b42bd82ee0d0a159c3fb18c5075e1da81d7116d0ac619588b6855b4a7400141d385e2074a155c62b25010a9e21b84d0854b0a9c67982a519fd0a9e15387190e4a33a2153ccf50e36337a152c71f19cd08de27d8a08824314d47cf40978e9e198c09082a50006025c313867b0b96175c04b918b1e721acc16882b0812f1d3c33181210556025c1538684812f0ab428b85e3054e08dc2aa809700050ab615686730e761f92156c2a70d0a0aae3138002854f1d3c3318121054b10dc001429b8e6e12b214ac45f00450a3e1a086ab067d06560ca8de303b21e8c40f8610850b015c3eb4121826a0484122c7d5000508b62908002844f) (ReplayFast.packedGroup 6 0xa4c076804d22e906e65f98bf5047e2fe2076cf8901da4972070cb0d160e08fc58440c18bb6178406a8167137e005c1b985850b76030480b87710c7a06e403080e10f2620b433788c0835b005c2c285db0bc236ac7279107037208040c840958b420d9200ec01d191629ec1728c82803b0074193825119510076545823f152d005e0db83730b0a160c2c085e10bbe063c5d18017181230bc1bc8c27003a1aa45b58095168e11bc1bf8583036e178400b837906e6309c0c78585174630242c08c2f003a1aa45b58095168e15fc09783f0812b11849164017802e06dc2c285e1003630f200bc5db0bbe178404a81ad1c9e37fc928913b0aa6005c62541ada4a212646ff8ee1035a085c9578dc0812b06dc2c185e101290ae615c8c1a86ff160c2b0855f06f2309c52f8251183249441ac86af1ded031675a80c51c9d0dce2ed837311810df61868ab686e7178418e433b881e11ac083c55f020e003c1ac40e582e20392103c20705810c7e64a8aa3064a332a17fc31f05fe0c341858a74863f314c539832518c90bfe53781f318a90bf65c2830d16fd0bee3a0860885bf334c55c8cef04f2494465d42d59e7a39d47908d3685930b24105827915110b2654a830d19110b161858325153d0b0e449801885032adc65c82511945090e1218c99040a3272121c325064e3362087cfd31c29041e2b0833b078d037e0f98cc481a70de46058c27061a2982061c367119902665a48002812b305c612825114d9014e088837305ca0bdc66f4049992a00765518251195d00063b0832f06c222d4461885f05fe230400080c1003a074418c80490c7a19bc416878500a623140019023115a1d8419788c322520b0c17d829d020e22c2029c66f105a1e144128d0d0f6622d481288bb00a622b43a888b120b202648bb912880a722d416f866f105a1e1406988af05023bbc95888b2809300041bf80c8803b00040608361116a1d8419780430a6e000c0648313003a0bf44598049115a0bd40e380bd084e090c6ca9055021d01261b08761065e230c02188b505fe230400080c906263dd4462801d05fa22cc3058049109a1f4481287511b8a0b0c45d88b10d2e31fa024c361116a0bfc46080030086000406483131eea231430588bd0ec20cbc461885f003a0b2416f87b50f02208406c83811ea619b42dd88ab00f214bc1ff80491175007642f8361116a0bfc460800300861d8419788c3000203241898f75118a106c16f82c5063e22ec3e88781070216ec2e280791155000684c8361116a0bfc460885f08360d84021805306263dd4462885f116a0bfc46088bd06fa1d8419788c30b8a22ac2dd8043000601e445d90250892143c25d82d5109a1e3c07080df0002007203cc43109be0ccc3dc83b100de014403c80b9002a36f404a80c286fb000c1b0804300a60c4c7ba88c510be22d43b0832f118622f41c0837d105a1e14415878310be22d425d88bb01be0b0c04c829d07410e06001836100860c4c7ba88c5116a0bfc46086710c06182c82488ac86fb10c4412882b1a1a1e0c81288bb09be3304595925901c20184356405386c2217c45a82ff0ec20cbc46088c3117a074418c837d06fe18f4029866e86ff3ebc021437d90be22f445783190a92191c029c8230fde014a17fc0430a6e217c3b0832f1186000c21b926d115e1f5406782ff118a0b1406488bb16662d7c190437b838e0c3c3e58540828323040019023118e23140a0914311690cbe46380430006281c0de80ab065e22f21bac1f314b90dce54a8caf196e154c1028cb2865f0b1c612432d89ca40ca15cca6104a2302a0cfc32f065a09341918c1a829b053445a4191859a2102043c0430006430c04b902322fe057c0c8828d033e05041b982b9107e0dd44888917010e238a1bac0032046025c1ba91c511e50dd616d828d238a34cc47c419f8322050486180032046232404b88d9051a234415c883f010e237a0c8c8ab000645fc861902302be025c5d18c05033e06440ce8c4317aa29b42d5804f0bde13942188ba9074e14047258d5e86e7234447391c512150dc61fc83fb16390dbe5ba848d18490db607f812685c34214001429b85360b84247849116450b865788aee85634de439b8e37043d0a6e5938b39091a2bca124c0bd000507be56f8a17040a2b820efca89047e2a520a4cab102730c8c5444117822e04e45968263164904e60f4827b1641045e5958b2304ea2cd2088caa9156209ec54a410983be27a2035c6830d0a0aac73a920103ad006e1b7925109120dbc1ba83710b520db45d183591dda0024035921b0036296c5188027022228ac22e80f5021204f2088c01b0b520d64004921b14b615f40138d73149a3bb45188a651dc2045c0888a6b03de29a439e82491f1e1b5a088ca4d14421cdc6a1867714ce085c0fd811113be10dc15889dc822f006c2d483590012486c52d857d004e35cc5268eed1462299400785610b0229a422d8117029207bc53581391c0d07be22d82650b421a2474d88351ab620bc40a86070661045e5328a5b1f8628541e681d913ae27641fa90b50535006e2d483590012486c6b98eed09123b841938c0f160e2f1400d8193022e15840f78acd1bc61e8400c41ef8b520d6400781491c0e0f8c001414987aa0f1a08bc737178a2c1c6a18677042e30440fd89028037006c6078b67178a)) (q (ReplayFast.packedGroup 6 0x884347412582aa0602080c54b008503e61c7855881ef010c2d885151fe6092c2b540a38dc2059a03dc217016a35ac03d80a3061e062a075ce371aca085a074d2870085031e0a18042815f0c4c0d240a9808614542d28e350a8e196a052c0430a2a16940754079940a010a01ec03d00f22a841858aae80f30c941868cc880d7157c1a1403d993e2a1c0f98c92806b04fc021402b85c200ac17a81c7025e07b401a838880570ab40398043005605cc17a9299020200f492e8faf008614dc77e403d808600f417a9299062614dc8dd802b02ea05cc0e38aeb1f2e49840748798807b010c17a92990a6e00ac0b980a9210a3e5c3cc402b80860bd40e38519007a01ac001929d017a4214039853706264a64824802b15d6040480a901b26ae01e4978811a80e70504021402b8086000c94e807300d600ac01e82f50a6e4a6482481010c62406c03c82348133015c2824073808601cc0558003253a0502039c03d06c222f419788b11166049445a406b8086154c1708043027e00f41b0806b05760a4c015885f025e01b2035c02b05c201ac02181c700e6139426d84e105ea146405e904d07de07b4427861f0a06001401a80f903ae37c41c4406b8086071c170807309c24cdc26d84e50056026417a80490086216c1ad806b088e04bc69840738086139427082f5014a00dc05e93748057010c0158073027e021426f848705c101ce021802b007a0d8403984e5061101ce0219357005604fc0e38ead00fe085c109805105c2010c18982d300224d5c01e836102363f0427084d308ce11d414982bb0e1e1a540b680170c9a3702015c043027e00f417a81c700560d8c12480ae80570bd401582491b0900ae02180c726ae0d8409f802b007a071c0d881b500e63ab473d812680e7010c0da81b1018e4d5c1b0813f005622f401e80f705ea071c03987d702de049e1098313024e1d2c0bdce17217905be0e382111b3a0b640b7817b03e9031e0219357027e0bd410b80c7039249720fac29302d5072602180c70096032c7538ead1af20d3c001412785260302015c043007a03dc09f85190a6a0b8401581c909560fdc2aa40f7808604fc17a812b06da049c29a80f71b3a497477e8216837306e402140c1917a04ac387816a816f154c021403d807a0b82052c04309c21394052403d808600f441f81c7061e0bd46ca812f0706050203cc0430a320f4c4fc403d8086071c18782f51b2a04fc01e800323364d5c279929d017a1c3482a8d31201e35d42d685a506f601e40fb8201070e154c7228048807b010c0e3830f05ea365409f83910016002405b8035005600dc0fa80030c62032c10e8e93007a075c21880c08723000c17a80bd0713071c7ab8d30870f010c10f840900a50e163e080428707351432686251a610e063348c4a86ff17cc00b85ea86f3312c61983f918490dce0278d1c86cb09e4531434ba00641dc342433186ee0c6e530827918350c1e52f8c27040a0ddc9288c28857330cc53681f304f2310c9288c24853b0fe41fd8bff16c22c1214bcab719a209e465c428194b23984582426986ce2a4a12ec2051839015e02b8d7884a308140f48a5e8467298c6148307186905260a4823319360c9466f4233840a0c9c650414982922aa20efc30704c6048c53c41c58be6005c6a14049859201220dcc55303ad06be3218cba835b4afc1a541a5973a005c2f9416d98ee315c1268c628037006c90741678a620c046818f7e8217231446188bb021622d20a5c1ad0571044e02b81d68213455c321885281df2b2c5fb80d91609023e047808c81c30f4401b846b243500960128c02818b145473240278b4a17cc2f787f30042031200bc3731866009c07081130aa6005c2f0855f1cd6160c076cc17184a08fc61e40e181de005e02185530bc2005c6b9858300cf06b40704017802e176c2f085df0abe273a020cabb064e3292013c5830bb61784013804101aa11140338d73018306b4076406794ae2f6c19380668083176c2f080d5088a009c2c1855f035e39ac02080678aa62fa2020cbdb047e2f7a013c55f0bc2042412d85df0bb603046e080d5088a15fc2c087e508820f2400b85850b0615b40c78041189a019c1408a7715722a245258a950bee009c774879f0f4e19740a584cd02ce31b2033cba30096309460b8c05046608fc013814f187a1e9c8d984cd09622d2a020c06100ce0a040208ca504a232f2020c0410ada05b462b8ba719123ba43cf865d18fa38b4653825d0be905b602082511976318c5d7859d0bee3ba43cf87a70cba1dd4266816d02cf0cc434d81c48213177c2f085db0182063c6e0857f0b0216142c1856d1746059c10b8b17188e305c6268e9f1896009c0d281088323382c6e140c18322176c00b85e10182035422285530b06315c53b832718e1064606085db0bc2035422285530afe16043f285830bbe06449288eed1e6a36ec0dc81df04be2e320efc997133243b445d41b981aa111479a81b904be265c18d88ba83732e041938a3a8323176c2f080c10b0606440d6c1df05ca0c9c644419181aa1114076c55301c34c6464d82511965030606085db0bc20354222855302ce06b44df8581002e16142c185df0abe39ac07081b901da393c754877104d2262c919829d052e3a7c4ed40ed8bc2160c00b85530bbe06e40b385850b020c4c0c88213212a) (ReplayFast.packedGroup 6 0x75c4528bcc83e306c410d8181006607820dfc1810f89059e0d8821a82a702dc0f040338006054c01980b7057206040e482bd005e07ea0a9c0330392054c6e68589016e0cbc46087611a7e073a0a9c033016e0ae40c081fa8087169471940338302072490d8033001238ac77c82fb02ba02dc1b080430a060a241e0815302ce37c416782ac82cf07c455f80f110c621ac433829110c1054e01a8d78808700d405b81810392486c019816707e605740df80091c563be417d85830e6a04041b081b100863b5415690850a0a0b3416883151a9242a412985e52642054c0648b048587115c1f442b9836207240c081ea837f06c470581810392486c0df428f87820f0c2b58353002903960f681f501c909fe0fa81a502d906fe0e48ef9016e09340df8e0b025609fc68a874483d307a41478c5903e63172147c2f704f23192021c04323ae0cfa021d1d71ba6032c7b7804285130f5c900424d851e1f1414481fa83c30784126428f8f8a07843e2824c84c30ed417e832503e62df2121c61d118d082e05b81ed006a071c04282b883f7082c13081fb06c9082e6658caf05ee2a8a0fdc27504c107a65398a7104ea29d20f0c3c504160c2c60e418b9c361a0a0a7c335049100fe01f80e1052d04de0f889fd10c5041e070803f020e2a4454d82751555041e08381f304f232d2083ccc705ee32b2070c0b7007e2adc65c82e519c102460a4806381c204da01fc023156e018c193803e80c70df4668403f816e3382011c023187e00fc6514021836207d405983c103c200842b5403f8b0616a401f900d068100fe0a0858324a2353c0fa8009068607b41b483d102d9008e2dd803f1502024455381e91536008c55a8e7d145a018c0a083d1029e35cc67d8a53020e12240fa82e30a0a2e4c25085991471018e2c691650682002c004917b1fe2018a011c091154e07a454d802319f601ae499814f0b663cf4035835900120a3a0a7c14107a21fea011c091154e07a454d85bb0d12008c0a083d11ae6294c083848903ea0b8c2828b93094203cc51c4107917a3c842478a388047024455387250b76360c5228ed108b235cc5c98023145a45ec0fa806a812302440f68ed1012207b477c8a450aea127451c849b19f6124c0d881f5091216ec1f48a191ae6007c5298b93008e1eac6bf814f045e03cc55a8e2905d903ce38c8094812302dc54d89cd144e39d41fe8ab2807f00fc121406b8676367a01fc1f3040a16ec01f8cc300d6229420688a517ce3c8479e917b139a2e2c67d83e1166e011c1618ae480d708140f9803f198607d41718bb3034201ac0c5844b0a0a0f44083809080d73b446b98be700ea2b940fa848902820f442828e07094233ec5c58265008e1eb43d7879d0f16389400c8b53166e00dc035825a807f07cc05b81fb091207b424d849d1df233ec5c38bb1248e35cc01f857503422f8c13280470f561eb46bf879d029e389408f822f169e03cc7e041fb816e22945f181eb039211c466789cd0f8a37fc73a8b2f170e33ec66681fb04ca1c6448182d5124507ae1ab83550abe07aa121c1f30b76090c05b8c8e86eb0e947d54331856e1d2a126c24d185109861ba8cb682f705ec38740b181621c3c1304287a2ea1f0c8ba890f050d09f6187827c860f0cc4183431b86ee0c6c66243d586d2273204ac6890129048623b873702410f3662383cb9886199462543c78b4a0dfa12ec2e504b90f166048c0d04ea301a1daca3514660c2c51b42c5955a0b14542424d9832093460441398272303461a832714c50ce61da917b089607d40c58505020e0d04207800906710ed63bd833d1f560cfc2af900d043d09ae0fa826a8247048c1da429b81920a6a0efc141017f0fbc280816c803b00740ef801d017e29f41058a8c84c71b84463426199d2335c1318cbe817f007413c830d190902be0ba80bf015d08fe4c68870808b011413041198ad6193408c4123824607a41e24123847e098c0918c86847f323411f8caa878b0ed413d832319050efe5e7819314c90ce60c5833900164d821dec31d064221c21ddc1411a550ee6596820514450ede1bf81c52089018e0fa8062876b0ed46458c8504ea325a1dac3b51952093466043b584160c2c65840c5a3e23922021c0c50085009e0138042875b3574021406780ce010a1afc35f00850e8693a804286570cac021432d865a010a19cc33900850d261a4804280a7014c021436986d2010a17cc2f900850e7e96980428137026c021439d9752010a155c2ab00850a9e1538042846f08dc021428f851e010a090c12100850e4e9388042837b06f40214391a502010a0d4c1a90085036e06d80428713422402140bf817e010a1c1ca0700850dee75a804286db2d7c021435ba4fe010a1a7d07300850c4e936804286134a4402142f5a062010a0a8c151008507de0fb804285c3445402142d99a22010a169d26300850aee3cd8042855b49740214293a066010a096c12d0085092e6ec8042849337cc021421d9b56010a109c855008507d629a804283db134c02141c989c2010a0e3c4df008506c626d8042834b1364021418b8a26010a0c0c4e5008505d629b804282e710dc021416f8862010a0b6c5550085059e2a780428293153402141438a32010a0a0c515008504e609c8c0b064a298209fc149008504e61028138824f24ec2ea802d1eaa)))) (q (q (ReplayFast.packedGroup 6 0x3f40d28d651479040e0b780970d0616bc28688cc81fb00540ee839d05f2443203bc1410ad609542f6403183ba0e5c00a803105f20e72018ce51221900b60a0856b26de1bea00ac18f002a077410d81f9031e3adc9599084802b063c0ee821b03f205bc07e855f069a0d4444e80312006084c28183c3002a01bc016807d1e3e01dc1018223020607ac87b4015831e157c1a68351006222742db85b30b5e05bc0198399002a163c8f2816f0d0603360b281a6802b063c80182130786140c0b78ea5019a0b0415f815921ee09b47408014819b031c0a88e83117a03345878abf0daa08fc179805d0dc233b2018c89d02de09241f6904300620f0c0b18161002a08ec407810303d709b409540fd831e07740b78209043615ac2c5824901fa0e640d28d650ba903f607e81ea84130504104421b82de05042d4838d0b0a15ac104c3c10a8e400c70441f9806a063c104821b03f2077210dc1dd07320694325420980a23aba0fcc16f00de004c5e641dd831e07e442381dd1ae617520fec0cf01922c3a0fcc1dd1ae624ea04cc1f500b6128404c83a883e3082c27541dd831e49442d481f503e216140ee41f18be2071c2f741dd9ca235cc8864023831e008c92881f503e1008e01a8022839f3cf46ff81f502d9008e0c781ed00460f7c1048ef90416037a011c1f9004619fc0e788c0804707f40c781ed0652008c6b98bcd02e63bc410482bb0072091c95981dd05b2273458783cb047d08260c781ed1ae628f20fecd73031e07b40fe41f99ae6063c0f681f903fb164451e41f99cce00240088e7503ea0d0c1478ad083e339040e3872a81bf037c11941ed80a239b20f5ce4b00dd071e0198292803b0ecc00e40df84a2037c53041bf891e03ca0d9cc330702310a0d8c36f187906b60e283c706f506ae2d4837e8333158c8a5413b800e00cc0b9813b000e00cc01a81730246099c00e418d805e01fc027808503763be40c088bc831705cc01a844082e705cc001400f801e366a0c0c1ed04d505de0378339043d059e2b38df90165056e05b813f02a749440a54135a0d2071c3ed413180ca09fa06dc3fd163103661fc84011635025e01a8097034a0002061c1a51ac9025e1848002800f036c01a8007079e000a003c0070bc6025c0198367028609fc0b685010006051480380c3121a0abc06c82f50db6159c11488cd061e04c410f815b20d504c617c835d00b60a2a06cd2bf0ddd030e01982a903590226032816c800f001c015c03510bd001e0c08167018605dc1ca802b065a14042f1803306ce05dc98d83370666050406a88bd03f209a41a781ad0a1a0aac1f588490d0e04c486980d9041208441588007031e0d8a003c34f0bc600cc1b3931b01aa22f46ce8199031a0ac46c38d0b011200cc38b8ba302a62d0400f813518362db40038bca826b04d414a8b70826b1234086c0f5021a3082098c5e300660d9c98d80d5117a0ad406c911f0561036655f838f0cae04c406c81348057178c01983670186059c0bb931b072a08dc01587c921023f941a2402b8186059c0bb83950bc60d9c04b8269257e00ac31d41778bc600cc1b382f502ee062c84081ab247a4afc35841ab806622f41b3826907d60d3c0d58285011d06ae55f838f011d04667f1811883170d9c3e441778bc600cc1b3931082cf04ac06a88290bc600cc1b3827f02ce2d0c9bd83b102ee092a0b3c36704fe035401985e302ce01bc01990d5066201920b3c03306ce0bd42f180e9073e16340d9923d13da2afa061c5e300660d9c0b3818b0356030c10f41ab86ce00cc11b838f00f222f4095808e8317178c01983670762030e06185af069d030e2f180c282cf059c0c0c39f0005059e710834e82a700cc38b8ac115aa0a54569410f849e07aa062c033021e101c062411780660e2201ec3610006054c0198035005e00f41cf8237117a0cbc0428ead0bca0a9c08b82bd0d0a05dc3418fe507d6059c31e828d116a41840fe92f482cf00cc2f281ac82a700d427a403d806a0ef40178033006a370c19580330cae22f2019c0b700661cfc39c8741030206c438b81670cc606ac0a988a5031600f410d8289037e09840f881f3064a2f640cd825283e307c455141bf837e054a144c5730ae20b140f98c9084a7165c2e38819008d086e0198741035632840b381b1030202dc019874102a6062c12980330e82072605b8cca831701440c5415380661d040d5818102a506ae05b8033039206043a0816703560ae40fd41eb949e29020d5c2cb0d09059e05b80330e8206040d881c902ce06ac0f58f6f04360c7c0c081b102ce06ac0e481eb1ede086c019874105120c340e04289851206c40d5821b00661d045584289830206c40b381ab039207ac7b7821b00661d040f8c30b038107ae0c081b100120d5a0d5c1ab016e0604019874103f506ae0b380b700661d040c081c903e1059e05b80330e8206040d881c90356059c1448ccb15460c940f58c948513094c0f581c084a70c341858ab083832a240f98ca0835702dc0198741035600cc0c080b70e8207ec0d881c9020207840e0803506ea00bc2b1807f10e23ab400882c31b2107c697281e0838307ec6e681e0806702dc01941af858e06ba019c1b1006a06040e092510066012404285e51182217c18c8c32838306040d8803303e2075c45281c1115606040d8803303e2) (q (ReplayFast.packedGroup 6 0x27e0058ea48137002c752800b00c219340fe407d80ee002c0c7820b00fa031c04b81a500660504080850d0d060aac34288cd0b62026c79f8eb70c4e0f5c8f880fb0a0901f600580610386040403b8033018e00440c782c1057e0694005820b00c23adc05a80ad01e20ba422b83bb1ffa175203bc00b00c200540fd403f82aa0afc0f4400b831e082c0198061007e027c0b980770016031c052921b1c7e475c2d585a520222f241fe807c8017063c04f807702e600cc03080150016169471f80488017063c04f80770066029471f85a70b56082c90d800b1c56489c03881f5018a05cc01f8061002a25045e482bf0582081c19091f523f2113c10a884b2012406c078901107f604da052c18f013e01dc0b98061002a012204fc035031e00cc2f9816f03ce0d8400882bf007e018405d809f1d2a2304052827305d63a4414140a582de018400a8bc9019a180c052409f831e00cc2f9816f03ce0d8400882bf007e018418881630afe02fc5e4809f01522304066cba3077e199c03e40bf84e604b205dc18f006617cc1b08011057e1b7c096818f006617cc0d28361117a00440b7803f00c2005405d8bc908ee100a05dc8c1031e00cc2f981a5117a106c121403f8066033405d80bf007d03360c7820b00c200540b980771df2012205fc6030066063c05f81e70be6092483b81e3209902fe2c2803302e63b5c03bc173074601da01fc8c10066018400a818f0cc6049406680bf183e00fc61f816f0b0a371c61583f9188903360198061031e2f342f98361002102fe0c7858b0066018400a812702be3adc2c780bf019a3a42093c18f041600cc00a81271d263b941bc4127a6de07940c78061002a02fc60e82bb22b630a487b83f907f6310458785ad042203440a881fe824b01842dd85d4817f075c0b782dc814b198c204801d03ae02945d1807d017e03761fc8a5c817f064c09340a58066063c7498dc714ca2f3c2c2910a813f05bc030818f00220b0415f830f0442346400a81d7013e0fc483b910c813f063c00882c1057e0c3c03082211a3205bc00a801d034a075c2bf8e4d0516063c7058ec9221901f61738ba28023037403e816f00c2005400880bf013e05fc0be80ef014a2302077c18f01dd02fe0b78061002a063c05f85b102fa03bc0c780bf16c202ec5d19113033a0acc5fb40ef83ae3af40b440a5831e02ec7488b9f174606748a78bf6813f0c3c5e68941075608542c285a71d390046030816f013e251400880dd002a02940cb8126813f004403e801502de063c04f910301de0a7c052cbf5014a2fda077c22105e2487204fc01101ba018400a816f047a23040e581a3013e0fe462040e7831e02f475b401180c200541c2816f031e3c4405f8e4f05c2069468e8dc701ee004416181d681bb018453640bf831e2f347858940813705bc0308015031e075c0b48bcd066a3adc05a80f680fb063c0aa807d02de00545fa8bf7013602961fc8bfe813705bc5fb801517ea01840c78f1101360e8c0528585053a250204dcbf7031e0a745e6407d831e05540b78061002a2fd45fb83f917fe393c7b28dc717990186030818f00fa039c04d81cd0d060dcc155839b1e3e24ea04dc1cd02ca01da030c18f01ba039c03e81cd002a018404d83b10666230401a86c50252115c0a088bd011e06cc17091a4813701840c780dd00fa0734019820b006a1b1422b8101118205040c781b31c9e03447ee809b03520492038c03303e101860c780e7031e05940e68141075e02fc03083af00fa063c0b281cd015203740389003073a05d403980ef06c204bc7268e8f04ae2304463927d028d03be0c78e73002a038e04788bc80e3063c1d78165039a0b4a030c3af00fa063c0b281cd01520374030855f0b0215fc2c285dd029e392c0268071025e22f4071870b043a04cc103825701920a7c14040e3831e038c03e8015053501de00385cd0bb201da06ec18f01ba069407340dd83ea063c0e6814102d901f601a80dd005e063c00a81cd010a101403e911f074a0cd410b804d0c9a415408a88bd01de023a08ac14104fd03be13e90bc81bb0d8400a818f039a03741f880e30ab1037601a818f01ba03bc08a804b1d5e24ea093cbc707f22f4208ac18f039a077400a80dd076203bc0198115057e0c3c093411581de085c0c780dd1b5e482c2c5862b20aa01ca077c1dd002a063c0e680dd076200d410580330282013c5858183022a0b0414f81df03d60b4410c924f203218b460080ef0d4907ae0c78141006a013c89641df859a44b208ac1150809060e0c78035080a002c0c141dd831e039a06ec1cd02ca03720e6c03502de02120b2c3a701cf00d404240dd839a029407382171eda16ac18780dc81cf038c704850102ca039a0e6c57f07e23b742bf8e2302cb0ebc1ce40a58c9a4154052416382ea0e0c878416184fe22f432f808e82b32e8c9128227033a29742468a3081fb29742458a6a8063085c187821505ae0734691926a802b07740b0818f006203f40ac8015031e07b41c5839d05f228f207dc0fb08ad05860ee8031031e03f40ac801502c2058c1cc8a3c82c7084c280839c82c305bc0a0827f1ac905662d4838d042609241e093651d2103f601881dd02de03f41c6839703bd040e0a0856b078208e207dc2bf01fe03ec227820681fb040c0ee4031831e0dac0ee8031002a) (ReplayFast.packedGroup 6 0x13ac2448d7301e62f92011c0e906a9007600d85bb03f600645ba85950b5e16dc2d9837b00460c940f98c9519a62f9466b801d0336335402388c70ae21a2438c87ab04a618fc40a40238b7607ec2d985b70b5e159c5518ab914ae2af418586691512007455d85710e32094c03b8d83147900762af8567006611c47e986d309d60cf411683ad07ae3bda00dc01d15622a8c00c803316ea000c011837f004a00b454a801b1ae6353c9288dff04b6295c01d8489157a28a4132804707fa1eb455c879d0ce6047c1f880f5025e28ba016c01d15620064019800300460dfc551834700260b240fa80e90542160c71f803124363be491382971f1e02845258a1b03b2358447a88f711da1a7c55d4023954616942d480dd1571007600c8b750046332c00e8e2b16a2000c00d8caf005a335c01885670b5601dc7028be48063006c0198803002607d407482a1014a12ca016c003003632bc2c180332026169c0e2801303ea03a4150849507d2486c77c8cd11f1e2b8c0508bb103b2358447a88f711da1a7c66a401d803200cc5ba80490b5235cc9288dff17ca122466b82650006009400e8046804b063c00585630be1008e0118025061a305a012c27900363092011c003061a07040fd801916ea008c4e68e75167a0ff416f402383f607d4074849b09260fa477c8cf520362ba45dd8d73005a041a00cc01900430c6c06980df24a207d4074816d02821dea00ccb75004204e40118aa919be0bdc659802519d2062c1e883df07c235cc0708ae717d2066c02387ab0f5e35fc3c58de300322edc59d83d50575009655482f700d632ca011c0210046009412e8110804b01ac09c4023804204e45ba8031091e22f40fa84af095a387c22882bb226a01d4070802522ca345401180091ae6399c01c8ab114ae09dc2b7871f04a500e61028bbb15d200b65f6857703b201a2012c031091e04e41528025005900c655e820519e900b601682051576292c51792d5010500b66798bbb15d22d5c0ec8082804b367c0118d73004a08145f6809519e500965588abb037e295a010cc3d00420d1c0a5817316ea0b9424688bd03ea0edc25783a10cea1cdc398818f1576018c51782e325b60412010c17316ea0084012802d029600dc01c8b4d175e010445e808d038a00c40b8404196ea0edc257867500631cc40c7810c805b00840048d7a804b00840048d7b1965008661e802d004a0c9c0a981f50912052c7708a2902e606ac2d48b750042160439e87310bde12b470f818f08a6128c55e8a770e2e01142d0822f1b2e046c5174021864e054c0fa8173029606ac05984890e2e16a401a8b750082116c09e87f90cba11046b981410042002c52b8e07008e2af2016d21b005a0e841b788bc805b3a1490d83d106d24942012c173006a11040b9814b03562dd42d481411ae649445ed848903ea008470380b3194e002c0238265003b04743d6401b9a9e494400480e924350056025811280270b1c45e40118022025c0058567031e05a416082bf044a28f41388273119a1a0c17881568023063c00581990ace158c008801b003a004c75b915b004a3c3c0c3818900b20054073805501e201746254025843e0694005822505de15a42b38563031e00b407787cb21164a6402a81550e1e083402f807b004900b60c282be803b075c06182348037063c0058199038500560ba86fe8023002c0c781990ba9002e0c7801500c2002c1b0809b003605bc00e821f0b06021c06a802d1e2217b4881801126f20afc0368eb70062033c064901080db0afc8cc805981aa033c9ae402d80c2002c00a801b02de087c00e85830ba20164016801d031e3adc8864059803605bc0a0805904fe22f202cc18f002a002c04d801b00c205bc10f801d0b06021c05480d5066e023c6b880591d7e489407e8ba3033a01b46e9805e811f063c00a800b0136006c030816f043e00742c180a926ca023c0a080ad20a2034400e818f02b205843e5915a815b063c75b8158815305bc726812108ee038a016c0bd0059021e01a801b00c2002c00a816f0136063c43880a90c86021c7888c4a810f0d8404d80a910d621c40c78087228621d2054c8c7011f002c00d8175073901e6321832e803701840058015070e01e40c7800b0136018400a81410be605c405480e5117a02b42d5808f029604ac70583e107a23fd458f801a815b17bc2c1815a8153026c0c7806100f2002c00a80a90bde160c0a540a9829616ac15d801b8036250203cc18f0136002c0308015003a087c2c181710bde02b490d8ed5006e42140d38079015102b6030800b002a087c04d818f01ca02a6030800b002a0c1a04dc00b00c2005404d809e80f307dc03c80a5a44e183204fc1730635026e0b9814104fe002c00a800706120d840c7809b02aa0afc060409b8016001c030801502e6087c2e6801d0b06040c1c2809b080e47ec1498173025e0bc498e87e08137018400a800b02e6007419b818f22ce0d84003829f05820c2410f85cd0e16160c08183d9023222f40b590a3128101f60b781148017018400a800b037202dc1b0807d031e026c8428eb680fb00cc0c7807700fa004419a889d0137018400581c280fb01f403b83350016018400a809b013e043c12083fb04b2184c067409f80161a0c03b833500163fcc342409b80fa01dc19a818f1d6e026c04f80bd01ed))) (q (q (ReplayFast.packedGroup 6 0x1c1e3403f8012045a01ec007035900ee004835e800300d4000402ba2a200aa01bc00907d100be004901a805b2cc40154029800e1962013c0d7005500960048504804300240b6401f800e230200ec3611169006e00c800f1686016c733837a803300b41c3400f80120e7400c4007848a00241b08173001e050c13f88bd06da003c04b80070216231a00ac313015d001600285f2802700cc3a4401180661d2a003c009038e001a007c011118e000c3ea8361001e004c45a88c5060244a461688ad253a22ba009c00900061f540e383610f9e343445a88bb118a40944614011806a05cc18980c9019e00ac1908b32801f05cc0748035001e0c8442f400f802605cc00c8f21195d001e00481730066001c0058393001e0064010874b094e067a004c36102ea231c01a885f001207d445e88b51f0221743c28301002205cc001931d113d004645a8011001207d445e8175014601cc90c40119f1e180c18088271181002600488c2801f17940024009829200cc0fa84f90012001400385e50276002c01e8036801305d44608073029900161b08003006a05cc0028011006a00140b98131006a0024007800503ea050c0b980150526006404c84970092406c71f86510d0100560b98015049a006a00ac17301bd00460988084800b00d445e8009253a1f540b9801d000a01c40088d25004e1562008c01f001e05cc0088014803f002494e817323ca0bc400f4015806a082c1c88009001e1f541898173053208ac44a80a7026a00540654005806a0e4400481730d06194445e800f0626001483293131d6e0fac012821f002238dc0178298804b00d40b98d2501f1007601a817300124a7400e807107460e5c0128a6d182e1564612837923ae083c3ef8b751d922f540148ba2803b00d445e800902e6022400287c9028a00740d887df0ab10076075838d003a388a002c03500120214002809e801f00d4003800e806f1d2c0e7821e805f05cc55f4027806a0e640424025806a3802011c14303a5008600580330ef645943a6400986c2000c3ea8009118e22d446290d1115d003e042803a801300d41b08065019e05cc0ba809702da00cc0388dbb0046073c77b837b1cce003c01a836100ca05cc04b80cf02ea05b401980711b76008c0e7837b0c9e055415f808500120bfc012805f0041002601a8097019e0d840b9806502ea05b401980711b76008c0e7837b1cce002410582bc804700d40aa82bf012e02140b9803f004609bc3278e3e804300d443c401f82e60d2c15680930ffa4242005c0350066002c0108027043e048c017807f009a007a018c035019d009e019800b0042009c016c19f1eba0062013c4090042002c0198052804300847908018804300d4013802d004213d40288ec51c12000a016c1f5004e00cc27e816c804f002c0138019006a39a40b98441028207d4250850507a60f344604027806a002c0198173004e1102010c00b006600ec010802783ea05040b68019027e128477a4021806a11040bb400b806a00c40168041085200842208027001600dc07288bd24a223640d7832e806f00d4020802d08520084220800b00621cf4013803300323bb40a5921b006e236419788d50c862d64671845f19f90086019803100410106018803b806605cc010402d806a0a3415b82b50bca00b4438832f10ce21ac16d8079264900b601680310066008415780310032000c01d83e10fce42fa016c2af005900ee019803103ea05040b6803980323bb40334031806a4c7a016c12b0031008e0118c5901b2319a011c37101b6317a00ec673003a08b40a08d1a803b05b40ba80428033006400f801d1886305c19180b71879006600c8e51003e02dc00e80ec803f007400f81e1006a006400f80511cf639ac7339269118e1a0c46083bd1b45007e00c8e51003200d41008558803b00d400e801909ea021400f81b7184a310c13a8c32803f0064017807f009e021400f801d004603a40ae81ba8047008c00c84f5003e00747638b75174600b40198e1909d6095c22c803116a248b466a403180260c845a68c630462219a016c023003200bc75684f5010a00745ba8237069205040b68175007a22f4058802d22ea0322011c019005e3ab427a8e7d00fe013c00f801d1d8e008c715832b02f222f400980311979008e00c807f009e06ec042401f803a00640178ef91b0603a438e8023010a13d47568473117a06d400f830900261a0c95f828702f60232011c01d1df203a400c80811b0600bc5ba808509ea3ab40da802300261a0c1c882ab257e32bc6318bdf0642477412f8869241a0a1a011c019010a06d40c684f5010200745ba801f1c320ef43938c68803f0ef432b401d80060064017807f009e00ec042818f1d5a13d405b8fed02e60f241f08023003a0e8415d8343118230f401c801f167900e613d81db15ba2f7c5d78cb91bc606543cf8cbb0cba4014727401f95d233ac5dd808b003e378c0ec87a30f1a027200ec0b7003213d400e403196ea0c0c182848d044e2f7c1518bae805b476459d4023803213d405b815d074200760d888bc8033006405b801b80322dd400d85bb03f600740168aa306162a242dd81fb0066008c2758ef90912126c55e8d7306b228f452b8e2901e62aea016cb75064a07cc64a8dff19ae00b48058cd4805b07cc1928c9500463be45d881a10066) (ReplayFast.packedGroup 3 0x7c25a800e802300b4457400f80160c740e881c919bd003605b816f0282008401e801a8017230c004c0030066007c00e800f00660c5c024803b001200cc008800b00720f841ef80911f1e42141ad89d31a0a0cba005c0470082057407640098016050c019805b094e00341ee80b90156128402280231dda0d6400480110026157c01f801900821b6a006c033001a03fc0218eed037a004400cc06f063a00940178037078200d40f7802b0772009c54e85af0051004600580330032129c00840098012059a01ac03500ad012e01a8130809300d40048088808f00d40c8404580120eea021c0351b85010601a8180800f)) (q (ReplayFast.packedGroup 2 0x12c00240078016098c003400f83a2004a003c361116a001c00f8643118d001e00388c7001e44a4891800303aa22b2003c007001f0c0446340078f9a34243b288c6800b00140018141004100160078009003e001c0028031002100160048005002e001c00f831d002a368c463401386c2007c08488b4801f) (ReplayFast.packedGroup 1 0x2400380030002003403e8004800f002c00384090006007c463816f001d001e1b08007117a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24339 : (runProg 6 (evenMask 217) (s24339,get4 s24339 0) p24339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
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
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h39 h64 h76 h78 h79 h80 h88 h103 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4053 u12 12) u15 15) u76 76) u79 79)
  have u81 := (R (R (R (R Z4054 u12 12) u15 15) u76 76) u79 79)
  have u33 := (R (R (R (R Z4055 u12 12) u15 15) u76 76) u79 79)
  have u97 := (R (R (R (R Z4056 u12 12) u15 15) u76 76) u79 79)
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have good : Claims4 f s24339 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1172 u24 24),Z5708,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1996 39),(R (R Z7640 u24 24) u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z2731 u125 125)⟩,⟨⟨Z190,Z4788,Z190,Z190⟩,⟨Z1407,Z6843,Z1407,Z1407⟩,⟨Z2185,(R (R Z7732 u64 64) u128 128),Z2185,Z2185⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨(R u65 Z452 65),(R (R Z4972 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1557 29),Z7101,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u109 Z2319 109),Z3041⟩,⟨⟨Z981,(R (R Z5219 u15 15) u79 79),Z981,Z981⟩,⟨Z1835,(R (R Z7361 u64 64) u128 128),Z1835,Z1835⟩,(R u113 Z2550 113),Z3335⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1281 93),(R (R Z6736 u24 24) u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2043,(R (R Z7657 u24 24) u88 88),Z2043,Z2043⟩,Z2771⟩,⟨⟨Z276,Z4872,Z276,Z276⟩,⟨Z1431,Z6861,Z1431,Z1431⟩,⟨Z2230,(R (R Z7758 u64 64) u128 128),Z2230,Z2230⟩,Z2959⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R (R Z4998 u12 12) u76 76),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z7137,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u109 Z2363 109),Z3061⟩,⟨⟨Z1005,(R (R Z5264 u15 15) u79 79),Z1005,Z1005⟩,⟨Z1857,(R (R Z7510 u24 24) u88 88),Z1857,Z1857⟩,(R u49 Z2590 49),Z3489⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1343,Z6797,Z1343,Z1343⟩,⟨(R Z2079 u103 103),(R (R Z7674 u24 24) u88 88),(R Z2079 u103 103),(R Z2079 u103 103)⟩,Z2792⟩,⟨⟨Z300,(R (R (R (R Z4933 u12 12) u15 15) u76 76) u79 79),Z300,Z300⟩,⟨(R Z1465 u76 76),(R (R Z6905 u24 24) u88 88),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2250,Z7797,Z2250,Z2250⟩,Z2984⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z5017 u12 12) u76 76),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R Z1761 u97 97),(R (R Z7176 u24 24) u88 88),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R Z2457 u16 16),Z3098⟩,⟨⟨(R Z1040 u88 88),Z5353,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1905 109),(R (R Z7565 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2639,Z3566⟩⟩,⟨⟨⟨Z141,(R (R Z4735 u12 12) u76 76),Z141,Z141⟩,⟨Z1369,(R (R Z6822 u24 24) u88 88),Z1369,Z1369⟩,⟨Z2156,Z7703,Z2156,Z2156⟩,(R Z2839 u103 103)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4952 u12 12) u76 76),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1505 29),Z7010,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2280,(R (R Z7826 u64 64) u128 128),Z2280,Z2280⟩,Z3005⟩,⟨⟨(R Z932 u81 81),(R (R Z5044 u12 12) u76 76),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1819,Z7318,Z1819,Z1819⟩,(R u113 Z2507 113),Z3211⟩,⟨⟨(R Z1121 u24 24),Z5570,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1963,Z7606,Z1963,Z1963⟩,Z2670,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1190,Z5757,Z1190,Z1190⟩,⟨Z2030,(R (R Z7644 u24 24) u88 88),Z2030,Z2030⟩,Z2748⟩,⟨⟨Z194,Z4797,Z194,Z194⟩,⟨Z1411,(R (R Z6847 u64 64) u128 128),Z1411,Z1411⟩,⟨Z2189,(R (R Z7740 u64 64) u128 128),Z2189,Z2189⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4979 u12 12) u76 76),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1580 93),(R (R Z7109 u24 24) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u45 Z2331 45),Z3045⟩,⟨⟨(R Z985 u81 81),(R (R Z5223 u15 15) u79 79),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1845,(R (R Z7376 u64 64) u128 128),Z1845,Z1845⟩,(R u113 Z2554 113),Z3352⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1293 93),(R (R Z6747 u64 64) u128 128),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2047,(R (R Z7661 u24 24) u88 88),Z2047,Z2047⟩,Z2775⟩,⟨⟨Z283,Z4902,Z283,Z283⟩,⟨Z1443,(R (R Z6868 u64 64) u128 128),Z1443,Z1443⟩,⟨Z2236,Z7769,Z2236,Z2236⟩,Z2967⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z5002 u12 12) u76 76),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1712,(R (R Z7144 u64 64) u128 128),Z1712,Z1712⟩,(R u45 Z2383 45),Z3068⟩,⟨⟨Z1019,(R (R Z5282 u15 15) u79 79),Z1019,Z1019⟩,⟨Z1861,Z7532,Z1861,Z1861⟩,(R u113 Z2604 113),Z3498⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1349,Z6803,Z1349,Z1349⟩,⟨(R u45 Z2084 45),(R (R Z7683 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u39 Z2807 39)⟩,⟨⟨(R Z347 u79 79),(R (R Z4937 u12 12) u76 76),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u29 Z1474 29),(R (R Z6959 u24 24) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2259,Z7806,Z2259,Z2259⟩,Z2988⟩,⟨⟨Z894,(R (R Z5022 u12 12) u76 76),Z894,Z894⟩,⟨(R u39 Z1770 39),(R (R Z7231 u24 24) u88 88),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R (R Z2461 u16 16) u64 64),Z3102⟩,⟨⟨(R u93 Z1076 93),Z5376,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,(R (R Z7570 u24 24) u88 88),Z1924,Z1924⟩,Z2652,Z3595⟩⟩,⟨⟨⟨Z160,(R (R Z4739 u12 12) u76 76),Z160,Z160⟩,⟨Z1390,(R (R Z6826 u24 24) u88 88),Z1390,Z1390⟩,⟨Z2170,(R (R Z7711 u64 64) u128 128),Z2170,Z2170⟩,Z2846⟩,⟨⟨(R u80 Z388 80),(R (R Z4956 u12 12) u76 76),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1528 93),(R (R Z7026 u64 64) u128 128),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2291 u76 76),(R (R Z7832 u64 64) u128 128),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3023⟩,⟨⟨Z941,(R (R Z5048 u12 12) u76 76),Z941,Z941⟩,⟨Z1823,(R (R Z7334 u24 24) u88 88),Z1823,Z1823⟩,(R u113 Z2515 113),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z1139,Z5581,Z1139,Z1139⟩,⟨Z1968,(R (R Z7617 u64 64) u128 128),Z1968,Z1968⟩,Z2674,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1194,Z5865,Z1194,Z1194⟩,⟨(R u39 Z2035 39),(R (R Z7648 u24 24) u88 88),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z2757⟩,⟨⟨(R u65 Z227 65),Z4825,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1415,Z6851,Z1415,Z1415⟩,⟨Z2209,Z7745,Z2209,Z2209⟩,(R u113 Z2934 113)⟩,⟨⟨(R u78 Z491 78),(R (R Z4987 u12 12) u76 76),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1592 93),(R (R Z7113 u24 24) u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u45 Z2337 45),Z3049⟩,⟨⟨Z991,(R (R Z5234 u15 15) u79 79),Z991,Z991⟩,⟨Z1849,Z7492,Z1849,Z1849⟩,(R u113 Z2558 113),Z3397⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3847,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1321,(R (R Z6767 u24 24) u88 88),Z1321,Z1321⟩,⟨Z2067,(R (R Z7665 u24 24) u88 88),Z2067,Z2067⟩,Z2779⟩,⟨⟨(R u78 Z287 78),(R (R (R (R Z4924 u12 12) u15 15) u76 76) u79 79),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1450,(R (R Z6873 u64 64) u128 128),Z1450,Z1450⟩,⟨Z2240,Z7776,Z2240,Z2240⟩,Z2972⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z5007 u12 12) u76 76),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R Z1737 u33 33),Z7148,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u45 Z2394 45),Z3080⟩,⟨⟨Z1029,(R (R Z5302 u15 15) u79 79),Z1029,Z1029⟩,⟨Z1865,(R (R Z7545 u64 64) u128 128),Z1865,Z1865⟩,(R u113 Z2614 113),Z3506⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1354,Z6810,Z1354,Z1354⟩,⟨(R u109 Z2121 109),Z7688,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2820⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z4941 u12 12) u76 76),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u93 Z1486 93),(R (R Z6974 u24 24) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2268 u12 12),(R (R Z7811 u64 64) u128 128),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z2992⟩,⟨⟨(R Z908 u17 17),(R (R Z5027 u12 12) u76 76),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1801,(R (R Z7271 u64 64) u128 128),Z1801,Z1801⟩,(R u80 Z2476 80),(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u93 Z1088 93),Z5433,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1951,(R (R Z7574 u24 24) u88 88),Z1951,Z1951⟩,Z2662,Z3617⟩⟩,⟨⟨⟨Z174,(R (R Z4747 u12 12) u76 76),Z174,Z174⟩,⟨Z1394,Z6830,Z1394,Z1394⟩,⟨Z2176,(R (R Z7717 u64 64) u128 128),Z2176,Z2176⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R Z402 u88 88),(R (R Z4961 u12 12) u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z7061,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2297 45),Z7840,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3030⟩,⟨⟨(R Z962 u17 17),(R (R Z5054 u12 12) u76 76),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1827,(R (R Z7340 u24 24) u88 88),Z1827,Z1827⟩,(R u49 Z2524 49),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z1144 u88 88),Z5598,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1973,(R (R Z7631 u64 64) u128 128),Z1973,Z1973⟩,Z2678,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1198 u88 88),Z6726,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2039 39),(R (R Z7652 u24 24) u88 88),(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z2764⟩,⟨⟨Z247,Z4846,Z247,Z247⟩,⟨Z1422,Z6857,Z1422,Z1422⟩,⟨Z2220,Z7749,Z2220,Z2220⟩,Z2950⟩,⟨⟨(R u78 Z504 78),(R (R Z4991 u12 12) u76 76),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R (R Z1627 u16 16) u24 24),Z7119,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u109 (R u78 Z2359 78) 109),Z3054⟩,⟨⟨Z998,(R (R Z5256 u15 15) u79 79),Z998,Z998⟩,⟨Z1853,(R (R Z7503 u24 24) u88 88),Z1853,Z1853⟩,(R u49 Z2579 49),Z3418⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3855,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1330,Z6774,Z1330,Z1330⟩,⟨Z2071,(R (R Z7670 u24 24) u88 88),Z2071,Z2071⟩,Z2783⟩,⟨⟨(R u78 Z291 78),(R (R (R (R Z4928 u12 12) u15 15) u76 76) u79 79),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1460 u76 76),(R (R Z6880 u64 64) u128 128),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2244,(R (R Z7790 u64 64) u128 128),Z2244,Z2244⟩,Z2978⟩,⟨⟨(R u78 Z715 78),(R (R Z5011 u12 12) u76 76),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1752,Z7156,Z1752,Z1752⟩,(R u109 Z2420 109),Z3088⟩,⟨⟨(R Z1036 u88 88),(R (R Z5311 u15 15) u79 79),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1869,Z7552,Z1869,Z1869⟩,Z2626,Z3534⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1358,(R (R Z6818 u24 24) u88 88),Z1358,Z1358⟩,⟨Z2136,Z7697,Z2136,Z2136⟩,(R Z2834 u103 103)⟩,⟨⟨Z357,(R (R Z4948 u12 12) u76 76),Z357,Z357⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨Z2273,Z7818,Z2273,Z2273⟩,Z2996⟩,⟨⟨Z926,(R (R Z5039 u12 12) u76 76),Z926,Z926⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7289 u64 64) u128 128),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u49 Z2492 49),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z1114,Z5491,Z1114,Z1114⟩,⟨Z1957,Z7589,Z1957,Z1957⟩,Z2666,Z3632⟩⟩,⟨⟨⟨Z183,(R (R Z4768 u15 15) u79 79),Z183,Z183⟩,⟨Z1402,Z6839,Z1402,Z1402⟩,⟨Z2180,(R (R Z7726 u64 64) u128 128),Z2180,Z2180⟩,Z2878⟩,⟨⟨(R u65 Z440 65),(R (R Z4965 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z7083 u24 24) u88 88),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2313 109),(R (R Z7847 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3034⟩,⟨⟨Z971,(R (R Z5197 u15 15) u79 79),Z971,Z971⟩,⟨Z1831,Z7346,Z1831,Z1831⟩,(R u49 Z2530 49),Z3325⟩,⟨⟨Z1148,Z5615,Z1148,Z1148⟩,⟨(R u39 Z1983 39),(R (R Z7636 u24 24) u88 88),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u113 Z2708 113),Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1173 u24 24),Z5710,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z1998 39),(R (R Z7641 u24 24) u88 88),(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z2734⟩,⟨⟨(R Z191 u76 76),Z4792,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1408,Z6844,Z1408,Z1408⟩,⟨Z2186,Z7733,Z2186,Z2186⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨(R Z455 u77 77),(R (R Z4976 u12 12) u76 76),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1564 29),(R (R Z7106 u64 64) u128 128),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u109 Z2322 109),Z3042⟩,⟨⟨Z982,(R (R Z5220 u15 15) u79 79),Z982,Z982⟩,⟨Z1836,(R (R Z7369 u64 64) u128 128),Z1836,Z1836⟩,(R u113 Z2551 113),Z3337⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1286 93),Z6740,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2044,(R (R Z7658 u24 24) u88 88),Z2044,Z2044⟩,Z2772⟩,⟨⟨Z277,Z4886,Z277,Z277⟩,⟨(R Z1437 u12 12),(R (R Z6862 u64 64) u128 128),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2232,(R (R Z7762 u64 64) u128 128),Z2232,Z2232⟩,Z2961⟩,⟨⟨Z554,(R (R Z4999 u12 12) u76 76),Z554,Z554⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z7138,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u109 (R u78 Z2364 78) 109),Z3062⟩,⟨⟨Z1009,(R (R Z5265 u15 15) u79 79),Z1009,Z1009⟩,⟨Z1858,(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),Z1858,Z1858⟩,(R u49 Z2591 49),Z3491⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1344,Z6799,Z1344,Z1344⟩,⟨(R Z2080 u103 103),(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),(R Z2080 u103 103),(R Z2080 u103 103)⟩,(R u39 Z2795 39)⟩,⟨⟨(R u39 Z310 39),(R (R (R (R Z4934 u12 12) u15 15) u76 76) u79 79),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1468 29),(R (R Z6920 u24 24) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2253,Z7798,Z2253,Z2253⟩,Z2985⟩,⟨⟨(R u80 Z823 80),(R (R Z5018 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R Z1762 u97 97),(R (R Z7215 u24 24) u88 88),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R (R Z2458 u16 16) u64 64),(R Z3099 u128 128)⟩,⟨⟨(R Z1041 u88 88),Z5363,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1906 109),(R (R Z7567 u24 24) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2645,Z3581⟩⟩,⟨⟨⟨Z147,(R (R Z4736 u12 12) u76 76),Z147,Z147⟩,⟨Z1377,(R (R Z6823 u24 24) u88 88),Z1377,Z1377⟩,⟨Z2157,(R (R Z7704 u64 64) u128 128),Z2157,Z2157⟩,Z2840⟩,⟨⟨Z380,(R (R Z4953 u12 12) u76 76),Z380,Z380⟩,⟨(R u29 Z1507 29),(R (R Z7015 u64 64) u128 128),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2282,(R (R Z7829 u64 64) u128 128),Z2282,Z2282⟩,Z3006⟩,⟨⟨(R Z933 u81 81),(R (R Z5045 u12 12) u76 76),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1820,(R (R Z7319 u64 64) u128 128),Z1820,Z1820⟩,(R u113 Z2508 113),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z1127,Z5577,Z1127,Z1127⟩,⟨Z1965,Z7607,Z1965,Z1965⟩,Z2671,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1191,Z5770,Z1191,Z1191⟩,⟨(R u39 Z2032 39),(R (R Z7645 u24 24) u88 88),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2749⟩,⟨⟨(R u1 Z195 1),Z4798,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1412,Z6848,Z1412,Z1412⟩,⟨Z2197,Z7741,Z2197,Z2197⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z4980 u12 12) u76 76),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u93 Z1581 93),(R (R Z7110 u24 24) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u45 Z2332 45),Z3046⟩,⟨⟨(R Z986 u81 81),(R (R Z5224 u15 15) u79 79),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1846,Z7378,Z1846,Z1846⟩,(R u113 Z2555 113),Z3357⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1299 93),(R (R Z6752 u24 24) u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2048,(R (R Z7662 u24 24) u88 88),Z2048,Z2048⟩,Z2776⟩,⟨⟨(R u78 Z284 78),(R (R (R (R Z4921 u12 12) u15 15) u76 76) u79 79),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1444,Z6869,Z1444,Z1444⟩,⟨Z2237,Z7770,Z2237,Z2237⟩,Z2968⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z5003 u12 12) u76 76),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1723,Z7145,Z1723,Z1723⟩,(R u45 (R u39 Z2384 39) 45),Z3072⟩,⟨⟨Z1023,(R (R Z5294 u15 15) u79 79),Z1023,Z1023⟩,⟨Z1862,Z7533,Z1862,Z1862⟩,(R u113 Z2605 113),Z3500⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1350,(R (R Z6805 u64 64) u128 128),Z1350,Z1350⟩,⟨(R u109 Z2110 109),(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2815⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z4938 u12 12) u76 76),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z6971 u24 24) u88 88),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R Z2265 u12 12),(R (R Z7807 u64 64) u128 128),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z2989⟩,⟨⟨Z895,(R (R Z5023 u12 12) u76 76),Z895,Z895⟩,⟨(R Z1789 u33 33),(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u80 Z2468 80),(R Z3103 u128 128)⟩,⟨⟨(R u93 Z1077 93),Z5380,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1937,(R (R Z7571 u24 24) u88 88),Z1937,Z1937⟩,Z2659,Z3613⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4740 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1391,(R (R Z6827 u24 24) u88 88),Z1391,Z1391⟩,⟨Z2171,Z7712,Z2171,Z2171⟩,Z2852⟩,⟨⟨(R u80 Z390 80),(R (R Z4957 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z7041 u24 24) u88 88),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R Z2292 u76 76),(R (R Z7836 u64 64) u128 128),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3026⟩,⟨⟨Z953,(R (R Z5049 u12 12) u76 76),Z953,Z953⟩,⟨Z1824,(R (R Z7335 u24 24) u88 88),Z1824,Z1824⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z1140,Z5585,Z1140,Z1140⟩,⟨Z1969,Z7618,Z1969,Z1969⟩,Z2675,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1195 u88 88),Z5871,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2036 39),(R (R Z7649 u24 24) u88 88),(R u39 Z2036 39),(R u39 Z2036 39)⟩,Z2759⟩,⟨⟨(R u65 Z232 65),Z4831,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1417,Z6852,Z1417,Z1417⟩,⟨Z2217,Z7746,Z2217,Z2217⟩,(R u113 Z2939 113)⟩,⟨⟨(R u78 Z492 78),(R (R Z4988 u12 12) u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 Z1594 93),(R (R Z7115 u24 24) u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u109 Z2356 109),Z3050⟩,⟨⟨Z992,(R (R Z5246 u15 15) u79 79),Z992,Z992⟩,⟨Z1850,Z7496,Z1850,Z1850⟩,Z2574,Z3399⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3848,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1322,Z6769,Z1322,Z1322⟩,⟨Z2068,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),Z2068,Z2068⟩,Z2780⟩,⟨⟨(R u78 Z288 78),(R (R (R (R Z4925 u12 12) u15 15) u76 76) u79 79),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1452,Z6874,Z1452,Z1452⟩,⟨Z2241,(R (R Z7781 u64 64) u128 128),Z2241,Z2241⟩,Z2973⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z5008 u12 12) u76 76),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1749,(R (R Z7151 u64 64) u128 128),Z1749,Z1749⟩,(R u45 (R u39 Z2396 39) 45),Z3082⟩,⟨⟨Z1030,(R (R Z5307 u15 15) u79 79),Z1030,Z1030⟩,⟨Z1866,Z7547,Z1866,Z1866⟩,(R u113 Z2615 113),Z3528⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1355,Z6813,Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z7689,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2822⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4942 u12 12) u76 76),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1489 93),(R (R Z6975 u24 24) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2269,(R (R Z7814 u64 64) u128 128),Z2269,Z2269⟩,Z2993⟩,⟨⟨Z920,(R (R Z5028 u12 12) u76 76),Z920,Z920⟩,⟨Z1811,Z7273,Z1811,Z1811⟩,(R u80 Z2479 80),(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R Z1091 u81 81),Z5441,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1953,(R (R Z7576 u24 24) u88 88),Z1953,Z1953⟩,Z2663,Z3618⟩⟩,⟨⟨⟨Z177,(R (R Z4748 u12 12) u76 76),Z177,Z177⟩,⟨Z1395,Z6831,Z1395,Z1395⟩,⟨Z2177,Z7720,Z2177,Z2177⟩,Z2867⟩,⟨⟨Z406,(R (R Z4962 u12 12) u76 76),Z406,Z406⟩,⟨(R u93 Z1533 93),Z7066,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2299 45),(R (R Z7841 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3031⟩,⟨⟨Z967,(R (R Z5055 u12 12) u76 76),Z967,Z967⟩,⟨Z1828,(R (R Z7341 u24 24) u88 88),Z1828,Z1828⟩,(R u49 Z2525 49),(R Z3263 u125 125)⟩,⟨⟨(R Z1145 u88 88),Z5608,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1974,(R (R Z7633 u24 24) u88 88),Z1974,Z1974⟩,Z2679,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3794,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1199 u88 88),(R (R Z6730 u64 64) u128 128),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2040 39),(R (R Z7653 u24 24) u88 88),(R u39 Z2040 39),(R u39 Z2040 39)⟩,Z2768⟩,⟨⟨Z263,Z4848,Z263,Z263⟩,⟨Z1424,Z6858,Z1424,Z1424⟩,⟨Z2223,(R (R Z7753 u64 64) u128 128),Z2223,Z2223⟩,Z2952⟩,⟨⟨(R Z509 u76 76),(R (R Z4992 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1628 u24 24) u64 64),Z7120,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u109 Z2360 109),Z3055⟩,⟨⟨Z999,(R (R Z5258 u15 15) u79 79),Z999,Z999⟩,⟨Z1854,(R (R Z7505 u24 24) u88 88),Z1854,Z1854⟩,(R u49 Z2587 49),Z3422⟩⟩,⟨⟨⟨Z88,Z3857,Z88,Z88⟩,⟨Z1335,(R (R Z6778 u64 64) u128 128),Z1335,Z1335⟩,⟨Z2072,(R (R Z7671 u24 24) u88 88),Z2072,Z2072⟩,Z2785⟩,⟨⟨Z292,(R (R (R (R Z4930 u12 12) u15 15) u76 76) u79 79),Z292,Z292⟩,⟨(R Z1462 u76 76),(R (R Z6882 u64 64) u128 128),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2245,(R (R Z7793 u64 64) u128 128),Z2245,Z2245⟩,Z2979⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z5012 u12 12) u76 76),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1755,(R (R Z7157 u64 64) u128 128),Z1755,Z1755⟩,(R (R Z2433 u79 79) u103 103),Z3092⟩,⟨⟨(R Z1037 u88 88),(R (R Z5312 u15 15) u79 79),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1870,(R (R Z7556 u64 64) u128 128),Z1870,Z1870⟩,Z2628,Z3536⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1359,(R (R Z6819 u24 24) u88 88),Z1359,Z1359⟩,⟨Z2150,Z7698,Z2150,Z2150⟩,(R Z2836 u103 103)⟩,⟨⟨Z360,(R (R Z4949 u12 12) u76 76),Z360,Z360⟩,⟨(R u29 Z1501 29),(R (R Z6991 u64 64) u128 128),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2274,Z7820,Z2274,Z2274⟩,Z2997⟩,⟨⟨Z927,(R (R Z5040 u12 12) u76 76),Z927,Z927⟩,⟨(R Z1815 u97 97),(R (R Z7292 u64 64) u128 128),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u49 Z2496 49),(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R Z1117 u24 24),Z5509,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1960,(R (R Z7596 u64 64) u128 128),Z1960,Z1960⟩,Z2667,Z3633⟩⟩,⟨⟨⟨Z186,(R (R Z4775 u15 15) u79 79),Z186,Z186⟩,⟨Z1403,Z6840,Z1403,Z1403⟩,⟨Z2182,(R (R Z7729 u64 64) u128 128),Z2182,Z2182⟩,(R Z2887 u128 128)⟩,⟨⟨(R u65 Z441 65),(R (R Z4966 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1553,Z7089,Z1553,Z1553⟩,⟨(R u109 Z2314 109),(R (R Z7848 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3035⟩,⟨⟨Z972,(R (R Z5204 u15 15) u79 79),Z972,Z972⟩,⟨Z1832,Z7351,Z1832,Z1832⟩,(R u49 Z2531 49),Z3326⟩,⟨⟨Z1167,Z5616,Z1167,Z1167⟩,⟨(R u39 Z1984 39),(R (R Z7637 u24 24) u88 88),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u113 Z2713 113),Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1186,Z5715,Z1186,Z1186⟩,⟨(R u39 Z2001 39),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2736⟩,⟨⟨(R Z192 u76 76),Z4795,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1409,Z6845,Z1409,Z1409⟩,⟨Z2187,Z7734,Z2187,Z2187⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨Z459,(R (R Z4977 u12 12) u76 76),Z459,Z459⟩,⟨(R u29 Z1566 29),(R (R Z7107 u24 24) u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3043⟩,⟨⟨(R Z983 u81 81),(R (R Z5221 u15 15) u79 79),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1837,Z7371,Z1837,Z1837⟩,(R u113 Z2552 113),Z3339⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1287 93),Z6742,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2045,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),Z2045,Z2045⟩,Z2773⟩,⟨⟨(R u78 Z281 78),Z4887,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1440,Z6863,Z1440,Z1440⟩,⟨Z2233,(R (R Z7767 u64 64) u128 128),Z2233,Z2233⟩,Z2962⟩,⟨⟨Z558,(R (R Z5000 u12 12) u76 76),Z558,Z558⟩,⟨(R u80 Z1638 80),Z7139,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u109 (R u78 Z2365 78) 109),Z3066⟩,⟨⟨Z1017,(R (R Z5271 u15 15) u79 79),Z1017,Z1017⟩,⟨Z1859,(R (R Z7521 u64 64) u128 128),Z1859,Z1859⟩,(R u113 Z2602 113),Z3493⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1347,Z6801,Z1347,Z1347⟩,⟨(R Z2081 u103 103),(R (R Z7678 u24 24) u88 88),(R Z2081 u103 103),(R Z2081 u103 103)⟩,Z2796⟩,⟨⟨Z329,(R (R (R (R Z4935 u12 12) u15 15) u76 76) u79 79),Z329,Z329⟩,⟨(R u29 Z1470 29),(R (R Z6947 u24 24) u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2254,(R (R Z7802 u64 64) u128 128),Z2254,Z2254⟩,Z2986⟩,⟨⟨(R u80 (R (R Z828 u76 76) u79 79) 80),(R (R Z5019 u12 12) u76 76),(R u80 (R (R Z828 u76 76) u79 79) 80),(R u80 (R (R Z828 u76 76) u79 79) 80)⟩,⟨(R Z1763 u97 97),(R (R Z7229 u24 24) u88 88),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R (R Z2459 u16 16) u64 64),(R Z3100 u128 128)⟩,⟨⟨(R u29 Z1044 29),Z5373,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),(R (R Z7568 u24 24) u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2646,Z3582⟩⟩,⟨⟨⟨Z148,(R (R Z4737 u12 12) u76 76),Z148,Z148⟩,⟨Z1380,(R (R Z6824 u24 24) u88 88),Z1380,Z1380⟩,⟨Z2159,Z7706,Z2159,Z2159⟩,Z2841⟩,⟨⟨(R u80 Z381 80),(R (R Z4954 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1509 29),Z7017,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2285,Z7830,Z2285,Z2285⟩,Z3009⟩,⟨⟨(R Z934 u81 81),(R (R Z5046 u12 12) u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1821,(R (R Z7332 u24 24) u88 88),Z1821,Z1821⟩,(R u113 Z2511 113),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z1128,Z5578,Z1128,Z1128⟩,⟨Z1966,(R (R Z7611 u64 64) u128 128),Z1966,Z1966⟩,Z2672,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1192,Z5800,Z1192,Z1192⟩,⟨(R u39 Z2033 39),(R (R Z7646 u24 24) u88 88),(R u39 Z2033 39),(R u39 Z2033 39)⟩,Z2750⟩,⟨⟨(R u65 Z221 65),Z4800,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1413,Z6849,Z1413,Z1413⟩,⟨Z2198,Z7742,Z2198,Z2198⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z483 u12 12),(R (R Z4981 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1583 93),(R (R Z7111 u24 24) u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u45 Z2334 45),Z3047⟩,⟨⟨(R Z988 u81 81),(R (R Z5231 u15 15) u79 79),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1847,(R (R Z7382 u64 64) u128 128),Z1847,Z1847⟩,(R u113 Z2556 113),Z3375⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3832,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1304 u81 81),Z6759,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2049,(R (R Z7663 u24 24) u88 88),Z2049,Z2049⟩,Z2777⟩,⟨⟨Z285,(R (R (R (R Z4922 u12 12) u15 15) u76 76) u79 79),Z285,Z285⟩,⟨Z1446,Z6871,Z1446,Z1446⟩,⟨Z2238,Z7771,Z2238,Z2238⟩,Z2969⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z5005 u12 12) u76 76),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R Z1735 u33 33),Z7146,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u45 Z2385 45),(R Z3073 u64 64)⟩,⟨⟨Z1024,(R (R Z5296 u15 15) u79 79),Z1024,Z1024⟩,⟨Z1863,Z7537,Z1863,Z1863⟩,(R u113 Z2612 113),Z3503⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3877,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1351,(R (R Z6806 u24 24) u88 88),Z1351,Z1351⟩,⟨(R u109 Z2115 109),(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2817⟩,⟨⟨(R Z349 u103 103),(R (R Z4939 u12 12) u76 76),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1484 93),(R (R Z6972 u24 24) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2266 u12 12),Z7808,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z2990⟩,⟨⟨(R Z906 u17 17),(R (R Z5025 u12 12) u76 76),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1799,(R (R Z7264 u64 64) u128 128),Z1799,Z1799⟩,(R u80 Z2470 80),(R Z3104 u128 128)⟩,⟨⟨(R u93 Z1082 93),Z5381,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,(R (R Z7572 u24 24) u88 88),Z1943,Z1943⟩,Z2660,Z3614⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4745 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1392,(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),Z1392,Z1392⟩,⟨Z2172,Z7715,Z2172,Z2172⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z392,(R (R Z4959 u12 12) u76 76),Z392,Z392⟩,⟨(R u93 Z1530 93),(R (R Z7056 u24 24) u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2293 u76 76),Z7838,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3028⟩,⟨⟨(R Z959 u17 17),(R (R Z5051 u12 12) u76 76),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1825,(R (R Z7336 u24 24) u88 88),Z1825,Z1825⟩,Z2522,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z1142 u88 88),Z5588,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1971,(R (R Z7622 u64 64) u128 128),Z1971,Z1971⟩,Z2676,Z3679⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3767,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1196 u88 88),(R (R Z6719 u24 24) u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2037 39),(R (R Z7650 u24 24) u88 88),(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z2762⟩,⟨⟨(R u65 Z233 65),Z4835,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1418,(R (R Z6855 u64 64) u128 128),Z1418,Z1418⟩,⟨Z2218,(R (R Z7747 u64 64) u128 128),Z2218,Z2218⟩,(R Z2942 u125 125)⟩,⟨⟨(R u78 Z502 78),(R (R Z4989 u12 12) u76 76),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R Z1604 u79 79),(R (R Z7116 u24 24) u88 88),(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R u109 Z2357 109),Z3051⟩,⟨⟨Z993,(R (R Z5252 u15 15) u79 79),Z993,Z993⟩,⟨Z1851,(R (R Z7500 u64 64) u128 128),Z1851,Z1851⟩,Z2575,Z3413⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3852,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1323,Z6771,Z1323,Z1323⟩,⟨Z2069,(R (R Z7667 u24 24) u88 88),Z2069,Z2069⟩,Z2781⟩,⟨⟨Z289,(R (R (R (R Z4926 u12 12) u15 15) u76 76) u79 79),Z289,Z289⟩,⟨Z1454,Z6875,Z1454,Z1454⟩,⟨Z2242,Z7782,Z2242,Z2242⟩,Z2975⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z5009 u12 12) u76 76),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1750,Z7152,Z1750,Z1750⟩,(R u109 Z2409 109),Z3086⟩,⟨⟨Z1031,(R (R Z5309 u15 15) u79 79),Z1031,Z1031⟩,⟨Z1867,Z7550,Z1867,Z1867⟩,(R u113 Z2616 113),Z3531⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1356,Z6814,Z1356,Z1356⟩,⟨(R u109 Z2128 109),Z7691,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2828⟩,⟨⟨Z353,(R (R Z4945 u12 12) u76 76),Z353,Z353⟩,⟨(R u93 Z1490 93),(R (R Z6979 u24 24) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2270,(R (R Z7816 u64 64) u128 128),Z2270,Z2270⟩,Z2994⟩,⟨⟨Z921,(R (R Z5036 u12 12) u76 76),Z921,Z921⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7277 u64 64) u128 128),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R Z2482 u128 128),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z1095,Z5454,Z1095,Z1095⟩,⟨Z1954,(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),Z1954,Z1954⟩,Z2664,Z3619⟩⟩,⟨⟨⟨Z179,(R (R Z4749 u12 12) u76 76),Z179,Z179⟩,⟨Z1400,Z6833,Z1400,Z1400⟩,⟨Z2178,Z7721,Z2178,Z2178⟩,Z2869⟩,⟨⟨(R u1 Z408 1),(R (R Z4963 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z7067 u64 64) u128 128),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2303 45),(R (R Z7842 u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3032⟩,⟨⟨Z968,(R (R Z5056 u12 12) u76 76),Z968,Z968⟩,⟨Z1829,(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),Z1829,Z1829⟩,(R u49 Z2526 49),Z3318⟩,⟨⟨Z1146,Z5610,Z1146,Z1146⟩,⟨Z1975,(R (R Z7634 u24 24) u88 88),Z1975,Z1975⟩,Z2680,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3811,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1200,Z6734,Z1200,Z1200⟩,⟨Z2041,(R (R Z7654 u24 24) u88 88),Z2041,Z2041⟩,Z2769⟩,⟨⟨(R Z272 u14 14),Z4859,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1426,Z6859,Z1426,Z1426⟩,⟨Z2224,Z7754,Z2224,Z2224⟩,Z2953⟩,⟨⟨(R (R Z535 u12 12) u15 15),(R (R Z4993 u12 12) u76 76),(R (R Z535 u12 12) u15 15),(R (R Z535 u12 12) u15 15)⟩,⟨(R (R Z1629 u16 16) u64 64),Z7124,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u109 Z2361 109),Z3056⟩,⟨⟨Z1003,(R (R Z5261 u15 15) u79 79),Z1003,Z1003⟩,⟨Z1855,(R (R Z7506 u24 24) u88 88),Z1855,Z1855⟩,(R u49 Z2588 49),Z3427⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1337,(R (R Z6794 u24 24) u88 88),Z1337,Z1337⟩,⟨Z2073,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),Z2073,Z2073⟩,Z2787⟩,⟨⟨(R u78 Z293 78),(R (R (R (R Z4931 u12 12) u15 15) u76 76) u79 79),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1463 u76 76),(R (R Z6883 u64 64) u128 128),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2247,(R (R Z7795 u64 64) u128 128),Z2247,Z2247⟩,Z2982⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (R Z5014 u12 12) u76 76),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R Z1759 u97 97),(R (R Z7162 u64 64) u128 128),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2435,Z3093⟩,⟨⟨(R Z1038 u88 88),Z5317,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7560 u64 64) u128 128),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2633,Z3543⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1360,(R (R Z6820 u24 24) u88 88),Z1360,Z1360⟩,⟨Z2151,Z7699,Z2151,Z2151⟩,(R Z2837 u103 103)⟩,⟨⟨Z366,(R (R Z4950 u12 12) u76 76),Z366,Z366⟩,⟨(R u29 Z1502 29),(R (R Z7008 u64 64) u128 128),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2276,Z7821,Z2276,Z2276⟩,Z2998⟩,⟨⟨(R Z930 u81 81),(R (R Z5041 u12 12) u76 76),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7311,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R Z1118 u24 24),Z5556,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1961,Z7599,Z1961,Z1961⟩,Z2668,Z3637⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4781 u15 15) u79 79),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1404,Z6841,Z1404,Z1404⟩,⟨Z2183,Z7730,Z2183,Z2183⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R u65 Z446 65),(R (R Z4968 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1554 29),(R (R Z7094 u64 64) u128 128),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2315 109),(R (R Z7850 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3037⟩,⟨⟨Z979,(R (R Z5206 u15 15) u79 79),Z979,Z979⟩,⟨Z1833,Z7354,Z1833,Z1833⟩,(R u49 Z2532 49),Z3331⟩,⟨⟨(R Z1170 u24 24),Z5641,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z1987 39),(R (R Z7638 u24 24) u88 88),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u113 Z2719 113),Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3759,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1187,Z5716,Z1187,Z1187⟩,⟨(R u39 Z2002 39),(R (R Z7643 u24 24) u88 88),(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2742⟩,⟨⟨(R Z193 u76 76),Z4796,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1410,Z6846,Z1410,Z1410⟩,⟨Z2188,Z7735,Z2188,Z2188⟩,Z2893⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4978 u12 12) u76 76),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1568 29),(R (R Z7108 u24 24) u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u45 Z2330 45),Z3044⟩,⟨⟨(R Z984 u81 81),(R (R Z5222 u15 15) u79 79),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1838,Z7372,Z1838,Z1838⟩,(R u113 Z2553 113),Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1292 93),Z6743,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2046,(R (R Z7660 u24 24) u88 88),Z2046,Z2046⟩,Z2774⟩,⟨⟨(R u78 Z282 78),Z4901,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1441,Z6864,Z1441,Z1441⟩,⟨Z2235,(R (R Z7768 u64 64) u128 128),Z2235,Z2235⟩,Z2965⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z5001 u12 12) u76 76),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R (R Z1654 u88 88) u128 128),Z7143,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,Z2382,Z3067⟩,⟨⟨Z1018,(R (R Z5278 u15 15) u79 79),Z1018,Z1018⟩,⟨Z1860,(R (R Z7530 u64 64) u128 128),Z1860,Z1860⟩,(R u113 Z2603 113),Z3495⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1348,Z6802,Z1348,Z1348⟩,⟨Z2082,(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),Z2082,Z2082⟩,(R u39 Z2797 39)⟩,⟨⟨Z332,(R (R (R (R Z4936 u12 12) u15 15) u76 76) u79 79),Z332,Z332⟩,⟨(R u29 Z1473 29),(R (R Z6958 u64 64) u128 128),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2256,Z7803,Z2256,Z2256⟩,Z2987⟩,⟨⟨Z883,(R (R Z5020 u12 12) u76 76),Z883,Z883⟩,⟨Z1765,(R (R Z7230 u24 24) u88 88),Z1765,Z1765⟩,(R (R Z2460 u16 16) u64 64),(R Z3101 u128 128)⟩,⟨⟨(R u93 Z1070 93),Z5375,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7569 u24 24) u88 88),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2650,Z3591⟩⟩,⟨⟨⟨Z154,(R (R Z4738 u12 12) u76 76),Z154,Z154⟩,⟨Z1388,(R (R Z6825 u24 24) u88 88),Z1388,Z1388⟩,⟨Z2166,Z7708,Z2166,Z2166⟩,Z2843⟩,⟨⟨(R u80 Z384 80),(R (R Z4955 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1527 93),(R (R Z7021 u64 64) u128 128),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2290 u76 76),(R (R Z7831 u64 64) u128 128),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3018⟩,⟨⟨Z936,(R (R Z5047 u12 12) u76 76),Z936,Z936⟩,⟨Z1822,(R (R Z7333 u24 24) u88 88),Z1822,Z1822⟩,(R u113 Z2512 113),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z1131,Z5580,Z1131,Z1131⟩,⟨Z1967,Z7613,Z1967,Z1967⟩,Z2673,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1193,Z5848,Z1193,Z1193⟩,⟨(R u39 Z2034 39),(R (R Z7647 u24 24) u88 88),(R u39 Z2034 39),(R u39 Z2034 39)⟩,Z2754⟩,⟨⟨(R u65 Z226 65),Z4822,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1414,Z6850,Z1414,Z1414⟩,⟨Z2199,Z7743,Z2199,Z2199⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z4984 u12 12) u76 76),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u93 Z1590 93),(R (R Z7112 u24 24) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u45 Z2335 45),Z3048⟩,⟨⟨Z989,(R (R Z5232 u15 15) u79 79),Z989,Z989⟩,⟨Z1848,(R (R Z7489 u24 24) u88 88),Z1848,Z1848⟩,(R u113 Z2557 113),Z3395⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3843,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1307,(R (R Z6763 u64 64) u128 128),Z1307,Z1307⟩,⟨Z2050,(R (R Z7664 u24 24) u88 88),Z2050,Z2050⟩,Z2778⟩,⟨⟨Z286,(R (R (R (R Z4923 u12 12) u15 15) u76 76) u79 79),Z286,Z286⟩,⟨Z1448,Z6872,Z1448,Z1448⟩,⟨Z2239,(R (R Z7775 u64 64) u128 128),Z2239,Z2239⟩,Z2970⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z5006 u12 12) u76 76),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R Z1736 u33 33),Z7147,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u45 (R u39 Z2393 39) 45),(R Z3075 u64 64)⟩,⟨⟨Z1025,(R (R Z5301 u15 15) u79 79),Z1025,Z1025⟩,⟨Z1864,(R (R Z7538 u64 64) u128 128),Z1864,Z1864⟩,(R u113 Z2613 113),Z3505⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1353,Z6809,Z1353,Z1353⟩,⟨(R u109 Z2116 109),(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2818⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z4940 u12 12) u76 76),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u93 Z1485 93),(R (R Z6973 u24 24) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2267 u12 12),Z7809,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z2991⟩,⟨⟨(R Z907 u17 17),(R (R Z5026 u12 12) u76 76),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1800,Z7267,Z1800,Z1800⟩,(R u80 Z2474 80),Z3158⟩,⟨⟨(R u93 Z1083 93),Z5383,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1948,(R (R Z7573 u24 24) u88 88),Z1948,Z1948⟩,Z2661,Z3615⟩⟩,⟨⟨⟨Z173,(R (R Z4746 u12 12) u76 76),Z173,Z173⟩,⟨Z1393,Z6829,Z1393,Z1393⟩,⟨Z2175,Z7716,Z2175,Z2175⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u80 Z397 80),(R (R Z4960 u12 12) u76 76),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1531 93),Z7059,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2294 u76 76),(R (R Z7839 u64 64) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3029⟩,⟨⟨(R Z960 u17 17),(R (R Z5052 u12 12) u76 76),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1826,(R (R Z7338 u24 24) u88 88),Z1826,Z1826⟩,(R u49 Z2523 49),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z1143 u88 88),Z5596,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1972,(R (R Z7626 u64 64) u128 128),Z1972,Z1972⟩,Z2677,Z3680⟩⟩⟩,⟨⟨⟨⟨Z35,Z3774,Z35,Z35⟩,⟨(R Z1197 u88 88),Z6723,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2038 39),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),(R u39 Z2038 39),(R u39 Z2038 39)⟩,Z2763⟩,⟨⟨(R Z244 u77 77),Z4836,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1420,Z6856,Z1420,Z1420⟩,⟨Z2219,Z7748,Z2219,Z2219⟩,Z2946⟩,⟨⟨(R u78 Z503 78),(R (R Z4990 u12 12) u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1606,(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),Z1606,Z1606⟩,(R u109 Z2358 109),Z3052⟩,⟨⟨Z997,(R (R Z5255 u15 15) u79 79),Z997,Z997⟩,⟨Z1852,(R (R Z7501 u24 24) u88 88),Z1852,Z1852⟩,(R u49 Z2577 49),Z3417⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1327,Z6773,Z1327,Z1327⟩,⟨Z2070,(R (R Z7668 u24 24) u88 88),Z2070,Z2070⟩,Z2782⟩,⟨⟨(R u78 Z290 78),(R (R (R (R Z4927 u12 12) u15 15) u76 76) u79 79),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1457,(R (R Z6877 u64 64) u128 128),Z1457,Z1457⟩,⟨Z2243,(R (R Z7786 u64 64) u128 128),Z2243,Z2243⟩,Z2976⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R Z5010 u12 12) u76 76),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1751,Z7153,Z1751,Z1751⟩,(R u109 Z2411 109),Z3087⟩,⟨⟨Z1035,(R (R Z5310 u15 15) u79 79),Z1035,Z1035⟩,⟨Z1868,(R (R Z7551 u64 64) u128 128),Z1868,Z1868⟩,(R u113 Z2617 113),Z3533⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1357,(R (R Z6817 u64 64) u128 128),Z1357,Z1357⟩,⟨(R Z2133 u97 97),(R (R Z7696 u64 64) u128 128),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2831⟩,⟨⟨Z354,(R (R Z4946 u12 12) u76 76),Z354,Z354⟩,⟨(R u93 Z1493 93),(R (R Z6980 u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2271,(R (R Z7817 u64 64) u128 128),Z2271,Z2271⟩,Z2995⟩,⟨⟨Z922,(R (R Z5038 u12 12) u76 76),Z922,Z922⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7282 u64 64) u128 128),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u49 Z2490 49),(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z1102,Z5474,Z1102,Z1102⟩,⟨Z1956,(R (R Z7587 u64 64) u128 128),Z1956,Z1956⟩,Z2665,Z3620⟩⟩,⟨⟨⟨Z180,(R (R Z4750 u12 12) u76 76),Z180,Z180⟩,⟨Z1401,(R (R Z6838 u64 64) u128 128),Z1401,Z1401⟩,⟨Z2179,(R (R Z7722 u64 64) u128 128),Z2179,Z2179⟩,Z2872⟩,⟨⟨(R u65 Z434 65),(R (R Z4964 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1535 93),Z7082,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7845 u64 64) u128 128),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3033⟩,⟨⟨Z969,(R (R Z5193 u15 15) u79 79),Z969,Z969⟩,⟨Z1830,Z7344,Z1830,Z1830⟩,(R u49 Z2529 49),Z3320⟩,⟨⟨(R Z1147 u88 88),Z5611,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1976,(R (R Z7635 u24 24) u88 88),Z1976,Z1976⟩,(R u49 Z2682 49),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3813,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1255 29),Z6735,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2042,(R (R Z7655 u24 24) u88 88),Z2042,Z2042⟩,Z2770⟩,⟨⟨(R u78 Z275 78),Z4864,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1428,Z6860,Z1428,Z1428⟩,⟨Z2229,Z7757,Z2229,Z2229⟩,Z2958⟩,⟨⟨(R Z536 u12 12),(R (R Z4995 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7127 u64 64) u128 128),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u109 (R u78 Z2362 78) 109),Z3060⟩,⟨⟨Z1004,(R (R Z5262 u15 15) u79 79),Z1004,Z1004⟩,⟨Z1856,(R (R Z7507 u24 24) u88 88),Z1856,Z1856⟩,(R u49 Z2589 49),Z3488⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1341,Z6795,Z1341,Z1341⟩,⟨(R Z2078 u103 103),(R (R Z7673 u24 24) u88 88),(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z2789⟩,⟨⟨Z296,(R (R (R (R Z4932 u12 12) u15 15) u76 76) u79 79),Z296,Z296⟩,⟨(R Z1464 u76 76),(R (R Z6889 u24 24) u88 88),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2248,(R (R Z7796 u64 64) u128 128),Z2248,Z2248⟩,Z2983⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (R Z5015 u12 12) u76 76),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R Z1760 u97 97),(R (R Z7172 u64 64) u128 128),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R Z2456 u64 64),Z3094⟩,⟨⟨Z1039,Z5342,Z1039,Z1039⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z7563 u64 64) u128 128),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,Z2634,Z3564⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z4734 u12 12) u15 15) u76 76) u79 79),Z139,Z139⟩,⟨Z1368,(R (R Z6821 u24 24) u88 88),Z1368,Z1368⟩,⟨Z2152,Z7701,Z2152,Z2152⟩,(R Z2838 u103 103)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4951 u12 12) u76 76),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1504 29),Z7009,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2279,(R (R Z7822 u64 64) u128 128),Z2279,Z2279⟩,Z2999⟩,⟨⟨(R Z931 u81 81),(R (R Z5043 u12 12) u76 76),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1818,Z7313,Z1818,Z1818⟩,(R u113 Z2506 113),(R Z3209 u125 125)⟩,⟨⟨(R Z1119 u24 24),Z5569,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1962,(R (R Z7604 u64 64) u128 128),Z1962,Z1962⟩,Z2669,Z3639⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4783 u15 15) u79 79),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1406,Z6842,Z1406,Z1406⟩,⟨Z2184,(R (R Z7731 u64 64) u128 128),Z2184,Z2184⟩,(R Z2889 u88 88)⟩,⟨⟨(R u65 Z447 65),(R (R Z4970 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1555 29),(R (R Z7095 u24 24) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2318 109),(R (R Z7852 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3038⟩,⟨⟨Z980,(R (R Z5211 u15 15) u79 79),Z980,Z980⟩,⟨Z1834,Z7356,Z1834,Z1834⟩,(R u113 Z2549 113),Z3333⟩,⟨⟨(R Z1171 u24 24),Z5653,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z1993 39),(R (R Z7639 u24 24) u88 88),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u113 Z2720 113),Z3732⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24339 ok24339)
