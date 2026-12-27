import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s39387 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3178821) (lf 7674728318260832927758) (lf 548875)) (node (lf 88253503491431971867082756) (lf 107214598307894) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 9297933719155262193694) (lf 17114325151) (lf 17114325151)) (node (lf 193520556818512) (lf 9371909865326282195008) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 2751602697) (lf 3277173) (lf 936838890366042148) (lf 2751602697)) (node (lf 1400875) (lf 139646433230915) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077023240) (lf 7896017203845363302440) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7315693645) (lf 137998239596558) (lf 7315693645) (lf 7315693645))) (node (node (lf 95667109314694) (lf 756694358065217564) (lf 129750291873900) (lf 95667109314694)) (node (lf 105564995961004) (lf 954862082686615568) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223437) (lf 7822284272944942678060) (lf 6510223437) (lf 6510223437)) (node (lf 13724936101522781667380) (lf 16845766772) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 819742003734659206) (lf 783720904101576748) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 499763) (lf 9297933718055750565916) (lf 499763) (lf 499763)) (node (lf 1761481) (lf 7896026217641687826484) (lf 1761481) (lf 1761481)) (node (lf 3408145) (lf 882802293115224072) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 936830091722686484) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 105564055797824) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 614467) (lf 9297969747952281223198) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1135019264605683788) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3473789) (lf 129754184122424) (lf 9597722763)) (node (lf 11068532857727317475340) (lf 1134992876326060048) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 876619) (lf 9298023796645367906344) (lf 876619) (lf 876619)) (node (lf 1067481769849749676) (lf 936830094608564244) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013707411) (lf 85768349966364) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579237) (lf 963875879145439248) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436416017) (lf 963864884700430380) (lf 5436416017) (lf 5436416017)) (node (lf 1007723) (lf 138001863475268) (lf 1007723) (lf 1007723))) (node (node (lf 253979) (lf 1144021519279570988) (lf 253979) (lf 253979)) (node (lf 2056383) (lf 810733701276532764) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 9371864822732938641460) (lf 1810643) (lf 1810643)) (node (lf 3359007) (lf 891787499989942280) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 96767090425878) (lf 10000375941)) (node (lf 127004935774343) (lf 1135017070347386952) (lf 127004935774343) (lf 127004935774343)) (node (lf 125908377247941) (lf 9298077834343338311710) (lf 125908377247941) (lf 125908377247941)) (node (lf 129757741613220) (lf 16845291547) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 42334217805837) (lf 107212987154448) (lf 1071986465498316908) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 864783491727163408) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827885064449117683724) (lf 9298122875837170237480) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735087) (lf 137998776565782) (lf 8523735087) (lf 8523735087))) (node (node (lf 29139004465157) (lf 864777994370547742) (lf 29139004465157) (lf 29139004465157)) (node (lf 103366241058964) (lf 1144030862041055248) (lf 103366241058964) (lf 103366241058964)) (node (lf 16309182611) (lf 7379517380278345973806) (lf 16309182611) (lf 16309182611)) (node (lf 14093884496544902398014) (lf 138002668896336) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 121506572181645) (lf 1144009971319988270) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107757) (lf 900805693824106524) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 900819987475267638) (lf 6241820749) (lf 6241820749)) (node (lf 3326247) (lf 96766419451916) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764917767) (lf 3309929) (lf 1071953479344177188) (lf 4764917767)) (node (lf 57728185999397) (lf 1135023665269669972) (lf 57728185999397) (lf 57728185999397)) (node (lf 963880284776317062) (lf 7822194198753371848744) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282128667113555558440) (lf 137997837041672) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1171471) (lf 109964249595920) (lf 936856481612562500) (lf 1171471)) (node (lf 131403519221903) (lf 1135001672419213328) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 7379508371979579588652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 202317388120144) (lf 936839987327189019) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 3691175955) (lf 810740302842593320) (lf 3691175955) (lf 3691175955)) (node (lf 104465887019174) (lf 6346436651858344083484) (lf 104465887019174) (lf 104465887019174)) (node (lf 990909030104334484) (lf 7822338317239982850094) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3350935) (lf 792714907404632072) (lf 3350935) (lf 3350935))) (node (node (lf 12886196380) (lf 1135006073083625524) (lf 12886196380) (lf 12886196380)) (node (lf 8523358271) (lf 6346436652957855711262) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 9372080996614564446262) (lf 8523620447) (lf 8523620447)) (node (lf 3522869) (lf 738668407972724750) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1062927585304739854) (lf 1204357)) (node (lf 99517413531813) (lf 1144014371850010678) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441187619047702584) (lf 7084333437505344225310) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 918844281589432392) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760605864921497911300) (lf 3211639) (lf 936845490657034278) (lf 79791760605864921497911300)) (node (lf 7181033515) (lf 1144052856904466556) (lf 7181033515) (lf 7181033515)) (node (lf 110514274869385) (lf 7084369471799921393704) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315497005) (lf 1130485979774369812) (lf 7315497005) (lf 7315497005))) (node (node (lf 44531361898509) (lf 878297595318222876) (lf 44531361898509) (lf 44531361898509)) (node (lf 3691421747) (lf 1144013269854748688) (lf 3691421747) (lf 3691421747)) (node (lf 663625) (lf 9371810775139363586092) (lf 663625) (lf 663625)) (node (lf 65428660084791) (lf 114354578456603) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 963870386419851398) (lf 900827139401121836) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 516147) (lf 7084333436405832597532) (lf 516147) (lf 516147)) (node (lf 761939) (lf 7527136372163099492404) (lf 761939) (lf 761939)) (node (lf 3391763) (lf 1071953477465128968) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2483101701) (lf 3342675) (lf 8781587009179482718228) (lf 2483101701)) (node (lf 30239724216359) (lf 1135012670153392192) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663171) (lf 819742000042917918) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 9371909876321398472788) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 3383707) (lf 1062957276011003972) (lf 13624270987)) (node (lf 97318390292621) (lf 810734797835190288) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772246155) (lf 7896107275837910876200) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 1130534358286712852) (lf 1957999) (lf 1957999))) (node (node (lf 14161436819) (lf 1135014318951071772) (lf 14161436819) (lf 14161436819)) (node (lf 64325255864357) (lf 918844280247222288) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712332) (lf 1144008871808598060) (lf 1712332) (lf 1712332)) (node (lf 2056427) (lf 138001863589956) (lf 2056427) (lf 2056427))) (node (node (lf 1302683) (lf 864786790463569966) (lf 1302683) (lf 1302683)) (node (lf 1400987) (lf 7527091322972686172188) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 963869282746941492) (lf 1827019) (lf 1827019)) (node (lf 3490079) (lf 1062924286769856520) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 8781587010278994346006) (lf 13221666949)) (node (lf 8486322024707362447522) (lf 112156629106723) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7822338331541218279556) (lf 9371900839435329765406) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274567) (lf 1130485978969063432) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049483) (lf 95668450738192) (lf 891820483057057848) (lf 95118293049483)) (node (lf 8707709976289488437388) (lf 963862685005709328) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323595) (lf 9372080988917983051816) (lf 130306155323595) (lf 130306155323595)) (node (lf 1144045712696983726) (lf 138000521789476) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136283283) (lf 954849988058832926) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508503) (lf 138546787385360) (lf 65424767508503) (lf 65424767508503)) (node (lf 46734814781461) (lf 819750796135940142) (lf 46734814781461) (lf 46734814781461)) (node (lf 1148555359906676926) (lf 16845291624) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10551960965571011592206) (lf 864790095440904244) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559197) (lf 918820092333621276) (lf 12953559197) (lf 12953559197)) (node (lf 6241755165) (lf 7896125297933001785398) (lf 6241755165) (lf 6241755165)) (node (lf 3375405) (lf 936825696092291084) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208302727) (lf 3195245) (lf 90166933258276) (lf 11208302727)) (node (lf 10920940896786378440712) (lf 1144030862041055299) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1646665) (lf 9371720700947792756776) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 1130512367516958732) (lf 15906726091) (lf 15906726091))) (node (node (lf 17043571204103) (lf 117653516083216) (lf 1062957272118689860) (lf 17043571204103)) (node (lf 131403384938639) (lf 864786790262095888) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436399631) (lf 810742497369554988) (lf 5436399631) (lf 5436399631)) (node (lf 7852679219) (lf 1130534359494672422) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691175943) (lf 900812289282998307) (lf 3691175943) (lf 3691175943)) (node (lf 855784546461073558) (lf 7822176177757792567324) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12618104422856248672326) (lf 9371864819434403758126) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3514795) (lf 7674521149379438624776) (lf 3514795) (lf 3514795))) (node (node (lf 303139) (lf 1144013269854871604) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 756691605259616286) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 9371846814931498893376) (lf 6376054815) (lf 6376054815)) (node (lf 3277113) (lf 738668411193950222) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 7305649324896429572116) (lf 1204359)) (node (lf 125906229469349) (lf 900827140743299136) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575601) (lf 783713203023888414) (lf 12953575601) (lf 12953575601)) (node (lf 1876163) (lf 1135017065582428232) (lf 1876163) (lf 1876163))) (node (node (lf 109960357789828) (lf 3342711) (lf 91266444886054) (lf 109960357789828)) (node (lf 15772000427) (lf 783712100156669968) (lf 15772000427) (lf 15772000427)) (node (lf 14027399365) (lf 819747497601056808) (lf 14027399365) (lf 14027399365)) (node (lf 139104127639725) (lf 96766956363796) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10035389073414974177288) (lf 864780749122306076) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12282405043) (lf 954863182198259728) (lf 12282405043) (lf 12282405043)) (node (lf 663569) (lf 7896125292435443646508) (lf 663569) (lf 663569)) (node (lf 13798732086116386390102) (lf 138004682096696) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 3825393673) (lf 94564442800163) (lf 3825393673) (lf 3825393673)) (node (lf 417835) (lf 783712103512260636) (lf 417835) (lf 417835)) (node (lf 778323) (lf 9298023803242437673012) (lf 778323) (lf 778323)) (node (lf 3490073) (lf 936823494652919816) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630618117) (lf 3408215) (lf 738672806019235862) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 1144019869408149568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042086981) (lf 7822284265248361283614) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 1135024762163822678) (lf 7315693637) (lf 7315693637))) (node (node (lf 15944059559947) (lf 3506559) (lf 1071965574777389126) (lf 15944059559947)) (node (lf 103915728511141) (lf 954849988058529808) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551710733) (lf 7822338313941447966760) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523735143) (lf 138000521674774) (lf 8523735143) (lf 8523735143))) (node (node (lf 3556941843) (lf 756694358199435294) (lf 3556941843) (lf 3556941843)) (node (lf 93091568025198314593337364) (lf 1144024264971190288) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 7379508373079091216430) (lf 5839167571) (lf 5839167571)) (node (lf 14020088513050675216444) (lf 1130534361642156102) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10478020865789331144716) (lf 954870335063883822) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 9297978754052024352796) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 1144013269855109172) (lf 2056403) (lf 2056403)) (node (lf 3227941) (lf 666609714423037964) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1006706695) (lf 3162467) (lf 7305658340891777351716) (lf 1006706695)) (node (lf 1384489) (lf 1135019269370642508) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1134993975838244894) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 882780298318929928) (lf 7986798663) (lf 7986798663))) (node (node (lf 112710479093893) (lf 107214463729680) (lf 114356189265976) (lf 112710479093893)) (node (lf 11142328850567594852390) (lf 783720896249823248) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130306155323589) (lf 7527055302971760164908) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696983726) (lf 936838892849070116) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136283269) (lf 1134996726899245086) (lf 117110136283269) (lf 117110136283269)) (node (lf 93694038668630720082395158) (lf 6420178592157042720796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308438262509879364) (lf 7822284274044454305838) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2072769) (lf 138004547944556) (lf 2072769) (lf 2072769))) (node (node (lf 12819095703) (lf 918841538447507508) (lf 12819095703) (lf 12819095703)) (node (lf 16980091061) (lf 9298113862040845713436) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 954863183003811894) (lf 14832803997) (lf 14832803997)) (node (lf 3359023) (lf 792714907807285262) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3441009) (lf 882795693897973796) (lf 13355835527)) (node (lf 97318121824393) (lf 1135024764781297750) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874311) (lf 7379481348182792060968) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224444023324234301610) (lf 137998105477132) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080514063) (lf 13087014928) (lf 1062963868517335120) (lf 2080514063)) (node (lf 8781505959783715651726) (lf 963865983540641808) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7449665551) (lf 7527091331768779194412) (lf 7449665551) (lf 7449665551)) (node (lf 68727329415253) (lf 11812167736) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 47832447049751) (lf 954870334661230632) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543159) (lf 6420241642551826022428) (lf 4362543159) (lf 4362543159)) (node (lf 14430134471) (lf 963865984212058158) (lf 14430134471) (lf 14430134471)) (node (lf 3211529) (lf 738665109437841416) (lf 3211529) (lf 3211529))) (node (node (lf 1351843) (lf 900819985864613942) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 6641602572536254922782) (lf 12953575599) (lf 12953575599)) (node (lf 17114587351) (lf 9298077853035035983936) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 96766553161742) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335435) (lf 3457357) (lf 96766955814932) (lf 1335435)) (node (lf 125905692565637) (lf 954870336271843392) (lf 125905692565637) (lf 125905692565637)) (node (lf 1581233) (lf 7084360459103108497438) (lf 1581233) (lf 1581233)) (node (lf 1892547) (lf 9371900864724097204300) (lf 1892547) (lf 1892547))) (node (node (lf 109962438189188) (lf 3375485) (lf 107763951239224) (lf 109962438189188)) (node (lf 1417261) (lf 918820090991050768) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 7527136365566029725736) (lf 1663051) (lf 1663051)) (node (lf 130307497500845) (lf 882786895388696596) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1204243) (lf 900827138327379996) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 1144014369366392848) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395921) (lf 7896161321232462676012) (lf 53331750395921) (lf 53331750395921)) (node (lf 13798732086115580952630) (lf 891820483057057819) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 153935386165268) (lf 1135001675037114412) (lf 153935386165268) (lf 153935386165268)) (node (lf 1548459) (lf 7084360458003596869660) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 7822338320538517733428) (lf 680011) (lf 680011)) (node (lf 3440925) (lf 7305793433487435923464) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 738672809240461334) (lf 9463472261)) (node (lf 96218610196615) (lf 954873085252239432) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681115943859833552900) (lf 900806793335734302) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 137999849668635) (lf 6778560549) (lf 6778560549))) (node (node (lf 42332338626565) (lf 85766403489808) (lf 114361021399120) (lf 42332338626565)) (node (lf 130304007577741) (lf 1144001175226662928) (lf 130304007577741) (lf 130304007577741)) (node (lf 59929625468997) (lf 954855486422417448) (lf 59929625468997) (lf 59929625468997)) (node (lf 8523735087) (lf 1130512368188047382) (lf 8523735087) (lf 8523735087))) (node (node (lf 3557007381) (lf 810737553727979550) (lf 3557007381) (lf 3557007381)) (node (lf 103366241173668) (lf 1135019264605519888) (lf 103366241173668) (lf 103366241173668)) (node (lf 16309199059) (lf 810743596881182766) (lf 16309199059) (lf 16309199059)) (node (lf 1139548160517701820) (lf 138002668781648) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10537312397) (lf 107214061436974) (lf 10537312397) (lf 10537312397)) (node (lf 4094074925) (lf 7896071240443822080028) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 864791190456238134) (lf 6510321749) (lf 6510321749)) (node (lf 3162407) (lf 96766418944012) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543626759) (lf 3342691) (lf 882802294994272292) (lf 1543626759)) (node (lf 31338833174537) (lf 963886879429279828) (lf 31338833174537) (lf 31338833174537)) (node (lf 6912794631) (lf 6715389554328785485864) (lf 6912794631) (lf 6912794631)) (node (lf 16040911015) (lf 1130517864806744072) (lf 16040911015) (lf 16040911015))) (node (node (lf 918820095354028164) (lf 105557411520528) (lf 114357128790072) (lf 918820095354028164)) (node (lf 97318524510351) (lf 918828887084204048) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 9297942734051098345516) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315726417) (lf 138000521805862) (lf 7315726417) (lf 7315726417))) (node (node (lf 954862087049461892) (lf 1144021518340046878) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730988573316399126) (lf 7822131141761518780444) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 117112149942421) (lf 9371810776238875213870) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227907) (lf 792710509358055432) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140077751713934) (lf 963869287243235380) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 9371909845535072895004) (lf 1564735) (lf 1564735)) (node (lf 1135028616360984732) (lf 9298122883533751631926) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 3522863) (lf 792716007318929422) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7305658333200028598407) (lf 3539313) (lf 936838889426518052) (lf 7305658333200028598407)) (node (lf 792726454291169416) (lf 138549404860512) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535120437257) (lf 9297942731852075089960) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742765) (lf 138000521609230) (lf 7315742765) (lf 7315742765))) (node (node (lf 96217938911371) (lf 139648916504592) (lf 1062963869188456528) (lf 96217938911371)) (node (lf 106114751783085) (lf 819754091852234768) (lf 106114751783085) (lf 106114751783085)) (node (lf 12322920488879407054862) (lf 9297978762848117375020) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 68727329300533) (lf 138002669371472) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 100615985488007) (lf 1134999476013858856) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825639465) (lf 7527046286976412385308) (lf 3825639465) (lf 3825639465)) (node (lf 14430036119) (lf 1144009971320225838) (lf 14430036119) (lf 14430036119)) (node (lf 3195149) (lf 747672308692598792) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 954863182198366262) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 7527046288075924013086) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 9298113881832055013440) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473729) (lf 1062946278613024782) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 8781587005880947834894) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608610) (lf 1135007172595253302) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581121) (lf 9371720695450234617886) (lf 1581121) (lf 1581121)) (node (lf 193520556802128) (lf 1135012667535917120) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 4899086345) (lf 3309941) (lf 1062939679932645412) (lf 4899086345)) (node (lf 3154485291) (lf 139651063988320) (lf 3154485291) (lf 3154485291)) (node (lf 12101532530700077006856) (lf 810740298346299432) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7315693613) (lf 1130533258372415502) (lf 7315693613) (lf 7315693613))) (node (node (lf 95668115988618) (lf 774708756574732316) (lf 95668115988618) (lf 95668115988618)) (node (lf 105564995961000) (lf 963869282075574288) (lf 105564995961000) (lf 105564995961000)) (node (lf 663629) (lf 7896071249239915102252) (lf 663629) (lf 663629)) (node (lf 13724904574675183108148) (lf 16845766774) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 963857191810515078) (lf 810742495423397932) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499755) (lf 9371720694350722990108) (lf 499755) (lf 499755)) (node (lf 1745097) (lf 819754094670823476) (lf 1745097) (lf 1745097)) (node (lf 3457297) (lf 936845488643768328) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3490127) (lf 7674728321559367811092) (lf 1089541)) (node (lf 8412526037914533249156) (lf 105559559266368) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 680003) (lf 9371756724247253647390) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1144026463994642508) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 3506557) (lf 130853695766584) (lf 11476770955)) (node (lf 11068532865973856059404) (lf 1144000075715018768) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 614411) (lf 9371810772940340330536) (lf 614411) (lf 614411)) (node (lf 1135037413930401964) (lf 1130517865612050452) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14161191059) (lf 107212853477404) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412517) (lf 105559559241744) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223377) (lf 9298122878036193493036) (lf 6510223377) (lf 6510223377)) (node (lf 2072827) (lf 1130533261996294212) (lf 2072827) (lf 2072827))) (node (node (lf 221203) (lf 810743594935025710) (lf 221203) (lf 221203)) (node (lf 1466539) (lf 9297969746852769595420) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 954862083492184116) (lf 1810635) (lf 1810635)) (node (lf 3408159) (lf 936823496263729160) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 1062946279149895702) (lf 11074117765)) (node (lf 100617059360903) (lf 954875276826345539) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747289221) (lf 9371864810638310735902) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 1130480481410842632) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 92369915805712) (lf 129754184188012) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 900812289282998288) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 9371909852132142661672) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485231) (lf 137998776582166) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801187861) (lf 900806791725080606) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 117654187327504) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 7527091332868290822190) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 14093884496544365527102) (lf 138004547862632) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8117414155484147122316) (lf 1144021519413788718) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107741) (lf 9298059818845317169180) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 9298059833138968330294) (lf 8389369941) (lf 8389369941)) (node (lf 3457321) (lf 936825693676175372) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4765048839) (lf 3342697) (lf 882795691481956388) (lf 4765048839)) (node (lf 57727112224777) (lf 1135023662652096579) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035937878814244998) (lf 7895981175048344272936) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449976939) (lf 137997837058056) (lf 7449976939) (lf 7449976939))) (node (node (lf 17043571204107) (lf 112163272884240) (lf 8707800059272789360708) (lf 17043571204107)) (node (lf 96218744414351) (lf 1144008871808172048) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 7527082324569524437036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1990771) (lf 1130517866820010022) (lf 1990771) (lf 1990771))) (node (node (lf 5838659603) (lf 810740296400142376) (lf 5838659603) (lf 5838659603)) (node (lf 104465887019158) (lf 6641584557038233780252) (lf 104465887019158) (lf 104465887019158)) (node (lf 1761367) (lf 7896125293534955274286) (lf 1761367) (lf 1761367)) (node (lf 3416479) (lf 7674512142180183867400) (lf 3416479) (lf 3416479))) (node (node (lf 12886196380) (lf 1135006070465912884) (lf 12886196380) (lf 12886196380)) (node (lf 4228309039) (lf 6420223629252828135454) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 7527172407557188288576) (lf 6510338079) (lf 6510338079)) (node (lf 3359031) (lf 7231862345302922264590) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 792716007721582612) (lf 1335429)) (node (lf 95119098552453) (lf 1144014369366499382) (lf 95119098552453) (lf 95119098552453)) (node (lf 175926223028284) (lf 7527055295275178770462) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892581) (lf 9298077857433082495048) (lf 1892581) (lf 1892581))) (node (node (lf 110512261111943) (lf 3252619) (lf 96768164167718) (lf 110512261111943)) (node (lf 90068884478223274941366282) (lf 711654505045000208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399367) (lf 7379517376979811090472) (lf 14027399367) (lf 14027399367)) (node (lf 68726792233005) (lf 1130493676355878932) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361898505) (lf 810737553593761820) (lf 44531361898505) (lf 44531361898505)) (node (lf 3557187603) (lf 864791188308672528) (lf 3557187603) (lf 3557187603)) (node (lf 5436416017) (lf 900814489917128748) (lf 5436416017) (lf 5436416017)) (node (lf 69826975162455) (lf 138002668585016) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 7896026205551422750854) (lf 918841537910636588) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516139) (lf 7527055294175667142684) (lf 516139) (lf 516139)) (node (lf 761931) (lf 7822284277342989189172) (lf 761931) (lf 761931)) (node (lf 3522835) (lf 96766151016456) (lf 3522835) (lf 3522835)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 1062930883839623188) (lf 4630585349)) (node (lf 30239724199943) (lf 1135012667535679552) (lf 30239724199943) (lf 30239724199943)) (node (lf 1728707) (lf 9297978755151535980574) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 1135023662652194900) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624500363) (lf 3408255) (lf 1071964475265761348) (lf 13624500363)) (node (lf 130304007577771) (lf 864777994168942608) (lf 130304007577771) (lf 130304007577771)) (node (lf 1053954476615417994) (lf 900812290893873192) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8523735147) (lf 137998642348052) (lf 8523735147) (lf 8523735147))) (node (node (lf 7748434236364146507923) (lf 1144003926019784732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 954873077803057168) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712328) (lf 9372080991117006307372) (lf 1712328) (lf 1712328)) (node (lf 2072701) (lf 1130517868967493702) (lf 2072701) (lf 2072701))) (node (node (lf 1269907) (lf 918829992434565166) (lf 1269907) (lf 1269907)) (node (lf 2056363) (lf 7822239228152575868956) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 9298122882434240004148) (lf 2056415) (lf 2056415)) (node (lf 3522847) (lf 6051171644292049518604) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 1062931983351250966) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 112161125564492) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 963857188119035934) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 1130494775062216712) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093899) (lf 107214061027344) (lf 936856480001851448) (lf 112710479093899)) (node (lf 1433647) (lf 92365419511824) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 6641611587432091074604) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877742) (lf 90170355810340) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339626117) (lf 963857187447791646) (lf 99516339626117) (lf 99516339626117)) (node (lf 30239992635415) (lf 139646433230864) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135158293) (lf 9297978763947629002798) (lf 64327135158293) (lf 64327135158293)) (node (lf 2089213) (lf 1130534364192292972) (lf 2089213) (lf 2089213))) (node (node (lf 10551960982613777399830) (lf 864790088998453300) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980123837) (lf 9298077833243826683932) (lf 16980123837) (lf 16980123837)) (node (lf 8389369885) (lf 918834385984782390) (lf 8389369885) (lf 8389369885)) (node (lf 3391789) (lf 936825696226508812) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 90167872782372) (lf 13355786375)) (node (lf 10920940896786378424328) (lf 117654187327523) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 44535120453701) (lf 6641611585233067819048) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 1130517865075179532) (lf 15906726059) (lf 15906726059))) (node (node (lf 25839664226311) (lf 6442737680) (lf 936857581124190278) (lf 25839664226311)) (node (lf 7010555477762724118670) (lf 900815587817930768) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7449747471) (lf 9297969755648862617644) (lf 7449747471) (lf 7449747471)) (node (lf 7986896979) (lf 137999850307622) (lf 7986896979) (lf 7986896979))) (node (node (lf 5838659591) (lf 918826688060915747) (lf 5838659591) (lf 5838659591)) (node (lf 35737953558581) (lf 756690505747988508) (lf 35737953558581) (lf 35737953558581)) (node (lf 12617996332616565440534) (lf 954858784957300782) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3547567) (lf 675614718815289352) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 1144021519816441908) (lf 319523) (lf 319523)) (node (lf 8523341871) (lf 9297915704756752678942) (lf 8523341871) (lf 8523341871)) (node (lf 1040479) (lf 7822338327135587500096) (lf 1040479) (lf 1040479)) (node (lf 3359035) (lf 8781388847497343172622) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 7674584206371291693076) (lf 1335431)) (node (lf 125905424130181) (lf 918841539252813888) (lf 125905424130181) (lf 125905424130181)) (node (lf 1581247) (lf 9297942726354516951070) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 1144024264971386952) (lf 1876131) (lf 1876131))) (node (node (lf 900812293645844612) (lf 3449251) (lf 7674737338654227218470) (lf 900812293645844612)) (node (lf 11745452171) (lf 810733698323546128) (lf 11745452171) (lf 11745452171)) (node (lf 13490495625) (lf 9297978760649094119464) (lf 13490495625) (lf 13490495625)) (node (lf 130307900154029) (lf 138000521658388) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1225023080250851340) (lf 864776894858919964) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12148170899) (lf 963870381587218448) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 918828888426643500) (lf 53331750395977) (lf 53331750395977)) (node (lf 13798732086116386390070) (lf 10402824248) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 3825377289) (lf 94568939520044) (lf 3825377289) (lf 3825377289)) (node (lf 94905178124558540946620442) (lf 9297942725255005323292) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778315) (lf 9371810779537410097204) (lf 778315) (lf 778315)) (node (lf 3522841) (lf 74773770469384) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483200005) (lf 3424599) (lf 7231862349700968775702) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 1144019866924638272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412128261) (lf 864777996316704798) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 1144031961552781398) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740152582155) (lf 3539327) (lf 114361021300816) (lf 24740152582155)) (node (lf 97318390243469) (lf 963857187447488528) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162629) (lf 918826689403387944) (lf 59928820162629) (lf 59928820162629)) (node (lf 909415) (lf 137998776074262) (lf 909415) (lf 909415))) (node (node (lf 5704425491) (lf 756691603313459230) (lf 5704425491) (lf 5704425491)) (node (lf 99517816152213) (lf 954875276826345488) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839151123) (lf 7527082325669036064814) (lf 5839151123) (lf 5839151123)) (node (lf 14020088513050138345532) (lf 138001997791302) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10478164980977407000588) (lf 963877534318641198) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575917) (lf 9371765730346996776988) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 9372080995515052818484) (lf 2056395) (lf 2056395)) (node (lf 3260709) (lf 792716007184711692) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1543577607) (lf 3195235) (lf 7674593222366639472676) (lf 1543577607)) (node (lf 31338833174565) (lf 1144026463994478627) (lf 31338833174565) (lf 31338833174565)) (node (lf 5839069255) (lf 1144001175227203614) (lf 5839069255) (lf 5839069255)) (node (lf 7986798631) (lf 1130511267736879112) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552835717) (lf 100066497314832) (lf 1062963868517138488) (lf 112711552835717)) (node (lf 11142328842320922066958) (lf 810742494416699408) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912724033677) (lf 7822203208151649861676) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976937) (lf 1130517866685792292) (lf 7449976937) (lf 7449976937))) (node (node (lf 810733704834072708) (lf 1134993975838007326) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730989123407855638) (lf 6641539521041959993372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544200348022960848916) (lf 7896071250339426730030) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17047716032) (lf 138004682145902) (lf 17047716032) (lf 17047716032))) (node (node (lf 14966579351) (lf 954862087988478004) (lf 14966579351) (lf 14966579351)) (node (lf 12684992669) (lf 9371900838335818137628) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 9298113876334496874550) (lf 16980353229) (lf 16980353229)) (node (lf 3408175) (lf 666610813934665742) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 7674737337554715590692) (lf 11208417415)) (node (lf 97318121808009) (lf 1135024766928781398) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120453641) (lf 7822203205952626606120) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 738668406630473742) (lf 1941613) (lf 1941613))) (node (node (lf 3154255887) (lf 138549404860432) (lf 114356994768976) (lf 3154255887)) (node (lf 8781505959783715618958) (lf 95663954444304) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920488879407054918) (lf 7822239236948668891180) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 68727329415221) (lf 16845766712) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 100615985488019) (lf 92369916264488) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655849) (lf 6641602571436743295004) (lf 3825655849) (lf 3825655849)) (node (lf 14430134423) (lf 9298122879135705120814) (lf 14430134423) (lf 14430134423)) (node (lf 3227913) (lf 7674584199774221926408) (lf 3227913) (lf 3227913))) (node (node (lf 1368227) (lf 900827140072210486) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 6715389548831227346974) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 9371864829330008408128) (lf 14967038111) (lf 14967038111)) (node (lf 3375425) (lf 891809492772634638) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597579) (lf 3490125) (lf 936845489449074708) (lf 1597579)) (node (lf 125906229436549) (lf 963875879145439267) (lf 125906229436549) (lf 125906229436549)) (node (lf 1597507) (lf 7527082316872943042590) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 963882476886474828) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3391869) (lf 108863462883384) (lf 1138699)) (node (lf 59926403915789) (lf 954848888546885648) (lf 59926403915789) (lf 59926403915789)) (node (lf 630859) (lf 7822284270745919422504) (lf 630859) (lf 630859)) (node (lf 139104127393965) (lf 1130511268542185492) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5570207763) (lf 954852741669879836) (lf 5570207763) (lf 5570207763)) (node (lf 16308920467) (lf 900825483422728208) (lf 16308920467) (lf 16308920467)) (node (lf 5436448785) (lf 954857685445673004) (lf 5436448785) (lf 5436448785)) (node (lf 2056315) (lf 1130512371275055172) (lf 2056315) (lf 2056315))) (node (node (lf 153935386165256) (lf 1135014320024813612) (lf 153935386165256) (lf 153935386165256)) (node (lf 2056381) (lf 7379508363183486566428) (lf 2056381) (lf 2056381)) (node (lf 614427) (lf 7896125296833490157620) (lf 614427) (lf 614427)) (node (lf 3473693) (lf 7674728314962298044424) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 738672810179985430) (lf 10000343173)) (node (lf 127005338443943) (lf 109957605818435) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111747322053) (lf 7822338308443889827870) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 16845766683) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957921293) (lf 107212852920336) (lf 114361021415504) (lf 24740957921293)) (node (lf 130304812884133) (lf 783718697226534928) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 9298113868637915480104) (lf 59928551661581) (lf 59928551661581)) (node (lf 909359) (lf 137998776467478) (lf 909359) (lf 909359))) (node (node (lf 5704491029) (lf 810734798842003486) (lf 5704491029) (lf 5704491029)) (node (lf 103366241173652) (lf 1144026463994478608) (lf 103366241173652) (lf 103366241173652)) (node (lf 14295916691) (lf 9297969756748374245422) (lf 14295916691) (lf 14295916691)) (node (lf 2089087) (lf 1130533262801600592) (lf 2089087) (lf 2089087))) (node (node (lf 14832345237) (lf 1135002774548742190) (lf 14832345237) (lf 14832345237)) (node (lf 4094074909) (lf 864776896805077020) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 9298023804341949300790) (lf 6510321741) (lf 6510321741)) (node (lf 3211559) (lf 936845488912203788) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3178857) (lf 891809494249029668) (lf 2617368583)) (node (lf 57728185999399) (lf 116559172075604) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821732469624815622) (lf 7084324435803647606824) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 137997836943368) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891447050372) (lf 105564055535632) (lf 129750291808312) (lf 918828891447050372)) (node (lf 131403519221931) (lf 954857684640038928) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854109071898132676) (lf 9371729710346070769708) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 202317522370664) (lf 137999849816102) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 954862087519248516) (lf 774711497837576227) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 100617327796375) (lf 711654509474201628) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832803989) (lf 900815589428756526) (lf 14832803989) (lf 14832803989)) (node (lf 3293443) (lf 630578718380752904) (lf 3293443) (lf 3293443))) (node (node (lf 12953313437) (lf 98966986031156) (lf 12953313437) (lf 12953313437)) (node (lf 4362592311) (lf 1134992876326617116) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 9371909859828724056118) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 7305586271203111387150) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3178869) (lf 8707800041680603316260) (lf 1122313)) (node (lf 92919873962120) (lf 138546787385411) (lf 92919873962120) (lf 92919873962120)) (node (lf 57729259970569) (lf 9371729708147047514152) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478797) (lf 1130511268139532302) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 96217938911367) (lf 139646432993296) (lf 114357129085008) (lf 96217938911367)) (node (lf 106114751783081) (lf 864790088797028368) (lf 106114751783081) (lf 106114751783081)) (node (lf 12322920488879407022094) (lf 9371765739143089799212) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 68727329169461) (lf 16845766760) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171532423) (lf 1144006675268616232) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543145) (lf 7822194192156302082076) (lf 4362543145) (lf 4362543145)) (node (lf 999917328870719638) (lf 9372080992216517935150) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244301) (lf 7674593206973476683784) (lf 3244301) (lf 3244301))) (node (node (lf 29140078370853) (lf 954870335600754742) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325175) (lf 7822194193255813709854) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348688) (lf 9371900858127027437632) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506497) (lf 1071953477867782158) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 1106053) (lf 3227973) (lf 936826795603918862) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 1135007169977540662) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 6641611579735509680158) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942181) (lf 1144019866924875840) (lf 942181) (lf 942181))) (node (node (lf 40134926016521) (lf 3342709) (lf 96768163774502) (lf 40134926016521)) (node (lf 3020251147) (lf 1144052854756982908) (lf 3020251147) (lf 3020251147)) (node (lf 114912455614661) (lf 9297969753449839362088) (lf 114912455614661) (lf 114912455614661)) (node (lf 8389501005) (lf 1071941932995690510) (lf 8389501005) (lf 8389501005))) (node (node (lf 95668115988614) (lf 878296495806578716) (lf 95668115988614) (lf 95668115988614)) (node (lf 105564995944616) (lf 98962489376784) (lf 105564995944616) (lf 105564995944616)) (node (lf 5436448785) (lf 864785692898099244) (lf 5436448785) (lf 5436448785)) (node (lf 13724936101521842143284) (lf 138001863180344) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 963870386419851410) (lf 864785697394393132) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 499739) (lf 6641611578635998052380) (lf 499739) (lf 499739)) (node (lf 14363033800) (lf 9297978767246163886132) (lf 14363033800) (lf 14363033800)) (node (lf 3490065) (lf 96766150901768) (lf 3490065) (lf 3490065)))) (node (node (node (lf 872488965) (lf 3539279) (lf 7674737328758622568468) (lf 872488965)) (node (lf 8412526040113556504708) (lf 107215269396544) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 7527091324072197799966) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 9372081008709192351820) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3539325) (lf 11812126776) (lf 13624254603)) (node (lf 11068532865973856010252) (lf 774706000279355408) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15772262603) (lf 7527172394363048755240) (lf 15772262603) (lf 15772262603)) (node (lf 9298226494919463764140) (lf 137998642249748) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013723795) (lf 1134996726765027356) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286629) (lf 1135012667535654928) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027423944) (lf 9371909854331165917228) (lf 14027423944) (lf 14027423944)) (node (lf 2089211) (lf 1130534361507938372) (lf 2089211) (lf 2089211))) (node (node (lf 221195) (lf 819750800632234030) (lf 221195) (lf 221195)) (node (lf 1466523) (lf 9371756723147742019612) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 9298113875234985246772) (lf 2056413) (lf 2056413)) (node (lf 3440927) (lf 936823497069035528) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 1071953478404653078) (lf 13221601413)) (node (lf 127005875364007) (lf 954875284275494988) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840311429) (lf 954849988864278558) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449944167) (lf 1130481580922486792) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017446539126980612) (lf 94568939094032) (lf 129754184204396) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 918826688060915728) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114897932) (lf 1134999473396383784) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773452463) (lf 1130494776941264932) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626131) (lf 918821190502998046) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772698647) (lf 1135024762163740688) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 7822239238048180518958) (lf 1744981) (lf 1744981)) (node (lf 17114718431) (lf 138004682096744) (lf 17114718431) (lf 17114718431))) (node (node (lf 1302559) (lf 819754099167117364) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 9371846795140289593372) (lf 12953559221) (lf 12953559221)) (node (lf 6241820701) (lf 9371846809433940754486) (lf 6241820701) (lf 6241820701)) (node (lf 3162411) (lf 8707800028486463782924) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3359083) (lf 891802890870915108) (lf 9597689991)) (node (lf 57728185999369) (lf 1135023667417153620) (lf 57728185999369) (lf 57728185999369)) (node (lf 8486466154191170060422) (lf 774711501327269928) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133265261412394) (lf 1130481581190922252) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 25839664226315) (lf 116553870237712) (lf 936856482417868868) (lf 25839664226315)) (node (lf 131403384971431) (lf 810743593928343568) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898083468) (lf 7822230229749414133804) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913395) (lf 137999850209318) (lf 7986913395) (lf 7986913395))) (node (node (lf 3691241495) (lf 864783498371137576) (lf 3691241495) (lf 3691241495)) (node (lf 100617260679318) (lf 6715371533333206204444) (lf 100617260679318) (lf 100617260679318)) (node (lf 65426781003847) (lf 918829987938271278) (lf 65426781003847) (lf 65426781003847)) (node (lf 3449251) (lf 792716006916276232) (lf 3449251) (lf 3449251))) (node (node (lf 1573022) (lf 1135014320561684532) (lf 1573022) (lf 1573022)) (node (lf 4228309023) (lf 7379454321087469649950) (lf 4228309023) (lf 4228309023)) (node (lf 778327) (lf 900825485033406528) (lf 778327) (lf 778327)) (node (lf 3424567) (lf 7305649321597894688782) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 7674521155976508391444) (lf 1597573)) (node (lf 125905692598437) (lf 1144021519950659638) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223028280) (lf 7822203200455068467230) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925349) (lf 954873078608461896) (lf 1925349) (lf 1925349))) (node (node (lf 110512261111941) (lf 3277175) (lf 1062946280223637542) (lf 110512261111941)) (node (lf 11745468587) (lf 756690501989793808) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614601) (lf 7527091329569755938856) (lf 114912455614601) (lf 114912455614601)) (node (lf 110016824868412175078228012) (lf 1130494775867523092) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 44531361882121) (lf 819744752848519196) (lf 44531361882121) (lf 44531361882121)) (node (lf 7717969971) (lf 900819985864507408) (lf 7717969971) (lf 7717969971)) (node (lf 794705) (lf 9371846803936382615596) (lf 794705) (lf 794705)) (node (lf 69826975031351) (lf 16845176888) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1543675913) (lf 954857684640227372) (lf 1543675913) (lf 1543675913)) (node (lf 516123) (lf 7822203199355556839452) (lf 516123) (lf 516123)) (node (lf 1007709) (lf 7896071253637961613364) (lf 1007709) (lf 1007709)) (node (lf 3424537) (lf 882780298319167496) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 6125057705276382412822) (lf 1409392645)) (node (lf 56628540203047) (lf 1135014321366990912) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 9371765731446508404766) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1144030862041153620) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 936857585956028486) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 900806791724777488) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 9298059825442386935848) (lf 1679437) (lf 1679437)) (node (lf 909419) (lf 137998642364436) (lf 909419) (lf 909419))) (node (node (lf 1220629) (lf 1144000075715338268) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 109957605818384) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027423944) (lf 6715425586424339398702) (lf 14027423944) (lf 14027423944)) (node (lf 14020088513050675347548) (lf 138001997692998) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269899) (lf 918841538044854318) (lf 1269899) (lf 1269899)) (node (lf 2056347) (lf 7896026204447548293148) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 9371909858729212428340) (lf 1826971) (lf 1826971)) (node (lf 3178789) (lf 792711609138135052) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 792724804888477732) (lf 7231862348606289805445)) (node (lf 8486322021408760414342) (lf 112156629106755) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670170696942895236) (lf 9298122870339612098590) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986864231) (lf 138000521560072) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552835723) (lf 98966985670672) (lf 936857579513495608) (lf 112711552835723)) (node (lf 61026049777679) (lf 1134999473395925008) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 6715398563727063498796) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654017663150) (lf 137999715598372) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 117108525670533) (lf 86867861594142) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633258023) (lf 1144052852273938448) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995510293) (lf 9371765740242601426990) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114833089) (lf 138004547928172) (lf 17114833089) (lf 17114833089))) (node (node (lf 10551960982613777399822) (lf 900818886352986164) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058221) (lf 9371864809538799108124) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 9298077847537477845046) (lf 14832804045) (lf 14832804045)) (node (lf 3457325) (lf 1062926485793112076) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134610055) (lf 3375473) (lf 7305793448880598712356) (lf 10134610055)) (node (lf 97318121824421) (lf 117654187327555) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259987013) (lf 6715398561528040243240) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 137998105378828) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973575) (lf 10939531280) (lf 8707800060372300988486) (lf 1140973575)) (node (lf 8781505959783715651750) (lf 918829986595848208) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449698375) (lf 9371756731943835041836) (lf 7449698375) (lf 7449698375)) (node (lf 16309182643) (lf 137999850324006) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838921751) (lf 918826693899681832) (lf 5838921751) (lf 5838921751)) (node (lf 3825655861) (lf 9297915703657241051164) (lf 3825655861) (lf 3825655861)) (node (lf 12618104422856248672278) (lf 9298113871936450363438) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3383707) (lf 6125057697579801018376) (lf 3383707) (lf 3383707))) (node (node (lf 352291) (lf 864791194952532022) (lf 352291) (lf 352291)) (node (lf 8523341855) (lf 9371702681051725103134) (lf 8523341855) (lf 8523341855)) (node (lf 778271) (lf 7896125303430559924288) (lf 778271) (lf 778271)) (node (lf 3391803) (lf 738668411999256590) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 738671709728833556) (lf 1597575)) (node (lf 99517413499013) (lf 954868685058244672) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559217) (lf 9371729702649489375262) (lf 12953559217) (lf 12953559217)) (node (lf 1925351) (lf 954875277631717452) (lf 1925351) (lf 1925351))) (node (node (lf 900812293645844612) (lf 3187075) (lf 936839989743452198) (lf 900812293645844612)) (node (lf 15772016811) (lf 819740897712504848) (lf 15772016811) (lf 15772016811)) (node (lf 14027399305) (lf 9371765736944066543656) (lf 14027399305) (lf 14027399305)) (node (lf 139104127590605) (lf 85222083723284) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1225023080250851336) (lf 878307490923020316) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16308936883) (lf 100062001020944) (lf 16308936883) (lf 16308936883)) (node (lf 44535388905489) (lf 9298077842039919706156) (lf 44535388905489) (lf 44535388905489)) (node (lf 13798732086116386258998) (lf 16845275192) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1261038683465875464) (lf 94564442988588) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1564861) (lf 9371729701549977747484) (lf 1564861) (lf 1564861)) (node (lf 1007711) (lf 900818887963639860) (lf 1007711) (lf 1007711)) (node (lf 3375389) (lf 1062924286098341896) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 7305649325995941199894) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1144021520621748288) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 9298023791147809767454) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 9372081014206750490710) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143932939) (lf 116561319460899) (lf 1062963873080770640) (lf 42333143932939)) (node (lf 130304007577765) (lf 86867861291024) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 9298077839840896450600) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 882787994900324374) (lf 7449927727) (lf 7449927727))) (node (node (lf 29139004465171) (lf 774706001822973982) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996881045) (lf 963882476215304208) (lf 103915996881045) (lf 103915996881045)) (node (lf 102158438002440724053245970) (lf 7822230230848925761582) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 114852565098911132447113276) (lf 138001997807686) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10478164998020038606868) (lf 95668451147822) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 7527136358968959959068) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956932425629850) (lf 7527136373262611120182) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3309861) (lf 7305649320498383061004) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 747687705076613156) (lf 2617319431)) (node (lf 22542605918217) (lf 1144026466477916236) (lf 22542605918217) (lf 22542605918217)) (node (lf 6912925767) (lf 9372080983420424912926) (lf 6912925767) (lf 6912925767)) (node (lf 6912794663) (lf 891787497707888648) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552966797) (lf 100060054863888) (lf 1071971067906097208) (lf 112711552966797)) (node (lf 11142328850567594852366) (lf 819749693805658128) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510062301325) (lf 7895990184446622285868) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449976913) (lf 1130533259848810532) (lf 7449976913) (lf 7449976913))) (node (node (lf 954848892909928580) (lf 1135014319085289502) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104703966975552176150) (lf 6715326497336932417564) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12544308438262509879316) (lf 864786792409727022) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3162371) (lf 138004682162286) (lf 3162371) (lf 3162371))) (node (node (lf 12819095695) (lf 954862082686738484) (lf 12819095695) (lf 12819095695)) (node (lf 16980091053) (lf 963856088607408156) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 9371900852629469298742) (lf 14832738461) (lf 14832738461)) (node (lf 3457327) (lf 7674512145478718750734) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 891802893152731172) (lf 13355901063)) (node (lf 792726454291169416) (lf 1144031961552699459) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57729259986953) (lf 7895990182247599030312) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389501035) (lf 738668412469018638) (lf 8389501035) (lf 8389501035))) (node (node (lf 3154239495) (lf 138546787147792) (lf 114357128986704) (lf 3154239495)) (node (lf 8781505959233624260750) (lf 1135002771930857488) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322848423588385046542) (lf 7896026213243641315372) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 64329148440629) (lf 138001864065092) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 118208171532435) (lf 92365419733032) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953542185) (lf 6715389547731715719196) (lf 35737953542185) (lf 35737953542185)) (node (lf 14967038151) (lf 9371909855430677545006) (lf 14967038151) (lf 14967038151)) (node (lf 3293449) (lf 738665112659066888) (lf 3293449) (lf 3293449))) (node (node (lf 1400995) (lf 918834384642531382) (lf 1400995) (lf 1400995)) (node (lf 17114341567) (lf 7084324430306089467934) (lf 17114341567) (lf 17114341567)) (node (lf 17114587295) (lf 7896161332227578953792) (lf 17114587295) (lf 17114587295)) (node (lf 3408193) (lf 936845489046421518) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335443) (lf 3539277) (lf 1062946279015677972) (lf 1335443)) (node (lf 6641602578041397330052) (lf 963875879145463872) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 7896017198347805163550) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 9298122895628379537484) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3416479) (lf 114361021104184) (lf 1006739467)) (node (lf 11068316684945203691532) (lf 963856087935844368) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7181279307) (lf 7896071247040891846696) (lf 7181279307) (lf 7181279307)) (node (lf 1135037413930598604) (lf 1130512368053829652) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 82814444134824463330082835) (lf 954848888547205148) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8929043885775664726162) (lf 918839882200645648) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223433) (lf 9298113870836938735660) (lf 6510223433) (lf 6510223433)) (node (lf 1024123) (lf 936856485035114564) (lf 1024123) (lf 1024123))) (node (node (lf 153935386148872) (lf 1144008874291871788) (lf 153935386148872) (lf 153935386148872)) (node (lf 1564851) (lf 7527082315773431414812) (lf 1564851) (lf 1564851)) (node (lf 104576584825608356753915930) (lf 918833286473154612) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3490077) (lf 882780300735184904) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 96767090032662) (lf 11074084997)) (node (lf 100616656707719) (lf 109964249792584) (lf 100616656707719) (lf 100616656707719)) (node (lf 125907840344261) (lf 7896125284738862252062) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 138002668584987) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143965709) (lf 89620801110032) (lf 129754184122472) (lf 42333143965709)) (node (lf 130303739076749) (lf 810740295393411088) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 9371900844932887904296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735147) (lf 1130533258909286422) (lf 8523735147) (lf 8523735147))) (node (node (lf 3556941829) (lf 819741998096760862) (lf 3556941829) (lf 3556941829)) (node (lf 99517749035156) (lf 116554675683344) (lf 99517749035156) (lf 99517749035156)) (node (lf 16309215443) (lf 9371756733043346669614) (lf 16309215443) (lf 16309215443)) (node (lf 14093884496544902529118) (lf 1130534362313244752) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12684861581) (lf 1135014320159031342) (lf 12684861581) (lf 12684861581)) (node (lf 8389107765) (lf 9298023790048298139676) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 9371810780636921724982) (lf 8389402717) (lf 8389402717)) (node (lf 3260711) (lf 1062946278478807052) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764852231) (lf 3211625) (lf 936845490522816548) (lf 4764852231)) (node (lf 57727112241161) (lf 116554675683395) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023060679) (lf 7379472340983537303592) (lf 127008023060679) (lf 127008023060679)) (node (lf 130857387475110) (lf 1130533257969762312) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 918828892453707914) (lf 105557613084688) (lf 7674737355146901635140) (lf 918828892453707914)) (node (lf 97318524477583) (lf 963864884028997648) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 6715425585324827770924) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 202317522370640) (lf 1130511269750145062) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1237015) (lf 774711505823563816) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 9297870667660967264284) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295802005) (lf 9298059828740921819182) (lf 14295802005) (lf 14295802005)) (node (lf 3318163) (lf 792711608869699592) (lf 3318163) (lf 3318163))) (node (node (lf 12886196380) (lf 98962489499700) (lf 12886196380) (lf 12886196380)) (node (lf 4362592303) (lf 1144000075715575836) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 1135007169977778230) (lf 6510338135) (lf 6510338135)) (node (lf 3391797) (lf 6125057700878335901710) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1140924423) (lf 3195253) (lf 8781587017975575740452) (lf 1140924423)) (node (lf 96768366002312) (lf 138551552344160) (lf 96768366002312) (lf 96768366002312)) (node (lf 57729796874249) (lf 7379508369780556333096) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792478765) (lf 1130512367651176462) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 783713206178758790) (lf 139651063988240) (lf 129750291808360) (lf 783713206178758790)) (node (lf 106114751766697) (lf 900818886352863248) (lf 106114751766697) (lf 106114751766697)) (node (lf 12322920488879004368910) (lf 7379562415175108132908) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 64328208916533) (lf 138004548419692) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 118209782210711) (lf 1144021519011135528) (lf 118209782210711) (lf 118209782210711)) (node (lf 11511056563710617616424) (lf 7895981168451274506268) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 14430150857) (lf 7084369478396991160372) (lf 14430150857) (lf 14430150857)) (node (lf 3326221) (lf 747672311913824264) (lf 3326221) (lf 3326221))) (node (node (lf 29140078338053) (lf 100066497658934) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819226783) (lf 7895981169550786134046) (lf 12819226783) (lf 12819226783)) (node (lf 193520556818524) (lf 963875879816708160) (lf 193520556818524) (lf 193520556818524)) (node (lf 3522881) (lf 96766553669646) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 1138821) (lf 3293509) (lf 936826795738136590) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 1135014320695902262) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 6715398556030482104350) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942183) (lf 9372081002112122585152) (lf 942183) (lf 942183))) (node (node (lf 4899282953) (lf 3162487) (lf 882802295128490022) (lf 4899282953)) (node (lf 3154468875) (lf 1144052852273938499) (lf 3154468875) (lf 3154468875)) (node (lf 13490512069) (lf 9371756729744811786280) (lf 13490512069) (lf 13490512069)) (node (lf 8389500973) (lf 1130534357884059662) (lf 8389500973) (lf 8389500973))) (node (node (lf 9346855575561) (lf 783715955829489692) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 1135006070465789968) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 9298023798844391161900) (lf 6510223433) (lf 6510223433)) (node (lf 69826975260759) (lf 138001997414456) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 963870385950048390) (lf 864785690951942188) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1007677) (lf 6715398554930970476572) (lf 1007677) (lf 1007677)) (node (lf 778333) (lf 9371765743541136310324) (lf 778333) (lf 778333)) (node (lf 3522833) (lf 1062946278210371592) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409359877) (lf 3293523) (lf 936830093333495828) (lf 1409359877)) (node (lf 1368103) (lf 1135012667535654947) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 7822239229252087496734) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 9298122900026426048596) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 3359103) (lf 936856486444400708) (lf 11476787339)) (node (lf 97318390292645) (lf 783713199668314128) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 7822320299542938452008) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413527748780) (lf 1130533258775068692) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14161207443) (lf 1134992876326379548) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 1144019866924613648) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027423944) (lf 1135001672419639340) (lf 14027423944) (lf 14027423944)) (node (lf 2056435) (lf 138001863573572) (lf 2056435) (lf 2056435))) (node (node (lf 1286299) (lf 864786796906020910) (lf 1286299) (lf 1286299)) (node (lf 2056371) (lf 7379517370382741323804) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 9371900851529957670964) (lf 1810587) (lf 1810587)) (node (lf 3473695) (lf 936823497203253256) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 936831191234314262) (lf 11074183301)) (node (lf 6715398561535624495238) (lf 963882483530252364) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670172896167502018) (lf 9298113863140357341214) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986815079) (lf 1130484879457419272) (lf 7986815079) (lf 7986815079))) (node (node (lf 81000834017453136196747268) (lf 107213926793232) (lf 130853695832174) (lf 81000834017453136196747268)) (node (lf 8707709974640019669132) (lf 954855485616750608) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 1144006672785342504) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654017663206) (lf 96768030367780) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 117108525670547) (lf 954852741804097566) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508519) (lf 1144031961552699408) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158341) (lf 7896026214343152943150) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114718399) (lf 16845275240) (lf 17114718399) (lf 17114718399))) (node (node (lf 10551816850382935736334) (lf 819754092724666420) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559213) (lf 7896125283639350624284) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 7822338321638029361206) (lf 8389369933) (lf 8389369933)) (node (lf 3244331) (lf 8781587004781436207116) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134560903) (lf 3457387) (lf 936838887815708708) (lf 10134560903)) (node (lf 10920724715757726105608) (lf 1144030862041055267) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1035945575395639430) (lf 9297933724652820332584) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 138000521592844) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973579) (lf 116561319460880) (lf 936856482552086596) (lf 1140973579)) (node (lf 131403384971407) (lf 819750793317302288) (lf 131403384971407) (lf 131403384971407)) (node (lf 7449747527) (lf 7896017206044386557996) (lf 7449747527) (lf 7449747527)) (node (lf 7852679251) (lf 1130533259983028262) (lf 7852679251) (lf 7852679251))) (node (node (lf 5838725143) (lf 864783491928686632) (lf 5838725143) (lf 5838725143)) (node (lf 104465886920854) (lf 7379454319987958022172) (lf 104465886920854) (lf 104465886920854)) (node (lf 65426780905495) (lf 9298077843139431333934) (lf 65426780905495) (lf 65426780905495)) (node (lf 3482023) (lf 675614714654539784) (lf 3482023) (lf 3482023))) (node (node (lf 1573020) (lf 1144013272338382900) (lf 1573020) (lf 1573020)) (node (lf 8523341879) (lf 7527028273677414498334) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 9298059838636526469184) (lf 8523604055) (lf 8523604055)) (node (lf 3506487) (lf 7674584203072756809742) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 792723704303091732) (lf 1138823)) (node (lf 99517145063557) (lf 900825483422752832) (lf 99517145063557) (lf 99517145063557)) (node (lf 175926223011896) (lf 7895990176750040891422) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990885) (lf 963880277863219272) (lf 1990885) (lf 1990885))) (node (node (lf 92368171745412) (lf 3309943) (lf 936839987327336486) (lf 92368171745412)) (node (lf 11611234443) (lf 774704900767711248) (lf 11611234443) (lf 11611234443)) (node (lf 13490512009) (lf 7822239234749645635624) (lf 13490512009) (lf 13490512009)) (node (lf 139104127639757) (lf 96766955577364) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1224988445433233416) (lf 878301993364799516) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7717937171) (lf 918834384642424848) (lf 7717937171) (lf 7717937171)) (node (lf 6510223377) (lf 7822338316140471222316) (lf 6510223377) (lf 6510223377)) (node (lf 65427854778423) (lf 138004547862584) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 3825393685) (lf 954870334929666092) (lf 3825393685) (lf 3825393685)) (node (lf 1007679) (lf 7895990175650529263644) (lf 1007679) (lf 1007679)) (node (lf 761883) (lf 864790090944610356) (lf 761883) (lf 761883)) (node (lf 3473689) (lf 891787497708126216) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 792723704437309462) (lf 2483134469)) (node (lf 88859811120685952419553314) (lf 1144019866924613667) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 46734412161093) (lf 7527136360068471586846) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 9372081013107238862932) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 3473791) (lf 1062958375522631750) (lf 1155085)) (node (lf 130303739125901) (lf 918821190502694928) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551710789) (lf 9371846801737359360040) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960495) (lf 1130494776001740822) (lf 7449960495) (lf 7449960495))) (node (node (lf 1946329107) (lf 1144021518205829148) (lf 1946329107) (lf 1946329107)) (node (lf 93089501971846011145191444) (lf 1135017065582231568) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 7084360467899201519662) (lf 1728595) (lf 1728595)) (node (lf 14020088513050675347516) (lf 1130533262130511942) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1286173) (lf 954858789453594670) (lf 1286173) (lf 1286173)) (node (lf 9224227824150015983770) (lf 819740900531290140) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 1135006070466150452) (lf 1728715) (lf 1728715)) (node (lf 3195173) (lf 639588116658765836) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3539297) (lf 747687701855387684) (lf 1105927)) (node (lf 8486322024707295297670) (lf 112163273048140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 9371909846634584522782) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 137997836550152) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049477) (lf 98960543219728) (lf 108858631045176) (lf 95118293049477)) (node (lf 11142112669538808283150) (lf 1144006672784883728) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121510062301381) (lf 7084333445201925619756) (lf 121510062301381) (lf 121510062301381)) (node (lf 139654017630382) (lf 1130512369127571492) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 117110136348821) (lf 107212987695134) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633159703) (lf 6346391615862070296604) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 7527136368864564609070) (lf 64327135043605) (lf 64327135043605)) (node (lf 2089153) (lf 129752774918252) (lf 2089153) (lf 2089153))) (node (node (lf 10671546511) (lf 918833285130903604) (lf 10671546511) (lf 10671546511)) (node (lf 12685058205) (lf 954848889352650780) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 9371864823832450269238) (lf 16980353237) (lf 16980353237)) (node (lf 3522861) (lf 6051198666989325418510) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11208351879) (lf 3408241) (lf 7674728330355460833316) (lf 11208351879)) (node (lf 92919941079177) (lf 117660831187030) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 7084333443002902364200) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 1130533258238197772) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603766799) (lf 6442999824) (lf 1062958371630317638) (lf 25840603766799)) (node (lf 8781442908838841073806) (lf 954858784151683088) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5033746447) (lf 7084369473998944649260) (lf 5033746447) (lf 5033746447)) (node (lf 137455262646450) (lf 11811618843) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 47832446984211) (lf 918841537642201128) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737953558569) (lf 9371702679952213475356) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038389123694614) (lf 9371900848231422787630) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3178761) (lf 792723703497785352) (lf 3178761) (lf 3178761))) (node (node (lf 417827) (lf 864791188510081078) (lf 417827) (lf 417827)) (node (lf 12953575607) (lf 6420241643651337650206) (lf 12953575607) (lf 12953575607)) (node (lf 8523603999) (lf 918839883542921280) (lf 8523603999) (lf 8523603999)) (node (lf 3522875) (lf 792724803412082702) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 792724803814735892) (lf 1204363)) (node (lf 125906229502117) (lf 954868679756505152) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581245) (lf 6715425577628246376478) (lf 1581245) (lf 1581245)) (node (lf 1990887) (lf 9298113888429124780108) (lf 1990887) (lf 1990887))) (node (node (lf 109962438189190) (lf 3219847) (lf 1062940779444273190) (lf 109962438189190)) (node (lf 8633859947400709554314) (lf 864776894657298448) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 936859236700815496) (lf 7379562412976084877352) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127590573) (lf 137998641856532) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1225023080250834952) (lf 900805692213452828) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12282388627) (lf 1135007169977434128) (lf 12282388627) (lf 12282388627)) (node (lf 6510223437) (lf 9371864818334892130348) (lf 6510223437) (lf 6510223437)) (node (lf 13798700558169410289718) (lf 16845291576) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 153933104447496) (lf 107213927219244) (lf 153933104447496) (lf 153933104447496)) (node (lf 1548467) (lf 6715425576528734748700) (lf 1548467) (lf 1548467)) (node (lf 778267) (lf 9371846808334429126708) (lf 778267) (lf 778267)) (node (lf 3391773) (lf 74774709993480) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3539287) (lf 7674584207470803320854) (lf 4630814725)) (node (lf 100617059377319) (lf 918844288233209928) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115941660810297348) (lf 9371810767442782191646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 1144052852273938528) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944059559941) (lf 89620666875920) (lf 1071971072335528016) (lf 15944059559941)) (node (lf 103915728511117) (lf 1134993975837704208) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162573) (lf 9371864816135868874792) (lf 59928820162573) (lf 59928820162573)) (node (lf 1040495) (lf 1130511268676403222) (lf 1040495) (lf 1040495))) (node (node (lf 1946329093) (lf 878297595452440606) (lf 1946329093) (lf 1946329093)) (node (lf 846776247694688404) (lf 112156629106704) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14430150867) (lf 7896017207143898185774) (lf 14430150867) (lf 14430150867)) (node (lf 16980484317) (lf 114356189265947) (lf 16980484317) (lf 16980484317))) (node (node (lf 10478164998020038606860) (lf 95663954616366) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389140541) (lf 7822284264148849655836) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 7896071254737473241142) (lf 1810525) (lf 1810525)) (node (lf 3326245) (lf 7674584201973245181964) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 96768029556772) (lf 4764803079)) (node (lf 57727112241189) (lf 1144026463994478659) (lf 57727112241189) (lf 57727112241189)) (node (lf 5839052807) (lf 6641602578033813061672) (lf 5839052807) (lf 5839052807)) (node (lf 16040911047) (lf 1130512367248523272) (lf 16040911047) (lf 16040911047))) (node (node (lf 774704907278172292) (lf 107214597963792) (lf 114356994572344) (lf 774704907278172292)) (node (lf 11142328850567594819598) (lf 864785690750451728) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306155323533) (lf 783720899605282860) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449944145) (lf 137999716089892) (lf 7449944145) (lf 7449944145))) (node (node (lf 954862087519248530) (lf 1144001175226966046) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 93696104730989123407757334) (lf 7526983236581629083676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14295916693) (lf 9298023799943902789678) (lf 14295916693) (lf 14295916693)) (node (lf 3187075) (lf 16845291636) (lf 3187075) (lf 3187075))) (node (node (lf 14966579343) (lf 954870335466537012) (lf 14966579343) (lf 14966579343)) (node (lf 16980091037) (lf 9298122869240100470812) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 963870382258569270) (lf 16980353181) (lf 16980353181)) (node (lf 3506479) (lf 6051207674188580175886) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13356032135) (lf 3506545) (lf 8781541981979301953572) (lf 13356032135)) (node (lf 96768366002340) (lf 138546787385379) (lf 96768366002340) (lf 96768366002340)) (node (lf 57729796874309) (lf 783718700582027304) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742797) (lf 1130494775464869902) (lf 7315742797) (lf 7315742797))) (node (node (lf 3154370575) (lf 138551552344080) (lf 1062963869054238800) (lf 3154370575)) (node (lf 97318524526761) (lf 1144009971319816208) (lf 97318524526761) (lf 97318524526761)) (node (lf 12322920481182422974478) (lf 819749696624312364) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 68727329300565) (lf 138001998282822) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 118209782145171) (lf 107213658783784) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543157) (lf 7084324429206577840156) (lf 4362543157) (lf 4362543157)) (node (lf 14967038103) (lf 1135002771931267118) (lf 14967038103) (lf 14967038103)) (node (lf 3326217) (lf 792724803009429512) (lf 3326217) (lf 3326217))) (node (node (lf 1466531) (lf 954863187500105782) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 7379472335485979164702) (lf 12819292335) (lf 12819292335)) (node (lf 139652943757470) (lf 954868680561950784) (lf 139652943757470) (lf 139652943757470)) (node (lf 3440961) (lf 96766553554958) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597587) (lf 3359055) (lf 1071953478270435348) (lf 1597587)) (node (lf 8412526040113757855906) (lf 963877535526600768) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 810734800788160542) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 9371909871923351961676) (lf 1925283) (lf 1925283))) (node (node (lf 2885787659) (lf 3441021) (lf 11812012088) (lf 2885787659)) (node (lf 11068532865973856059428) (lf 85768349646864) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5167996939) (lf 864783493874843688) (lf 5167996939) (lf 5167996939)) (node (lf 1135037413930598572) (lf 936830091722448916) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10134659219) (lf 89620667432988) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 954868679756480528) (lf 1482805) (lf 1482805)) (node (lf 53331750363153) (lf 9371900847131911159852) (lf 53331750363153) (lf 53331750363153)) (node (lf 1040507) (lf 1130517868833275972) (lf 1040507) (lf 1040507))) (node (node (lf 237595) (lf 1144008871808360492) (lf 237595) (lf 237595)) (node (lf 1564843) (lf 7896017197248293535772) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 9298077846437966217268) (lf 1827037) (lf 1827037)) (node (lf 3522845) (lf 7674737322161552801800) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3539291) (lf 936845489583292438) (lf 13221568645)) (node (lf 127005875314855) (lf 1135017065582231619) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377215173) (lf 918821191845249054) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 16845275163) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217707533) (lf 86865915133968) (lf 130853695766632) (lf 42334217707533)) (node (lf 6936768500368374268044) (lf 819747494782369808) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344237589254090412032012) (lf 963862685677174824) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735143) (lf 1130534358420930582) (lf 8523735143) (lf 8523735143))) (node (node (lf 5704687637) (lf 864780749256523806) (lf 5704687637) (lf 5704687637)) (node (lf 846776247694688404) (lf 1135023662652096528) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14430134419) (lf 7084369475098456277038) (lf 14430134419) (lf 14430134419)) (node (lf 14093884496544902529086) (lf 138002668879952) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14832345229) (lf 1144009973803499566) (lf 14832345229) (lf 14832345229)) (node (lf 4094009373) (lf 9371810766343270563868) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 7896107283534492270646) (lf 6510321693) (lf 6510321693)) (node (lf 3309863) (lf 1071953477733564428) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617434119) (lf 3260777) (lf 96768029949988) (lf 2617434119)) (node (lf 31338833158153) (lf 116561319559252) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023044231) (lf 7527046293573482151976) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047028777) (lf 1130534357481406472) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828892453707908) (lf 107215269134352) (lf 891820485338775620) (lf 918828892453707908)) (node (lf 131403519221927) (lf 94564442800144) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707800064226900869260) (lf 7084360466799689891884) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 202317522337872) (lf 1130512369261789222) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 2080563219) (lf 783718705078321192) (lf 2080563219) (lf 2080563219)) (node (lf 855784546461073558) (lf 9371657643955939688476) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 121510330671253) (lf 9371846805035894243374) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326211) (lf 639585917635510280) (lf 3326211) (lf 3326211))) (node (node (lf 1294492) (lf 107214464090164) (lf 1294492) (lf 1294492)) (node (lf 4362592287) (lf 9372080982320913285148) (lf 4362592287) (lf 4362592287)) (node (lf 794719) (lf 1144014369366736950) (lf 794719) (lf 794719)) (node (lf 3424565) (lf 792723703900438542) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1140924421) (lf 3228021) (lf 936838890231824420) (lf 1140924421)) (node (lf 96768365985928) (lf 139648916504672) (lf 96768365985928) (lf 96768365985928)) (node (lf 12101424440460528091144) (lf 7527082322370501181480) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 8389501029) (lf 1130517865209397262) (lf 8389501029) (lf 8389501029))) (node (node (lf 86871016292486) (lf 711654507528044572) (lf 1071986461606002796) (lf 86871016292486)) (node (lf 97318457409704) (lf 918833285130780688) (lf 97318457409704) (lf 97318457409704)) (node (lf 1712209) (lf 7527136367765052981292) (lf 1712209) (lf 1712209)) (node (lf 13724936101522781798452) (lf 138004682637422) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 118209782145159) (lf 783720896249823267) (lf 118209782145159) (lf 118209782145159)) (node (lf 516157) (lf 774704904257503260) (lf 516157) (lf 516157)) (node (lf 1761493) (lf 7527091336166825705524) (lf 1761493) (lf 1761493)) (node (lf 3375377) (lf 96766150508552) (lf 3375377) (lf 3375377))) (node (node (lf 55528894341157) (lf 100062001127478) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 774706003769131038) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457348688) (lf 9298122889031309770816) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3547567) (lf 936826793187803150) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p39387 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49fe03b91a0a4fb0d3c936527b88d2121c330862b20dd49e601480251f6d49de328856708b549d60e9924ea4e721043ba436780ce02521b2c365073a0d9a900c1e9240149b60f5926ca4e30b2c366526f800a060a936c64b00be08ca231c07108c50d061078151067b0d041cb833ca30b01dc8c2526ba4d636441e08cdea4d70edc1d883b319d5062601c808f001e036a0c2c18900220612934c1f100860872933c3df0bc647d2932c0f101e62f8a353c11f02a51a8e353860d0d45498e38e85c7017e47ec34582a324c322843e6c8750f991f3e3ff87cea4bf1924330525d8f7203cc118525b85060b5292cc63f044915662ac85b4a4af1adc92ac5112231494e05080d69f8b02fc7e2525187ee0d7a927c11f0305493628880f30d76400a899c2d50e3e44ca849c6490c96424a102c1e9005e0a6c102524b823e0562924c14f0675491e05080daa48b42d485b92438da642ca262c3f109894906080828f01420b1a91fc8b30fdf0e4c3ff87eea47b0d4c45687e591261f9291dc0a101b148e60d681a701b114e629c86ee90fb225c43e5237814203fa91ac1f5051e0082919c347046548c616586caa45f004c311522d883e018c22d522b8f6622064358880a4530c441d7522783e6196431152258d9e216a8eec01123b9488e23e84711cad488614682eaa43f3c541938eaaa43b154490dc89f105b224c416512b8e3a44aa44dc3dd080d1d8e44d8763243321142fe5217876e1cba90ac5bd0e59484e20e8434a4232254405520f868e322a906c1e904091cbe38e872ea417019c048520984ee09fc11c8090a40f1c741de872ea40b107431584770869480e365828d075d4806193862d0066081a06fc11f02a9037606e800701bd47d68fa85fca3ff06841f28165039547f60d083e901ee07328e9c3dd23a547ee1e0868b0e6547e61db85bd0bba47de2ff91f5881647ce425884d0ff5131614682f905e11306260858b098947c639185cf0e71056e2e386852255055e3b287a48133055c004815a812f02640028096a3df012422451ed8cda12aa8f5c5ff0e8647a688e8842a3cf211c3c6c8930f1947961ff8748a3c718b410251b7884e46da8f0c0a705c603f28efc7170c0a19828eec01701fd476e18c83aea3b3173427051d786220d828e8c1cf23a203f28eac04902b1474e1db840aa3a3005c0c151cf912a216a8e6c1e707a60c128d9c1a72365472e08f8186a39310640f251c78766444a3a4c7250e911fa643587e8a373109c8dc51c5882a0eba441d1c30cc11d763ae88829d0b3a1c74285b4a3871ebc42e51c18c7e012c22551bf8baa079a8dec841100d06060e781812377005c07e47af912e1eba8dcc579091611828dbc57909161192898c121075d1ede0e791308ec31d843db40ad835a02b28dac0a901fd46ce2da839b0385431e3228647218d46c62138460a35f109c23151a1884e46828d6c20b004146562e585bf1a4d1e868ca87a0a3571aa417851a989ea469e3b387a68edb1db43d051a58c7a1a82396c71d0e5944c607f8017030120868988820a347199c363424f8e4a093c32c8748a343196c231519f83e6093a8cec1250301466e08f8180a3330a3417b82f0a32f06bc0f3481f903e46564548842a32705340a3802088cf109c23351818b26162c1c7837f230146468bf85fea31f07cc32d824ea31b1aa48c5c6730db946263a7874b1c051dee445877aa2f318ac8bc47e19152207a3b5c76b0fc1461e44b8802a30b196c126482f915220ba8c1c79710891d9e3b388208f9722743e5476d8eda210c2ff51818bfe1ccc8bfd129108920d642688348ecb1d9441947e7906a21343f3517d900e21043da517b878e45728bcc6310dc145de401889710b945d6333869e914f229c36e51738fbe224c44f5171851a0bb28b7c6170c361b1a8b6c60b0c1a1b1a8b5c79d114545a6057867322b9229e45388a910d9459e36e88738ece21ca8a5c3bf2295459638f85eb0d6e1cf28b1c36922c30e8c17a515f83ea07dc1d7515d851a0b12889c71f0d6e444a8adc72307aa1a6c39c51398e3a44e289dc3db227545663b387830225455e3fa8797913a1e5a3e2d141080d1e163fd81130ed31da43c247578eae1f14145515584120f3415f51538fea1f7644e87dca2a310a421585b4a29f14c42b6514d8d0e0a8a8a5c5cb0d0e1cca8a4c311228f0a341e683aea28b067c2e581b4a28704b40cc5141a2521fd288cc71d07821a1c36e886d10de1db43b1881f11361ccc2c39118a27f0f34163913d858a0824181513b86120d4a89cc5cb0e6144de3d686cf912a1ee2366c6cd0c2a1b3a082c0f12241040e081800f020944d645984070ffb1dac3fe47d98ed61f62428c75710a21822899d12f0e8544c643a88aea25f22bc3eac8750fa944b635d82830dba0b5443687d191521f42895c6dd0e6621bc894c89d1135448638f9120a24f06841ef840b039a44963f9912391521e82890c5ed03421adc1f68743039a447e45887a9909a1ea288ec8a9114d446e05782c4a233162c27c5117879a0b0288ac60910b62254428511387c217ac3a191118816443e45388a90fe51e763b4879ca21b067c05d81b72217044c3cb889d0f014426286840f8bbe17fa206c40f06fe1032883c19f0b7e0ed40da51058d761b7a301c4a509b5180630185870c01440e1b883db0819) (ReplayFast.packedGroup 6 0x7660d481d88e731c8c39c5067878644e2225c4250895111e2128446a0a701dc8c75037884a4702809c5d322b53dce02e80631fb936fe269844a8eeb0e8c1cf836088c305f411b8102804f36fc013848f084e009c3ba80670af21182119c64b03d63dcc1194775804e40dc829806920ce063c80992c5206e009c234848f0eea018483942c980d207cc13882dd04950b0e16183990591414e81b905300be1dd42349067004e36fc03592c2a34306e40a9801701ad420632b91aea0f3191c7b9927c8eeb41e40138dbf2102191c247877500d6419c7db91a120a545260e281e49fcf01a47f350938c9249d48e7925ea0ff18ec957480b8606451c18247b983d6192420f925f10b622543dc880b252208ca83ec067011d41be1fb91489b7f36fc1139073004e41e4833907d08d211b4837803f20fe404c0c7920b206d41fe013907f20f249748498096a0fb41e46df906704b61dd483991df24bd36fe8298dbf004e41f48094dbf9b7e414a82ec03f011d1dd63ba90789b7f419c0c7903720e6009c82e8271012e16046df47c18fe21f022abc25b0aad49e61fe81e4a4eb07ac20f87b9101608cc94e845aa0fb01a401d907ca4bb00ec90551df90b622543dc92baa0fb41747f3c271011d200e01f80650121153600381008a93061c004808e886f17c48f24435806a107c42e885b112e2254401880b086a10dc22d854d0a92179424d88338b3a20cc2b64fb784b648cc7b9d2250cc136fe0138067011e00240c181cf1fce07cc97784f10496196483e444d8692159c6df4027a0f23dcc013826520cd009e7b99079004e11ec837842508ea41cc2348fb70aba0124226860b25a240dc2bc92eca0f701dc8d74fb7a0ce4b547b94ed3908a20ae44e882a9da3455c202488f8372157e20c81e68ab3048c2da40538abe1562013cf73004e014c2bc90370322419a403c3cf03cd156e20e843680a73dcc833855b009e014c02892a9206d156e83c90672102191c01392d30ab6196c82992330f821fc443186610eeb18a483f455b804e01d48408775084e3dcc2328193090e404c837924f0056073c403855b1fcd1dd601384271ee641e43bb87750fe2013c02a886320a6196c23290810c8e49ea3bac027084e41e43bb87750fe2210443187bf251a01d48408647246649ec829865b08c9203e0f582328aaf07ac32592b2804f41cc7b9805720f2419c2ab9053004e158c840834723bd009e2ab905320ce3dcc02b80270eea210484087bf2465009e833855720a64b3c81b8f7300ae41e4324905d0326404c407800f000a01b40138fe724ba3edc8e7907a901f015c83c92bb249e1f040e787f11fce218c7db925f255649b22abcf7300ae41e4324841f0aae158c22d880f10822184972455ba4da3eda2abc88f20ce3dcc02b905d1da63b44968903700e6420493c87f10eee064c809811f249e49d40c383f9039e0d6c7f38fb700820adc0dc926d01ae156c2ab92e8a4f307cc83c864910c62244977925f0496091c302865906864bc4389488fa0ce3dcc02b90790c92107c13d92790ac6116c407880b10822254430888f0ede4b3c81b80732102064c92f90130c0a4aac38b926d06863edc94a5279a0f209ec8338f7300ae4b4c03992e70fe21ddc0c99013249e073c7f38fb7008249b42ae92ab251e41ba7dbcfb724f24bce0838088a5cf4b9c83c52f18d6e41f2977c2dd05be3f9c278907ca3bf192c0f582330f821fc4431889123bd4bb603a8464a5d71674419c833112620f2943c41d0c564a1a974c0a50b694a369468f72a5cf218c972d29920fd4a5e94b882aa53318a492f4807a0f2191c243906f083a11a494c88071082218493d52e3a2ee497a970c7c10c121fc442c52a784b2015432992a6a3d717848f552df87de0d8a434c89710d14b7631a854f0e054b6e01d8094910b1f0438187f111094b660e78182a577018c95d52d7807e024296ac19320251fae45487eb07254b4e81b92d1a0ce4b3e0c88f72a59b03540aa52cb879e0eba94cd2ab25314b2630d86caa58f0d1494d52c58076024294ad29523354b0e048803b031e404a8c2c1f323094a9e91986e50e2e4a9c3e052c1878e0afa95fc42508994af601d808ea57748cc84052b98c1a1b2a95bc039011d4ad601c8090a5670d1411952af884a011495752ab8aba4aac837523383d648ca958c41f069e49dc94d928ba516203a957c4d908954ab61658100a55718d483f52a99fce064c80981cf249d4a9e3f8889090a7225c4298608849b07cc126475d8eba201a443c895110d4a960508100855301040dc80a30552035a951c1eb00aa48ce3299232a54310740158436a53f199c365529d8ac61c661a181868e2b0a541d746078e32181c38a529b83d6195411952998a8a157421b906ea52f227442285faa52b073c7f3526d8372010406f509384a2424c829903720e6419c1a2926d0f821fc444890810ace1b9438b525d83d64972949c64b068a49b49129284856f0adc15483aea52305b422d528f84ca11ec015841d24be21740c88193112e40dc8098803037210dc2a280dea51b064481b528b90821efa944c5a909b54a1e0158434a0f74a14330907b0c560ae483784d901b5009e027802701114a163138660a507186c36845778aee15cc2da4027804e404c08f802b20de49e401181b90aba0552940c1cf0309)) (q (ReplayFast.packedGroup 6 0x461c42e8fec81373fac7e6827104e6420c017862d212e192c0328091091a43bc031902d0136424c8255051a05646dc3da91bd242612b42965035802e05627f5d0351fd643e281ac06500721254048502d80ca216c0478fed84e6420c31686609fd7019436b90ff218a0b8495244e5807a00ec01c908320563f3489d88090ec246dc86d44df8c960974118416f89be168c272409b8caa018c0f5841f0d9e48447f491cf08b6026c0b787549fd3195403186cf255a08c27f2c2e91fc719648cf489d85d222727f0c3f906c53f7e42e91870a0a48127eec545086b0c7c04c4059886a016403480271fba3f7c4548feb0dae3fa27eec435234201627ebc5fd1ee71e2c42244359ee610d244bc1b9067910d644b848f086a0164013905b00d209c445486d720ed217e41d885e8a730c6429c4fcf852a188a7d5c66f0147028c14b4f7389d2009a739c3f903c9016602c889708d2009c93a8e731fba3fa47f284931ee63f8c3158fed22763eac8ef8fcf1fae216c36785571fc140461fd83ae9fdb461c42e8fcfa4be096c7f04e73a4ea016444b8027092613a47394fb588320c0a739c46920ea4144836864b20ca18ac12d866110ba216c8c38e732276019c95b8fb49d9f1e5c8834e7580ce493a739c05b0d9e155c7674b2b8cae119a38cc05f0aad016613b8897004e01647f484e9086b123c83a41198372026202cc11904a2225c23480591fba3f8402f8345046618a47f640598232225c0138059091e49ea02cc49300b2418c315825108d241e4835405980b20944234834509d2123c38c906c8233225c045825108d2046473a8e731fae3f747f48fe10c96123c7f28f7309263f8c315888b04660d0c0c3811f1f9e10d43304119912e009c08c8b2b1d9f13a481a4b2b88d212248164119912e022c0468469004e046493a928b24ee009c93d8b2b00b609440138ecf030e0d0c946880e9d9f016c1288027002e06ac092811f251a203c1a1818509d23b3c83690110c5600d4330885d03a2461c15b9213095a036a946c6cf10b613a4836862b0cc14a2e24988968233225c0458251004e49d493b84931f6a046493dc4e920a104660f584e9023210748364fb589d23ed208cc09d00b62cac274906d0062046293bc4e920e949d62478896a4c7217433047198c5608ca08cd13b10021b3c3aa880f02321c6292cc6290cc144ee018913aa40318d42ad51d1901e4a2c22d50718aba4afa44bc897004e14442868b2c9657192c32a9074912f009c8f78b2b23a241c444b914d8aba161244bd14d031e225a8fec03f23f701ac048503b862604aa81cc069012536fe6df9056a06716bc26e503184e201a4454502da07240c4819903b205a18ac02d888aa3df01ac8d851ed8bea07628f1c4a70159474681c84712069458e1fb91629657025c9058039007e008c0048067004e09440c3834323a22cac7f48fe51f563f8c89d88010d9e473c7ee91a184e23f7a595d1d1004e019c905803f0072468401d84e9004641d47da906d2022042404e84b5227620143bd80c3027204ec57e83411655474603391b0a34346c4838d07120ea11dc83644658cae11928a6d06908e241928a5d28b239d44ee25a9204a0e311c42359070a21b18ec225501591563ede89487fe9b7f417c12d904c91530b7c44ec6590495225e80a84712021225632d846482b71c740ad4893877e4432446c0412341222e3258fb690eb096c949486b8782498a0c0c06d0301219e03691d08f6f01b43db424f83e6093a432c3c1229921662128dbe90af0d1c953485580c64ac2426c41f24ed212e03192c6908307a48f1483f8e3a47ea0dac19f0369071e0d081c6839b06840e647358e3a1cd2101c1e9040508060f48200840f07a410341b7833e06da0d8c19f036106ce0cf81b28873107421c483d86d644ea0e5c1a1039507260d081c8846b07ac11a445b883e116a118c1eb046108be0f5822e8e7f1c7c39f47418e3e1d0239ec71f0e791ffe38e914a8e631c7439847338e3a1cca3a1c71f0e8504763ff811c8f571ffc3d5479f8ffe1e7a3c9c7ff0f251e1e3ff878690472134425481b909a208a3f8c84d10351e4642687908ebf1fc43af477d8fe21df23bbc7f10eed1e2642087888eb721043ad483990ea20e240cc8751031204e43a88128f8721d43e1478390ea1e0a408c89310211f7e44987de8f1722743c54393913a0e4a3acc89d0eb1205e44e88168ccb22a433247c791521f1a3f1c8a90fc520ee435888c8517222c1454779912e1de23aac8950ea9199643286649073219c332460990b21822414c8570c11209e42a86088b3b20fc2ce47ed907a16723e3c8390b391e2e41d859c8a6b20a429a4789904e14d21c9c7ed07250a2e3e3828a823b1e2c08e47598f120472001c75900051d563aa80028eb71d6c001475f8ebe000a8f0c61b0d3d477e03392b6a39f018c94d4463884e118a319c1f124b114e63938538840b18cc10251c1885247b28dcc5ed23f946de1309200a31f10948f7515b80ea46e289cc075236d41ce03791e0825706ac09546ef8e4e1bba14bc1f5052d092e0f9824a849307cc12444ab885212aa0e1c1a7038508960f88224844707c4111421f83e2087a110c1f10441091e0f9824688931094224444f884a113a338c7290ce111962138464863b07dc18e45438856150a10ec1f10439) (q (ReplayFast.packedGroup 6 0x43f423a81dd0552420a3dcd077075d155e0378fe48317073c03691bb0315118603692d88553431444682a900663ea413690db212e06440c9904b205601b42ab41dda1fa18b423390ef03ba0aa4036904b00de425c0198fa908ea015c83a87b883bb0774447909683bb00cc7d4888d055207747f282e921b60644825846110cd119e0ee82a90cae01c423385810ee1223e01981f9111a089c13d488d83ba0aa444682e1218922367da90c48f770e4c3e982d48ee301c484046a78a9e48022abc11f0caa00cc7d4805520ea0aa40e792d92336158c1a191d0856f01bc44e42a9856e0aa221ac0750af2061a154d0db0f76155c0198fa92012014421a90e900560aa404487710ef222340d781b91f9a027406184ad096a1a9a3ddc55700663ea48048051086a43a401582a901121dc43d79187111a1eec02390830c72156c7ee82068f77155c0198fa92012014421a90e900560aa40448771230e22340c8904b01be15142ad863522010aa680480331f52041c7e6888d218a0aa40dc80410aae10d4874802b1ea23d3c0ef81e707e610541d7812102aa054c8808545063e0ccc31a855b1fd2420a2abc0331f5210d4874847921f211a42954435911a10d44478fcc856f0adc84b80331f52096486d4435a1fa22340248557220218a415b90970c9600cc7d4825d2012041c04e805103ba157495f84490c16183431f84ad210610d43dd9231046110d60198fa9004a1de43d780c3040e06bc21a4557856e425c0198fa921fa402412e846921fe49cc4308556a51f185c9644557856e425c32580331f5209742ab488d806622347d452778c7e49da93ad27301114716125906f04990ade15b90c4a0e3121c83851c18c7e012c227507b814a470215bd075056d41de3378296856f43f40ee8659201200cc7d49275056e11a423a907b21dd0ade0ee82df0cb200cc7d48f511e9e43fc7e69077209601cc8cf90db06ba0d6c0c982b720560c0415491c4a4eb077416f86591ea23d3c93a908304da092c12480050d9a1b2c1fd860d0cde088411182b1245149d60ee86590c5a49d4877928d80ee119c2c091aea4eb49cc43080331f5211d492f50ff804a014497946a78a5243e20eed0ff21fa077493988610d4e191483a8557a4b244020eed077209643fc87e80331f52077402a8057212e43bc2ab865b2271077683b904b0d4e00cc7d481dd1f9a009483a8089020e49d4804527780964afa836d17724251a9e83686a7209541b687e80331f5211f487c847522b643ba353c46921fa00cc7d4847d21f211d4877847b21d23d447a7818d205615748c78585098e133c2694575800e12aa269c5750ae216d20eed0fd00663ea40ee846908fa11d423d90f921de43a402284d3251a1124305855d227241b20eed0fd21fe155c87e81dd210618b4947927721de41d40198fa920ee412c948928d21d2223402081b924da1a9c2a2831f1fd2156a948c60b227107760198fa903ba2236815819321b507768628f511e9e0acc0dc82a9111a0cd41999077075e412c20881d103b94a3e93b90ef21fa43fc0198fa9005200ac84190e90c7e155c946c48510b14a2e2568528a4ef43fc93b84f1201149ee2ae918ea4ef49dc815888f911e431293bc0331f5206348259275839e472486251fd8792070a42cc04510b147be0dc9252a36f0ca431b8206a3431294338509386220d8a83cc1b901ad41b6836904aa0ef00cc7d4819121b541d686d80331f52099487e506d831a40aa835c54d012141962bc91eea0c720b43f6505d806e11b410391c324bd414618883f706c540b630591ae9fdb00f404a4feb879a45727f4c8090ec2081a019c03321893f9e430925e859300f4048409b8c7e088a019c033212e40c487f809b20120b2427890ee9107125404b48038c7e08822abc6d721f10b26019909704e20b242468096859300cc84b903121fe43e436b90fc8067026c8048033091e125487784e921f1017601e821c8067025c86d803300ba40ac128827321fa420c32591b70c5a220a019c09b2012016c02e902b059243e486d803321d200d440190830c72094c19382070f5a1b3c87e864b0aae11b4118904b21de0b3489c865721fd200e2348802806711a40199083100709cc04b403380ba40ac23490db22020cac04d900900b600cc31b8253040e1eb436790fd25ae155c033904a859311a487e847108ee43bc8fe90e880bb0174877806b091e4b1202ec09b2012017401d8fe7212e0b24962809700ce094413990db209643f4841884b0c5a1eec3d784e508e211b487c90e90aba4404224832909a6081c0178fcc89cb0d1411942c9892a43e404d84e92011026e86d809b0592420c032809b04a2122601e808e8593098487e409b80ca43f486d82c921d2122404d847708da43e487792c52056456c0c7904a8137122416490e9205a09cc84190fd1fd63f34017862d21b6026c272803b20a243e2244c2c921d240b4234808d01350b268168273210643f431682c921b609c484b8065100611a424490ef1fda018c119885b068a3fa48258017212540b6032902d20ba43a2816d02d012e125487e84e521f140b6032809308d2026a164c6430c960b2484b409b80ca023c048827121fa425c7f5809b0c963f3400b8fed10ba216c8c38fe9227643bc24690f881373fac7e68271212e192c04d90f92276) (ReplayFast.packedGroup 6 0x50162c18da2a8070a341ff8725034e17541e980d5075e0b1c0e180470242160c0ac534793b6277c206840b07be0f6c60f8d83268e0dec6415347851a0bdc9839347113a4bbc8ae817301f2034c0105401876e1a1497993fd9142229443987fd08160f7c60f85f527f94ffe2f481cca7fb47949fdc6a927f3144436e53f781e2449a9fac1e727e70f4c06a82c4a7e303bc0b281c6a7df1b0c8d0486b876e4b4443588a507164fb63fe840aa7d70fe41d753e981e60b529f3c1e727cb0f340a780d503854bce34292f2a7c7084413f53e18b964c529efc6a905a14f7621e8640a7b71ffc2e5916b26294f661bd840ca7af188c1228360a7ab084431153d386221c829e8c3a3058d4f3e1e683fd051a451c9e6c333058d4f2e16182c7051a0c0a9e4c3cf06754f1e0fc82a0a78b0dc46ef53c3a596079a9e0c4951efd3f861888fe0a77f082413f53bd817e4cca87cc3eb21f147ae38f91eaa643177c990505d8c7241729aac3eb2189453e2ee914ea69318a49aa4735877a1cd299ac50126694cc62f59330a2e717a49a450db8bde436a84bc3bb212d1c861e69172823b068c08e46658e4219923c4c4230f1114d6211853490731c8441c475983461d623abc1ed0ead0a2e0f6828aa76f0bdc9db53ad877e4d129c7c5ef275940261f39008a55b0f0c9c742a980c60aa2838c5c325591a9e01a86a6909b0124838406180c221329ddc7c5240d0d5e31e83569007012c4014633809618ca9dcd2a723d244229dbc3ff0d8a08ec8b853b58b764ece28b85fea68b17249a252938bc2143494953b1829a070a9d7c31124914eb61f68740a5eb0f0c2e5879725ea06d29d5c5c302760f0c0da5251846e4942804c5e720114ea61d98404a71717249c553a78bc217f29d2c31321f94e8e2ee85bf0bf94e8688e87430e7e165c1a687eaa73f0dbc206539d839a119c08a539b8bd2059c0e553998bc61c7c2ff91eb10861aa489184c501c207329cbc5fd272b47a43a0489d87ee22729c9c3e121f14e461d1839704120b0287ec2ed05e2028487e504b879a412c19c538f8b9606da9c6c51b0225014e024805325394e2e05e81b6a7130cdc0a29234a3db10048f65387807a09cc3b9435780860af4112435586ae0e241aa44df80aa137a9c2c0370c72156a9c1c06723954e0632b86c689a3134434e517d8c7200dc8be537f80de48da917c015245d45f6909917d24194df634e80d30d3d4dee09f813b15254de609f8206a6eb18ac9094485890a4dd29bbd1910e654dd62689036a5ef010c97b537380e6060a9b8c0470ee54b7602587728ebb1d7496e536f8cb20b7c94f52f78c7a0af41104773856a4bda061c0c30ef61dca89bd13724194db601c80d8a6d717bc0e6536984ae009a9b3c5cb07861cca9b2d12508114d8e2e58732a6c31f343fc4735827e1cd29afc1a7035207829aec05708b54d6e0d581a7008e05529acc667244d4d5e30a86a0a6ab191c3305353842a0afa9a8c1a7269f06a40ef534d897611ec90953178bc64c5a9a5c3df08114d260b381c8a68f022c11e827ca68b03040db534387b60d449a0c4090fca1fda336c7290cda16d299fc1f503e60baa99ec5bf212d4cee0ba817b00414ce614982f0a66f109421484daa66b16ec96753338102045a998c28301e644ca997c5dd0bc23802899c3eb0d8244ca996c5bf26294cae2df93152653460c2fe53278a1e177c992c5bf262a4c8e8c185fea64303c428781cd263f1e84300531d8c02044c98dc787109d4c6606881c2a62f0734152c7a10bf90a86152838305414c561df80bb036d4c4e295816ea62343847d1846f21d5486e11e83648e6b170c37d873524364c3e2988554a61b41ec2da42f387664b52177c2f3073e0bba41fc5bb232220fa985c0af09b94c2629887c6a60f08dc1b25305846e4c0e3ba82eca603140c96452ff850621aa095c53f02554bf60378246912b22541b052bba576227a97dc6b925f30fb42f78742a5ef18f411047d985aa1f6427c52f5825a0cea941c61725054bce2e38732a33701cc8cd51ab81c246aa978c7d705a9087e31e821e8faf1ea43eb52ef872a0e5c976c23706c14b9e3e882d4a5cb087c96cc63d0e714b5614182a2a5a7447495752d18b8e20fa967c49b09854b261f092c78d6e4b0e2f588a6a57720b42aa52b384864942958c75b10514abe2f591d0a55b0ef437d8730906b20d42b650e9914e1b742c990e910dd4aae1048313066d4aa633982c6a54f17b41f691d0a54b0c4419d529d8c764afa94dc15d06c94a5611e835e880f101c3f3d1410e650d4e3f38352a5271adc45352918fe212f2841c3bd21061cc2124c659049148c688e87428a770c5c29d812aa403095484551d18d6e1d0a8ddc63d044546c61e185cb0ce61cca8b9c2090671440624d84f8a1fb01bc01050f98d72229a877c51b02b5229e4538742a1d3205c26150db87da1d0488f81cca18b1b043a15097827206d2841d173066141d63a1882109f1412e1d182c0a0570fc417850098e1a1d027f2c3090fd51f663ec8824906b20d445847f18fe2228a7eec4ab0b693f36450881909853ed615f82910d393ea630d869c9ea3011c10e4f4f82ba0d8a44ec23705d5223e10f821d0c160014125488d80ea46c2233c7830f4d07060e085b48553195411840338066119c87741dd82420c72019c0331f52)))) (q (q (ReplayFast.packedGroup 6 0x18a444553e98622160c9ad81e70baa069c1e7833b075e06e4a1f9462a6b70edc82588a50ffa474c66b886b1ac94b3619d833926b60eba825d2f31a265024a2142698e8e50e4134436f9b963594a098cb284d30edc354943308161fd489492f30fee1e343fc8873079a16042c182690606082439090a9067a0c4c096904b06de0b1c33993f8a0970edca2d8dcb282e15d60b6819884d307940d48575041209a22bac3cd21520ce419e904b057e0c4c333869d06df01049664269876e50cc20587f522524bcc1e686a90e4a09a4a0b836f0aea19cc15682bd0e660ebc2db8333282115d61db840b0fe61f449fa828127d10dbe63b836f1a9109a612483cd0e4a427c852908503ce515c134869d055a0af42ea8575075d09a677783b72866102c3f9871d214209a436c93f3213a0a0424a87eb1efe0d3412e8c90a8af199c14893f304d150e6188836306c2196403987210495506614083aea82f0dc46e5541384520dbc842513da27a0cf2022c045289a1d4a9e4c3a307320ea47e753c38472022c13d51e58a220452854c3a307320ce2443c0f900411c4e07d823905e919066eb8167185110fe2e18732887b0c5437740458ea60a1c8f286c3008a0ffc1db87250e8a1904339869f0c1e1844309843d0c7a0cf42c085830e2610fc44382e105be09ec9c191ed2872102c3f987f50ff2448c89488730e66161c2e19416910f09dc13f82e9282510fe9a881e7028a150c2ea814b0b6a1324253802103ca03ec21f47138622201c19c46418ea60a1c8f2804507fe1c942348713087a1904108830527821a1c9a88033218642a40f386e5079e1d7480e833303720ebc0b78fbd05ce12547fc81071f0d1d763ae86a68e271d4c143874523ca1b0c362804507fe1c9423494190b02160c9e4868726a200cc9db946504a21c4c17082db27860c54189922f0c46061c8f694568e274d4485090c3217a079c372864726920f3c2ea885b22a2221c3118713062a0d1c1d782e5211951969a881e7079e17548a88623062a518619c833b008e08829e4ccf71a36506c690816d22060dc418a87f50fee1e5c3c693ab03324f245bf545987b6102aa0dc993132e188aa0cc3ff0e4a0c441b082e528314f06632851106f602049e0909ca8334d449e153c9825a4f22a09d38328354fbe2e1912a8f2306643c887faa7bb0dc467b53b79326457c9ed83cf123d47963548045076e14440ad8d130d0e44ac2e185831c2916b63438d12808b0114a2c93b7281619cc1db872523ca16b42ed906f2872102c3f987f50ff2448c89488730e66170ca0c53b7a7ba0edca05828d27de1c942569461276e47942cf85a90b5a41bca1c840b0ff21e0ca09946389c61244270546187fe1c94a3091e4a8af253c2f69456a8c316b42ed945728a5517e1e6814f0ba2070ca2ec2bd0679516e9798e1aa8b301140f38725076e069c83791e52816176ca1c840b0fe61fd4891912928b203c40e65459a5e630faa2bc3b727ee253aa2ac31300414f7610b93dc808b01141ff872528aa1a64a2b54558d861b1435483ff0e4a516433981c128aa0edc49185110b9644aa0e0c5d503820792a2cc3ff0e4a515e0f39451851a0f340d385d501aa451c16385758666070a0e0c6c30d8a0ffc39281a90bea4544a2940458d861b1414683cd07fe1c943a280450d3a183c10b863b06720cf42c08583074a0c44189854303820afc17b82e128a217640aa85750b695146294814b03ca10fe0ec907d030e01d424b41c1a0f601040e040458d52514414683cd26be451ca2983150626085c163843f0c820cf483d80450b02150c0e0c1c102a951569af9453879a451c8af83150c4551461db90ef149d4bc68dc83e925e1513e167834b038d5136a0581e4a89717540e15449a5ee0cfaa23c2930041511611c80fb05dd1da63b487faa88738549688d1aa8830bb4a1b82f0a87f12942538296a87b10040f24fcfa2be3f3c1d7543b81e230a2a1cc3df07b630a2055cfab052e02ac270543387ba50caa1bc06f0499455e8ab840ca86b020408a543387b63522a18c315075d50be2e38a4aa85b03bc0e6443f887e19029e8d3d1067d50ae07980f118214d969b291fea6d3454491a5095a12a4da48795429808a113aa13c017030d509689594238b8637daa10c06523d9507e2fa81e4a83b01a4123541ba3da0792a0cc583282f0ffc6e891ff0a22311436e85f5282b1aa43a45413815e504c06a81e6a82732cc2889332a823070c0f3540f81e217b40e653e78b9a4f9aa06c6a9281717d42008748a813170c3438732a80f053c0e14269881a1fe43e187830fe61f441e694071966372c6b2808107b608a4134826703f20b0c16080af0502045c36b82d0a80f10343fa9129280b0edc97954018d8a188a143c2870ea54d1e079850502290a1e6d78d8f050e4d1c69c86731b1e0edc8e987f522525002a01c0bf27fb141496753479b5e19cc1db93fd2801218e05f8112850f363c9a38d3923a61fd489494031b1e4d1c1438d388efb0a448d04287876e474c3fa912925e61fe443987830f2e1fcc3e8940705320f7423481af0a221aec07991050dba0b54089811505ae189c143808100fe192c06386610efa218a9a3cd8f076e4d1c674868727fa500e67486871b1e0edca00c7330b8650129a3c3b7280236749a387f50f2e500ca03cba12756) (q (ReplayFast.packedGroup 6 0x4be445887a9281d4d4e14682eb22e20384354948326d54d1e6ee83e51aee42c63a794971c6d1526033806503b1093e0338548840707040d4820314fa29e412793472966331470183f301020c4453e8d77231238dc1b183610d7205e412586591dfe3e2418881a902f205cc858534783824d1a127c1c11c06080c1f98cc514fa29e46ee934701020dcc127828d1efe3bcca32935305e20bac32c806904994d4e14683cd01f6221c95b9352849f093c7bf53478832380a858d2bd28d9080e9e9820318a229f453c81c11c0637741f290b11c6e525c6bb82fd04124fa49a3827ea7d3082413b5347851a455401c820900d2077c863c3cd03720324a2a8336a16307048c450aba2aa03249f44203a7a6070470182fd041209fc0e08e0305fa0fcc3a78a7d14f24d1c0e08e0305fa1d3c71b820905320c7c6bb86b904a209dc82980691fc642c485f9061218e417431690ab040600fc3d7809110ba52ee2348660a74b082413f9347851a455401c828d22aa08241e682c1035209dc11d91a321fa4e94a32947728f21c9c3114fe380d23f8a904c03b0679070620181c124124d1c1b893d31bb9526671b8c51292f1ae4a169483a23e4be294ac17925294d1e90493d30806070420687f32246520c6bb83dd24120824a5d934700f609eca5e8752a68f10343fb878d0ff21e0c20181c1290635dc0f383cd0ea64d1ca49c12d032a05748f680e123c9520e9048209080607040f381a7079a0a3417b82bf01aa388428d948314fa29e41b894b31bb9520e294909ca413100c0e08cc506f610343f9911d03ce069c040920914fa29e4a598ddd07b64abc20181c114fa29e40f381a7296637741ed87f70f1a1fcc891837b0102526471b83ff292e5194a28946b2816514e1ff9452a8a304b40a58195110e4fc2904ccc506f6100c1818f7f29b2093ea49941d21090706a63831f008a093c14681e70382082417b9155019e48220e0c24f03ce069c0e088a50ffa514420641c1849e079c0d381c128a352fca69906f29661c9453f41c183ce0c7c0228097049e0edc20687f70f1a4bcca4180811c9e1d4c0f281c11c1214b42908f9083830ffca2886990382502aa6ec42d0aa553262f39354849f093ca63c73b0ea5093ea6493d3063e01141db9433049e102c3fc878306e235246e08083298d4fc60ae91ec849f50cc1db84050fee1e343f991232992082418f804529ba01ec3a9808327e217d4200824f04f5537610494dba9ae0cf2a64c31f008a025c18194c906f632ac29080830a563e0aa6cc3111de61d4c0f283fb0bea1d241b183610cb205e48e254c9863e011418194c8a9070f34a418cab2896020ca6bc12d033953561fe9146a9a70dec4bb54d1819e0afaa61c6c12985533e0be8362a68f512c9a38e20a99b45541d18336a80f1744a0354cb8bde47fa25bc5c7096e1cca9f8cdc11ab64fc461c54c9812e3dfc04080831955531e07994c58a160452a61c0f305ad52ce188947720de1c9ca5954c186e2102219fd145025a0cfaa5fc37b06e23242915d22b0e0552f62fa8401049d52ee6bb8c5127e23772a5cc7f523a552de189811f066d524ea498ddca96b0edc39854b3862241bc1fb872927ad52c605d94b1053a07e419e54b1833e1f243f58307067550e6a1c829ca95f0f349e854538d8a1b0ca2954ad8706102aa55c0af017e070c2ea8e20a8df084419e42f385e60ecc3e5946ea953146c70d54a781e24562a27c81727f9165689180ef289e16540e654a5841e0cdaa51c1f90671528634a8738a93f1b14a05549d87fe17d48a88623110e1b1417a424f849e502a124c2492815526e14486af05a9526639287231c6d525ea078c50a92b0ed49c55493998a08a46bb50c58bd64312a48c3df281d523e5ff93db16b552369ed8baea9171fe420253a5873a0e8c9d25489a23e072a7a7cf4f0395521e2d085af09c552160fb9454a9074bcc65951aba5f246ac9b55481815e51fe399916b255951f689487970b964ab439980af0ce63faaa3dd35f20dd44f68948797079a172c97a9145255a1ccc1d1812d015e44f2a3cc72905220ebaa3bc3cd042e0ce2a27c1a122461f44a2787eaa85b17bca1653a1a7420b42a3ac769022951ce66b93db172151c63438283053d512e06a944aa27b19cc89e546f8fea102aa36c3cd075e0cdc10a9234a8d7085c19e5159a2b21e9aa34c47521a1519e1f481cca8cb06ac1899146a823172c1e194110369221e07d8886a8b7082413d4745a5a21fc43a2545782964c62a26cff125fa4212a21c27700d209faa1cc1f9066d4ffe07783e927fd504e0378100a82345ac83354038f9a1e6a9fac0e123d94fa60678020a783022c01053b78dca1d72986c1bf01aa4c329adc07304954b2e0a2814b00414ae62cf81c2a49331146e885ed23fd46fe1d182eca15f0f3c924508da24a07323a3c6730e5d1d162e3868b280519c633886228c07199c16040ab879a0e8c19982be808b1d4ca26804501560a1e30592b884d3089c8eb40ab8ea60a1c02287450e8e1c94134830122ea4fa439285810b0607949ad81a9276e46fc8a8908d049e09f4046808b0926125430184db02de02ac253802106264b2c06b424f8aae093c03981d8a11b07940d48249211a201ca30508d862a0c4c2a1846922a219b431193c10cae1a1c8578033218642f4850908d00c6) (ReplayFast.packedGroup 6 0x3e2c7cb874f208a005403782f122de4d649f985290a224e2466393a51bbd4e2686d9389274b02041b98f90a71304145f45045838e3e2c7f981df230a0a3417c937d034e3e5c1e6874f049a185432c84c501c21edc91b915d0d3a512c05591470b6216ac2bd94e920894df61e6821728d64bf60dc82bea1b730a4a1d9120a08b331c5f48c91197e1c3486d4ff3838e3e2c82281db04060be47f9892303e61d3c9d2512f83521c94a4f906f238a50dc03991eca08b071c17c8f8b1f2e076c0d481f3051a080c3a7912f05e24114839d4b320de25dc0408e4ca08b1964146824d002a4bf48b793591fd602bc8398081208a2ebc1e1851128fa1e0408b5073a0e63242897c1cf2126071c07c8f8b00de038417c874f1f2e076c0f9828d040644bca1b861920e64df401094e928c94df630a860b079a4df2839ccc707ce41ca932c46d1f3d3e2e0e382f927d2071c7c59264a5fb001400783cd042e0b0415f869901b1499617c828d05d61d3c8eb92fd24ca331ca838ddea4cb49940408f7f06e630a49a9c3ed26a54bf603294fea4cb2fa464883e526a53e2e0e382f927d23e2a89fc3c328f93e2e0e3828d05f20bac0e78f8b21570c441af4f8b838e080c17c828d05d603eca7f81db01c21d3c89790ab1f16331a897cc91175e020428883c3022a51f43c050ab87ce41cc7c5c0811efe3ddc1a38f8aa0e72dac96994d89fdf019ca104fdb87460c4c855433f87860cfa7d6c51b09853d9e1e185cb28fd071e89f81c1079a071c5128a211ece3fbc1048fdb062208f419b81e702963eb27edc1c703ca07040e38d551b7244fc7b38fef04123f6c13f4fef9f2e3fbc0f283111ffa0c445108a2529c20d8a7f7cd55193e4bf40798ff69ecf07040e38f671b720794188835f14422894a714f678382071c6aa913f1ece082413a81e51fb753340e08a21144a079c7d68065011601ac03381d91bca17cc6fe80f308a605b47ed4fad84120f347d64f678382071c6aa913f2a06327a0e3d13f1fde071c7b393d3041209fc10481f3079a01a4a66919f0c32077c7d6d0c722aa0e8c9c44f67840644fc0e38ff31fde076c9e994bd17ba089c5c8912f175d09267ae8fad021a3fd20e3c3cd049244fc7f781df034e3e5c7b38311038e31dca7483af1ffa0f344dc831129be48d40a2833a9ffb01cc1b141c783be0f347cb8f670622069c1b181c729d20ebc839942a838f05740ef81a7044e49945f483e9038e1e9c3ea81031cf250641674f67844e091c97e80731ffa31dc6a48c1101020dcc0b28f669ffb3ff4a4080ef2a0e30a2a15d42b1fef3d747fb8ff0a9d33934a26cef304ca3bea7fecc9124ca3f64a2683491ff93d667ae8f5902123e0a124d13f1fde09241888363227e3fbc7cb824903e601cc0e781730496186418881a9079a53a410a8338a9d3008491a83af0b6653a405680cd0a5153ae130905ca9d3393473c810b1df13e5e03494fe8493089ca0e824725fa092403981d90be653a463b8d491af235c404083730e1a3e5aa74d4f901e652067ae944d1fef09947fb4fefa27e4fa47f74ff38e42172c1e183a32722455433994809fdf475c89f8ff31fde5422a6cc5cb07860f343ca8899228a4ab4399812d015e0cec33983a305893fbe7f794eb1fde5364a7454eb8e9e53aa7f7cfef2a1331dc6a49507810241161b98f7e9fdf4114a838fef01e63fc27f7c0f31fde0d1c7fe5045839e4114a83cc9101023dfc7bb825b1f0941163a79045045254167bb908504ca422a822ccc70d724112a78c3cd067a0cec10a9454a08b1b34a7c90a3068a41127f9d13f1fe653fc03394f118ee3524608837302ca40f2a78d4e90e9e53aca7895009fe753fc033806500d607642f98ff318ee35246b8837302da40f27f9c09708d203cc7f95503845254061b990849fe73fbc7f88ff71fe63f647fe825b10a953fe1e692bd256e023c10a833707460afaa66c209079a00ec01c94cca7cb17449f254fd822a1e0c3c754fb875e16cc05654f998ee3244663912f87c644baa7bc00701f953d6a758d48a9d31d3ca7454f38a8616d2a78c22929d553be6a48d711af23044a76c5e907da40240b89488a9d730a46ef949787d2525aa74cc7719222fa466383e3292d539e19983aea9b30204a6c513f883244faa72c2150679530e451879d275544bea61912f2189538e0bc94e182e653840f3513fa27e0c0aa70c1a9079a537c91a8021075e03242d981cf0159537e1e6821502960cdaa6cc22906e63de289fc2fd03ca44fc17e875327a652f289fc2fd03ca4f4c17e94c705fa07047028209227e534e03d827aa27f17d40e082fd0e921aa4104913f04f6079c5108a2504120f34a6983a3051e0cdc0a581452706508401054d383ce1c940d483cd075e0c4c89e94d323d944fe10490a904f60bf42fa87490d52079c0e08a21144a08241e694d323da05ec863913f0cce1604048814b28d6512c34e54d39442289410480e100ca144408a878710f21b74339913f218f033c86354b7810637929a3d4b7227b019c0c350b1878644f21d6c039057d080e1018a7d14f2070470193472162534c1d694b2a9a74d4483750b198a235dc1f490b0a9070fbc8eb546d8e9e38da9a3c20318a2070470193470e9e38dca3684c501c244829bec21505824df415f546d9bba080c62883e50382380c3a78e370d52))) (q (ReplayFast.packedGroup 6 0x1c7414186870d724e84a15889905aa1ccc3ea8587115e4d5221fc17124021d4c14e83cf1aee30446bc83c10d0e536418883ef275e3d3c6b58899087d53660b892011aee1a1c1e094ef29f253643d154f9982235e4a658d48859f03bc1674f4f8bde0fb48918f4ea9e30fe4a7054e380ea061aa1cc3cf015e06e4a1c529587f24a529f5c31127d54bc614192f090c7141443154e186720ebc0fc8281053d536e0a790af067a0c549ea42698fae1c743e893a105a209a4a7a54d9a2521ccc2e1857f1ad553360ae92dea403480466b54c1867218f4a3054bf8f4a1e340ca548981023312a36c27704fe01a48cf543fa87e0eba14ec1e70ea20a72a0cd419211551ae20c8fbc853b0a740f34f6d8c7a45d214ec29d172205c43a78b7f17b61a1c1e0828317ba3db41f586b907e651ac16a87d30faa44a44579421a8421ccaa35c6b90e3a0f0414180e1285644749d094c9175e50745ea542b8d0e1f24436942aa7430fac3e893a0a79f100c0f352d387c2102a8a2d4332982352214ec29d03cd08b6116822b2561422e1df8339067607e4096908a853b51ac1e2817125a60c4419c833b03f204b414e8d271ebe0efca44429d87de0f0c0ef91450f2a1e6c88e87cd0e9e4f3c05d828305394f3e69494c9299e3482969d46b078a4b4c14193cf1bba0f8ca58871f28d952c605d83bf033e52c409681b10f2a1e6c3f587cd060e528c14e52d382e251ac1e28d27232a1d3c694817119ee0f8c1e1871d132226540cf94bf060e4b4c8a292ad1f1604dc09780b11a364abc45588ad22520e4c3f287650e66419c144867f0afe34842f3870d02da0d64116822b0ada1d7c3738608a5a733dc1f192d30f2952fe1f1948fa5ea523645592aea9130a0c845d08b03615206032808ea8d705c4a35547f8be60762a3ec081032951ee18383110fd60f8c6dc54738bca1f8441784f90b3215b2a35d4731aed51468a0840aa887173426d543d8a42045aa1dc07b032d50b60418d0aa857219408486dca843161c3a1541d8be605f40ec52f18d764bc22cad1230b2a50b46ef52df86224b7a3cec79d11613db69008f6d279e525c5ee53cf850602ec9f0879b0f9a21929bec8990d0e1cba900cd29292e2ffa167d1d7285a089c167508ba8060a727bed48d19ed3de6130908a9edb523c62847d787d20fac62942cf8fae0b3a7afcd2701762f6a44bcf791eda09847be436f821a3d7a0b8c3cd02e20a341b7820905ee0afc44b92009f2f3fbc010417182e20f34900836f1f2e1c8418885d70e7219cc809874b26fa50cc33993cf081a1fcc3fc911d10e65074a108e230a361aec36e54218d724d5436e85e70a42146c70d85811c1150769578d78a7d3032415c944300414f3e1b88dcb1bbe146c964537d9aaa37bc6dc8e050a360f8c35c92c2a6d31e0c08b52fd8bea4542963c0f3022548067cb81e6a2cf10ac2128560a1d30a3417b82c0a09b146c1f586b921d13e2e2e28f8a9eef3ddc82f92011f093dde7bb825d04c6413283ac1d302f205cc9b44ff78bd641d27c5c13b03690dbe0b88f9703ce3e2c9a8872320de0f342eb874b20261ce43398ff7297e10343f9911d06de377c89fc3e1255d0dbe0b88f9703ce0dbc7c5872326a241bc1e6874b2026175c39c86731fee52fc20687f3223a0f6c89f92af198d44fe7cb81710e460f3483790130e7219cc7fb840d0fee1e3415a808129b53fde6dc8e051bde0f9c28d92c69f173e5c181836e9ce7019403482ea86df3e5c0b88e7306de3e5c93c436f86de3e5c0b88e73a6a2079c2eb8723079a1ce473983a31f164bf419e4f8b879a0ccc89f4e73879a0ebc156833886df3e5c7398f9702e20f340f381e50bae100480987390ce60dbc64f8c77192232cc66391030a361ae48b387f886df0f341ce8f9703ca05c480981e70bae1ce419c82bd0ce607549be836f283a3e2ca5f8ff71f724e960838f7e86df4e24a5f836f081a3fc4842851b0ff20b348b35389aa0636e29becd551aca52fc040851b1efe220c84e51e58102099a89fc2bd03853dde7b782571eed44be30c861d0d8d431e1e6821507593fce32c86c89fb71b348514f978ea205c20e0c3c3271505c60b881c107ea50f27c5cc9f1f2e079404083f91efe0dcc6dc4203878645120e0c1c10ea5071e29e843c8383104c0b8c1c1038e3e2c10181711fe6289451081e50e4a06a4897914704723f6c0f34f6b8e1a05b47b5417183823e2c0e382f7193e080c16f90c718663fcc3928081086e37f4a3d8db907ca17a40b890450395431e10181c705be502c7f9cf8b0ea5080e7c581e5038e0a347f982eb22e207047c58a21144a0f340d480fb01f2080c392945328ca085c44382bf008253c2101c1c11f16071c7f99171051a0bac28886a90406381486383e723ae36e2863c5eb01c2288451283cd255e41d4455849b227e37bc5dd944b02960514443507387da17bca4492f8a08b1e9c3c190449fe707047c581c705ee327c8eb8db91fe630cc1f2940f0f4e1e0c040904581e247927f9cf8b0382071c3a991d71b721c94a3282f7193e288451281a903ce02041b9940b0d52514ca35851128a206e49e7878f0ce6459a7c5cf8b03e6071c17c828d079a3fcc822820922aa08e416081df218e0354308861d0d3941167f981c705f23e2c0f981df1f2e069c83981c7051a0be47f981df26fa) (q (ReplayFast.packedGroup 6 0x2dc343806d00420a4ca1892cd27ae0bbe31e8efc80db090c959806d05dd219618886110fca5182097c12f00061f260ed8c510e9e041471b473f87821a1c43292610e5d1a0e178937f05d919c61318f7e825f000c0ed874f025e19c435486871ebe21b49fc4671800604bc1e0826907e21d3c0ed81710d0607dc1d183a7062a0c4c17882ed01c201bc8ce86870e7e5104338814f0f92170c39988991ebf448c7af8ddf06b2314a7afd11d21b6218e1f392ae8f9331148908e2c8ce31a1c13483f105e203841e083cf02e20cf4a3781f9041e19c445087330f9216dca03916721f919c63c187cd10c60a8405781c30b3e168c2ea82cf0d4619c23e4d04b0e6617542e181c314be43f239fc60b0c2a1a7c01990bd2182428482186d70692377c614819107da17bc9ce4683800604bc13483f1079e076c0d38171215e0a2c19c86830e2b18f434f46838d0e0f0477e94e10f921f3489188a10e66170c924412f8e9e076c05bc17129de2ffa001c00303cd0146a379076800705c4001805103be04bc7af8bdb016e1aa41e28311077e1d3c5258e371c620cec84585e7025a0e2c0d8879d0e8502de13483c507e2014418881df035204bc5ed800302e202da145c7290e2904be09781df03520144188800304d20f140b8874f06760ce402393db12461a1ca239251252a084406f91751dfa1cfa097c0030782077c0d48051062209a41f883c502e21d3c05b8bdd0d0e1adc2888eff0dba4f7c3e78878816f0cec19c8047017650641d58e6724a60bc2028c0031efa2f6c1df81711ebe377453d8a7704d20fc41e2874f1c6e1c7c1f380b70d5252c4142828b04a2144495785eb115622bc45387970f061d9c4398683262a06c408b81130dbe162c09b812f00a2020c279875b1fcd0a2e6ee8f89198902de13483f10e9e38dc0b88f5f0d6e3efc14580b69efb000c3a781711efa4f6c5ee83e70d0e465635b851125850a2ea78828a9f1302dc1b98fb8932303c4288915906b10a2e1f883c524a6529417840b7a9e25362001c269000626440b88f5904d20fc41e283110e9e34a419d833928c2011c8b686b71f1241f41b1409f82f205cc010400382e22dfc8ca8d2703be05c467b8b7f0786067c38e8269078a1d3c69483e729f25234354948f060e4abc4558797072606dc145809f016e34843868002a91f0f9ca47548d87ce5232a7cc17119ee31947ac837329eb3dfc04b8511092a4272a23d16d28c126461f887e5846e475a39fc3f1078a457c19d83af0292511a1acc3e5281d0a2e9d5857f1a35000e1e1819f07ce1c744c98991132a265c1e283f105961cfc45588ad0f2e44a497a87e5036a4eac399830707460c4c0978d1b0cea0e4c1a0828b110e000c1758169044e0d62a46d48d1326265c1e283f10f2e4bd49d583a30626346c1788341110d50c63939430a9e30104021833ca94b0e8c14980d700825292a77c1051a5141de83b82f0a9b3494c06b800f05264ce483bc2eb0cb20932053c0a720ed3eee95b8039001e035a7acc08118c909267ac8249020e042c7dd54cf82ba4fd2a2bc8631c414fbe1e793dd029600e40e153dd9fde02429d0c5d5079e515a9c4d2bd256e070a14ec797262909a6134874b0539451629b85610afa41fa896c3cf029652921a6d3dd1a090a769d08269053a0f3c2eb87390ce645141a693311c0a0f74079851122593f6e1a48196869b0a749c493a104d20f3c2eb87390ce645140b883010e46069c4cb89931a5234141f586b91fb60c441fc8a4b067653041d783391a42052c0a281b9252a08442f38021069a229c0538fbf02123fea7edcd290d724f747ed53df862253c29d0c171228a35546bc91c719ad4e268a281e4a5070ecc20551458ea209a21a6c66b2506489c3ba426982e209a48a293ef06024e246938e0305060f741d9840b0fe61fd43e893a10bea10041a691d70e92089c9ef434d876652f46ee83711dde42147788393069a42929c4c269274210042fa8725053a0f3c0d3938929730c448eb83af0e921964a3dc66f0d954e2614e8269228a4fbc9d094cf02e20c0434383c105061c741e794bd29b2501c8579389015e1ccc432858f0f921f2ca5c947aa9b309a49d094bd053a45149f794cf02e20c0434383c10e760c7c9c487330b8637dc6e8804523a60dc470687f9210a1484041878310e6045416686dca7130f0445088a50f9a1ff4a3891d303f24e2413b8c9ea99f05c439d83cf063e34141db804523a6342c3fa87f90fee148404191290f061e3408b811525e602bc0708d1323da17540ae94a3838604b40cb54998f1a0662a15d4c10672084434f53ef8e9e09a28a2c17119ae35dc34383c104d21cec14e83cf063e4e842fa840103b635540228d5b0a42020ca159145275e1d246b586a927dd50ae0b88cd707820a741e787f50ff244a43c18733022e170c05794071ad54e8613492018e9e0792134c29d04d2076c3a94a4b87f2533a2caca4b149e008221fcdf71bfa179c38690090a6205b441a42cf834e45442ea8a4e84d30a741e781710ea6480421f93a10782165418883ef275e09a471686870b861ccc45087cd294651c2134c59507820a0c3eb82cf188a1a1c35c85c304d222643994595853a1654a7a53a18fae52622cac2830fae0f3c1e093a118a6165434387c911324b5439980af0b86501c71653a18782) (ReplayFast.packedGroup 6 0x69c00183d10e460ebc149828122be175c26b81c30296501c39c867302e23e5c3a583391f1207e421f8a01081a1fcc3fa911d0f963fe489f8d289ff30ecc14f4a018a224b249e244d780060f448b385d70e7206e47cb946f02e209a482581e507fa0cec1d18723034e457c18994f11fce0d2c19e826d05ea199c35084d909ae1aa49c381f9015e19cc18f85111402408486590d71f224364868847b276d28061a682a10f9621bc36e434b80060f448b385d702e2412c7cb81a70e4609a40f283fd22be3fe40e1814b028a3f9c1e885d70e721c8c1fe874b06960e8c17882eb0cce08ec363434b838605140a59407034e0ff48af83af1f120a4c21f834b1506280489783710d6e428a1a5c3fd034e501c1a582ed047209f4959c08b0b0949867dc93a51fe13fe600191670bae412c7cb81a704d207940dc83d10e721c8c1fe915f0e9651bc19d94f107460c541898fe705e2199c7fc50db8d8650027cbc26900061c8c8b381a707a2412c0f283fd22be175c0b88f97038605140a58fe70e720c143a590db07460bc4175866724a7196436350db8006459c2eb817121b510fe51282ed087d3e5e1e885d71f2e1ce2924c3b30545467613682f4a2cf412c0f35135800a055286dc3d129821ce2855c0df0675422e19d80470671412e3a880029ff30bac178912f244d3f9e0eb9151110d3efe1f391949f2f06e497b833c9f2b003c00280da9f130a2c19c82110d413dae00d800d01ad227e2f783ed03951f261e891f085b30fb49b540458b9a138c2d7856080073dac40380031ed6011413483f70fca09a418881e7049a06a41fb81710f92518410d833b0c220b623e4c00b1442457c4b9808f06f6020472742d9828a06e41a540459ed60792001c04500064d447b581e703ca1f24134948900f6380c0b88d27076629f453c83fd079e0b64a0582df05b61b0c362827b28624f523e4ce0302e2349c1d98ddd06e20f6c20287f70f1a1fe43c183cf0f920b6670191131c6d01167b5831f113e0b646dc80831b82531c02242d9913e09a400193511ed607940f383cf07fa05c418f8f89076e0f6c20587f50ff21f2c89488731f2a12b49d087530e761c942fa804522be0b64167942d0a563db40ec933b111a0dc434385110dba3ffc27890cc9f2b0edc1e7817120964bcca03814f1a2602bc19e8687278d3e260b88d05296e1a1c7cb8753114221cc2888f5fa81a1b7244fc26900064d447b581e503ce05c418f889f1b7233dc4fe8a0110d6372c2ea93a10ea61cec39285f5008a0b646e093ef0a5647b47b6851126763d7c6eb489f84d2000c9a88f6b03ca079c1e783fd0ea61c942fa915f1f1212b49d082cf05b247b47b6815d2676227c1db83db08161fdc3c683710335227e0ae85d5079e05c42888f951f2e227c450878d0f06045c05794a29f2f341434383c10e66160ca114f959bfa37949f7852b1ebf22342298f9e85b30ff41e782d91ebd3e2639d8171063e1a8c7c483b707b6011420587f522524bcca0b904b1a26174434393ef1f293e266828def078202fc979851b26d22282087c11709d6043a7afcf5f075d3db614980cb23c5014605780509ed7106400142eda6760bb23e4d4930a2252ac08b42ed87fa17cc0ec80fb01f24e847af8021028a04aa036c16d02ca312a028c12d0385000e001806d00a209a40b881e505da0c4412683f7079e069c19d814b028a06ec0dc834b0c22518492881cf03a622741d5915086970084443829329f50bb61fb81f3267e073c855424d82f24aca028c06d000609a40b882ed00a2349c6ee8e0307b607941b893a90fe61fe43f18783049a0c1c1d187531ed60bac8f6822702ba0d42126c06d00a2380c6ee83db02e2349c1b893a90fee1e343fa87cb1dde3bcc77881e5076629f453c82ed00060f3c0d38269075e0a04149839328723ee4a55812d0296051444380211fe2041c7bf819500d20d2c842405185da01b4001826902e20c7c7b681f707460e9c18a831303ca09343e48f890e7617d4a4f804528161b0c295886b059e188c10d93dd110e0bac8f6824900e606e40284f8980da1d4a3e4c17104d209341db83a3060e0d3467b87c905d6089c3a993f1268509361898315074607dc6828a2507821a1c3a9949f1f121aa436186230436144444391ed05d601cc12694db28493e262fa83a305e23d7c3a24f6d85da01b400183cf034e09a40b8831f051607947b690af06760ce40a58145037606e40f88f890e2a3df43a9873b0bea01148a8927727ba221c989852d04913e264cb834d110e3bcc7f88fb9075e041c1498f7f1f2e1d4a7bec6871df93db60f283cf034e34145128a211b721a1c7be833b0672052c0a281b91eda221c7de90a11dfa3fe4084810706e60ebc85a8f87193e0a4c9e0852a9efb34143438a21144a0f3c19d814b028a221c99c8021288a530464f837321413dae0b88d2704d203840eb94571ebf0c4c1d381f7095a4e8416788868437052c10d833c8f930c4c0fb8997110e052c19e820f007a1f223a2c7451bdd10fe6dc843f1c093d6689a874290cb02047b547c9869a3d647bf42ed80da49e4134406d800601b43e4412f846e09da05bc1f503e60bb2036c26900060f3c1f881a7025e0c4414581db02e21d3c9d7833b0672052c0a281f110ca01b48b7916d27ad01b60b8826910ca0c4419c81f10516))))) (q (q (q (ReplayFast.packedGroup 6 0x96484c54438aba510aabbc797275554b6077952caaeb17842f18ab8aae745ac968557187be4e6aab7c073249d55b63cb92ad015e0f3416283a325e9446e97a92ad0746446aab5d2d115ad519e0779466aad3003c00280d6aacf196c31150699e9e22627c7c4d920d13e367c6846d1f1d55961e88738a72b4e542ff5231a462210a42bd09d1f06422485d88572171558e1ce8395067155862f083e123ed557e30091f30819557600b800901b5556e2eb8738aab3470424b555787c247aaaaac5bd0b7632d2aa9c5bd0b7e2a825e1c5bd0b7e2f0aa20c3a3062251020a4c31302920ceaa03c3cf280d55462df85bb1531553e041819aa7d706a49f5554d8b7e224a289c8e30a262382aa5c5bb0b7237aa969c3b725a5552631e86a4966716ec2dc8b32aa5754ac55255479f06096484455458b7a16e46fc53978bc24e5aa79c313074e0c54a795543879e521419d833903e24b2aaa0c5d509b554fe0f881f304f554f62f1876d039154ee2de85bf16d90a962f182a5039154e62de85bf0b762f2aa9bc5bd0b762ce207ec007000a03f2a14c5bd0b7e16e45e850918f2e06da846c63b088d41a631d9428a0ab0feca12504f80d63fb2808c7a103953e4e2f182a503953dd61ef908c912f1c94188901084c73dd48278f9304ae098c44b504f9eea099412d88969f273dc412e904e9eeb3dd47c9825304be225a7c9d09104aa3e4a7bad06920aa09647ba5505aa0a54dc7c2825b1efd54de12e8259213d54d62de85bb188154ce1d983b7133154c62de85bb1be152d61e781a728ab457ca2a83aea28345042065451876e5144a5a552f8bfe1e840e6552d87d24c5aa95d2d1156d385e2de85bb0b72385aa94c37b06e22afaa93c8230c0154961d983b715c1548e041851f08fd51d6a3a840ca91f333c1e08d56a84f003ca13516981821a248b4421f9006087c934816ea6c70f0c3cb9129255a4d8c057948e8c831ea4a65406d80da1902a7bc06529ee0242a90c2370eea2272a8fc63d04491ee600b83170f71534610594d08e030f6c38052b3800e4acaa8ec007000a03faa8dc017002203f2a7dc5eb01e653eaa8cc1fb193d512e1e9944aaa2f0ec488953b18ba20f4c06793b0a73b03bc9ce53ef82724fba41ec3f7107952fe10f92690c663d4402246dba97e072a142c3b1066102ce14280b30545193e325864f0db5545620181e4aa27011c15f551187620ecc674550f862e4942a86c1eb25c208baa85c3b70e65542601e920aaa0f145408b550387ca0fb46ef54ff85060ee41c954fb8d824edaa7cc60b0c7a51b2a77c57b0b0940d60039034a9b3064c98754c7819e070aa5bd1290e5e0c8e3e5839306460a7a2d6c5ad1c421a2469345ad8d0a16b28abc37722ae425aa37c20b28dd52c61ea83aea95702a43e954a5894a1f4a380c36b0e011f4e2e684e30fa61382a51c2bf0cce527e31e869ca927005c0088100a68b47b49a283648fa710ec295459785aa1f643e985970725523e33982c29fcb0f8c7f2548d875e07e418382ed877604e41769096869b0f0c1a654898082054aa37c0d3057d515e376853f06390b5e17c83f1078e0b5aa23c3e127894fc618493f0a8731a6c8f8542d825a0cbaa12c31906c1508e17b823707ee4d4aa0ec49504f9506617b823707ee45c27acc3e11eb115062a086eea6870c241b59342a82f1c9c18d83aea807005c00480d8a80312642da443fa246447421f50838df6170c09f9082a7e30db419753ef827e2f3a9eac3bd25e54f1e0a1916b20e14f161bb8ed1212d4d160709344a78307c40f98276a76f126c28284f8a74b1adc35d8d78a70f082c06982c2a6ff04040ec414182da05029b5c31706c54da63cb9096a68b089c16953418a2213ca99fc3db07c2377a3c2c78508194ce603d81f904f5459e8919166a60703c48b952cd87f61d22961c0f31d231aec27c4e8f9d1e3a441c952b3800a040291ed11d26a946ae1fc941ca2d34b54a019344a2cf1fcc9d450cb87ee08dc17d90cb0f5222c497c86a92605432e17d83ed0bde0b640e580e102ba432c44e50d7a0e238b2865c3a324a1412ea4c8798814f0b9c0534fe785f63e5a7e3c22705a13e5e11b8775260e073c44e414187ce1c3491e9008826b04d40a0875e8e0b07ec3824f8986b60baa41ed123223a3d3c1d1843e85af0a3404d88ab0f4610fa169c2d707160b4a3efc67302dd1c167bf805d20ad1c069a0883c84e309c480c46058b96425a0a1c3bb0b8a050c0da44d787b6102204dc3c30b961e5c894809a887f0fb48d5434d83820d2e8b592f281374ab48b487328097012c04d42ed8f321f7c1974271a57a00ec008815284d30024008808e82e31c1430287008007000c1e8872304d2412c8b381a70bae07941fe915f1f2e05c4188929524a20ebc89681d302e60a4c8654171a2ce000c1e885d709ae070c7c4833304d21c8c0d3904b03ca0ff48af814502963f9ca03834b0e723e5c0b8874b04e2199c16f916d225e1a847b6827b00420bb49594271a2ce000c1e885d709ae070c7c48315074609a439181a7209607941fe915f028a052c7f3940706961ce433981711f2e0bd411d8271069a1a3c34a8f6d087e188ca0d91c715050d362948511069a28067e18f91020e3ffa1a6c5110a520d345008e051bde1adc05f8fc6a19745440104f8984d2412c0f283fd22ce) (ReplayFast.packedGroup 6 0x64c744927688b7064c7524231a2961952117c05b0592396a02dc719068a0b2412883a1074e09f4118845b1c96394c3158e391cae119402d8e4506c2398c1a3822f2b3a11a4ad687711cbd08be325825110b61b3c11782cb0af2062a73bc0430566491a232c2c91c72395c03a862b0af2398c44584692b5a119472f4e398c560b24031846d1d65116e11882c904fa1c641a2815d04a21c6c73b841f0c92015c23a8e9d005618acad0885d10b621840c991870d9e484493992a12426116c04485450b8214c4282849b0bca38e43f6878b0eca21142b685fb25463a34023811f0006056271cc1a3034a38e40f5875a9d3b11d476e8f292546489474e4e7784620b2413e8719068a094473b8edd1e363ca495186cf10b63a7423e915b1e3d3a7632592852a123c8a73bc719068a0944315847b1d3a39dc8c3885d2b3a3bb273bc251068a1c6474e8e770c5600ac23d9213095a4a842a28251068a1c6474e87290e46011c08f8eed00aa08cc1a1815902aa084410486a5086a3cbc0dc934d1cd13a7623d862b07420e9c32383610cc2217442d91870d9e4a8c76f8eeb00ea1a9c7468579239539de0c98eac910b0acc83c42319d3a221423a82c904fa1c6412882311eae3bacad58eed0c861c9431492590dca217443e923324ee124477184e91cee49c617086cca46715142ae870306563a327abcee90dae3b8c24892770aba064c74642319d3a221423a805708a256ac32182c904fa1c6412887250cba48cc7ab823124b148ce23a80571116189c3148e47aa123d32442ce9d05921c64725806305920944730862924e249dc2a2855d1c8e0cac73192330dca2212938c06308d23ace4458e629d3b56ac164827d1d3a395c32b95ad1cbd3a7638c82c904fa2136a84884d1dbe3cbc02a86271e6a222c23492770aba064c74e484dab56195c759884d1d53064c7544eb38da6357e42681931d4d08c642d86cf24e208c238cc2c904fa3c3438c87230e4a1d4c17d86cc90ab1adc6af47199e221b4ca848f0e868b215478b82c910aa393c76d8eb31e1a09441cd83a724fa1b3c42d83450e3211ec23a8f051e0e213419d86328e334d2478a43458e32215478682510592393c15a8f0f068a11d4ad98f06868b0d14ad9cec30da63c429a6c0250c4e4d32832c4bb2425215638c906510aa56a438c90652b66542442a86d32b6d56e67718edd1dbe121477355b3a0ca1c6442a82512b6556de0c88ebcab6b015444555b38c8e5424ad98ee71d5e3ba431395b70cc2216c90880612b6956de23a95b59d863b7aad9d5090c8e015491986cf10b6064475f8ebd250a11d47618eb8aa131ca439195089d871ca46c0c7252701215616482511cb6392c7248ec32b5a397c32b8e571b022152ad6c7290e461b4c72e9509856a1c52761c25124fa1b3c42d82c90e521c9c39281f12b56394cad08e57084e188c31e8e5d0da61b1c72f44e580aa109c394872703e256ac31186252a1256a42728ec2ab53064475d55099e9211ec79451cf88ea11ec78d50658592398c0c88ec29d1315747524d8188d20b2472d8e4908da063c7298e470aba49da38cc2c904f90d1676d8eb31e0e215478b42c9aa1256b4832846904e609bc12882c92b5236047448ef708da3adc76e8f050e320d142b387bd10761c5c3728f269d133cd42368f289b0316ac2d8857b007a0e6c1d3863f24ee112c2a2855d06760894a258d811e2e3b0c0c78eac9b030e6c1d3833b07420d7c7448edb1d663c1c74b834f0ace360409c8bac9d1356a47448eaf1dbe3a3477583490ace0cac6c04e89868e56cc7608e891d7218a419586e5110a473aad9c7190f7a20ecad98567031e3a72ad9c3470e46063c6ec8d810e2e1bcc755484d8c7e2132ad8c579111956bead7847108ee3c6aad7cf2b08da3c7a164d06500d611a41645509a0ca11a4a845065a0ca56b61398efaa0cb56b4139826f04a21b3c76c8ef30e323ac47818347239e3bdc2479064ab5b09cc137825110b63bec76c864b24b23c02ad5c7290e4e07c4212863f0c4556a6324864b1dbd11be7968f2108de396aad3c62b0c523c9a049c069007a09bc04955a58a2e1a149bb55a38d121a1c59c55a18c5611b492f559f86660772acec64b0cc1566e195875ca067173481985609f130e8c7c45599a3e6135aacbc13b20963e2aacac6b923d5564e29180ef2a5d4bc607b92f0ab230f043439376a8a71c94a29552f8bc616f4a97558f878e026aac6c13b0406562e8c193a2ab130f348a394790d9548b615988028cab195491642a985960aa27bdc2531ef5561e0fd837920ad4e562f09394ab0b14742918b28a26b004489a530fa64606ca94bc5b90bba4a5c98753bb87621a1c9dd43e582ca0f947c953d1879a08249e847df908a1e5c89492ad26ce02bc3ef414186120502ac1c3b70d0e1f9c94155818a1a1adcaa9d1092aa31b744398848952f16fcaa895530a1a560454b958315460f848098a8f076655fc20555838e96554aac0c7512aa555fea9387faa3d347a430053af8d1e468291fc71f050648fc9aa52bba0e21bec95d471387fa1c4a862c3eb21894cf61e793ae8a830eec99e431b86361502abec029004d4e661f69398a1fb02dc87e53778b7a4dda44ac075112955ee1f38d3ea82f06aca0b52318bc248c42fe55798b7a16fc4945087877e06da7c0cf81210e)) (q (ReplayFast.packedGroup 6 0xd9e01e805b011d08be27687c681270d9c24a8093110a18a4117804f0e3639047948f1706fa398cad0885d10b6461c908844c86cf221411784ff009e016c391872506ce0df678b826504b6398c21a8eec86cf32b46578cab0b7a17842fc8843108a447489487410e7a0dfc369873281273d1cad3822f009e016c38d837d10ba216c8c386cf24223c5471f8f270126113473083671d82212c7448eea889b192401592a103224d7490985310bca126c2e0883286fb19241be443580b63a221bec04f1e2a1984049c26504b639840498eea834b32b465386fb18f9068e0d181a50ea9024e24a8092845f013c394872510f60df41178f252b4e494c727422f86fa08bc43d84ff009e016c1a287250e461d4c20c94e92b4232bc6568cab10ba16f42f0918723d60dfcad28e4886fb08bc43d8451009e016c2d583a1074e16c47a28f0d06fa0d9c75d857b06c611321becf0d07420e9c72d84351dca0d8412c920e845f21ec02d83a10e461c941d384950ea6160c201822f1e8a3d1c72d8f0d086a3b941b0825909b60d1c3de8c93191e1fa437d837c845f1c9424a887b0e5208bc22d92531e49116e394872524a6013c7a98e5f1e2200ac132845b25164dd2117d5a70b021c943918753092a21ec0278e4f1c9608bc7888e9d1dd1393e76e8e9d1e09392e16583a707420d841d58e4f1c963b6c0c884191d5e4a041754e4f9d3a393c26f825d0d9e216cad04e9d80c6222a74dc7290e4a39ee16f8ff29c8b3974a848e4c88c718ac313846286cf00f424a836690f7221435484511c8a197430595a71cf621ea746cf0f04ca397243dc6d310f539ee027805b0e521c8ca84869d1cf63a2601e8495207139ee25694e924be21748c38e499c9a4a1c77a4e459c8a016c0f887270e52188c006922f110a1b4c7448e491cba542473d4e898da6016c03d8e7b2a1221ea73dc72529d21adc4be4e539e86542477d4e49892a0252442c7230e4a2212722c7230e4a18f443d86d3110b216477d487b8e461c9477e885988321d4a26dc2592545119602d85b30b4a137497b84da809f21ec232804f08d2016c1cd83a710b211ba43fd1cf1cae11b4729487b809e1194234805b07360e9c43d8e5708da2164729487b809e11a402d839b074e11ec23a8f1b10b31344025484da446396423a8f2a8d7b121481b446588d20d1602d8096846b3cb4790846b1e71013e234804f046a016c827404f809e11a402d83451e4240dc77d92dd090a3d0c232862f1e8d121602d85b30b4a4b7491684e088cb0d140278f210c7e11a442c8e6d004a56ac32b8f45090a3d0c331805b100607c41648ee503d63d2493b8545206e12b4321804b063e0a647a386e50e06020c000c87b10fe21443bd800101890d16027846908fa0d1432f845100b607c435e863f009656ac93b82c9063e195c2a2888508ca3cf47aa8f530dca1c0c43d86cf24fa456c75f446583e218fc164845100b61b4c23292dd109a3c3a442d5b90da63ba235ecec31e4a1b4c231cf232a123bd21a2c451068a569a11ac04f1ca656ac32b8e5f08d2396c36b8e592b56195c72f805b100618fc72d83ab0736121442c95ad0589013e213872907561c9c1d08725074e07c420e88850c5611ec23182c90c46190c32b8e7b009e01d4038806b08be39241b482f51c8a392c7318e5f069e0b340f58d471a9a08d435e870725c139ee442847b03e2118c2348e7b0e4e1ca421386230cae397cad68e4c9cf7016c7f64463910a11ec234863d0c1618ac20e8463205a013c03a807700d639247258e5d1cc239143258ec31cbe198c1668e6303d61b941a786090f8208d271dc05b0129221602d88851cb611a4827488588f211a42958f3880c30d8c8c2405b80c2221402d826d1ded22160f8805b059218f432d826d1df63bf439487250da61b1c77f47bfab523c32353c6e52b350b263948727084e559a030c2c900c2016c1368e4c89a349dc2ae833a80c3016c13680611df510d6394872524a5018602d826d04a21ca4393864908ea10d4212863f244e0184942818b08cb1ca43918efd09a23be20c5c6d71dfd018602d84352b5608fc11d87290e4e18fc212922708ea1924136885b24224d742b18f031dfe01842788eb1031639e221ac05b04da3bcc23284750c92094438d86a7005638fc0c995a110ba216c8c39211086a4dd49ae85c10a62155424d85e520c51c66ad086d1a2ee10d2353cf2708cb11d4324805b04da0944232925910b648449ae85631e0a1ca4392819303223a6c75b8073023e493c0c384611f2e08fc73d86d109e23c92232c25100b6116c23a864900ae09b4015843526ea1a9c2a3929910b62184908927326ba02247ef8ef3093617942e0854500b609b438d81911c763a4c75887c7008e047c42181590bf6000a22dc62908ea4b8a21ac62b08f64a821a2c6270c523d3479f84851e6508c68bb959c845f1c94366405b87420e9c1a2871900b608bc1b082311e5a116c08f84348463094438c805b1dca08bc1a282c904fa3d2495187bf24e60d1c1d383a106c201542288e891e4211bc015823108ca064c2b19427030a3a940e780471d02041c4428e6c9d13016c1178719059209f4772825108a21c94ad5865d1d120bdc3664e899e924a8c3de87e9068e1c8c3928633063e0df420187529c734774230446585920944044846908de) (q (ReplayFast.packedGroup 6 0xcc02d804f0e4a3bf476c92f71cce009477d818b289a02243b786cf05521b32062c03300b6043477e92f71ccd024e27484e71d0d01de391872510b100ce27f8031006601dc030c4850b064702019c031073649dc02d804b074e16cc33984ff206e510c19d4031812600c432d928c806300cc030803100ef1b6477d4031806600c4030804f00ee3c84772802b0c6212cc02a921310121ddc062808904b23c32062c03100c213fc232810b021a3a0473b8e6c80ef00cc36c8060806700c403084ff08ca013c01983491e463d0c01584b51cde3d3403b8ee70c96097402a8efd1cee3a0c085808924e6218492c40778692024c0628f4b00b601dc4548efc818b0d241a28f428067018427f846500663c8c26d8ef48067018427f8465056600c4015806109fe1194902918710ba1134062804f1e9a4d2401940c5812600c403084ff08ca016c062825d09b63b9c03b88a90dae3d2a062c093006207c477d8efd04ba18f41648ed88127018427f84650126031479784db1ded03160498f1b1e5a018427f803100f6125c232804f00b61ca439284b3194a097477b8edf1cf61b4c79840318126016c1188e571e5a00f40628e69011e024c1a48f2f007a01940188e7c818b06241b3403180c2024c78d84b300b61c94018913b02120274402877b018a1b5414c8f3122da08821b3c0931ded0bbe2758e7c846308c41b382ee8313018427f846500b606221b3c34506921ca46c08f4a8693018427f846508990d1636b806085df08c403084ff08ca0ace7a184db1df508c603082310db2396a118c06b06cd0186049823100c20acc79683451cb50ace03080931e5a018411882ef1e1a0964772865b05650bbe0308231009e016c1d08725074e122c3df8caf0af232a444a8f490e1a322a159d1390f7d0186177823100c20acc1a28ec31cbd0ace1598093009e016c72b8f311dee00f474d8edf1e0e21d483e8eb880c30bbc118809300c23cc415986270126013c77b8e9b1dbe0154783888b1e69018617782310566189c761848b009e016c1d083a71e2209941be913900c20d7c75f8ee919160d24272437d8cb63ba4ada8f5485df0bbc1184345807a01ac2468e3a85df1b4c159c09305663cbca848ef68567394c39487252702013c02d82b32a12118c7918f4b083a0bbc2458f4d00661c9465789690c8a4d24372885b0d562142177d50900b60d1474642b383e20acc1be82ef05910df602d8ed904ba39141a2c48d209d0ace77a82b30c56013c77f86450cc10ace027805b10ba461c77e92f71cce00c49ba84ad089908c6394872308ca10d479c84ed1e16024c7958f39068a3c7c315804f0e521c9432b867d0d923be415982df1cd63b8c118845a868b024c7958f3908ca013c02d83451cd612bc79d8f3f1e3e18ac25d841d1e161b4c79e84b906fa19f6132825b1df239648188ee289731c8c65a8e0b04ca123c72c44af8e521c8caa4434581263cac79c805b1e7e4bdc79d8f1f0c56107471e8465009e1c6c39187251e160d141be8cad199232d42478583095e12e42c08e59198a32ec66085e10322151c975856a86fb3d049a486e50c8e216c1be8c5f12b619ec428437d8cfa1a2c4b58850868b016c78582651cb2062477c4093812611941a2837d1e721c6479d87290e4a3c2c12d8ee31df21b4c73d8f3c8e33136c77c44ed8da63cf21bec4ed06fa3bec392927109d23a021bec4ed06fa3a6c0498465089a0d1436c8ee704b63c3a1bec4ed06fa1b4639483ab07421c9436386cd0cb20baa1bec05b056e3b641a2805b04ba0df472644ed89da3d14276809308ca113436c8f4a89db024c23286d5089a1b5c7a144db8e521c8c31e82b50d490df60328488868b024c1a284650e521c8c1be949f1e450df604983451e3e1b64790434586fa0d14096809308ca016c2d287230b62158427686d91e7e153c26d44ed9e723d1c259854f196111468c3885d2b410df604984650e521c8c1be8435a93e3cea1bec09308ca0df41a2805b086a12d4658854f1c8e3c0221ac345012611941be805b0ee6153c658851b158d0df60498465009e016c228805b009e14042c18caa868b024c232804f00b60df42768345096a11421a2c4ed00b60df40498465009e1b443b98545086a160c1a24435886a397438c8f42886b013c02d92f71c8610d4736477380b63d3497b8e708da312cc22844ed80b6024c1be8465009e113479d8ef909da39ac0c487bc89db12ec228c583194910d6368929886fb016c1be804701261194228804f086a13b43f48e6b092e329425d8f3b0ee63be23f4c05b01264bdc79d8ef90f7b024c2328451009e016c39182b3092e32b4652868b18b913b621a809308ca016c77c84ed1cd60626159818889db10d40498465089a3cec79f8635009e116c8c3885d2b423ce226dccbb0d0a32c222dc03120c911363948723293d10d61be8435096a12cc02d804f089a329c219834508b639b472180572b4221847ef927488b7016c97b8f0f1cba06449368ebc889b016c023809308a2125c226826902a9113625a805b008e023c03281b909d2399221ac09308ca016c659850f15890df61be85a50b6215821bec09308ca3a8c1be809308a2013c02d839b0e460e9c755833b034a088c01e849686fb016c1cd85a50e460e9c2d8863d06763a9c7558561096632c465a86fb18fd) (ReplayFast.packedGroup 6 0x28941bb8a250972248c20687f30fea4474894865b227e2a0a32dc7250e9629f4979941f059d152e47884b912461d34541810503b6253a25cc54b232d0e4e09683930cb6174425c465b825a1094215837d027e158452f44b994be04fc1be439392460e4c25c45a787ae070a1c9c5a7072518fe1e292a48c630f4419d462f86220fec1b146199f1a11d423d90c88b4f109421585cf0ac1152e3a883928a6b0ef43e2907089db1c8c0d385d722a113ae9c8872089d3291447389b114321464abf91d289cb0edca2c44db84120cf2268d1830c0112e609d8a5e896f00b409d8a64896b03840e444b3918246e446544b1908a44a483844af87f6475a246c5190bfd121609d930e88c70eeca23445b85f245ea22cca41005a2462226c6850d0e262a21ac02d1459106e1f89220872700b453e434b853612ec4c543499da6154a159c029236e18dc19487b311021bfa154ca470d0a29ca118c90f003e00540c380b5125e17842db85fd1086447443140b58e9e1d2c2c089151252246428e8371076e013eacc8600805b013c2138349005a11e4235847708b23e82016c34905520acc01682a9009e11a42138015084a02d495a9311040b11ec93240b58552013c00f8015001a109400d8205085e16540b786730169081615483c304620d2c15482310786118a016c251084a180442287972252121410192ad20ce4d9c01680af0c6a19cc0b7818b10121d8410280270c0a2744104898b27c2238a1a4c2a9009e11a42138425069243741c98f9b08ea43821a4c04f08d2109c212834921be11f41c98f988693013c238847308d210941c98f9c8567013c2348015001a0254154804f0566109c21283491f363e7c23693108693109c1a4846b08ee3e821a4c427084a3e642388f9c85670aa40278427084a0d2415988450c0211e4239847d21bd0ace02784250f2e44a415992ad26ce02bc339816f010e25ba1a4c04f010e25da159c04f084e10941a4848521ba11d498842a988360aa4006801f0036005421a85948553106c22689770566297c27f804f0b9a0aa43c088f1010a116c232c0af022d116e2148425085617342b084e3025a19cc164c2c9040511662348392889b0acc20d8a5f089a0df4101879f114a0f0c0d7801f002a0034212842b00360c7c0a985610b9a4bcc2ca444d8566106c52f812d0c3a1864308801f002a003431084250856006c2b085cd0b2a04e44ef833d0412506cab993ac883713fc159841b0c0221143cb92ad015e44a49b38673040604b421280450f2e239c9f0898f22524d9c339845a8837013c234852687270054006809083df211430041ed83da07bc1c9434587d2564a159c4ff089909661b386008237474c51a404f809e046c52f93c706f904d607882d8816b530c9b340b186224bd2027c3450b96103c2328259016a0d1420d8429084a210c4228849109e1f443f0879722520acc3c1887304064ab48339367025a02bc02786731002202402284e3116a16942d388e727b619d405885df131e04d437986e913ae4f444b8845901e61aec169811504ba1b7a22cc98f0786067c38e89b10eae018483787ef14320f6c4fd41358c6a1d7442881350d6603b422c84fa88cb02d42328845090b1e5c89492ad09764d9a232c3450b96103a12cc3450c0202d412c88450566160c52240b584b2160c05a8485068a0f0c2e58a5f148a177c2ff88450f2e4e2c473445b8f2e172c0d7909703ce275c20c956c816b02d412c8485068a0f0c2e581af0c32007c00a800d0852109424a858308b618040aa88e70bbe21149ed93770f2e263c33992ad212e02bc4eb84e327a216942d38971238a1192242c345089b172c9e3844d06f911962af8f80889b177c2ff8367aaee211205ac2590786172c22d8345084a172c08d80b50bbe1f7c2ff411b8b06096205ac427068a109486e8f1d1e3e172c0d7819f0e561c7420d85d922a2176c2ff8843108a1e5c8948203255a419c9b3802d0c5e0d9c05a867b09621f1c08d86e7089a152c3c48535116a20a422c875e889b1594873434584b20f0c2e58345089a116e2c0858314de116c52f4463a71623c222dc5311f1604ec3cc882d0aa511362e5844d069210e64229108868b0d1427f8439046211362e59109108a143c27f84250f2e4ab4057912926ce19cc0b788e28463297c52785cd046110e62e593c705662114884837c886b0d34478437d91e2000c4ef4367a75629121a4c3c30f2e44a425b92ac868b12d42598f66859345ac9b342b38f2e44a4101854f20cd0aa6212842b0f2e080c096856084b3096451b82a90786172c51e85fd108a1e5c9c588e084b30964154c5df1479096612c85cb084a28f43ef85fc84b328f427f83c3084a180442287972252080c9569367025a02bc33980451f1628e2118c429084a4cdc26e8673015e3d9a0c5c54f08710626013957d236d0436333866b05e10316305935681130f0434385bd0e65018617c958e80b747f40f2404f8c62116a019d54b0bf900c602d803100960e6c1d3803309221342019c0330062016c025839b074e0cec2ae91c1090a3be2019c03100b600cc2498096806700cc77d8033009e3bdc01895ab0cae062a019c04f006600c402d92dd1e5e39746af8f0e809f13fc018804f00c21af2027c031009e1ca421287270c7e489c0c584e71e89013e72680c500ae)))) (q (q (ReplayFast.packedGroup 6 0x12ce2f085230c02210c88e91d0891b1b0491844298bc2109e2868601247a210a212c00d232d0df62918600805b21149d3401f9d9e211200dc3b106f9005600686b714690036006801503b622ec016875111ed0056006801f059e1e0400a8429084a006c460850d01fe1314465886b0d760fa4801852903be175406a84e32a5e1a6c47b400d859e00cc006801f0f02005400d84b3084d10d61f6842ba63e4e6a213c2cf001a1d4421385bd0855003616780330d4a00340ed87510869003600f81db059e17841e387810c22003420c87512af212342ff84c5051a210c42280e1039e44743f08797255e218c35b84f90eee24a44879181260e414433988088eef00b42a08a0720a22792246c2cf0a4655e421a88330eed10ae4aa8a89292e26f2213c01f059e1e0400a801b0a1a03fc2ef85ff098a210c891911d091a21ac21389370d7610647fd44278bfe210c89184270856503ca9e83e902ba45cc4d985f10af521ee2f093549097148c419c3eb2b291dce1f882f922e112ce07f84c4891b007c3c08015003603fc26284b3091a270c8dc8958891b04d4862893681b7178424640b5a63617ea00fc751003e02d427f82cf01b600b448295910bc200cc49740db81b624a4993899a8cfb0dfc957401f859e02d400f80330ee619f429581db0b0217da3b9c52901691a861f6939a8c3b106482f8f8504be427a289c41904fd0a7614e884484a736fc42582531ef111361f5923e81b71dcc45d40b581b618743088429084a02d4aa087510d3d0bbe1df8f8a81b70b3c17785130c3a1844350844d05de109c21290ed21c643c42368a371312003400d80db1f8a2382226c75108990bbe30e8611084e003421286a50d42125c1778027044209cc85a92430f0242da400c419216d0bbe3a88425084e187430886a10d4a113487690e321e2434c17790f68d4b1434167462187d61b040798ff6803f007c31085a50e461874308801500361a7c07f81db1001188630e87230c221a940188427084a11347978ed51e463d0c7878f4d05df0ca4a75401f884e007c1778f2f084e1e0479886d31e59007e2d584290f021694391861d0c2210ac00f8e850d3e3a0c3698e80869717e44228093a252022200fc0310f0213c4049839b074e007c006852b092a397c78883390b06056475442ef8e461874308869e81271e0421380931e7a3cac17784f11cfd0bbe1a584250b4a10a426e801500360bba049c5a5084a10a41a584dd002a006c04982ef90663daa049c78101260bba273c7630e650d2e3c084270e460b3c30e86110d4a0d2c7978f4b09ce3cea1a5c00d0036036c01884250c42009c78f834b1cd51886280862089db0eac276487588e211f47cc42ef8f02109c79882ef1e5521ae43588cb01e224da435c0f701e62302430c5c30a6204fc95d484ba10a095c84f45138a26146428f8a369067076c07f482d87ce47aa404c223058120161ef9282889b11344cd868914a120060068429084a006c06b84e28fdf0f7420547e985fa4efa3c0d12f00660b3a3aed5510c0116de848884489db00c416044e987da48c20d9c12d015e06ca25cc37f25e511be43f846e896f4c8c9d64459877e45a221aca89005a24ba154c03107560e6c17c82c084630be420d40b58c3a184421484251ed613740b785d30d3d00ce3a79201097217d43928427001a10ac05a8033143e16042bd874b142205f421a851d046219f4905852d0eb900ce90080b528161aa42ee81e7097217d439284ed0cfa17445168a13006614343429550816b007c00a9201281612e42db80b52212211489488490f06079c2e88585096e061c0ae84690e4a17d433e84ed109e1ff44398843105e1f443548427001a109428684590dba1b7c15484e90a52125c03d808f022e3e5c13982f7004e113414d899a89d31774313840d09d214c48a7856b1d3a1e041ee94ad05a11e064d68685137912de39292010bea19f42768401084e10940ec80e10a1a14a424b807b022a116647188f70f024bca05ad2010bea109c215857f0b0215ec3a5817d0fd2116428e8601108a1e5c25b80b5121d12de25b91068fd348042c087250bea19f4286842b084e15ec0be874b002a0034300884f0ffa14943f480910eb91fa64f984e514811f7e1db91f48f8b0ec43dfc37709ad1ef6ab8912526951e262de83e48f030edc3a588f68eef242401689bc8ee700b447b476f8a2e56123aec427084a1d74988846d0ec311d47cd475d884e109486e820521d51d5e2fd881910911c6e3b695708e33059c7c944e989d22992374d1f3081112e60d484b88dcf1d9c42485fa8d9f210c30046c981e64eda35ed1830a8119f60d385d522a119ee2e685608cb705b4acb46218a1e238a2cac5b92b01152e1f4939c89731c9497e437d86ee1022167c2cf097229f41de837c897312e42a58a2489730b3c1d8837c8727140c96742cf91e218844cb861d0c22007c00a800d00360e4c34f8a7d059e1a1c2ca80db10d602fca358a2487271d443a58a2522262a0a167c4b9124617542568621132e184430e8429084a1a7c53e84e30d0e12e44918393037240747538419059e1d4c2fa91c88c4323c41be831f0972248c0d38611003e003431083d30cb61d3c3a88a8314fa10640ed8413129e525c4dc828d087e22649798a4f01aa0afc0188223075e508c18e465b86fa) (q (ReplayFast.packedGroup 6 0x268483b49c380062d2458a8b4b153e218c03088aa937b1cdc338945c8e6f26c4837828d22aa0fc44de9077138650dc30a8feb078a0afc31e915f042a519442686710e6d270e1f883c5051a455415f89bd042a26c4837907722be3faca32884d0ee6199c4e149d7816a04524e8c003165926f61e2828d057e08541f889b11fd650c48af9465137a1d04333884d13870f143388feb051a0afc31e873793861a7439b81c303bd270ea2581de937b131403787728ce30a344d883c507e219c405589b3a6a20eba338c9b107e20a341e281b90ce2445c199934f075d19c64d983f1051a01044d894650b4a1d3c8b6461d8c3a26f41308670937b3dbc4dcc26520ad26ce1f889b126a20a341e2943122be0104a3285a50cce06e40c4841b109a077a4d8c3c5074e26b60188338816f0bc405b884c92bb09dc129895c9343003c00280d89337412c10149978d364fca4c7c71d0b861e2a4c5c5e50a16114c27d4989852a4eba4bed40f0a1e529a4bbd45f0f9125c628f860092df04d43d0c7a1115125ae98d811492d31774484495b802e004400649598bc6519a3f3c3b70fce102a4aac3d70bae053498c494f8bc216e43b19070926f3b4c2aa492f87c2006a3a0c28d05d645743a082be925319cc8f847698ed2045a491c3b10b964f1248cc673048d0aee7688f8a80ab00a412a8055226e203a156c2ad05760eba48ac50302b5030e04e8107018643fa30bc6150622185c305846e900f100c1fc81a9095e18bc2fa87490cb24d6c1728807112d195e3338657023d243ea97837f26ed24262dc85fc920b14c42ee856a91fb178c80885fa91ef3e3c39c48f18cd20294255400d801a550a473c00d2909235e006945491830034a5a48bb801a4b2a04fc00d013d221e00690da910b0034a6d4859801a4fa2426c00d110d1ca600694528e0700347e74623801a4f222d5c00d2965169600690fc89cf00349ac446f801a4f5a1d0c00d2675096e0069192846b003491a4189801a489a08fc00d0c450086006802080ef0f743ea948a80030004381402d805a221408f803100ee09dc29580971c9a11f477c402d823e00c41cd85ab07421694016823504f609dc20c81e503b2019c92e8188846b221408f825b19561c94442811f04b632bc3918cad00620e6c1d083a70b7a17842fe8843108a4474894836119164024654857f0672239a016c885023e096c01887230e4a08d413d8cad195e00b465586110832325a016c725110a047c12d8031046a09ec6578723195a0eac1cd802d057e317446b83c10ce632ac123c5bd0bc2139a016c247110a047c12d8031046a09ec3928caf0e4632b40dc846f19562d9c9b185bd005911be02091ee848f221408f8031046a09ec12d839b074e091a11ac885023e096c018839b074e019411a827725b6091e19b88df18f908d6032839b0b4a4b140c4c55f256a070a08fc23500ee00c4237827f0312091c08f872529d2073c45d423580ee00c4237827f0312091c9ad865924fe08d2123c077006211bc13f94e9023e06242d583a10e4a0e9c123806f03b222ea237c06900ee06242d985ab074216942d8846f256a4b148d9809103be001c9bf446f88de49fc11a81cf29ed08d677f8ef709e239e208fc7230e4a216408f806924fe14ac11a446f8e521c947f9411f8312221493f803129d209fc911846f00620e9c1cd83390b5616c4426811f11bd2136391872518d632146438c8307d616f4aca4235a5ae08d20c4c07703111b462e192ba831323c40c482b70da1047e2ae91d50b0a047c2bd4189910a16c42d285ab0b6649fc1d583a105e201bc47e94e911ee23c429588c1006221343308cab1586217428787af1e1639640c48f3e91e349fc01883ab0b6616ac1d085a50b6208e413f88f105e223f696292b5012246cc01f81df0ac2073ca7748f1801a1c9c39481f3047623c431148f78c8e19147aa48f18e4a45b2123c363048d239e63e9071194d096e018825b11ce3b3212dc03104c2096c76248e784c2095c76d48e391c61a1c3428ce291c7367c3448cea91c300c47798ec906523c0246fc03111be3b3476b832b1d15237e90f8329065a3a5a46bc0311d92399c14d8efc91a301242ae8158919753fc3fa48c780524832460c0310c5a18a476b44df89be48949a44235ab5e08d245dcbe5195e0b3c63848558d76215245ac03f241522a6287840e912b0ddc3de488b8a4647da43fc00d058a0b0405091ac87330e8c1cc833690d707ec1504741801a18f49ac4569801249ba212c00d20aa436a167d0c5223e46e2117c1e90c7200dc958411b86223d3a019c5e70e3e14c42dc85f91086447441787410e7a15a41c6822e801b003416740158a46557a006c11b006600343a9800d11be109448a85d707ae00cc29180150e722026339875c82371094404811b0e4600cc47e892f034e175c1eb85230c02211442787cb0ffa440c2068a0d06ee0dec4f5897d2aca0c44339872113420ecc94183d929c1046e404800d00662a242de83b72212213c3fe811b09ca103420589c3141a0ddc1bd83d913d61f944be48098966202430888f69013109445d8723034e0f842f0850d0c02210c427911d0ffa4d54881840d2506232c46b8377118e41bc46847dfa5061e063fd882306f91b3e3678777a23a44fa259c3e109651a9628686008c230f842f085bd0fbd) (ReplayFast.packedGroup 6 0x143c48142ad80620ab244ac3b1112926ae0d494d4831700d40c5420588ee08124d3c39d1f1105061b681408b1b0f442c6499d807641f24adc00912b523c62e994a08c470e7c31144ed899a23c21cdc39b09d91df6349877c932700c4764432383525272116c3b9064507ae0f5822c90b3033c42c43a9875241d24c0c1a7261911be1fb846e8f7306ac3dc42f387ba0bca1d2c3a529e525f61ce94408e030ec4380492b87624d0a488c3c128e1188e1d58622904b1d440f248078b7a209465088070e9e3322403c5bd100e2fac0828acc904b16f44038beb07be4c8456648078b7a2b342de85bf16da201c0ed8ca0900f16f42df8b6d2aaa16e465d882519920df442787fd081a440c1bb8c93100e3212412d1c718ce4f94a8b8c848fb30f742c3858b09f21f64412838327d91ba637485fc87eb07d40fb872507ea0eba483c72329611dfe1ff83ae8b1b07dc0f88338872b06f41fe88c910f623b2142c36b06120a120dec723037a0f541ca915f13e64d7a1cac41303ce07941fe83f907b21dfc48381bd0b1a0e544d3490793fa1dfc53f800313b628841d8836b080a1fcc88e89ba91970ec4445477f837a0f544ae877f07ea26aa3bfc1bd07aa241a0dec00b0032232c06b81bd0bb624443bf890792ba07923bfc97d0efe264c4da933114fd1dfe00580191196035c2ed891107b202bc3bf890712551dfe00580191196035c2ed83d913021dfc3c1911d0ff244fc941899c9303002c00c88cb01ae176c1ec80af135e44fc45987fd2506266c4c049bba18a26d24d7ca7f137e266e28792c692fb002c00c88cb01ae176c4889278925725f449f49118822095a481c0f32a99232e4cd8a071196266c4d781f3002607c41ec83fd08020c049e089030b4e163495e8f7712bd232e4d7899b1222100446549119336281a483ca21130a28c448893310bb60ff44d349039256178448889bb12064cc448349bb8b7e0ed4445491192224c9c4c2492b933a4c9c49549af83ca266e4a3899b082226ae2ed81de934b0eec9c5499b83ea07c41e582bf04ad251e0d4872313d5232e5108a7f0006545c4ed458d8bb60fcc1ec88cb0b1a28c429195949197176c1f983d70b0e16e446591f10ce6163429190f91461232e2ed83f3142a16361eb85d707ba148c4cd85870b1a163c2dc85bb119621ec87c88b30ce61ff48f8956508160ec44e948cb8bb60fe41ee8a09128e29544f383b10612404c20588cb1339266e29185db07f20f74aca8a090bbe266a4a3c1f12ac50e56201875307f20ff41ca89b5137e269446489470bc2266e29185ff12a3213c3fe9102928f16e42dd89af287226aa49cc95901de456248fc6b920e5246e09c899a8c131be437986088e531ca445b81f303ee276c48f891b1086448c2bf89d92ae224e41fc8360923f100c4e2861f076a135c3fd8823123715fc9d189d88e5322dc1da89510b7e1ca453089e102861e5c42293a314e2247c9e247298e52274c48d91072b1a1e5c4ec87f5108a139448489c50bc626ec49c4729a78e16fc48d91070e521e5c1ef83db108a251c4fb93a3137629624a8c8b714f2276c9e38a5a923f0f7c1ed89511376280a486c3dd2b05242ea0582e123d922de49281f3116e247c509884f0ffa139420692d3121a0ddc49584af1215284e2de88a88ce319c41c49082942307cc0fb83fb06c128362f191fe85770f6c15d495d8352257215dc3b50575281e2ed81e693f716f42fe49ed827e3a3a4d9d11d0bc21d0a4d8c0bb03612576392840122bd246e4d8891b13a519060de83ae8b4f175c2d3461f8c8227141bb89ec8c270f04ad24257882626cc12b93c10e4625e44ae861f0c261a7c7be425783e607c477d8ec904ae3b624aec1f303e225724d9c41703ea07dc4d949f383ea07dc1e389b293d70fcc1e5915e923704e448d49df8b96455a4e4c5c507b61ca24dec309210526ee0f981f707f205f41b446718ce241c24d8c13b027e242a4c8c083033921968b3940e8e6f25441fe89ba8e530eec9e24671914a1ff400d464186da0dc44e445db834e1c8c1eb915e8b6f3dd420645a593c20ddc51442f187ee0a3417881a707a60ebc18b83190e82032406780208837140c8804217817e02f45c141b7ab462b643428ae080c34d444d883f128ca0a341e2915f228e41bc1838737015e19044de91172722085c02185a50d521ca420d80d5019a404c46b850d036e01842db8aa316be26445d945b780c216dc2de8a97020a2d722dbc82d27322d52030c5bf00c217848f585ff06fe16da030c5bf0ce221142ed80611bc119c62ff88a92ae9176e42188452246018462a8359169906de1f8828d1ce61aa442682eb044e01cc0ec85db0be619c42df85ff108621143f1879700c206dc1bf91eb199238d46f0837302da0d42338c6710bfe21243c18865105a2dbc9998aa290cb2a549998b648ce316f454b953b17ae2f7c4328bb088371904286828d136241bc39b83f1228e26f49c89117008619c44ef85290192003473989e500e61edc20d49e593ca3da48238193201927964f28f63032240824f2c18f031a3e424e1c2f109ce0baa320c7370ce251741f883c50c821cdc4d8906f228e0a3488b93910e72010c80985d713bd190639b83f1136241bca32828d137a445c10b80430b4a1ca40018b151696270c43181db1162190455a49dfa476))) (q (ReplayFast.packedGroup 6 0x24840e5883183b61fb6511896111dd123e0e585e70a8a158c20e841f0b721fb44188f190b0a123c47f8e50906315142b1858503961fb42dc85e7083e20c447fc5fd083a108c20f8843108a20bc415856b031a154a418c487092639523f6c5b90bce1c7c21184211fad1d5e0ed88be897f1d5c25f41cb82ae108c20f84210396248449687ed11fd072e0e588311262255c54085dd0b86108c20f897312d227a4421882f0ad605740b68fe1141524c62e18423083e24c44a685dd12e625a449d8843105e15ac0ae816d0c5e24f227ac41f0842143c07985fb103e13d2498c1db0b8625cc20e84231262154c415884512d2261650189dc9263170c4b9871d0846107c2108931139627741db85dd12123f5c421884f071a20bc3fe89849263280c2ee89311211280e00188ee9263108c20f84211086213c41787c70ffa15ac1c6838502ba05b40c784090c5e27ba418c423083e108453d8a8712a61fb62ee890910861f8441784fd8ad605748f6940b01c21aa427e435584520d520e5c41d0846107c0e585dd0b721d2c4ab87ed0aa6076c51989091086213c41787fd0ad6063c20647ed905648620e5c74b1501055e21184210342055c2f4816711e620c441b87650f5624c40e5838f0fda16e45408a230e9a29ea4e8c42308421c7c2f387c6938b129408f4999a81a13ca4c2c56b031e10224bdc01b119d25e60e6895292e7107421190710df648720e6c0f10399055e2f488f302ae55c24b6c3b70a061aec0ad470182da1c024afc3b70b8e257a4b0c3e112c125961888a4a92c34abc410894692bf1074210851b0d0a4a44979495d8a063fda4a3c5eb083e108435b9340839b107c21085ed2352073249cc67313c124c62f788f88a0b107c210850509e920c62f481a1084610844c788308adf108c20f870d0add24964f4933d141520c641888f292031a149b3426783f6099a47cc8f3106e1eac35048f38846107c0b3856a91b702041bc819c91a706e4a898158919b03cc1ee850f0bbe1f648fb88a907064b9c42148c989f2162c2fd48c584b60762461c003169122f6300931b266522eea2487c8916f17440f18560910f38b471b8bdd278e36c2442c9c516a521fe18886308ab3131c2ac91d48c43212c2c5862081b7171c06d46d187864dda2c8d0710da2228c2c888231211216617b889c909b0ba40509412837b00dc0de480b87ee0bec98247378bc2178c62447298b76036a32bc3b32ac118e64e88d948c3f0e748b0461790da21bc88e91292841004e34280128b570cb491582068017002c50145a58016195a178c00b05e111be0058616884b002c43f4415801610921fac00b1175027e005809e8743002c443437580162212191c00b10b1096e005884c83ef002c2d541f580160c8a0f9c00b08dd07c600583a083c7002c12d411f8016047a010c00b004106f69c286391fd1002e00581f3037a07c412941bd80164f040f188c303ce078c4b281f512f607dc4ae81bd12e625e41e7896106d70ddc20682578ff6208c50941f5837a078c4b28973100e25e41db95610a1e230a0f1c1f10016095c1e381f5058219cc0fb894712f2078c0578f6703b624020fbc1f7037b06f446141f792f224c40fb896511860f7c1db840b0fe6448ca0741f792f2002c0fa81f104ae078c1e380af058219cc0fb8f67120107de0058257078e07d49a883f512f6078c05780d512e6230c4b688cd0a32036c49c884312be0fc421f41e3801607d40f892c104ad0076343850d0b7a44aa00cc3db2b05004e2e387e68017007420a875303c6007445e836b11e610549af800b05ee25e451481f70e4a0ffc40588f90e5222dc1ba85bf11a61032005ca290a460b2c00581f500260064a9989990c3e1cdc8898a850e4a4c9c49288c10b4a557a30fd5330bc64fda20ac1e3080623220f1c419003a1d4c30f836b117a078c4ae841511b6231417b8985127f177c2ed48c583c6257420a91cc83c7187c462861f06d622f40f182f705f6261449f89fd8bc6176a0f1c8bd07fe1c9420c81e311f20c1230fc40303ca100c00e8753279e22f41fe836b001607d400980190e4a2304508861e93b71a1c895461f880616f430f840d11db1fec411910886d710640f38419003a1d4c39288bd07fe23b400189db14f22884005801311f20c1450889fd06d60f6c29a8a5b0b060244a9f48bd883200743a988bd083247244ae83d303cd23e60d383d322bd234e3fd8823115123362de942e9193007420c8a28918b106446d48bd88320c022edc5232b2116362de919120e110461e68896872b448c94d889e803b06f400e841111b607941fc840111a623e41b8840d0fe644741ca401d8bb6007420a81e6803b07dc0f88339037a23342c6872322be176c005801d117a054c74a48bd8b1a07c4765832d1e2516360de8a1f0b1a236c17d894705fa232445e92f1118916360de84030b1a236c1bb88cc943f287c20c872326be079418183fd22bd287e20a83d5060928661fe8906942b08348744a098ba61ce2042c65f010a120a503d3f30ce64dda501c0fb01f2008404f950e93ef09f44f9c03d04ed27ae92c91c3236d0d761ae835b075d04ae18b812a93cf0c641b149e187ae556a4ecc009000a061a4e9c3c122821cca4e2cb5d20e22d624dfd58b0a8126ee1da91f4936b0fdc1d18319138526be0e295149207) (q (ReplayFast.packedGroup 6 0x1c7c3f6848f0b7a17f44248813083a107c0ed88bf2a4616044a1448f8b7a0d4c2f0841d083e17f442488130c222374a918581141d0d4e38f85e10b7a108c210835312963f5c1c281db091e28721a9c5bd0fd90d260878349039a055c2f0835310861f8435b875686a70df4474434986921d441a94387a3d24a9a1a9c6e70692055c0e681db12a60fb425f434982ae07341a48a2b07c2178438f835314c6107420f857d147e141c30088491026548c47a4353884610842dc89091fae213c1c293ec8693055c0e685e10dce0d4c09683870d9e0d2427e850f11c913f628584fd0ac31ddc3f944fd8a1e0f844bd44d980924a744f0438782ae0e1c0e6435382ae07341a983878ade23721a9c6e7039a055c1a983870b4e175c39185e10e3e069c21184210ac23f5c4f0841d083e136426684d31e310d4e0ab81cd0dce178438f841d0846107c210857f09fa072c7eb83531e323a642bc818f1d6915862dc8560897f12fc47a456191ca15aca25898d0aa30ecc1f0878108150d2620e84230b720d2448441cd82ae1b9c08781cd14d9142e29b85d10afa1f240a7940720fe15820e6c83103ca20c44a681cd14ba154409f8984839b20c44a688ef07da15f451d850b039915462f781a10e3e15443b2c75114f5154621184210b86418c20e84230b86154a27acf8f13c10e1e2d385d7228a278212bc57b0afa1dc20f7c3db0dd1055e373810f03de095c0ab8267070e1d3c51143878e9e16f438e8423084222e42a8894084cf1d3c515415782ae29ec47a852306fa210c3f0826712a6502c354876484cf29ec0e284f482af099c47783870b7a23a445c85df02ae0fec49e837106a5055e2ef85f10e921aa40ab48b9a8161aa42de85df02af14340ab426784ce16f41db871d084610841be884f0ffa102c1c688378bbe3f5a133ca6d00062774133857f14b91d9620f84210bbe13ca12bc10f0dce07bc543825714ae23ec3b2895f1465095e0878a750dce07bc543857f04ad1fb621184210aa306842f18fd684af29a42a886fb13d2095c519876591f62a042de871d084610840ed89570eca06842f18f7284af4e84540838712ae1eac12b88fa8f5714fc0ba81452075095e540838712ae095c8e984e51382282c12d91aa8aa329a454085bd083a108c2a8882b108a1eaa3b2c37d150107be0f7874b0eca295c53a857f14d22a042dc841d084627848098673133e1eac422884f0f9620ac3fe8553025a169c0579283071649223d5ca8106fa23ea3b2c7510e9628ca0f7c74b1502145c2dd841d084207bc49c84bc83df205c0f746e791722484373856f8a1e15bc4a34757883e108428684f2870f178c1c346e7925a18ee3a781e68adf207c300456b89fa29742e08a4c89fb16e42dd8a4289eb0f7c25fc50f12f1123e2de871d084610847eb838d23e90e1e0d0842108461c742de878b108a27ea133c5c312e5055e20f84210dce13ca087c157021e1774133891d070e244c3a889270b7a17f420e841f1092204c2c189172a4622e21c3c267279d0d4e21184210bfa12fc4218387070a1f1a133c157021e099c24785dd09fa0d4c50b88dd09ea28ac2de841d083e17f442488132a46160c50744f5942e0f5c8f8874b0ce628cc227c5230d6e1d721a9c15d02da113c27a85bd06a62394531874b12c229a21a9c16d06a623d4502933d13c614161bb801486a705b41eb91f10e960d4c46a88fb267a545c46743538a0a1a6c00a819106ee148c3008849109e1e0c3fe811706a602bca0389828a0b27d499e801506ee273a27ac5dd09ea107420f85fd0ad6212440985052a46235499e88ce8a0b141499e858313e114162b58583139913d62ee84f4889f17742dd844f142e13d64fc856b07f2424c4ea444f8b7617f4423878d10861f8422780af280e15bc2b589c707f2233c2dd856b015e501c2fe884f0ffa210c3f0841f0842146405f89830a0a13d427980e113461aa4206919906f6258a2b7c0af280e17442dd841f084227bc46e89cb07f2146405f898707a6070c09688db12ce141427a84f301c226a43549198889f16ec22788dd11aa4cf4467856b87620ddc25f44fd82ae043c133848f03c912fe21184210dd20e341c78fd6891f05b40b3815d0bba107421083c903b61d5c4a4893d0ba212fca0381c3127604b427e89450b76146422785fd017e2114423848f126a205c3c681e3051e12f446d867312660bf416244fd8ba20f2425f81c3025a501c49d83ef0a1e1804423848f0f1a078c46d84a712660d8c9838103074602b225fc5dd015e113c4a280cb01a2143c1f788bd12660d8c1b28317047a0082247c8470f1a236c90d8932889f107421085bb0a3212fa133c267021d0d4e941840d22060f841bb892484cf177420f84230ad61d9442386a4821f055c4908a5d021e2a04133894d03b6288c50189dd06ee10343f987e1105e1794211841f084213f2133c5e911e620dc3d5930311dd043e2f3810f11f22532087c44f14f6179c2e88423083e076c5018a2311de27741f083b706a60ddc00d8f5913fe1fcc1fc882f0ad605741f0801b0fee1e343fc87c30f061fcc88e8377218a26dc98389750102236c096810f015e070c1cb83d306d226541138266889f1d443f643538bce0f9c386816d0ade0db4184835283970f5c2eb88f70b4e0124227863b13c1055e0ab848f129a) (ReplayFast.packedGroup 6 0x3762492c14304d60c4c2dc8e270f0237fc881840d1bb20ddc99e8daa924317fc8fb884f07b61ff46ec840d06f60ddc66087e51b5523d635d88cc913b22e488985b90b760ec41d98e271c3a36ac9f28d22862709ac0f342ed9172376a135c74f04d638c41a281431c660c4c47a83f30352172c1e193db000634846d483c7051a0be484b879f114a1ccc339915d05520b0402183af03f20c1c176837906da32fc6eb800b113923d60ed8bd4862709ac71883451ae2076c1894821a9f62084862431382862f542e580031b52425c3ca911d218909ae3a7826a803b0f0400e426b84d623d41a2814303b60c4a3e1c93f1a490c4e291831305f20f1c3e1809b11ef211450947c388460be414683c70b7a0fcc0d48bd9173e178435b83bd2b4a4ddc4168bc70ce62eb48ae82a9019a034c1d7809f062e23dc1b243138f8616f41f98b7d1a4a148c1a685e11426096468886d1108a346433987970a824ab41018ce7015e04b41e2863f067a011419d8cf50886200c1d18313105a0bec35480b684d71d3c135491d893213e2489ca1301e6210c3e882d284d723d41a2814304d6076c4894917877a5692489c5230b7a244c5ec8dad0d7b1af450949138bc217fc422879710662e3c2a08d36921f148c48947c38bb617849ed8bd884d7148c0ed83c50b7a243c48b8a1310862114424911d0f2e44a497a87c3255a080c9b38311015e04b433993d1295e07e448e8d7518ea351c040882d06e61b4c135491d90f6330c6ed83730452479248bc5bd27b6244e692883319a9243e2de8b8f10962f6247ac74f02860d1471a890f1ae6076c2918e350bc223d45eb82f90b7e17fc42287970a8201846d5490f8a460facaca85bf03b62f5a47fc50f0c410d161a281e491f70dc49b248f9862e073247bc243004123d65eb932b1a4523be04d88448e0b035422d4345868a1c143a78e32868b1c149a881df02860d1447788f50e9e178c2de83f10792148c2ed85ff1a4a210c424828d05f2448c3c191ff1bb623dc6618081022a045c07080af098a457415f874106320ab247bc2f9051a148c2f1889d00c203846d6890f077a1a145038e1e868b1c140a188ef11ea1d3c1a28d7491eb1d3c62748f38d5244aa477c74f1c691c160a18705020a312a382c70503be050c47782f9051a0fc447b88f3087e210c47a48f3851a0be42f088f50a46211489488f3077a018460e48f3a5e6281c61e48ef91de16f4479813591ea210c891813491eb16f42f085230bfd23ce4258c0e8e0b050c4798003189636a420c94971ae21c148658dd7030a01b41b6903c8e0b36a46908cbf01020de438248f38832050c2f088f911e616f447a85db0bc2148c2ff88432246532c41e8cf491f3050c47bc105189923d62f088ef11e6176ca4b8cd491e7176c5fe48ef989a525c6b948e982063f62472cf6d0041235696f956f2905233e2f686bb01ee46e48d3841a8287050c2ef8b428287050c5a1467187c244449aa41438ce2050c4678add11aa2c8445c85bb20262cd246ec35b1063049441848cf8286233c46ac74b168d233e33891c7164114de1f083b3222243120a1c53702862acc0d48b450b7a233c5a38725080219c459083b70eae442428695a515ba213c45f9377166a0f4c3fe8af10ce60354a25828d22ba0ebc16382f70666103456483791605233e5a285bd0ce222e459046718a6e050c0ed8ab28a6f14dc3a58670917f0f748fb46718a6e2a5c5a388b90ce1219609282f90462269c418c073030d14de54b8a9d02862acc0d48b45117e2b74418872510ca44242868b03108a213c36887970ffa19cc10192ad025a02bc9e88ac90e9e2c848e9939f0a6e2bc2418c8bf15ba2d1c3a9883115e20be44328061160522fe3ab8b44917b140436095569173143435b955690cb2a7454b8837a6521502418ca970fdb0fac2464143838a07943a781428eef0fa428680f72a5d1d968bf93b28eaf1a1c1e0850d26ed050e5a38143059e2bc2338c7511641050e5a381430ce20fb45818b210dcf0ec42b0840a8ce31d445a18b45168e15be2de93b882872d0c5a381c5028620945a24537a0de2c4a0a1c1430c222c820a1c42315ba022444c91292246050ca658b128a0f07140ef442385f201820a1c7a3299a227a087c10f0286465a210c1c7023d099e2ef95a482871d441338143021e16fc21184210e3a067c41b42678a0e2a1c20182668a0f050c08785bf0846108438f819f0bc23f5a27ac07123d9136618c86ee828713d454084d90286297226cc4f5150214dc53d810f0b96067c28384f515021364511853725a629ea2b5c293013d14de29b8a4d09b2288c27a8a8107c215ac8099283132915ae3f9911d09ea2a0426c913f144514de26c8a23021e0ed427a8a8107c2102c27a8a81021e17240cf85078fe627442bf8a6c89b3043c47784d90b961d9226cc421084613d4540871f021e067c28387c70f2a043c00184d88a0f13d42f58a8082871c7c087819f084610842e288ef000627740a187950bd61f1a27ec6970e7113d627a8a7b0e9a465c0874257a81614dc2fa825723d913d6477810f0e9e288c00189df13b9136684b89dc897f04b42d3448f86ee19c220fc37707be219220ec5f303e207621a9d15305090d2626c84f50b4d073606580d10041055e34389d2821f043c3738157039a0d241a985bd0bc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x257e14882c689db13b4a4989e112be2586493854d8a9a05624afc5a701920ae41ab810100de019413a44ed83aa175c39185f307a6069c14682f7121e25442d3825b0a7e16d427689e086bf0c5c1af46ef8a7a1bba4abc01712a714fc7ee495187a653424a6c3b123ed07fe06481fe928b16e44a2494b862e241a4a4cdf11bd641c46c449478b7216ec61d49458b7638624a1c22906a116362ef85010b19250657383e7252524ee02382c692530db44de48219b1220846974927802200140ac490f834e0a344698121120d216e0ad875105d91f7e8f388da8b6f03c42db44bd817e12f2310c24322c518263e1885a8aa320c417541ff819e00820fec1fd03fe1eea25ec68909850bb631081e703ca050c291814302b60bb449d8927121e24a41d984bd0c1215443ef85051b591f7e99e86bf1bb5182630485b92ac200541bb83711b5a1de46ed44bd8286056c49484bd0fbd24a61eb8d2511724b242dc89291a31243e48783b30f9e444c70f490f8a46344469285bb0e52243cab0884f07fa0ec43fe8ce7081a440c1bd8cf50fca318a49ed1ed103b3db404f47cf8766148c2dd80bf0d1225049da8593098620743fe87cf127925061d98845109e1f2c3fe893d85460e2c941493b8286056c49382ed1a064cbc2918e01264a2ee43008523109221cc35b8932907704fc0cc42a3817e1a2415147d98d76496a375c5bf0b762f1a176c1e705da18866fe8143000636a41d88927222638ca176c15b0c42404c0a1892705d919460c8840c85db19442eb81a705da1bac454884f0ffa10341bb88b91b591bae2dd8e1f2a2e366a176c1f72aca20ec33982ed0b764a4c70f42ed9152254417646518a4637b4700932f0b7617fc42187e1223a1c7c50d8863255e126c8b295810ca20e343e386810cee1bac3ec493581020de40cd48538d2e1a4408f462182b6050c3108dfd1ae2000c6d483dd00361fe4439901310a6249c71986b9126724e436e4621924e18840a1815b126a35d449990131ac61ca442787fd220610346a3837b27a631d249ac8f5028518860a1815b0e961882496c209062224b49f54933aa2e34da498c5bb106518862918d530c423802496c399252a537c14781450041249e3a5815a924b177c07986bb083524868b7831c81b707048c180da913b183c8f046178c2e1b7225ec3e109791eee3ad88148b371e5c88d42b18b361eea153c2a705620eba3b6c5e30eda2562429c5232951214634286871a2120ee1f083db1bb51c9e39391da90530ffc392828d27e60bdca2580d507a6069c41382c70c1e50c40238222904f069c1e980d528960ebcacf82c68fb31c5c41d87d88c13444c714410f821e18220d1c10f034508be087822e9033043ca8641eb821e07aa3afc10f0ebd1d560878754902b043c414480d821e214a3ecc10f104d1f0e08788508eb7043c3ad46f3851e027a325c0832989151e3428fac8973126427044678106541a208c0832879101688592ac868b0f04a0443138d0a171c9fe88151032447445084b9255d0446233811084d71aec079925482b7050c1a2826b02b638c46fe80031b520c4c20289df17a910166fe80031b520ddc71883b70ea610343fa87f90fba44a443992f31c3614442028d210d0e3d7a202c72507fa06a41e9828d01aa512c1d7812d060e0cbc0fc8389858e0dae8c6940a8627056c13581431ae2043c7188dfd076e0f740018da906ee10143fc88730fe61f4453585110d7603cc88286dd0fb251d4169949b0c4e514404180810c9656743799114845b0edc1ee84050fea1c74ac1868705064eec2c7822c83eb0c5c12d415b8286148c44e8143127e22741c48313068a10441db81430b7a06a4308815b0f86177c50991f7109e0f6c3fe82ed081a07dc1bb8dac82b7050c20883b70b7a056c0fa8d110bbe284c8fb884f07b61ff467a840d06ee1de467341f58286056c1db85bd051a07d41b585df1426281c42782f70ffa10341bd837719010dae1b58d9a83eb1c940d4906f03ea37241ed84a58bbe222a0adc3b7281a056a208c1430c22129420888f51ae9129647a8cd48823050c20884a506d634da252c7810285104625285470e4a17541db85bd03524e843c085df23ee0f6c6a38411075218ba3c0c78123a5151e47a8d62894b12942a346bf86e200522a3c5bd0d0a18443f384bd87ba35d2252c3b70b7a1a14251d40d22550e2644e831304d60d140a181a90bbe143c25183fd127e340c1e9828d1426210c422911d0fba205c89483891c021c941d78307094a36341de93772b4a19cc6f693f301aa512c17b82c7025a32740fc86be894b177c2de871d03ea37b434295a509364cd439684bd070a02bc3e394070a8e37d20fac3fd0e4a519414683d3035250c420883af0bea0354a2585d527ca4e84acf83a504b60b1c25384a523da1a6446b807303e90e2614683d30bbe4abc431837f071236dc9bb95a50ce637b406a944b27e60b1c09682f703f200c464e906f1b1a1afe1bc832e8ca31afc39e865109e51de69d083cf06224a94126895b07ea195612d8f6c8947050c28785df035e354c0798a13108621243f08783127e266c08a802501061aec489841b09f213ec32a84a3101a1de4063489d868a050c189826b1bfe227471a84010e4a148c0d485df11ea35cc49285ff1242213c1d883b30ffa36ac691910320de) (ReplayFast.packedGroup 6 0x5644ba8219008e52f406341e980e205f429e8175009207a42d187b703e25394a25850d0c02213c3fe88452252502c354874b12ea1d74132868522062c5a132cb3909ca2c3a10cc571012e1a5c206837116190856305860f0c1a0c7490140498afe01220f4c3d312e6070a0ddc5f1038616840f287710af5031e13d8856809301c43a58048809b3f2c7d38107200d01260f285230b0201c429585570a7a502c1e98601109221cc024804d2382423422484472796182c30685710d950136300884910e61604038852b28161aa42ab817b02ea05f420085790ae60f4c0d381af0532073c026807b27ba025c9628023007a09442b8833d004e07a40b88761013a4a3c18e94790d96190c0d2862d10821eb43d8877b018e1d7425d867721ca439c37287c2834b43d4879902721c2153c31a86e50b550136a05804902ea14f420085f10e4a1a5c0dd853d0492502c354817507a6070c2d181f1009a0854105821906060e84371882113461b7c353810704ca06947e446a79f4a3e6c7d386a71ec5268e7c881071f8520867ea90051ffe566c80041bb8d520f4c0d381bb0b6a19b42558007051e05641d7918b12cd012635481750a7a512c4108049231605ba2abc58100e2155c0f28771a8161dc48f6455780e2155c28781e5015e47b4070931c8aaf17c42bd853f0b4216041e9856303860794200940b23da14ac291899f258a155c2a6890b0c31155e1e981a70ac625940a58557056608d442b84f104f5267e7f7892700de03eca2d88578606215a4c2c53d037207fc7f789e48a171a1436e407183ca01c44a8850b1676145c300884f0ffa2c9c4c289959612261e1bb840c930b25948818b188a1701c44a88753130a261c28585e1117216ec57f898d87621adc1bb8f58930f26140388951166622e24c2c07112a22c742dd898527722aaa4c2c07112a22c742f093b5108644743f08863161646ac07086b70835260e4318b0a8ecb2c3c5888af90eca41c24bdcab120e22aa24bcc01b160d25d658f8b2520e22bea4b9c53d03c916465a08b09027e2d345a085911611259e1d193cc92af1a64349811e8ddf1bbc010490f8b7a16e459f48c5851a0bdc15f407192a201c2440c52b00a7137402984e0815303cc6ac407180e202a40dc81bf0ea65174ab2476192d61802278c03129cd02a6038876103ca15fc3a981c70f5617cc2eb81cb0b4e55940a5885305661604292876f09e21b34054845f00de1972054c6cd01c2180442487830b4e175c39181a707ea4b1405484d3022a1a5c42a904903224352278c1d9073a558c390937109e11d863a985810af2079429e817b02fa15fc03885d70396169cab292c50ce614b43b78601109e1ff434b87611bd2440c6e247618ec2552cac0476187c2465234bd311040a1d8486e466187c20facabd41f182f607c411a80ac8a7b032434b407192a201c2278c09704910ace1fe88c483ab0dc41bb8d8683a304fc2c8407180e21d4a0b8c6012636045a038c1e50bae1c8c2f981a713c21a444ab85810ede1804422881713c219cc1e985d70afe07940e881710be607540ac80710386076405783fd266a254a0eac9e10d2219cc2c0876f0a520f4c2eb857f039607940e887230e5617cc0d38299000e008c06788810956070c2da84d3008e14f401388530c860acc0ea854d051a243c4b982dd06c90ace0ec824907fa0c0c12884f121e63e8c87a90d10dca0aca278c8410c5a1ebc42e86610eba081486e84f1200107462eb872307a6069c0be817502f607442bb857f12ce001c255861b063a51e24b9c5d70e460f4c0d38907058e0c74348853d1fb9254e6f988f51ad1153649394930a9905c60b88951a0261d4a410c17b039e07c4377c23523c505c62bf81710b7216ecaa595171b311a5e06781f082e305c43a94619851a0f4c46981c30b420906120857a8ae30a3417b89508483160412044ed81222792120d27f0ee245c20b8c1710bae1c8c0f285f307a6069c2948241235613b40ba817b03a2259c00380cf1102169c124804706064f2c146869112e513b6120817103ca17cc1e981d9073e0ff418184ed0012033c46985a689db278434b81e50be609040ec817107fa0c0c1cf852907a6088c15f81b90b02025c3b789e48483175c39181e50be60f4c0d381d5039e27843488071000e001406784ab0202169c2da828d121e14f448382dd06ca0772038c9e10d2e1a442eb87230be6069c10086cd2926259c038806f0af614f432e811e840317cc07c895304b505c60f281710bae1c8c2f981a70a5213b48d589750bae1c8c2f981a703b20e741ec83fd10421b344f086ef0d2e1a4408f824112f22784348850f0396175c39181a7000e082c44084ab004e16d42b882012622186404183291f4925e64ab896682e313b48d585d70e4617cc0d3852902e225d60ba817b03a2259c00380cf1102169c12489e10d220aac4b9c4ab120e16d429e81dc82e314a42f981d9073a0ff40b84881819e1ece01d85a68403125c42a923082e3175c39181a713c21a444ab89e10d221a5c36682510396175c391872b034e0a64377811f0482259c0038023019e082c25585a70b6a04b401d852f0ae20f842f084970ede4e9c91891f5004e211442a83b1040220ac98887b3040a2204872855302e1090622f82410cb9259e0ac80210192169a4b1c85313c1)) (q (ReplayFast.packedGroup 6 0x20cc25449d18e9e01223d8c9d10d1a012429490530afa1ec24e8c50d0a521a34829800700921d3c3a895370a26112481b86968d1b01242ecc2fd04f9036602482fd078e076c06c81cf0bb23f84525836507460c5c294850d256648ec0a982bf04de27922ecc04901b20bf41e383f303b61d440d4868d03164acc91d82c5057e18f48aa85d905591a3606c82fd051e029408040d985fa0f1c1f981db0ea217cc0d481d9235605d40bd868d01b253e434e861b0c2a51e418e8209233e09da06cc5f303b205ec0ba8235235606a41cd82c505820ebc10494570afe0362346c75105fa0f1c1058985233e144c30580390d19180e2ef910085230a4430149cf87de1c9a4e6d1e72a9d17667d4831c83eb034c1f8828d078e4d442ec81df03ea0eba178c2f90462090c17849cb848a0d9212fc2f9051a0f1c12f49c787e20be414683c7098a17640ec817b0e8241da4e0d1ab02fa26f61748364936f090c11844858b7e12124d4c59f2511031e94f80c693474af4244833c933f17c4966492198860f946e743ad84160eb2462c9570a9d117622e865c908338944d28db28e73443439c40c7818e1b2a3dac8ff18a905fe0bf86688ef71dec3da482187460d8a3dac36506c60c5c11e82628f63556428945d981a61762334d1ab03be18660ff81b9025705dc09545d9819a03543be454f846a109229fc53f046a16c206cc5d901b248e497442418f6e090212fc45b0a9e0b0212ac0f101e630520c5c0170012524c20e40ffaa8e4272055c02701563e4412a908e8157097c7bd4007815601243a7857f0b02001c211809903be4d440c580970a56148c07f81cf13c913b630e81a5a4ee1a5a07fc2f9235603fa0c5c3f105f20a342c083c7031639cc04892b5041623120c5c3c70b0200b41f8828d26a20ebc21181df1fce515c2f982f90e9e09f493f857b11a605d449084c4800f02ac0ef80ab009215fc2c080070a56148c20c818b012e2084a4992b311a61ec20c5c0490afe160405580070832148c295818b034a524c46980a502aa13b20d2c3f30be6076490588208317094402485810156001c20c85230c02211c3c6852b095a0fcc2f98299000a008c95980d3041607644108619004e057403d803f034a210431687b5237a065c85c818b214d001e0248581015615fc296876f000e524c95981550832073c334809713c919a695984ed014b01bc032827c800f01243a786cd0ea215fc05585d90b021dbc29683f30be606a4016841903b215dc0528007095619a492240a58be607640bd8091083a02941244985841609da4bad0670e5a1a145e648d3839e077a3a0c28d118a1d048f1820b282e0082434c1ab2261208612480d3019a1df60ef841308391a367da82c28ccf019483540ab80921d4405544a98c02210c89184a90bc647fc6968d4503a2352a254c68d1819117e4ab82c681ff0fc41e384c5046203fc8b7916d05160622189c291004212a405640ff87e20a3483b84c500222482055c0490e9e03fc21181c70cce1b3418981db01aa512c9d0877d02060514055826328ee047c2c0852b0492117c034865c862714a429180ff0afe385c02484230e9e1b340ed8103249a2084057831312ea533443448218092076c07f84230cce14a408186830492160404b4683841242a48aa46678832012231ec2c50c7a0afa07fc1a700920f1c07f80d52896104c20c8667051a116c15f82ad024215fc469466781fe01240ed8419289603542bf8103124e18662c092c50a5609222c6c72712ad03fe2c688210afe03fa25dc24302fe0d9207fc5290a46012425d83f105f20a341e3899f23ba234c07f8e7302fe279207fc28d01fe48dc00382bf058a46ec31e869d0cce4c1225dce170a4601241f882f9051a1d3c30c86a90976178c2ff884322461f8421f91ff1b9e03c420d44bb9c2e261425d461987e20be414683c7098a1a0c3db91dd0c32234c95c499f851a069c1e383f10e4e0be442c84c504621d0412181b903fe4adc0bb89e48b6316c4a2b83ae930b17848f5882d06fe3094ad28c2a8b1b15fc2c640ad804207fc056497581e254f24b9c5bd0b76359a434c5e30bfe210c89191ff12de35322c6c0490e9e208443489731c2e1a344b78d691af6163469e468d982607446024313982a304c189868c92e71cdc6b68d61122e34d2434c5231c2e2084024874f0eda385c41984ba90af05dc11a835c9043076c02447df827e1f7c2fd476b827e17ec197876b109d0d9e1b389088f6305544f2477f8c62422c06f477b82fe05dc13146ef83121dd2371c3db07ba2b9a346cc0b1096310a2d5c57f0375155e1468a188a9f010c91d44fd9be6364c4d28bbe8977312461181d118a9112657588331661111e434868c84cb0f5427e40498092079a131c6ef019a00820ddd37b153604e458040c785220b12038c725051a1dfa029c0d50d3605ba024c57f03ca031c03880490be21604286852b0ee218042bd88430a7e1f844c285f10ee215ec2d785a10a561434a0586a923da038439283d3034e158c0dd8053231e267c9628697165208662ef841a83d30b1416180470469031e0f2807100921c941e981a70e9610040ba853d02f6502c2c085790a1a14ac3008845109e44a43fe81e924ba031c0a58235075e13c415f896726de4a74131827b0d2e2b0a063d25d0af205f40ba856311a2) (q (ReplayFast.packedGroup 6 0x79225bcad115da153457b4337907e4b4434585931f99029e041876080bf54c46f88e07177a341c2f084b68093029c02f83370a0201246b48d6712e60f842f085ff109e1ff400d84e51a6625946a140498bbe01242a485ff0b7a345429b8e248a93210c427911d0ffa43141d38d168a030cdc053805f0a02359c4b985df0bfe213c3fe84e51a86031c6b081d112ca34ca280c337014e017c02485df0a0216f41db88be8a03177c1ee8d15076647dc2bf8e16866f029c02f8049066e14042a4454d8bc220fa2a4c5bb0bbe4ecc42787fd0a9220fc2728cdb199a0f8400d83f902fa424c66545499af616ac1f0801b12ca34ea19bc04900be029c2a485bb0bbe4ecc421884f0fc21ff419b85ab107e15322d5ccd91a96166e1d994588a93012402f80a70b76177c2a493b3076e0ecc421884f0fc21ff419b8591a20633e22bbc3cd02fd15362728ccc8a9316ec2ef88be814f029c02f80490a9215346b491c719a115362a6853711fe2b622a6c953167515262a485bb0092029c02f88b919b61f3c57b45498092029c02f850187ba16ec2ef88bd2766213c3fe801b074e33b44b284ec874f0f749414181a27e2e52053c0a703cd017e1d3953100be06042808d4e8303017c02485df074e060429fcb25107e2b5a02fc0490bbe0e9ca9886a30bfe210c3f085290602017c19b90b51be21a1c67f4501906637ca19bc5f3259a46ac3548336874f079c02480a70d9a14a418083a71ab21adc85b43a786021aec85b40a787ae17cc0d4806100be4b3406391ab2566029c92388970a9a169a1a7c3b311350cde070860284831a1469541bf8112389202fc50d00be06fc03080e104822c7456b8ae9161616ec2ef83e30bfe210c3e887d884831b8c180852904821d2c36690b70bbe0cdc2dd88b923ee0ecc571433796761ae4576405f8a46017a0c0c33711fe0e9a02fc18100be06fc0708061060214a436690b7069e16ec4a986b91a9d0d3e36690b70bbe275c041858110a9060602f81bf020601843a594bd060214a428090bb21120d3c0c0903e8a0333bc6dd8db525fe34fa02fc061037e017c07083010a521b3485b8181207e14042dd86b712a514062ef88a913ae213c3fe865080bf040c95985630e7652f41808529211242ec3298181207e0d3c02f860711221f044078251010252047c143a7874e355a276d10319f50e9e66783a71a9d12a62808b1c874f177c41f43998bbe47da19bce071ab2342497f8df2837f16040df42418a520c042868240837f079c0f2876f0a5201841808337037e1d2c1eb85d7073200e439c86cd215a42dc85390b308da21521ccc1bf0e960cdc366876f0a5201841808f83215a42dc42a8475216506fe0d4806106021d4ca5e91ed281606fc04b89f327b906fe03083010ede14a4120802d049206fc83d8576866f1dbc030830120a60cdc3a98399074e00e48fd43a78d9a1dbc294806104923e548d780c524890e66366852906023fd484490b7059a2bdc5688aed0d12250219bd1ed281605ec8404257844a011c02185a6807300e43d942418d4606dc85a41f58be226f496640c782fa095a030c57f0092031c17c80610092031c1f882f9051a001c3a78751121e16440fa8399221107d600380490ea21d3c2c880c707e20904525817d13ce076c4e583a7138206ec04c850d0d6e40a4294895703ea116a120c5f30352001c024874f0ea2164406383f105f20a341e385b1066e09044e343378bc2243c286833708bb1adc41643999086211421f91290731112657b80f7157105fe894817e875b15244d1439992f62ada0d2c209277e069413b8069001a03243414337921e1d9458b41a580760e64863417fa362166a063c57f0b02012420c8007018e1d3c3a8890f02fe025c286852b089203fc93f84ec82ff2aec3f68ace81b31d44a9b40c78b020364063804902fe0bf41e383ef0206073c525836513ce0e8c18b806f047e51bc462417f82fe199c06c417f8092104c06c82fd078e1a34037905326a2144c9df820b0a7e05fc2f9810282ff06042bd40d98b02031c024817f01b246ac11e81a50122077c01d944a834b0bf41f7877b041609fa06cc17f018e012417e8007078e03641378069012251bc01d850d0a560e8ca2583370b56406a06cc17f018e0124289820d041601242099053000e1d44286852b034a098c0c580d90d2e15fc95f41a58a56001c286800f083a03642bf81a482ff0124063817f0d190a4655b92fb169905fe17e8277130a0824048800f0efa512c2bf892681b32bac5568777165d031e06c810300920bf41e384a907de03640bf8291011a022c9a881df0cd20eb4063826f057e0e8c1d5885706c5031e17e83ef011619a4a128277041a031c366845d023d0eb6a3c83170625031e1e3874d018e1dd430a869d05890a460bf804905fa0f1c25483ad047e09bc148899f000e03643b780490ea254dc4ea8833119d0eb60bf804909520bf41e3877506ca0eb4905417f80920bf425480d90d1a05fc13f429185221b2a0bfc23d047e0f1c1f78031041a082c9a888571042273c1d7811f062e0c4c0ef40c78be24b34063817f06c912a602482fd0f6212a47f1826f28da182c30a85290a1a1d444e849d5954e274e9dc8af6919f2ae44678b3a93a31a7492244a98b02274400380d90ede012417e875104ee54dc104857f0b22) (ReplayFast.packedGroup 6 0x178441d893106ee1ba42dc91c71a1d24c68e38ce28e9b0dec1bb8c7e87570ddc3a6421b87c20f7c621417787ee069c1e783ab0622071c82884bb0516047c0bb833b0436008419c8293066923ee35b907290770ecc1d88ce28d630f7c47d44a99042036402f8049163a20ec2548db50d621d2c6f983e70a4624c4aa5845c92630f5c8f8867325251ac606c805f00c21ac2254cb1d2356184c25480e1193223160408760907703640f2482181b2079a38dc3b50b7e178c1ef85fd0dd21c6c7c9480da12e36223a6c3711afd1ac66f8866919fd03663a780d900c2017c3a68b3b1a2e076c5e693db0d611d3606c805f03b614343a6480581020dcc0cd474d8bc220143a685ff108a1e5c421911d00c220342ed93250ea22f2a406c4ed12ca218c67848058b6256443a88b3881b303643a7806100be2cec6218d170bc6176c35840d980c2017c2f080d917f22abc2ed87511881036608280d9277120062378c5e8f832a6484b8afe8efb2d5c84b8c1a853b0a74300471783f60a7a276c71716f10e666de8dfb1b2606de1b6883a80bf143402f8049086e1aa4402874b0e9e0e64276839900c21f3c0db85df2aa24ed2276c4370d521d2c27680e10bbe1df49da46f782fa07d2276c0610b7646ac2ef93b5108a213c89487fd0a7e1642219c3db0025099ea92826715c10e6603085bb090a10cc05f868907324422219c5df086512162dd8d070d0a554a1ccd44f1089017e286805f100a012424286f709da1f3c37b84ed076616ec58c83db073113b603085bb11da13b237bc5bb0dee1f3c2ef93b5109e1ff43098729a7b22b3a37bd1ab01c2018457185df13ae184c462448580be103e2dd88b8866f0ecc1d88ad280bf143440285bb00be121419b80bf0d12103c42288172669184e0be9306866f076c2dd8b270bc217fc421911d0fc20cdc4c1448583b6018456b8d090e52210c88e87e1066e218c6774337900246aa02fc05f01bb1d440f3405f80be1d4c0ed880480bf018435180dd0f82121405f833700be02fc344946a890b01843e0848500be2ddc06d8d08890b018440281c5009220842f086f70c262e0405e84850afe3472309c729108644742f0806101b6218c30946f78e5221143cb85e100c216ec0be8965260e20342bf86f68f8306dc49887c10bc2085c19b8b4c92632a3c5708ae30bc21b42462c08118d120360e0880c90670edcad24805a402145c40280611066300c55c80bf066e1f3c62a88bb8ea230da419c0610b7601242f085ff108a205c45d88c5117a17842ff884f0ffa2fd441993d917c2440c2378bf2918b018445d85bb0bc217fc4228817117a01842dd85e10bfe210c88e8751180219f4ad248bb8b7617842ff884f0ffa21148948aa52a561d4455583e12505201628688c503ca012403088050b76178c45d85fe925b0bec25a48058bc616ec2ff884f0ffa211489487b315c62014467c751164d23162f185bb0bfe210c88e92a6917f08dc13d48018d6e200245dc5191086448c2f191ff108a205c2dd88bb101e126c25e48bb908a205c45d88bd817e1a249fe48bb87e221243c188430fc2448c07893b703921aa40ae943518d20bec11b91bf24a109063448240896b08dc983836102ba12d44d3489192122ac2444d56b164920ce4198bf490b30fdc9144857a57a0cea42ad42d0b4d20ce4978bf0901f4ee467d480da12e4eb4675480181c20862309c61316e91db648b8ba4803b1aec00e475783b63152233d2ad275a34aa05ac0b508cd1bde5478519151e2d845bd87df16e511661b983548093012437b84590ea225ca22cc4590dee01243ab874f1ad11d5e22c86f70eda2bb43ab80488edb116403086f719a22bb49938b8a8eaf076c4b78c0a8e9b1d44a9c4717a12e338a37bc0490a1a14a43a786cd0d762002358c7511c491aae6999097171511662868458896f076c55c44598eae16ec02484590d5612dc05f83370d121d3cac08d7a866f16ec19b44b788b201843ab80490e9e12da355c45900c21d5c2dd80490ac62b4466c897f069a1a145b8874f19b6178439495a5108621141bf912322524e548f5857f242a1b9435586b119a61bdc40688890e2e532c40744598eae16ec02489310e9a1db43a7882125fe315422c81db17bd20863a780611a56300c1a681db17051d3649880610e9e2d34571874d2b22076caba480f83b62fba25bc4b715e91f0630088450f2e1f023f2cad5107e2c5a3e0d3ad107e2a823d9cb4d25a22b8a3d8cc5525a2300a3bec8430fc208623bdcd7b25a2336a3bbc5e30b760f946f089171b0d1dc662a93d518451dbe32c935a8ecb00e4048475f883209f23abc7510091085e10b8aa301822b8a3a6caa308b22b8a39cc3b3076e345238dc18f003d112612a8448815b08d4056457987a624b22a3c5c70a8d14861e888ba810b148404240c384c227aa012c025018513c62bc8770866b0cd4278468d879a259a345c3cd255519a62ef87568ccf1cac0ad465380c2216a30ec28d10b111be1fb87e487570fdc23743238832187215ec2bd06450ea61d583a8816f0ff405b46518bd21c6a303c3dd07c20f7c60a460387ba0f8457b45b180c22b622a6c5bd076e1ba2024c50d00911526011875e8953143c254453f8d0a542a280c67127260ec433991f11b3110ce0308500886310cc21887ba8a0314fc58e40498092)))) (q (q (ReplayFast.packedGroup 6 0x2d63a78037806e02d420781a5042e00541b887cf19f509560ea840c8433440c2614217834a00dc207804908060bb428c8601109e1ff49ec85dd042e069c05a8219097e0c441e781e504aa119c14989ad10b109562aa825489830a4c42c44bf834a00dc20780b509fa0ddc3e78cec8433069401b80490806103c17685190c02213c3fe8845225216ec3288217016a12fc10c84c10aab175c39183cf048113063bd91d3074e34aa10cc4c1130e34f20d2c037081e1464300884f0ffa4f6410b80b5043215542cc801506e2069464a459983aa00522aac5190c02210c3f0801506e224946a64219806e103c024840305da1464300884f0ffa4f6442187e10b76194410b81a7016a15540fb821905461414643421997da1874a0c80e10d5208622aac037081e1464300884f0ffa4f6405a85552a2a15ac8e993d3061e33222b5d3d318f5155601b840f0a32180442187e1016a13f41bb89251a7913f601b8015081d10be303801a881f02d401b85bb009210bc20781430bba17f442787fd15c6166c58c44c399f60e9c6a6440f880616ec20784c305da2c642ee837102da17f43748843108e213c1c087e30f1a1ff41a8819b27b2089c03d945b159d130e20781d50b76050c2ee86e907622c22217c217016a00dc2dd8049085e130c1e784fd028617742fe8843108a213c89191290ffa55c455c87b30e464fac14984670e5113f621785bb028617742fe884f0ffa2b8c1d38af68987012401b80b50b76050c2ee85fd109e1ff44ca44c187ba0e9c00d8cec897f300c1d38c14885f16ec0a185dd0bfa213c3fe842f27a61ca2217c1430b7617742fe8843224655c442787fd108a44a40d3842f07ee0a3455c8b0927aa2d34483831727b22b3c232c57104b61872217c1430b7617742fe884f0ffa2c24301801a881f0f6c58c430f86220fe40d48907051e0f3437b41a585ee0692120c4bf2ac906f629f8cd8826715ac9f540bd8de63f8205ac40f006d017e1d881fb1ff20e4419740378b76012405e82ed265e09045938a2f0a3217ec42288490f96205c3c188730ea6119418f821700be342405f93bd0d12130c26086e10eba0a8408b80b522f2166424e849f0c8a06f401b820700fa1eb43e1875502660c3c345405f8bae069c1e8831f0e5616ec176932f164e14642fd88470f1a212443988451056210c41795650ce6017c6de816d0382328c1049563215225dc19e94311bf604b44298531229e15542a986430dca18d421786ff10fa498c370405f83ee1d8c02f4465817a0124176932f04821d4c2dd8b270a3217ec423878d108a205c3cb84fd1b261db423288bd1a111db66c98dbd02da0db41ccc3992a9e160c6f444658b764cbc59385190bf6211c3c688490f0607943b68d5908ca0a8c651476d8b7614642fd88430fc224923b1c31103661c84651468b82c61d6225fd3eb0cd6469485444a9817e1a241509339022d119e188912d013e4942120c0bd00920bb4997824088cb020446d8465097d0a8e2b8800b0c39097e925936b02b109062dd851704bd085e05e81e683670fe41e6909302ba02040cb812d254902f602484a9017a216c0d9821703b61d442dd85dd0a3217ec42291290f961ec4120871907160dfc39982a31a550956664883f18d1085e0d9804910b617742dd87510ec61eca0d9c049017a216c2dd81b30a321db4211821704aa076c2dd846705fa069212ac5bb0bba17f4423878d0382353402781db1859085e211804910b617742fe88490f06076c96f948300e6493c0c1868b042e0954a1a476d83b616ec2ee85fd0eda211489487510eee1dc23b6c1db0eda1d442dd85dd0bfa2114894884322461dc49ff917301c2210430e8d3d122e35ea420cc87122e33223b6c1db01021d442dd85dd0bfa211c3c6884522521dc438c816706fe066c1bc95a51b6506ce2dd8049017a216c3b681b2900b0dcc4a1476d8bba245c4a9446797da0f9464a421798f6013c5f641c182da20120d9cb0903b6250205ec0491202146405e821703662f645c185dd107e259a0d9c85b274621143cb875108cd02f648085190b76194c2ee85fb1086211442487e10f2e1e0c3b68423017a24945ca40bd817a0704999875119920bf40d9476d908a1e5c3a888410eda2f7a4b3c75117bd21060e0884092030124551814327462114894890112a71d445a649419572013c2118af6926304fc94b48358e1a20d22fcc95b25be4dcca4144a98a2e178442a85bb04bf17e442187e1223a12a4422404388460be414683c707e606a4154845b04be0b041d789a128061874021848910ca054c29489e490d70b1416183a3051e082c04f836290ab012442d482187720de40fd886b053e02bc1c888548e73351c8ff8c0e8367082434181b306791bde845809f212512a638f849b0d6e459495784f30aca0e343c540d987da1c6202fcc371ab23804027c3e90e31012602f84a900c203643a587390a1a01242528371009d12965878cf1127e3732024c04901b20184254882100be250437b91aa81b312a402f80d9094a0ecc88985b196761afc6e744a580c216c435f8cf081b30184254882101b2017c024817703ca184c3a6857f094a0f8441dc0151675129641d89311676251425249418bbe1d2c0bb857f12820f7c6208c3b091e306a4a0ce170e7225041bb86e89283338cac18d9e9263) (q (ReplayFast.packedGroup 6 0xbb405e8db507c207dc5d48241117216e46e387c9161e0df442787fd28be4a0c67842418756005458741f78b7e22e205ec5e107ce1c341688589272d007e0de80430e46007c2eb83d7017a07dc16b830f04810b5e02181bd006e007c05e81f707ae178420783e1117216e416b8aff06fa0054291884f0e9a14043fe8d3325060a8c671440f87ae00dc1c2954b23e22c741e6c673089d0e164f0833f8ce656020fbc03703ee0f8419f933d135e251c15e9231109e1ae43fe8c0b27b211bc5f3433f806e0b5c2078c1a85af17844c641f7881e30ba05ec1bd00920bb200fc2d7037a010c3918037003e06a41fc80bd07a20c449f581f70efe424a05ec5e1006e02f42df8bb5131a2e72061c6b71eb102f615e8843108a44743cb913f0185007e19f887f025a007c2df8b57135e2ed200fc0bd01b20af400f8c2e867f0cfc2df8b57176a22545ce433f817a0364617846318350b5e0de8037009237b437588b883ef1f243358339055a46920dec751008700dc2f08049008616242de8e1d037a54c41c28e172a7216f499e95370a0a367a0dec043037a54e2021c753008606f60ed82d68087012401b82d702b60af4421911d2012213c3fe88450f2e010c0fb81bd0c2236d20fbcbcb1be2425c88383e125064f646cf812d1a2a136c65a41bda2521e5c0d4887b011218445da80c31a9e33fc188906f079a00c419f4043809200dc0ad82bd10864474804884522521e5c0218ba91b9a4ab43ff936710f602bc678867308b6350a021c03700920b5c0ad82bd108a1e5c421911d00862f2c84b81bd10f6367c2118d66808700dc15e88452252210c88e81a90bc221ec0448043078a02c45bc81f71715010e894803701121e5c02484ed0f820f1c29186ab05f2010c04d8673173a0ef49bb42d7806e012416b85bd2a6a3874207c16711f50b5e01b82d710aa0364620840f0c2230ba207c0d9006e0af4421911d10f6302c6208845225202245fc828d07a6402461283f710921e0c0d385e10092108c5578c1b0a460ef49bb867305520bc41d780e1062e50d4230930717cd0b5ea9c803705ae02f406c82bd1882210c422911d0f2e44a4804877d0ffe30945fc83cd01610b5ea9c803700922f1c70e8c3d0e360b5c6f643a7883240f216bc3c309d2091c35c885105ae358a1c2cdcd05a340240b6883484cf34541d38d66837b345498a8b38834b0cd407ac2930041030e4068bb4817b2f3406c8b56816b0f340d483f906224a948458339017a0cd2026c36d123500de2dd8049009a100c01b87fb10460af41764037809200dc02682d1034a02d42ee874b01ea14341c280c30b220ecca2c87cf0fc9030e28685bb057a2124439940b0d524f64061850d04ce319c00a846f0dba0ddc47140f58b760af442291290e96103c07a85ab074e164207ac5bb057a2114894834328161aa407a81bd0a2e030a07ac5bb057a212443988430fc21f442ee93d90a2e106c882849b01e9103e2dd853e85a301342dd804905a21fec41182bd01690b460248037009a103c0d2874b016a1774168883308ce261c1e981a700e20a342008725081a440c1bd8d85192651942b882f704b602e2233c1a70e960a8c0fb840d06f60ddc6424431813e0aca168c5dd0e960b441c28af5002a440c1bb8d4b07c634ea1c2c5dd10650b463a58833070a0f8c88186bb05a10f8e39285790c5e12bc3b7940a870b0f7447a897885a3233458b42bd8bba17f207ac0f509e6114c1ee91f707061b74168862704650786434802081871a243ae40b9880215448f640b588060bb202bc3dd0035013601b85bb0092015c28c81a5009a02d417685dd0bf6211440b874b0a3216ec24d84bd281a1212026c0370e9600dc02b81a50ca617742dd85190bf6210c3f088470f1a02d420081a90e4a012429481e707a6013405c828d00e207846dd81c119420bdca0580c328ca4e4415e915483c300dc02b81a528161aa428c81e081871b0c35483d3035201c414686530bba17d4200872500924edc07091ed13b204940c38215063a01cc34e86ed05d6260417b8223279502e62dd85190bba17ec4229129102e02e46ab849b2b4a151c9ea871d070a02bc6978fd7280e14c46a840b98b7614642fd88430fc25034364404d8b76194c28c85dd0bf6210c3f088470f1a079c1e9840103521c94a0586a90d920f8c14680710d8a1b0c83782a30e4e0c5c08f862509364edc27980e108aa114c8f6815d02f20d740ff804d08621c746c889351941013686c8fcb009a02e4244805921ea030c87d44318bba15947eb8f091dc23a7479b43e38a32355c0f0c6850eb9015e02b8037009202d40a1874b03c10976096814d028e06640ae82b283c316ec2ee85fd108a44a444441a5816a079208ec16d036d015e01b85bb009207840d280b5081e0bb458585dd02da17f442188451092211c42787e3105644a4439878d0a2e1d2c592868525e61cb41bf8381070a015c26d8ac106e6066c1a8825d0dc1015e38e882f02da177446c85bb025a053c0cb8b1f0a6224148a786f10aa61f1c08e80570e1e127424f8430842f0f8c40241e1806e1c940d28311042e108c83789ab034e078210bc0370b76012405a814315d2013c55582170bea0fec28b8685282a1d72207c0b503cd0cfe3cb833e842f1d2c59241a5806e012405a81430bba2bec3a589171649) (ReplayFast.packedGroup 6 0x2d0465e863f0382375228bc5dd26562d32276c0371b3d13ae2f0836689d30a3c8f142418a86500412044c397264c9c66c44a5825a06e429884a487b3347c9f08bd2866f284c5ef42f3970640245ba421997be34ac9968b4c8087006c021821905e6404c3a58ad1238e2bda179c2190086006c1ee82f3066e0f5434d91f10e962c0458485b909190cde1ee833708161fcc88e887b0e962c22179c3dd0036174c20190130e96559433984c305da177427483d915c62a8c1d982f323ea02bc2dc940716810f662ee83dd0d7202f433883d924620ecc54b933d15a9130e00d874b202625942bf83d91632440c24fc7fb0a1a549a1ecc5e126aa19c445883b31046242456d42198086006c80988f50086086466583b30e96444c69e42198a46006c2e9872303520f443a595650ce61804422884f0f961ff41ec8cdb04320ecc9ef43d98ba6559433983e12525010e02183d909862b942758ad10ca6127c05a8ae689d716f4ac180890dc6228c4b28823057a056a261c5bd11da474a1ecc043076e16f400d84030a46558426184eb0ca601842ee849f0c0247e49bb8015108a0f641c6867306f613b428b93cf0baa0354a2585191a6a1614298898f0932518a28cc5830aba4c4a28bc725016a31b4104872121520c5441381e689db353405a8d3c89d7130c02185bd076e148cab0893f080606a466d8ccb0e4a10042fa81e7079e13ac0ad849f29723332275c9650d7e3332261c7810087010c58388f51a75010e00d84eb15ea0f742768b4d0986194c02185dd162e13a41b8910302da2a843fb8501a8961e348a144c387ba549420587fb104614040ad8601057a1474261890e8a0315fc487910889fb15fc17644ed8bc24d5433888b1076a54944118aa10ca625a49f28b3e89d713ac2fa88f5080606a40f383cf002a0dc41bd8d4b18f2225c25792cd0cde08fc36544eb91ea148c3678d7a89d316fc4dd44db92e225a46ae85831ad9130e2c18b2e897f23fc6d944bd9b86160c6e944a5a9ba138a24fc3710bba0f6c2a6449da53e182c8ba4485877a1c74a5b446f82de476422089c48147183405144678c8e1b94233934888372ffc20d8c1e82a700140a9446790be1c42231c56703311166070809f23d9115e3ce886288ab07dc08f441b83f62fa2207d28f25990eae0b784e10886129c010421b8766086a12bc3d70bae4b6412b434f87460c3e18a89c285e307ec648420d841a09fa16bc2811f8e1dd2168c3fb23ae424c3b7874885131274357867705121992152c0ef1fb1099e24d86b712b909062f2930883df146c0f7421ba5aa4d841a741f787ee08dca1241efa1f2161c82641bf851a0fdc4a54071834e0f4c03841b5a762078c29d8020809b51cc421401b80021d2c0de801b006e01240ad801f037e013459c86bf1be10136024815b006e006c0de801f037e16f415e8845109e44a43fe84e5036a00dc00d81bd0092056c00f804d037e05b42de82bd108e1e3442787fd09ca2c740e08b1d0a46326410482990b7a0af4423878d108a20ac26d812d029e065c6f580830a5214c42a9917d004d06fe2ee8dcd1b6a16f44fd83b7108a213c89487fd2a161fbc9ec86731a86323425282f709d506f6000874b0092216c2ee801b006e007c0de8d7f1b3e36242de83b7037d06f642d81ef02da0db40de87c50ff6208c0fb41bd90b654c40de8b1d057a211c3c6954f0b06378a0f7c2411b6906fe1d581ee837b37b46f88d8910c237aa00dc0010e96012400f8001009a086c00d82ed079e1c949f5933d006e385c15e8845109e44a43fe82670c5e12bc021940b05ca19649ad81bf2a161a1c0de4267809a086c00d933d1c2e012400f800105da0af44229129006e37c402181b4803700043a5801a80c7069c038831708c9006e00f821b009a000401b804902b6018c70b82bd108a213c89487fd00362522031c1f7108a213c89487fd00c6006e00d82671b3e141459c42678b7a542a00dc01b081a1d341bb82a311c5006e00d8d3323a6367a00dc37700360f7400a8aec80c707dc423878d108a44a4a0586a90bea069c1a18d892a6237c458e83bd036a1cc429183d327621be40318d4f00e20a8c18b8c99056608ce0ae893480c72124439878310861f842ee80f312261b7c4c5943509f6018c119421b803e07920fbc2bd0c02148ca9b41bf808611bc13341bda3a64f644008cd0836b022467f413788aa115c3dd404d803e079a021d40b095e196418881a907f61c94ac4401f8e9e000601b801f000237cc2d88037003e012470f80010ea61c8c6f98043009a2f3409b933d128a0af442787fd27b232dc2bc8554826f007c01b80011be636841bb883a809b00dc00f80491c3e00043a98df30b7e4e8c1da88450f2e06d484b812d10fe3682021cc430436225438d87191b422f3499e894480031d440248037003e387c0218dcf1c4a16f449081db1c4a16f415e8845225206fc68b88470f1a1e5c42187e302da17745298bcd12ea0d9c10192ad26ce01340968137015e19cc33f86751b424f4422d8cb71ad2070422c87090e1e0002021c751009200dc00f8e1f1c4a16f415e88450f2e44a40df8d170086310c0ed8bcd0406425c096863f1b41010e1e385bd057a211489488432246059c9cd804f054a0dfc6b480e10e660be4339809b07360bc45e6401f808606f400f80370092))) (q (ReplayFast.packedGroup 6 0x2d4488485e106ce30344218845224602c42bf8739017a301a153c5e10ea2304c1e281a7154e176c5f786532896035405e8145180e0fbc188833900620ab4153833503d23ff43ba41b38b7a178c1f285fd036633347db884483672d445c98789170d013657b8cdb0bb635ea021c1e5006f01340d98043006e34ca021c04d03662b94291804307e60b4469e85e1067e34ec2de95910bfe332c4228849078e076c329879710262e14ac680bd0da2080c9568d351a5a19cc09680af0b060114698842d010a31ac17e886a867f1d4402141b38086013416880010ea20f140d98af715ea16f419f8ad100c2076c0ad8a91057a02f442280b115cd0cfe3a88af50b7a0224451882303b62a4415e84a5041315fc0a141b383b61d441e281b30ca617741be88451092211c3cb912910261e3419f83c306ce05fc0588203255a4d9c17e812d015e19cc10484eb0b06011405e8d41085a021463643c39af602f405a8d4a867f2e5405e80b5170d06ce0d9837d108a1e5c9968cd90162210c422911d0f2e4cb466d8863199906ce0d98b9285a31d3c02142099a9a070463d41b3927e2dc2021c04d008634bc0d980371a9d06ce0d9833f15d2148c30081e7108e1e3417685dd15d21d2c6ab85db199e512c1f1812d1a7e0704637820905a10cfe574852300c2502c2bf874b199e523c3548d572a8a276a0d9cd590002178457485230c0221140d98b892656333c80990b11aad06ce57485230aaa0bb430088470f1a211441580bd1a7e175499e8d510b7206cc1e1833f2ac906ce0d993d318dd15562f08ae90a4601844b28ccf0cc256446ab85d32aca150e339919489d735140e08c72894b2bbc2758af687870c441fc8d570b7a17840d48ccf291e4cac1238b890ce60f3c2ea933d254a0f0c2528d5089c300dc6c442538dda0c72026c2530e9e0132251c6730a850136251804d0086094c0f382ff037a175406a944b03b6018442d85dd0bea1c940d4874b1b2216f429186bb0aaa1d7424c867309c2138c3e985588b1316445d144a384a6013402184a30e9e2bea251c04d0086094c25185888b23176c5b945898e961d3c66f8b9927b63642251c1db0e962bec66f926b1b2216f42918687094512fe2299522891b076c6c942ff83b62bea129c04d0086162412981db0ea2194c25f85bd057a210c422911d0f2e166c24693ab11fe03cc6d385830b220bfa129c043009a16243a882528b3309f44fb920a8b2314743008843223a029c24642ff97860bfa246c87b16110bfe6cb884b15f9094e02682ff097e0004021858904a6164424685988b3721ec5d245998b7a14342958601108a44a4289841904ee01a404892b5007e05bc339873326ce0f045b9459185fe013412980010086162424686330a1a14ac2c884d1007a547c048956902dd134634b927f0ebd123626885231612123454944d18b0218040ad8843108a4474894887b19da13445d242ff809a010c0ed858884a7010c026858903b600042cc82ff04a6223c191809700d23eec125808f0c16185401f869f092a05ba129c25300ba54122cccabd16c6240c62b44bf897e2c1a2c8cafd11fe365a2c4cafb11fe364a2bccb2b281514ee286853a8abb084419c4355927e2dd2026c3550e9e01322aac54d103e22a22a6c50f01e613e22a1c4990fa50d1ea8282531fde12221a1c0e1083901361aa8043009a079c1a1801b0d7614343ae872101aa512c339868c8687079c3a585f503520c042a683430a9a0c041e78543068e08fc44b947b25990d0e1a194bd0a851536592801d15ad150e28780f30ec201ec13e42d1868652f40b694d3032d01361aa85f505a2010c0268b0b1912143c07988c4868f33bc585826b1b750136021835506061d2c2a185550a9a17740f38ac1100e328400d816d0bfa1aeca25804d108e244c0968347293115562ee83030e96153429f454386aa0d0ca5e804306061d2c0ad86530bbe150c29f454d84520d0ca5e95008a87160404b95048a7f2b0462d85db19410136560816d0a1e03cc02688a889df13bc48244479046206c464435586aa010c223451f8a1e03cc4b588a8888f147c3a884468a3f111c28f801b164e174cab286730a4614ee35d875c8a3f006c22385d32aca19cc1f59292888f1d4c0ed844707d61b0447f8a972461111e223806103b62e0c551826b17bd111e0ed815b15462f7c2de82bd10921e0c28780f3118a2dbc35d9119022a244c5c1807b044e17621eccaa101122a3a1e1c5b3287d0dce3cb912906e638bc1778d2a86e716fc1e183670e661a1c68f4355808600041aa85bf06e61fb4467437386aa240c47f90130ea234221aac00107b212342ef85bf033e2d34593871d07860d9c33486bb0a1a44249bb8b4115c6210c42286730ca61f843f18797255a080c057812d0fa64f4431f8499159e2c647eb84f306e605b42b2835487b316fc454884910e61e0c42291290f2e210c3f088ff01e6143c48184ad0bbe147c32986bb286a192c98e84fb09f21d7436f80af09321284339862724be1f4c42e83d9088d147e2df8d2b07860d9c20282030e66192c68f80af025a19cc686843b0089146628f85fa8a2f020c28f8116891b0fac2df848c87b34e8c4228797035e4eac28c83d91bf60bf42bb44d18112145a10ccb4d0432148c2684519a74621143cb8203025a211c3c6958d1bf6) (q (ReplayFast.packedGroup 6 0x37485780df0746143438981d38d521d720bfc03d0e961f2418f804301ba501c0a7817f018a55748d181d306820dd414a80b683a725f4290417f829e1f241e883fd11e24e840bf834f067500f601e801a81bf256c32a800c80f31224904403d863e010c01e87790622079c1e2863f2116037c828403d863e010c1fe81a9007a10640f383cf009e4e8403c828d20260354a2582f728620cd43a98145279617d403882b312ae20c403a86c50cb901e618f8043007a10640f3804f079e0ff418280790bea075c0ec83a5281603fe1fe81a905b60b7ca18827b04220e8203cc03d08320c1418f804303ce4e843a9895b04b63db400682390baa559434a804f10b60f3c1fe85852786022c07f83a3062a0ccc17a85a5038601e426681d281ff0c140f393a1063e010c4ad825b1eda00340278585278607e423482390baa559434a868f0ce61c8c12883cf095a0ff40d483af0c620a0416d812d037203fc1fe81d90c0616a4245848709b903fe0ae94e30cba047c21e852f01fe08641e18b19238e2b5210ccb0b017a2c9a07fc5dd0a4618043ae8843108a2124423882f0f9620ac439878d0ada1b840cc819700fe03fc10783c31ff233ca107c6b71bf503fe2dc94d90aa64d24314906c807b0c7c021803d0e4a1d3c0f3804f03ae02e44d580fe83af1c941fe80f901f6182c173940a81ff0c7c021803d0e9e079c02780b91eda216c1e7874b01fe0ff40d4872501720ebc8f6940b06760b949c1827c81ff47b43a7815d079e0cec09683f500e60d1c2ee853f100e0af4423878d033254a41b88c93127e316201ec0ff007a158c2c2417f81f203ec00640ff863e010c07f80f901f605fc0ed93a107ea1d4c473863082ff00f418f804303ce108c3a88219015e03fc3528843223a075c07c80e107fa06a410783ad02fe13fc291859b0bf505fe35288490f06211489487970bba15bca1a83d906e61adc1f440ff863e010c1fe80ff03b617549d08f6d0ea655948098695079e00340bf8239011609f20bfc221298242a418740ff863e010c01e81e708461d4410c80af02fe0ff40d480ff041f1d441e28423041e1254046808b0926239c0b7828b2855083e1e2827d0bb2144c9f182390062083c473802106361c0a10cd429057a055642285ab05c6055405e8219047724fc5c1415586aa2ec207fc1e70ea20f14211856307fa16ec0ec859f0b5203fcab4913528c60cf4086871481ff41dc07a83a305260024a6080d728c500f62c8831f0086216c02781e70ea2194c0aa831f008603ec01681e7078a03fc01e829081ff0c7c021850d0a56073c01681e7078a025c2b789e501fe0ccc191415590b60c7c02183fd28fe05d40bd804f03ce0f142b980f50b3208ec0aa803d812200f4904415590b60c7c02183fd28fe05d402781e7038e17cc0d4851327c6083c93b811f0c4610740aa810d234219b40bf84d50a1a134484e86a70326406a07ad07701ea0e8c84545918b02216a2b7c5d30ade1644993825918cd03d607a90768c1b276483e818700e65412305d3a111810e96139934683a7074c1d2833a8c0708e404580788b5744a43cb8a970b560f62171c8450f2e210c88e85bf262a4ab467c90091a5503fe07d83fd03520ebc42b82e301fd02e61d18311017117ee55f9009159d176611d827c8b63174c97a85b11599174e5b6866916c116c63cb85b08b770f141fe81db13b242ac2a8c3a30aa116c699692f518cd16ae956908715c1166ea828323230a200c24b4591997619a4630456f959a2b1c12c8a8c852303ec07c83fd035209fc148827c87d32a5c8f5882d06fe2a547c58b1085230b8c10788d680eb01d42bc417f8526478a027c3fd0f564e8412d8f6d0839010e07b8043003e00dc0bf83e9009e4e6c89188430c021ea445885bd0ea21d3c291829082ff010c01b80f702fe158c0e0c8d50c7d05fe00d8043006e007c07b87510e9e0fcc2de82bd108a44a442187e3078a07043f68c2d02da022460193e516be05fc97a82fd060e085c5f643f3985602f462a41c1854e0af41f987ed108a211c6248c2d22521e34ac6808916be300c06a8ab903822fb417e86828ad702245fd455581122fca252c523162d0b4661882d1186d0f0e1b88791220503de42d84a50086007c3a8874f0afe0f0c1f480f7262d13be00e8c0289d724fc54544a58086007c01b87510e9e136c1f980610fda129460144db8afe0a9a252c7ed127e2ae21f9c7ed18a90f8e0448bea878716f42dc82cf1c5d0cfe3da8ab685a316e43f642a78b7a16e462341bda372143498f41b38ea22bd208dc53102ce16e42f181a10a1a17ec47e8843108a0e3c891882f0f1613bc8b9401f803e046c01b8c050e9e34f40d9856f1a7506ce3a8811b803e34bc0de811b1a7a06cc3088d3a8367007c8e390131995046e00f8037180a1d2c69d85bd076e499a058c7a12605007e01b80430ea21d3c153801f023616f42f185fd07ca02c46a681b301b2194a058c84510860f141f7831101623d3c5ca411b9af62e4c2df93b8803f007c3a8811b0b7a178c2fe83e5108e1e3416886532896059c06c812d032e2bdc6a680810ad50b462f185bd0bfa210c891804d113e057496f8ae70bb6333208dc5e30ea235ec57a811b1086242426d8d6d0afe35ca08dd123141a352c1f7811a854f1d3c60a801f0ea2304c2de83c5054e) (ReplayFast.packedGroup 6 0x1e0c0e9887306d60eaa0e9c74f015e145c2c18de6826f512c9d8814704b624f4414940b0ce6074a089c0eb0e9e48043a582ed0bba006c0118b2504320ef4a2593b10a1a4ddc0a3825b0ce624f441440eb8e9e48043a582ed0bba006c01185d10bea069c39281130432143c09b95910b7a284c66783c51086212467e87e10f0621cc07541138e9e48043a582ed0bba006c01185d10bea069c18f944b01aa051c0898523026e0ef49bb867311a20eaa09bc5230bba1d3c3928d5701e61aec3008761088e210c424808310ee1f843c18de701d710ec07541138bba2c9457485bd077a1aec286910926ee210c33987e10fa6126427983ab08a61042011c74f05da48043a5874f2a8a17742fe88470f1a212443988430fc2211420e85f5063e006c291834107120a2c1718531144e341c49881f1027e1bd437e8ca10226126425384310a4617742fa837505b64c1c1f486a9060e057401186dd09f213cc3ac867901ce04da1c4c4010e4a0f4ca2580d5051a21a40ac804707110d063a7801b0baa069c1a0828b05c604fc21e43418e9e177400d85d50a4655142fe884910e61e0c42187e1034e0c7c392944b01aa04b421e83bd05c64ddc6a8867301e603ac35d84f9068212e221ec5230e9e55142ee85fd109221cc3c188451056210c3f087251bf2355c2988553085a03aa089c74f0e96177400d95450bfa211c3c6884910e61e0c422882b1bf204fc2a9842d022610c608e8dba8227175429183750d521b7433984e301a2044a20ecb2505c62c7a1b4c5cf13361aec07580af06d210ec2d384991101044e05780cb08b2044a208c43b16350ffe05780d101960d0c08943f5800a0fce2868ad30bbe564458343e9862e10c21f1c2fb046e507484e43d1851a0f1c22d93510b1903ae35d899b06d21b7405784990ce6521c2da407d80fa03ac3b043598fa61aec48e411181e204441ac43b5939a0ed21b9c3732636145a1e2c0830a3d0f0e9348f5103850ed62ee8518875b1e643c688da8757160c98943a580ce060a158c2b10b2d0e4e6c38a0d18450b761bb82dc86eb17d496643738b7214621b4c5df0a9906fe2e683aa80c70f4c03141ab835606fa1aac1a90aad0d4e00f8d3881ef0c7c07b42538252094a1a7c0cd09d10d2e2dc876a868f0bdc3a04201835208021a0c4cf0ab107c62dc87de82eb05d40f8433d839e219219dd3b915c50cd62ed8da486670ca4193929686371624549431590c630aa16ec5e105b90c3e1a987be85cf30840fd8bea85c712c44b442df8cd22d3216ec3e10dd10b6e1ff92ec856f0e5c0e1429589de3052148c08918a90a2e6fc86691a01099e5d89071175509363348de681bf037c533423987f60da2110cb9b15fa4cb4670421995ae19a459241ed9706176c5ef41d78a4616fc1da9560838335bc47a8dfa835b4c9c68f41a5974a40245cb4181a012443c3e2417f8a460d2a0aac9e7260e0d941b182b7048a0e5c4c494a1023d0076703801d1a11054643d8180829f0f9c1334043a252053c3ff8042829f02245d84149985631548048c4c823707340e140df8e3e07b206bc5db17a101e60d684c080872c5c252932519f1001600281e500f20c7c2118042818b3f6c0ce4079800a079403c80df10b6035c00280c50b7a0af41f288452252022408d933d01622b5208dc1c1023633ca062c07901be216c06b80c502921514a03933d0b0602bc0a78601108621248918783141a12f42088b16829f148c28e8b2e8293059c0a485b9121e148c30088432246227c3a78e2e8293001406c83e503821d3c6f040df80f2035c062831f00861d3c2bf817701be16f41f28669101d037e06f85b9121e041471740df87ca4ee46f040d7800a079403c80c5000a035c2de80df10b60af44218845223a44a404481c10aaa40243a78c0281bf16f4002831f00861d3c2bf817701be300c5528bf301ff148c22e40df81be24fcaba40df8112228c41185db1121035e00280df03821d3c06b40df800a2adc291831f00861d3c0bb84db18aa117461540d787e63132062c751000a079205cc3e317c102de16e824311c901e60ef8005800a006a01ec6850725001618f8043000a108c9f3803c800b006c062803d063e010c00283cf03b6053c9d08079060a0cec06f833d074609cc38980ff0ea501e618f8043007a031400293a10afe076c4ad90af04b602e43a9400583ce10640f3803d063e010c1e2814900f200f41e2831f008605240a8857f10b600143a780c501ae05fc1d185a9016e45b48ba87d3015e17740aa86010bfa148c54b417f82a20ff412d80d70aa20aca06bc15107fa06a42ae828b06760ce434f83350526035c01087d3288a16a436382b3227a1762002c03d063e010c1e2814900f200120a8c44302a253c407ac5830a5640ca03cc3c507fa06a4188824d0c7e0ce484581a4800b143418f804307fa0f1401e81490afe1d3c300884502fe0e8c07a800504b602dc8b6834e800b00140a889d900f2160c29589e481eb0c541d1814907fa075c12d80b705d603d48b681892ad252920ebc44302a253c4022417f863e010c01e83c5029215fc06294612982422c2d884410c1a0acc2c1852b1351031601e874b0f921d4418f804307fa05fc182834103ae03140f391a3280e053c8579247067a0e8c8ce41d7807a1d440bf830506821f24339831f0086))))) (q (q (q (ReplayFast.packedGroup 6 0x194c3cb88f7098503de00e81ad02a22e4c2de801f006e0ef40de8a13108a44a4399867303a22e34287802301ee1b342c1852b083249120dec2190b7e06f42f0801f106e00da10cc151003a2a420dec023003a2bda0d6c75101ed054600f81db01ef007c01b80f7037a24bc3fa87970a8206b401187f3223a05420dec1ad003a007c01b8b890b7e15043cb884511522ba20d9c3b105b906b60d680f7004600740d985230c02212443986b70dba19cc4f0875283672ba48e38ad0835b008c4a8800081ef008c00e801f006e35641bb801515ed02a6422884f0f2e1ff42a0892f176e07445de401d8852007203ec57f10b5007600f803700fa1cac0e881bd003a02a4329815b01ee1af43958023066e212407987830c9615f45e240f7804606b45e940a983a2008c4df821917a5007600f81db037a007c01b807d077a16f439580230152194c07b801c815306f4291807d003e00dc0e8822f077a16f439580230002177415e81b3108602a400e87e11d224ddc06a84a2845f008c6fd83dd127e148c68f91f90ca5070601182df0ca62b8a03ec01f00fa076c011803703822f7c0f4c5bf03d1086629180230002177430080f30d76210c98e875d0fc202bc339835883831d4403ec1e700fa13f403e81bd003e00dc01181c1003e00dc28287230bba008c000801f0352148c05486bb0c024c743ae844710862124057867310ee1f843c187d30b520da203ec07d03cd044e09f811280fb06f400f8037004601f40e0c5051c0d01f600f8037063e008c0e086cd00fa194c12b83010046148c3008849109e1e0c3fe80571a121aec29d899b0536418203ec023000214c4809802300fa16e42828dfa80fb008c15e88451092211c42787cb105621cc3c687fd00ae37ec684813f0226154c291828307721bd403e89e10ce602cc14f86dd06661abc35a819903ef058c11741bd837a008c00f803715462a5c0f4c5410f2e10e20dec1bd03b6007a0dec023164e007c01b849f00ad06ce1ee894c81ef177c1ee888a81d72d744df8c4c809b008c2df85b917a5007e075804d003e194c07b85e1104a06cc5f785db182506ce011884b0b7a0cfa09bc419214503de00f8653009a008c412829518a9007e07b801b01d6148c02680230bba04dc47f801f137e05045a88601180e2114423884f22521e343fe842f18120f241f781b3182616f41de85db0e662fbc33980d5289604b40a388db17c60bf49f981e9074606f20d9c01f0046148c300884f0ffa10bc0d94137809a008c09b8005184504de0268023182a03dc00d80eb0a4626fc5af8601108a211c42787dd22521e343fe842f186e0f2409b8c55052216f41de8733180619cc06a944b025a051c46d8bed05fa4fcc16181e907460e7c0fc81bd27e230b20dec23d06c104de2918601109221cc3c188430fc2008c4df8b5f034e158c39185f706d103de0758523009a04dc32980f711fe007c6068bef0b72195c604875103a2304a07bc13701ee03ac291804d0046312461181d10c02315442787fd085e22ea09bc00501d6013409b81bd054e212c00f8c1305c630320dec04d01d6006c09b8523202623fc6068bef0b72195c0d9c751181104de2ee8023182a312461185b905c604dc168875118a904de0118607119503ae02680232aea2a9c2138ab8809b013408280ea809b04dc00f85e3004606f43298cdb009a0ee42249127036506f609b802301d606f46bd85bd016106f609b802301d6148c14581b38ea2356209bc0eb12b21e9c3b380ef0bc654b4291858b1d2103ae01181bd15ee06cc3298ad101d616f48e381368367007c07585bd112a04de0d98ae881d7274c011c0050c761d2c126821900461d3c09b926b06820d2c07582ed086e0fcc0fb85bd127e177c44583db138233720fbc219086e1d2c1268023002a0dc44e08d8481d704dc3a58023049a006c10c81a70baa0d041a5850d0c02213c3fe93d90e9e49aca2c88430bba158c2fa872508160e341c783350b7a564466e8c5701d60b6c0fb8ce5062e090219ac24d00461d2c3a7813724d6006c10c81a70baa0d041a5850d0c02213c3fe840b071e0e342ee836b27b2516442185630bea1c946758d85190a03ac16d8335062e0c642dc824086d72c1cac88ad286972aa45f8893f18410d06011824d0e961d3c93585e327ee0fd2145c3df085504de10c874f0036079428681370712549c43b424d8e9e079c011874f0e9636441458c1904322bec126866919be284c42488730a4604dc1c4428b838a4802126c74f0046138210cc023006e4802011c0230c75074e1a780a12955044e2dc89690a6224da075c3750a721aa41d0844110120932011c02300930ddc24f840c8047008c2bf92010e96008c030874f04320124aa2828b01d607443a7852328161aa42b1874b08021cec683813f0bbe22a41dc875d03e22114424884719421f743c188730f1a184c1ff86df1b760c241b681b706962644198815d0536119c4858fc081d71d3c030828b043207443a795451aae0f142c08de68047008c3a782ed0bba480400d80eb0226148c09b81d3077a176c5099377109219cc409824d085a10ec25f8cfc849b0eac0dc867b0b0616bc295954083a748043a5874f05da008c00d80eb0226148c09b8d070c02212440981d3085a10ec25f824c83a748043a580230036044c29186011092) (ReplayFast.packedGroup 6 0x1c00280a70126209404e40a7800e001457d8751160d02760828c208127001c00280231b2602263a88db2809303e47b640078092001a019c01d260e00140118254800f001c1de81d10b7a022404e80930bc2008c000801d0bfa091c422867322521c14019885b03b602c42bf856a806700cc00e80230002027400383bd0126091c33987050bc216f42fe88452252210c89181410d42076c2aa4033800e0ef42de80930bc217f44229129003a008c000809d048e19cc38280b310b6029c2bf8032814f027401180010166216c0498089000e074400e83bd048e16f42f085fd108a44a43988843223a448c1e483f103420fb416c889f25f24e3c1ca8f4f107a029c06f80e901c6057c3268663062e02dc2a4810e816702740498089000e00740118001077a091c33987050b7a17842fe88452252210c89186a10066160c2ed801d0046000404e8007012617842de85fd108a44a41de82470ce61c14044884322461a840ed8731108e1e3439583c90baa00145fb808302d2057498383c30172025c1bc88db065a3dc2019c1d103b615aa003c089013a024c291860110864474003875103b6041418a40078112148c3008843006602741e48093000a008c000801d03b61d4407d8007014e12ec0d680b281f702743a8801d004600040ed85230126001442d8037086a02cc17d93071c725482059cc01297e2fac17381bd1106009a053d11d2246175416c889f25f203840ae86a91eda18840f1812b023500ce04e81db0166022404985230c02210c88e803301f60c52019c0890a46180401980070166027404985e1004600042ea8005003a12ec07d8c47054e04fc0f88beb2b020beca9080a70ce646d491b863309c503ee3a8809c814f211c3c682fb260e08dc0ae943b04e900ce059809310b605040198c27014e30aa019c089013a02cc049885b0282148c00e8023000200143008843223a03ec07f85e105961d4462382a7027e044c01981f12b021bf437a870b17d619e417d9307046e20642b4924b202d03fe04e8751180103ee0119013006e0522059c089012602c61f693208113027404980230002007405983bd048e19cc38281db0bc216f42fe88452252022405840b3813a076c04e80930ea22adc28683868163008c19d8aa4813b008c04e872b0ea5027604980b1013a02cc0a88dbb0a4647a443140b3813a02c404980b31b76551407f40b3812624e422740a78b720e1204ec0b1012602cc04e885b0a4603ec0828c35235603842be80a71bcd03ee0118001003a25540f291ab01f603e40bf409d816602c404985e10046000400e8151144e148c21a8601186a210c4248847223a1f843c188730f1a1adc8b2870b0e0e0554650808111b624d4a1a8171027a04c40b58567013a1d7436f84f30eb6189c250881482ab0fdc2ea8237003e0d84068814d056d054604983d7079a47c2059c1e50162008c3a98093003a008c00086a5108e1e34002901304ae02cc09688db13c219cc0a88595193502ce00e80230002404c1fb85d50b4e0344065809f13c21a54983830502aa26d41b140b1816201f4059809316162c7c1f385b90d6e48c2059c0b1003a02cc0f2417f83c604ac12d40b387ee008c00085d5164a050c8d5817d02a902c604981411616008c0008005003a02c40598b2520262b5c12b8955003e2b0407bc3052b0d02ce0498aab0a1a10d2058c0050046000400e80b1163e25a442287cb0fba2c94809825713c22b5c339882102a22b02058c093004602c46188167041e41ca058c0930b7203645554093816616f407b809302fe02c432981db0bbe176c0118cfb07ca300a058c3bd0b7a177415e884522521ccc33985db003a008c000870503b602c20bfc09301ee02cc2de80231632008c1f284b6812703dc05981d1012605fc333865303b615fc0118d1f0e6e176a0bfc5bd000a008c000801d0ac6177401b81db0bb602c601180b1180505a604183b502c30cac0cb40938e5607042de80050046000400e8563057a00dc422809315c503de059802301ee36f41b68b2702c216f401180010bba0af40b6817f108e140468440f7804602cc0e88dfb077a2c9c07b81618ca624fc68440f780462c9c29185bd000a000400e85dd02fe4ddc684867307a60a340f280d5058e0a8c02583aa816703dc0598523004605843a88de10eae4c7c50641618792008c00085d5000a00743a881610ca6216c69581db097631540b48e2f035a33241e19389037b0de404081fb1ee106b601182fb101654848b69175236a48dc3e941698bc600741f88023121207c44218cc9224624b20b0c0230c02210c89181db26063152059c0f7004600047039013145e342429183b9035a36f41b68309037a216c2bf8dfb027e180442288470f961f743c68331065e06dc37a816902c22784339875d01661ab435981fc837b008c6de800502da1804423878d073106b60118523003a06b442d81e50bbe15fc3098dfb03e2328a0d6c3d70046148c000801d2026342430088450f961f748a48c37035a37ec4aa91f10ce6208400f8ca2835b148c2ee802300020074809800504ae07c46518151846e09ec01c801e81ef008c4a98b26806f0fdc1e981a7051a1c9ca2580d505f2116c15f863d0062011c4e1822310d21184983401f80162074983401d803e00dc00e8151035a06f407b89bf0a82)) (q (ReplayFast.packedGroup 6 0x106a019c0012a21008e1e9823503fe0afa00ac001160a00545a4401d87620c3a00dc0011185000e0008002802b41c459e400580020bc467b4001800a0002003c2a9014d0006030804d0002010c01180db0bc200cc2de801b002a001c00e852327b617fc3688ce3108a212433987970f06204c10192ad025a02bc022842d0876088404180850906315c36982fb0c9620b4070952119b90186000804300c200ca011c0010066010c395801500c20fca000c04d0bc200cc02185bd0e560054003801d00462a4c18d85230ca600049cc85ff017a2d4c4248b9703521e0c04c404d8066010c00a800700462c245d293db00c233b2021c015000e007402185bf006601342f0807d160e13b4291932b0bfe33ac424865327321e0c05e8c211b0a06a4059823101c250d47f38c84809b00cc00a80230111006e04e804d0b7a006c2f08015000e17f442287970406024c03081bb26560d9c6724093813a013400d85e1002a0d9c049409d809a16f4395801b0bc20054003801d00462a4c18d85230ca617fc4218849223a1e0c0d2861117324e645a981a900020266059823101c250d47f38b6281272c040eb8d8a809b010c2df801b0bc2005401185fd1086211488e87970002024c80985bf003617842fe88450f2e210c88e801501324cac0268ce481332b4c1778b0081273694026c67d1f15010e00a800700fa2e8a00dc015000e008c5848da7174a148c00d82591b65006e01180151612148c003804d174a000414e901319d9005604c85e10126005403e80b1002a01f400d8099013a16f41de85e10bfa21144248783108644741238033000e008c8048a950152010c17940a9800e02a42c18ba6815319cc00e845b015e145a04ec007176202f40584099802a01f400d8099000e008c5d98aa317be0db404e8653047502762de8023000e05b41da85831789006e00a807d003602664df80b080c3007432982f9078e23bc9d1401b80fa005400d809d0161006e0118033002a01f405485e100c20ef4123801b0b7a17f442291290132000439888470f1a007417d80b9297e0de404088db065a160c04b8f70813b00cc03083bd002a01f40548247003616f42f085fd108a44a404c80d9013a008c0008731108e1e3405b94bf01720de446d832d20ad02e6003893f16c102de7f3801c813b001c2758b4e8133001c1ec401b8ce6001c00e809900350186003855f002a01f401980a900c2008c0038001003a077c7f38b8116da52fcac340618046001c000801d00c20a341e38099013a4d4434c86930166273c0f9833d06c902ce14683c7139e09144ab80988153001c0118bdf077a02a4058c57f02b502a6003802317be16f40008aa3003a177415e884522521ccc33981ed01330aa404c409d800e2a840588b5c8133029c0ef4015813a1784049800700fa50a404e85e10bfa21148948843223a005413390090ca602cc00394290bc217f4421911d2012026432983e7272e0c24423878d108a1f7400e894f15422e0409f836d0772236c062832f16da01ec0fc82fb04fd026600380a8802b001c03e9429013a17842fe88450f2e150404e85e1000e01f400a8653013202ce0598a9a813301f400a815b000e50a404e81b30bc217f4423878d108a44a400e894f15422ef409f88db16da432c3098884802b001c03e9429013a06cc04c85e10bfa210c891801b003a00545db8a9b17a21a841de824716b219cc46f80a70167035c5bd40a783520fdc14683c708b60ebc06980cd062e096c4db8020802b158c00394290bc217f4423878d1086448c00e894f15422ef4350813f01d6236c7f38014813b01f40f4800700462f4c0e88bde812716fc41b407d8ea200ce00381e6802b001c5b482e316d9001e059807d013a00540538007000a02f401991c719b900ce0538033013a00541f080b30126001c0028023000200742918601109e1ff49ec928302aa315a053c033013a00541f080b30126001c00280230002194c80980bd014e18446c240a7a762007401180012896051c12d804903c60a341fe82430a460bd430086a91366210a019c007000a029c0198ad2814f00548e3809c8067001c0028015013a008c00090130c222c1a00ac007000a008c584809d01660074000809300920df400a884f03aa0dec3fe8c87054633b449f8db312aa027c019409d816601f404981db014e02f4059809d0bc2001c0028d7d0a4618044248873016e337c2ed8d9107ae47c435b918a816f02cc053809d000a001c29186011086447400e80230002024c024901301aa512c9d88d91028e027c15992af0b520dfc48c87d2814f024c0038005014d02ce05c80b3096602da05cc0b70166007401180010126012400385d5000a369c1be80150b72210c42781d506f61ff464382a30c2633b442d893f250617742988db3071a0e3c12b87c7093202346cb83490a564c2c1b9408d846e09ec9e1808d013e543c01040b78166001c002802316122c042dc88b88167024c0ed80230ea600140038d8b0b72024c1c280a78046123204ec093000e001417f4093aa2a024c00380050046000400e809d0166178409a80a68167027404985bd000e00140118001003a308c6c985e30a4627f42ff8ced1086018489180370725029e60c85db17e2194c03080bd006e305a04ec0930b7a001c002802316124ee45544093aa2a) (q (ReplayFast.packedGroup 6 0x1e34a48812b0376075ca1a80e1046708cc8f641bb8a220a741bb840d0ff221cc3a987f32246524409583750d521b7433986c50d8608dc16d8455072e285412081bb00160b844fb41bb846e0a64339829d07861d4c16d9055062e187c983841f074204ac0f38179127a01240e68213088a023498940c18d460f0c86940bb81760d9c06081a4817702fc05d81ba887b0dc41bb83488873096414e830f12520cf221bc437026a0fac089443787c20f74074441187a6531a1f9c3770a6a4f5419840d781ae0ddc14841f78a361ae4285414da78e24a41a540f788220bfa07ac13b04cd03b69aa838881cf09640e8830f278e0a72030c1e706d6000c12c829907e604d421c80e101ce03b43a591ab05da47b40bc817306d60a740308861127a0734187814d088603d2076c36b0006096419e80ed053a24a418780f70106160c14840f781ce10e407091ed01da0dac0018259067a0a74494830f0afe03dc1b685111f22065e2c1852a81ef27642c193dc81db1d2c073c36b03ce1d4c08980e7067a24e47df40e782261adc14c81e706d6000c3a9825707e604d428880e7087a10da073c43901c246ac17681130bd61adc14c81e706d6000c3a9825701ce03b41f981350a2202bc08380bf0b4e0a5409680f7052214ac229802705361b744368871223a1f843c6881122ca13cc0cb848108fe191c38384a103ed03de024829906d6000c3a9825704b2023407b81e888730fcc09a836b0a22079c0018299088250d408a81e900f6111c3a9811304ae10e445f833c88731adc431911d0871111e1b58395281a4952220c4410d521adca05811288831e1c43c836b0a22079c92a86dd12720a7221ec1e70f0e21e41b5851112650fce1b5826b26620fca21cc86d126510de999811703d201ec45f443588e651a2102c4350d2e081443a44358d2e10d423c846b1f4110d67ce847321bd0e461ea869112bd0e0604f936b004101de1c8838100ee0b52218c36d049910be14580e305e20504122442d90c60cf2215c6b703810eb609c83ad04051086082824c868b09541a28266879719cc12384210d0e05441e58a088853218c213c74f01d510861b38689048d10763a881508837076c14f838d02ca1d3c47d80ea88230dfc1ac892906a5015602a832e87eb0544342836687a3151c3f893d482b31fd43fb91290f1a0664096944b0b4e0d9ca02815080130fcc0f381e500060a7412c83f5067a04fc1e981590012033c2d380470a221adc1e88135051a119416381e90ce6236c36e88730f1d0fd60a083f282b314c42a2829d000609640f281e70bca14441fa8135202606ac14a852902b211942e0849b1d3e3a840f4859d0f26236a1fac29d03ce0f441f9c39502250f4628885e5127243e20c5c3f92356062c4b042ad83be0a7c00182a9051a0fc417c83c7034e0354a2589970e0a0afc31e812d02560ab40fc804704460ef418383d1057a0db419787db223a1d3c1f6c3ed021d0f460ef83c705fa0a34a3783f101aa512c01b83d10976176412f858301210fb61f3809c87d30f0c35190b48423084421040998236026406b43e5876e101a000c00127dd0f7e00093a487b3000444343cd800218e2036c00100d90f160009502878700042d643b580024cfa1cfc0010fad0e660009432872b00048c44393800229da1c7c00111d50e360008b148713000457943878002335a1c2c00118210dfe0008d7686fb0004710437380022f6a1b5c00116450da60008a4886cf000459b4359800235221a5c001175d0d260008d82868300046e5433f8002370219ec0011b710cee0008ddc866f00046ef433580023832199c00116790cc60008e1486370004622431580023742187c0011bed0bfe0008d6a85f7000471542f3800238b2178c0011a410bbe0008e0e85cf00045ea42e3800237f216fc0011c610b760008c3885b300045ad42d1800230fa15ec00118510aa60008c1e854f0004619429f80022ad214ec0011c050a560008dee852300046f2428b800233a213cc0011b3909d60008b0484cf00046d142598002363a12ac0011b5d09360008db0848f000456f4245800233da120c0011a4d08ee0008bfe845f000468942218002341210cc0011a35083e0008c8283fb000463b41f3800231920f8c00117d107b60008c9083d3000464f41d7800233120eac00116fd07460008bba838300045ee41bd80022f020ddc001179106ce0008ba0835b00045e741a580022a7a0bfc001198d05c60008cb882d700045b54169800232ca0afc001159505560008caa82a300045a441498002359209ec001172104d60008d5482570004628411b80023842089c0011c09043e0008c5281ff000471140fb800238da075c001169503a60008d7881c7000469440df8002384a06dc0011c1103660008b2c81af00046ca40d38002356a066c0011a1503161df89b08143506417b80a125de02da05ece73012102e611b827c8143028415182f70c3a029491b40a185ee187411b80a124764db41058278816f0a34a51915c81631724281849b09e615942ce40a98002312c62994c91821027600092af18a502660008bc1278e3832049c0011b52307ca768d82810b00040424089800236c486b8e36810b33a469390711a3501f695788b30ffa4ea2030c0011a0a1d14701404d82163fc2022c0011a0a54646c740438002) (ReplayFast.packedGroup 6 0x17ac06140d1814e0792066c0a703ca033412380a706d609d41bb80d10df60ccc4c381570fe6162c2c387e10afe050c069c0d30b060072069c4530a122662068c687014e0dac13a83772282485a066c74b02a1029e10483ef0276076c14f8275014e17443a8841902a21d3c07582cf071220f444c93d506ce1adc890907301c205740b38f6d10b612ec1b188f900b5029e20c82090276076c14f874f0ea203ac2f780151132447441e80ec80b7078c02d40998826105c1d7400583f202640f88003041e0014192832903e60f1c3a7875106da05fc0eb949703da10640fe83ef051a10fc16088990e8d02660ed8099041e0c9c1948751046502660ed81a4800b083c14c809906da001204cc20f06520c8404c874f02fd02660f881a1041e0ee42f7844d083207f410783b90ea220f49be81d6805b11f423990ce803b0074016829080bf500ca44402d81b2017c0de8003079a04e43a8811b0132080c9ed834d05921e5406680db0ce61d3c88e80df005a218c19f402d805a017c0ef857f014e0bbca6480d280bf017c0ed80d905ba1d3c08280de80bf0a4400ec3cd003a545c06f401d8806079406c805f067e1d2c08d83cd0806000c2478335076251643fb878d0ff221cc06b80d10afe0bb4288816d0e0224aca0582530d520074a3e819509be1b7a068c0d900be0cfc1ed874b0236004c06d83cd0806000c9e783b128b21fe443987f50fba1c7418480d7045a03341e9944b01aa04b4288832f01e61aec15886dd03f20a04954405f8496100c06c800301ae0f3420687f30fea1fe489187e1225221cc3a5811b27aa036c02f85390445017e125874b0236100c06c8253079a000c9e780d7081a1fd489493d501b61f743e587f32246035406880cd045a1a1c069805f02aa007ca4882dc8447100c06c852b0a22524416e8375018e1aa417686dd0bca19cc23787d30d8a126411180d284a703641e6840300064f3c06b840d0fea44a49ea80db0f9604b4a2580cd0d0e485c196852b0a220a8401380af0c6640ca125c3cd066a123c3a5811a8447144496140f581ea0dec1bc825881eb07a41bb820e8003000407a81b2842319bc37741638a220fa2098c163061604c429987588413106c09d40a5814a10920d2c0030277079c09d81a5041209d43a780eb0bd61074211838926aa22ac20c8576841308241c681a5083a18143ca911d085108260f3813b03be06943a780eb0bd61d440a88419041222ac9aa8389084609d409c82c90ce6001c1fa42098f2e15dc3028274827704ec0a887510276054410482468277091c0d2813b071208443a780eb0bd640549aa4211834a172c486836a8277091c34381a50276088c13a81e704220b22111c1df048e04ec34381a5077e18ec07587ff1132228488e87cd227e4abc1b5838b0e2e3f9c0af42098e96082209dc38d027608561ed83e7084e0daa104c0eb238e0daa09dc38d034a091c09d80eb0e9605442e595830e9e0daa09dc247034a04ec06e815082771a1c3ff82c9113204ec88e833320120822108c12d0c7d00f62e3803d0fe250120e8c295076209e2002c005069106ae07880f30709067e7f881cf207905ee0798134829f08ec0ed81d4817f0aa40ed81b2817702ec05f81db05a104a619788c703290486105827a81630fe41b28361039e187a056c3cf034e0c441fd8897133e1dd41b1865905ca19bc039824b04220ce2010c09f06be0082004c009001e1cac1ca400980c20884007901302260a54058806104420dac0078003001214a40944009801e00244f040ab82820cf2004c6730012073c030822106d60a5428d8113001e0d541fe8529015605f47df833c81570a3446e82eb05ee0ad40f4907d015500261b582950a36044c09080610442003c1ea872b07fa14a42f586b7093602c42eb826500060964094825b056651fc2d482e3015a0504004833d061e119412191f103d2088c3398379004e1b7484a886d10e20cb488e87e10f1a1cf423184f2825309641b582950a3600e42b881e906f202047c840b186d6074405881258006269412c40b1833e1adc2f5871f06d61e543cf911d0fc2218c39e93b7067a02c407091ab05c504860308221001e1c8c1fe81ab28ca0cf412c81210bea17cc089814105c504861fe80610442003c1aa812503b203840d5833d20260a540a7874b0225003e030822106d606a414e84490ea61c942fa919703a20f4c038800304b2003c09081292896070c2da8295015e12641e8400f80c2088414e919703a20dac3a98071060e000c12c844f0bea0acc0308221053a465c0e8836b0ea601c4183800304b2113c22483bd07a614442fa872507fa06a40e787490d861164007817b02f2019c2a8833d04a6085417b836d0b6a26041118a01095613249e544598d520a7413189150529113e2b893b103d20c3c1bc90828893167c1b584490ba217540018447852a1d4c14e825908720ef41fd84468893000c0e8829d069a039c2e68294888f0a741b58753282a43ba220c44105151116154837903e1110e85e86d5217d1106343825485cb0b943ba441f855241cc126423383ae50440b5401b853a0dec00d812b0bda0a742db815080370a741bd8151003602043a98511081a0954a3a87f701c21e3411942e1827e236a0ddc1bb000609520ddc511053a1d4c1bb840d0fe61fe43fb91230f06)))) (q (q (ReplayFast.packedGroup 6 0xbdc30e823713ee002a092cff100f606440c9827d1fb2466c7e8411b887a0cf41b6825882130db41bc81ec812b00541a4406987ee0a34739403f82e20c6c86582f280570924006402780d200fc01384951ede124482c802b20be18ac245905b012a12b42288144812b14a40134069807e009c24a8f6f1372417a013c0270a22003201fd05f007e3dbc094905b024a00fc82f8f6f0212009c0a190590252416c4c98ec700d2131c26784d3031a45348074069a0be00fc7b7814320b249ec0aa403fa0ae417c034803f004d01a682f806920b2046c099905a80d322d4817809500d209dc441413380d60254092d5b1205d02560c792c5201d00fe099812520b2416c01f806b012a49fc13b4155831a403a0a9c07d017d023e047907d290218820a8d0c505fd052e3b4840c828f11a42ad414588d2484a00ec65f0039050e23d801c8277145400e413388ee0072094c47500390496238801c823711b400e410988fa007201bc423006d00861fc802081db525409240eb87f20e02016c39d0059037e28d84a881b70fdc25a40d787f221aa02bc347233100b64d38550804b00440a9400f8afe003c006920128161aa4200874b002a1d3c0f3802d23da46ac21e840d0fea1fe43fb91290f0621cc3c685110dba035c0068025249600ec02b85810a55035e1ff853d078500960ae81e7035e003406b83d30786021425683450d0e006c17d813f13223f4c7d880250329035e339800d0a2246ac0f381c30b46175429483c300ae3ffc0ba80ab01e615c407b402d8e9e079c90084012816003c00a81cf01ae00b421e836503ea0d8c0c5884d056d00b690080e1001e0034288802d28e9036627d859309ed00b62c084f1003a14ac01640d78be216842bd858109e1034e07a843d06ee02840dd926b21de09e2007c74b002a17c43a7863b0afe10e422381e5001e01840c5944b044103460b8848f041d033600d81d68183007428485250181030e14683c707e20eba041c083003902b69228443248a1b5c36c90c0809b42740268f7e80af280402b836f1f5d02ae03391df09124f2a053c18500da410a04dc39b291a0b0203ec0ab014e01f48cb8003015a0fac04d824c815b000c0d7875104aa077c00181af03520d4c1a68279016608c446983648157465c03e800306920f9c04340a780060a2c8cb93db0ea2095203ec00300fa09543a8919680fb000c03e835301360934001834d04f21ae40d78511255e03cc8ca84051fee22ac33980af09321e5c3e980010405026e3a7919680fb000c8cb841900fa0f1c04d88ab255e021e3a7824c80fb000c9ed828a80f307540f9828b075a0902016c435005a433202bc10b02123d6a027d09d1f7204240cf4031810e0072014c25905c602ac0894019892e081400e401580060036014836b003204ec00a83cf034e4cf4199800d0e4a225c3a5862f095e054405680730b8600c40a58145249e08d40998247121a0e2201ec3dd0fcd00c600a813b00320f3c952400d80520794014836b01d600341c48015003202d429b8246801b005400c831102760f3c8458015003204ec1e78311067200c403c83f7001a090c8eb40298276076c14f802910b61d3c0758015003205dc96f838902ba247a014c13b03b6158c00a85f90033006402b8142803300a40a8813b002a15fc19985c3007a1d3c1b583b7038e0e3410a872506e201f4200940b0d520064123804f071225b444d840706ce1fcc33993a1104e1f44140828f06860b5203ec38d007a1d3c1b5802902a20edc14f85ed0d61013e01e940b005205443a7836b076e005409d804f0199015e1c68215007a00a40a8820906d601f41db837106661ef414f84090fe61fd43f0912900ae542c2c5858701a501f601481510b860e341b58019048e01f4219836680fb0e3409d836b06e200a40a883b702da085406a81590811015e0a8801502761a1c1fa93e5048d00f6075803d0052054409d838d03b60a7c02b83330b86532c3d1912900fa091c1e083cb0e6501f609d81db053e005421182cf0711015e2bf94ed028500f6075836b0ac200a40a8836b09ca0e32014c38d0e961d4409d85d7002a5594075803d0052091a01ec36b06e20f9c03e4029a0260d9c339930106d50056053836b04ea0ddc1d8801501d60f84204801501d6029c2b0836a802b00a401e87f522521d2c00a403d814e0dac13a8377076200f444d8388807b029c068813b01860dac13a83770762135c9ec838d00c6057a014c0a703ca029c1b5802901d60f843738274805304ec06180a706d609d43a58151007a0e2402b87f5225200a4a2580d68053029c1b58275018600f41c480570fee1e343fa87dd00521fca06bd3d506cd00a609d857f02860f4c20081b9025a0e243a581510e4a4ec42e880a706d609d41bb83b1034e502c143928f0052035c18383a3065e07e415f82c706064dbc2c193dd04f5035ea0584010e4a51e41d78189075208e2014c12d0fc6029c1b583dd0e3a04ec1e9829904ea0ddc1d881a7071e0e340ee8309050a05b41d78217065e1be41a88195050204a411580291fca068c3d6403d8276030c2fa874b02a24ec42e880a706d609d41bb83b1281600f40a381b904b60acc0ae80cd127a0e340ac84d6819b1aa40a8891506cd00f609d83d32896070c1b380af0079030e13a80a706d60ddc1d880cd01d6) (q (ReplayFast.packedGroup 6 0x1841104039803600043a985d700260fe4132825f0072033c05280470722047c18c8096814b08fc090409780021d4c00d83d70e46004c1fc81a9075e2784155827e80971d4c00a8257060209fc01c825e804300540228927206a000400d875300260a8c11b8257004200e445f40458002006c0098015008a012c0048613054608dc019885b00b21fcc88e808b05e604fc126408b8bce0f843a186a901610166205840d07c2014e1bb824c8097005402280010ea6006c009805304ae0c04025827704fe08f43b2405380021d4c00d85a70bae0034a2584110192027c1ef86cd0a52144486a818f2091012e00680010036004c3a985a704ae0c0413f8039011603ac06583df0d9a14a428890b6808b00043a9801b008a095c02280010ea6006c2d38013001a09441fc804b0012184c11b8585011a4f0c45f80cb052603e40e585290a220bd402c90212046409c595837720ba4092025c30107be1b3480f40458036003400982a3289614a428883df0d9a40a200dc1e70003076c05281a90e9e1d44022817d06ca00042e291ab01c200541ec800d038a054c1dd93c71f161e543cd879f0a2217ac88e8783114a224c9aa9435010a0dfc00581d680030054000800d05f60d349ed8203066208643ca80b3223a006a022c0150e9e076c3a883d900020294006815b008a0bec1a693db0592080c19882190ce61e54003911d29920bfa022c1db014a071400a800d02a60eec9e38f8b0f2a1e6488e878d2992236c1bf8fe703ad00d6041819c803705441794013802a012c0ed830503b6004c0258035043e009c04b801b043e009c02280f5081a1fd489480cd0b06034404295870689012e04b8035002617540ed81a707a60354a2580f5009605bc26e80530d3216cc3a98401001e01d442d811928160aac18183a110d2242c2c18727124e061a025c013012e512c025843b23aa048c00980d507a617540ed81a720264f2c3a984cb0e4a17d42da4097801a14440ed80f5001a020c04b8f91006b14ac00981db01ea00d406a944b202604b43a9800f10b601d408c8303028a242c20687f70f1a05740cc4119801a02ac0e7899d24c102ae84d813b207900d60ed80f5060a02ac3a9800f10b6003c03a800d213604ec81e81cf1106160c2488f7f24c2046484f9099010249a480c80270c5a00d4ad0413b8ace4292055c1db060a004c2ea83d725ca009c00dc0450e9600cc889814680270054009801b0156003c07f40ab8036076c0e891130529007600787528037004c2c081db001a03d404b80830276149c7c840138156076c07a801304b209e420687f30fea4474894940500361d2c89f824c8027003405581db01ea004c14a840d0fee1e3417083310b0614b404b8511003904d61d883bd0539004e055885b0026076c00680f50a3604d43a980cd06ea1a142e383bd11e504d6006851b0bae0f5c0a6874b07ae175c00681db086e052c09a81130d7253242f388a7115a19cc3c682e123e20c3a0a5c00d0102052a0a6c00d0a3602040ed8009029710340a587f7015e1e34a6b81c28157076c07a81e902d210343f987f5223a44a4a0281d70e9644fc0bf401383b6003407a8013010202ac42d800d0a52144484e8f91028a093c2069475208e1fcc070816d223a47b489f8336815700340ed8013010203d40d385f30a52144484e8f0b1f220c140a2830304d20f4ca3a814b051a0ff407080af075e076418e899d0156183c30d85a70d39004e0ed81e9041e05a40f683b107b6004c0eb814d0e9605fa0a6d11303d1051e071817f03f609320a2c009060500d601a885d230e1ebc9bc8146827304e409740318b86055a00ec031003a3e8a09cc13900f904f6041819a825f04340f3402f8d0e0f6c9d487f910e6193c1d987f522521cbc3e583e50b1e162c3f9871d043608b41418911045200bc3f58637061a081c3d687c30d5e20e2086c00d00061d3c0e080bb069606cc07381410afe0b9a05dc1df014b02940b58419001a000c0d98379010253d2052c419001a1d441b9874f038217ac21585111fce04f436680f304d643e47fd913303aa19cca498281078e029204ec31f047602ec3a8812b0d0e428486186fb06520c6c0138633013a0eaa05dc23b05a202ec3448fbd013b08ec0578751021a0274095868705421f2c43793f8813b106411d83b9015e1d443a7812b0d0e4284194872f0e7e22641c5911d013904363a786b7021d010e18f87510e9e010c0a681de808719cc18f83ef016e051420c8385021a1c54013812f008502de09583bd021e02dc1568385073e465205bc3c702560b4497988a110e607dc20c8385016e13120a6c67305521d4409583bd0e9e043c0578357029a035415c82af05a243bc0f786a920560e120a6c23b0e9e051420c83852b0e04bc0f84145821e4cc411d405b87d6465409582d907920fbc342868705a2053c2ea80d528960d3c20c82c3058a000c02383a304be1dd41b1807300b5050e1f586b90c2e1b741c183bd10da0aa43e88fc723ad04ce03e81b281cf039c0d9807d0019039e06e80e70266053419d837306da0eec32d8f8b05be1e54007911d10c603ea099c2fb035a0c5413386050f2a44743a7886307b1039e073843d02660bec0d6831504ce0f6c491413382660d2415d81b28267123c19d89c906e501d603a84f50af104a630494ba8017) (ReplayFast.packedGroup 6 0x104c0d3820d04fa08f411f835b030651e409384d9023d01160b38f64806f059c0224027806e00143a8815b02ce106401581db004e02e4022c1851ec9009e0ad816700063d942b488671eba03bc1c3835306fe1d3c34380e91f0e1a84a8f87a3004e44a41949206806f10640158f7e800b106401580371efe00dc3a7875102b6059c2098003083200ac1e481db034e01140c285691c9a011c10e802706460012023c04706f2093420f891f0d520d4c3b9835b0185011e0bf891f03fa0a341ae9352808b059c20c802b1ec900de3a7875102b6059c001841903b609a41d28037008a0174013800504c24102022c003008a0de447d824c808b000c107817f000a042448f802703fa01a4244403783b609a41d2875102b6059c1d34031806e0282015c03901061d440ad81db035e00ac0b38003025602fc4308583063500ae01c808301021d440ad802b002a0112015c1db0072011c2b4807b083200c4015924f00e609f2015c015005601ec3a883c90386175413f951f078642840c9901c806300c401580390792076c0d381b91c7200542b4808300f60124085804b03260f8c0d5404b9d26144c13e8225046e028c1ae40499fe2064c7e84047883200c402381db00f60e9c0c9900b037209f47d98237020e23a2023c0390006020c040875102b6011610781d70b060112018c1db00721d44001808302b600c404980868063061403683a706da160c3a78031066d00ae01c808301021d440ad85830056005410781d7008b21840b8402b80f600e404187e90b061d440ad81db035e00ac05f812b10c20c6a015c07b0072020c3f4874f0b061d440ad85e902ce00ac07081c90f461ea489488b1254e0222018c0930676218418a402b85fa01ec022804d0056064c0dc8030808b020c2c1807b05fa09fc105852900f61fa417e83c903b60354a258413124e097c02b81ab024900e62c0808280633f44085901a803f0b4407f94970291006e05f84190139006616880010681001e1c283590003001c3a78001000e079c00c80090036004c031800d267a17d43a592cd0b061aa406980c08037006400381e700260dd436286c305b611541cb831700710066000800703ce004c06385f500ea103c00d91ed02f205cc3a592cd050e084400f83d3276207fc18982630d3a14a406b82c704e6006200fc0070bea4b340f3874b00360034180849d003e14a40b1401f800e47b40b98179000207340cb81be8037001c0f380130bea006c1e981cf2566524c20792cd06ca0a1c273806f248209b42a7401b8002001c0f392b3267a004c2fa8301259a0a1c112858327ba09fa005c2cb07be1b3409b400780361d4400380fb003e076c0008751002a15fc018800d027202ec12a83bb05be105c0058241018a1e5488e94c91fce0dfa005c0010afe0b7c005837f29920fac4558797036202bc2a180d68063075c12a800d0272011200fc4190035001e00d84190036076c018800d038a02d40a98139008e001c022817e800f006c01880010afe216c006875103b602ec1a681c5016a054c3028795223a172c09c82c90ce6001c00f803c808f006c01880010afe216c006875103b602ec1a681c5016a054c3028795223a172c09c82c90ce6001c01e85e726aa011c00fd38703a6027c00f4047801a04e40fe804581020de41388f7e807b0524a6480fe800f0f1c0ed80bb07f206a414682f9000e026c050837902d100c600d8031007a1d440ed80151fce01e4006403d83b600ec05d40318036076c05d803100774f6c0064031870e038c000857f05e2179c00d81db0176172c9aa801511564da41454021825e248c09940198b06112c00c401fa43603aa00dc0010ea615fc42d853903ce004c00d801f0042258c366823f0cba160c446836480430054030803300a60ddc2f3867106a5007e0f3801b00260054000857f10b60024151823700a600cc045910f00b1006e0f38013001a1d4c000857f10b6006c00482a3046e10343f987f50ff244743e587830116038c06f80ff12aa007a00dc00d0ea60f7c36690a30602404c294851121a9000600d80130002003400a80210bea00c40048063046e00cc3a5800f259a0b6c20a81bb02b61aa41cb831721de00e41e183310e6a09e201cc013260e05e42ea801f0092073410981c3011a4b1445f403180421d2c00d803107a600340008021002a0fe4007815b06ea1aa401c803b06ee099c12a835323a6170c1db90ef07ba1fcc3f382790fa200f201dc001002a0084007815b00720dd4354801b00620f4c1fc840d0fe61fd43e891290076099c12a8353280a170c1ee82790fce00f616b944b01aa19cc49d825e8077000400a8021001e056c01c840d0fee1e343f987d106ea1aa400d801300620fe40d4803b05f60dfc09f819902ba4d1201dc7f522521fcc3e883d3280a218419882ff289603541ee825f05ae011c01d80a50e4e117a01cc30f04b2218414e4031800200541808061007200f41bb840d1de23bbc3fa9129010a0114183804b06fe00c417f404b87ba53fa022c01500720004030800d004200f41bb840d0fea44a404283010036004c3fc887306ea1aa439283f903520d8c1b0815d008a3ee402781cf09fe498436e826f0536009a01ec26704aa11041a985c3007901167d5864080731d2c010c0150036004c00083f9008a008401c804a80c3))) (q (ReplayFast.packedGroup 6 0x45c33a862701ca01fc0f54013800a004c00081e480270014001800f081a1fd43cb80ed025e146c005885b003604c43fc88730f061fcc00480130ea6169c0578785022e01fc00f8023800e0604074401f8a364474005885b29920a24072801f066d004e0018005001e10343fa9129280a006c011874b002604aa011c74b06fd004e002840d0fea1e5c076812f0026094489494050a36002c42d87f70f1a04f43fc88730fe60a243a5833b07261c04384870f28161aa436e86df0d0204a200fc70112561c2416681eb0d021b7200dc003000a003c20687f522521fcc88e80090016216c15481330002006c00f944b04f250143a58254803f000c00f840d000202541ed87f30fa20a2c1a980f30fb1007e00181330016216c20687f3223a000400d809502da007414587f70f1a04f43fa91290e96160c1a2401d80260004004800b28960bdc03885290a2240fc3db802c801f046c1bb80010551002600281e5025a0014001800b10b6000408d800904b2007c04a4009803a00140008023067a002418a848f0e960cea004c00f003a00248f68023000a000419e812d0006046c20687f70f1a00943fc88730fea1f743f987e10fa20ec407085f504ba0e641ac85110d761f6488280d90dba01dc16986490c4e0152012c003000a000408d833d001200748f680e10a2251d2011c009003a47b40708003000a000408d812d0016216c0b6801f0046020c28894fd0279008e000874b0b0610e200fc16d0f22103200ec003000a000408d812d0016216c014840d0fe61fdc88e878d0aea00460008011066d006e04a900904990026000800b13b2000c925815d000a046c2c180830a2204f43c7878d0f061fdc206800902f60452007c1e7000b1d3c002800303be000407384130832003c0998139025e002c42d80dd00360b2430293db069a19cc3ca842f223a007480c836d0212006419b93870b06532404183591ec20a3405e401d800a04bc00181330016216c00781df0002037400d86050f2a44749ed842f02720b24339834d003a017c22d803c803b002c00281df0002000c0128419026604bc09c885b001e037400d88e127b610bc164867301ce105c209801d000a077c000800b000604bc42d8133001e037400d93db085e04e4164867301ce10640e986cd07be04048518ffb06da03cc003401d88b60a340e9804103c1006e07d812b02820056000833a801f141c002c00b000a002c0ed800f0006216c0a982bd02821d3c087400f800600540078152802b002c002400f80560f2420c81db0ea2000c005885b0256218418d85d1001e11147bf826927120e9403580aa801f076c3a7810f0ea204ac0d78003001e08ec011801a801f002c0ed874f021e1d440188385015222bc3c185110ea2076c09583ef005606bc08a814301c219cc02d400b8016000400180150236003c45688b30f1a1ff42068259003e15fc09f830e801f002c0008015001e004689f842c801f002c0018001002a007406e80130bae1c8c008800f066e093408987c50a221fe443989e1202619cc34886dd0d520f7c1fe85710402466200ac00b0002000c0ed857f01cd00460058001001e00443a881db021a04e403e80150076031407d8457067500560718241048a115c3024011803a005400580610066000421e800f076a10243fb878d0ff21e0c06e8511002204b400fc581006900462d380af0072045a005c1df104a06bc0078011021e1d4c095800b0476005434381530036007c15e80238086038492b401f801e00447df810e8017003c3a98011035e043c0018153003e03541568385020602dc339805b057a0db4005401f8022003c3a9800302a604ac08782d10a364f543428899114244743c1887303ee0e1400f82bd014212ec0f88619286a038405b401f801e0fb2008c011001e000c21081c503be079400785ed005610640788511020a152c074801f0392036c0ae817f06ca0de47f88f7f2a3a0ba4047401f838a077c0f2802b208900460e281df03ca003c01587510792000c1e2801f02ca041407d824d12520db417985d10bda004402886da803f003c0828336802f09041458929043100462888110800b1d3c0d381db0ea21064002801702b6059c2f4800300560f149cd87a32252007ca76801101f6093436d93d5025a512c07f401f8ea2056c002816711f60cda00bc18502b6059c0d080030e9e0f14217939b0f4640f4758912900220d2419d8687014e1214903889d05020cac04c81dd20150046a768430800b001420c802b0ea2007c008930702b6059c2f48003207a005c9ff80ef0a961e9c3ea8365044e0b4c36b9040802f059c1c3835306fe1d3c34380e90d421e8c3d291290f1a05849034011803e009c002875102b6059c001841903b600c400880170e9e03a41ef9072802f10640ed80ef1fb2019407e802304de0d92008c167002e0044a8d81b5054a0d4c1bf886105fd007e01380050ea2056c2f48413000600ac0ed8e75074a0c5c3a780370062512c00f851b0a960d4c1bf80e920d24f5201bc02703b615a40338091000a10641e4874f074a049c00b875102b6069c01b8867007e10640ed81ab1cf100fe18b8017082602643dc82970cd61254056403784a2000c20c875103b608dc865827701f6093431988b710c200fa013c751000a009c0ed83c9005610640ad8037008a) (q (ReplayFast.packedGroup 4 0x4f4a679474802700140f280010006004c0734015891e047400a4013800a1d4c0f280010006002c42d82fb062a05b400e801728161a1c9fd40118036000c002800f081a1fdc3c6800b10b6004c3a58011030205b409e811d0b060bca008c40d0fe644740028010802700140f24007800a07940008003000a002c42d800f081a1fcc88e87f70f1a006c00c813d000e1d2c2c1802329920cdc0db82f2800f000c002800f081a1fdc3c68019027a004c00d87f50012079400080070042007c2c180f68043160c073401f8612079400083990762512c1808583002e08b414189ed05f5001e1cc8003000e0054010822d003d0066009801b0006001400780090016216c0b6800707ba006400a81e5004208b4000801fa896091200cc00b10b605b4003815d0026000c002800f03ca0f7420687f30fa244740048005000200448f681e701c2512c2d38245015e086c92d86d50f09004e0018005001e10343fc87830fea44a43cb87f3223a0024005885b002605740b6801901da501409780150b4e0794057801127ea4e3200ac0150255004e0018005001e10343fa800b10b6006c09891290fe64474004801300320b441b4803d02920f6c380892b0e121d2ca05837d0d5200841f9802f0ba208bc1e981c3015e144420687f910e61e0c36e86df0f0a) (ReplayFast.packedGroup 2 0xd000a452400280030016001c153800100521d2c0058005000e0a9c0008003005209640308009026a0a7400782952896079a007d40d21dd001e00280030016216c007840d0ff21fdc439878d0036001c008875303ca00540098583081a1fdc3c680830a22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39387 : (runProg 6 (evenMask 217) (s39387,get4 s39387 0) p39387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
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
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 39] [12] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h39 h56 h64 h72 h76 h80 h103 h108 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u112 := (R u128 (R u108 (R u80 Z2480 80) 108) 128)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u108 Z3084 108) 124) 128)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have u92 := (R u128 (R u124 (R u108 Z3097 108) 124) 128)
  have good : Claims4 f s39387 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3632,Z7129,(R u1 Z14 1)⟩,⟨Z904,(R Z4496 u112 112),Z904,Z904⟩,⟨(R u93 Z1595 93),Z5220,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5742,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u12 Z158 12),Z3847,(R Z7544 u123 123),(R u12 Z158 12)⟩,⟨Z1042,(R Z4707 u112 112),Z1042,Z1042⟩,⟨(R Z1843 u44 44),Z5346,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u56 Z2746 56),(R Z6148 u116 116),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4126,(R (R Z7846 u122 122) u123 123),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4831 u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u39 Z2032 39),Z5457,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2969 u60 60),(R (R Z6484 u24 24) u122 122),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z559 u76 76),Z4314,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1469 29),Z5100,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5592,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3393,(R Z6819 u24 24),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R Z7240 u92 92),(R u65 Z34 65)⟩,⟨Z932,(R Z4534 u112 112),Z932,Z932⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5245,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),(R Z5809 u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3877,(R (R Z7638 u24 24) u92 92),(R u65 Z221 65)⟩,⟨(R Z1118 u24 24),(R Z4766 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5371,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2783 u120 120),Z6203,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4171 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1309,(R Z4853 u72 72),Z1309,Z1309⟩,⟨(R u56 Z2049 56),(R Z5494 u112 112),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6548 u116 116),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4368,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),(R Z5122 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),Z5624,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3460,(R Z6850 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R (R Z7337 u24 24) u116 116),(R u65 Z66 65)⟩,⟨Z972,Z4584,Z972,Z972⟩,⟨Z1755,Z5283,Z1755,Z1755⟩,⟨(R (R Z2574 u116 116) u122 122),(R Z5946 u123 123),(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩⟩,⟨⟨Z267,(R Z3984 u72 72),(R Z7678 u24 24),Z267⟩,⟨Z1143,(R Z4788 u72 72),Z1143,Z1143⟩,⟨Z1947,Z5406,Z1947,Z1947⟩,⟨(R u39 Z2807 39),(R Z6284 u122 122),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z476,Z4211,Z476,Z476⟩,⟨(R (R Z1359 u92 92) u122 122),(R Z4888 u72 72),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u109 Z2128 109),Z5522,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3234 u64 64),(R Z6624 u123 123),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z715,Z4419,Z715,Z715⟩,⟨(R u29 Z1509 29),(R Z5152 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),(R Z5667 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3506,(R (R Z6980 u24 24) u123 123),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3799,(R Z7508 u24 24),(R u1 Z103 1)⟩,⟨Z1004,Z4666,Z1004,Z1004⟩,⟨(R Z1813 u103 103),Z5320,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2652 u60 60),(R Z6020 u122 122),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z300,(R Z4012 u72 72),(R Z7742 u116 116),Z300⟩,⟨Z1184,(R Z4811 u72 72),Z1184,Z1184⟩,⟨Z1974,Z5433,Z1974,Z1974⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z6417,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u12 Z515 12),Z4262,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R (R Z1408 u92 92) u123 123),Z5073,(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R Z2187 u122 122),Z5552,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3328,(R Z6752 u24 24),Z3328,Z3328⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),Z4462,(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u29 Z1557 29),Z5193,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),Z5707,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3570,(R Z7084 u92 92),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R Z7165 u123 123),(R u65 Z21 65)⟩,⟨Z920,Z4510,Z920,Z920⟩,⟨(R (R Z1629 u16 16) u64 64),Z5224,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R Z5756 u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z164,Z3852,(R Z7570 u24 24),Z164⟩,⟨(R u29 Z1057 29),Z4732,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1848,Z5352,Z1848,Z1848⟩,⟨(R u56 Z2750 56),Z6172,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z357,Z4136,Z357,Z357⟩,⟨(R u29 Z1255 29),(R Z4837 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5463,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z3015,(R Z6501 u92 92),Z3015,Z3015⟩⟩,⟨⟨(R Z563 u76 76),Z4332,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1473 29),Z5104,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),Z5599,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3403,(R Z6825 u24 24),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3706,Z7268,(R u1 Z38 1)⟩,⟨Z941,Z4546,Z941,Z941⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5253 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z5842,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R Z7647 u24 24),(R u65 Z233 65)⟩,⟨Z1124,(R Z4771 u72 72),Z1124,Z1124⟩,⟨(R u109 Z1917 109),Z5376,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,Z6220,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z452 65),Z4184,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1322,(R Z4859 u72 72),Z1322,Z1322⟩,⟨(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R Z5502 u112 112),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6564 u123 123),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4379,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),Z5129,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),(R Z5638 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3465,(R Z6876 u123 123),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,Z7373,(R u65 Z70 65)⟩,⟨Z984,(R Z4601 u112 112),Z984,Z984⟩,⟨Z1760,Z5297,Z1760,Z1760⟩,⟨(R u49 Z2578 49),Z5968,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z281,(R Z3994 u72 72),(R Z7688 u92 92),Z281⟩,⟨Z1147,(R Z4793 u72 72),Z1147,Z1147⟩,⟨Z1953,Z5417,Z1953,Z1953⟩,⟨(R Z2835 u120 120),(R Z6356 u24 24),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z495,Z4227,Z495,Z495⟩,⟨Z1370,(R (R Z4896 u72 72) u112 112),Z1370,Z1370⟩,⟨Z2145,(R Z5527 u112 112),Z2145,Z2145⟩,⟨(R Z3263 u123 123),(R (R Z6668 u116 116) u123 123),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R Z746 u16 16),Z4426,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5160 u112 112),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2338 45),Z5674,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3527,(R Z7013 u122 122),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,(R (R Z7516 u92 92) u116 116),(R u65 Z117 65)⟩,⟨(R Z1014 u24 24),Z4671,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1818,Z5326,Z1818,Z1818⟩,⟨(R u113 Z2713 113),Z6068,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z305,(R Z4027 u72 72),(R Z7761 u123 123),Z305⟩,⟨Z1193,(R Z4815 u72 72),Z1193,Z1193⟩,⟨(R u39 Z1984 39),(R Z5438 u112 112),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u49 Z2902 49),Z6436,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u12 Z520 12),Z4273,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R Z1412 u123 123),Z5081,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R Z2210 u44 44),Z5558,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3337,Z6771,Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4467,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5203 u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),Z5716,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3585,(R Z7089 u116 116),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,Z7206,(R u65 Z25 65)⟩,⟨Z924,Z4516,Z924,Z924⟩,⟨(R u80 Z1640 80),(R Z5230 u112 112),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2509 113),(R Z5781 u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3857,(R (R Z7582 u92 92) u116 116),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1077 93),(R Z4754 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1855 108),(R Z5358 u112 112),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2769,(R Z6187 u24 24),Z2769,Z2769⟩⟩,⟨⟨(R Z375 u16 16),Z4146,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1281 93),(R Z4842 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5475,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R Z3020 u60 60),(R Z6520 u92 92),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4349 u112 112),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1477 29),(R Z5110 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2302 45),Z5606,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3437,(R Z6831 u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,(R Z7309 u92 92),(R u1 Z42 1)⟩,⟨Z959,Z4550,Z959,Z959⟩,⟨Z1729,Z5261,Z1729,Z1729⟩,⟨(R u49 Z2528 49),(R Z5855 u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z249,Z3885,(R Z7656 u24 24),Z249⟩,⟨Z1132,(R Z4777 u72 72),Z1132,Z1132⟩,⟨Z1934,Z5383,Z1934,Z1934⟩,⟨(R u56 Z2792 56),(R Z6248 u24 24),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u12 Z462 12),Z4190,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1330,(R Z4867 u72 72),Z1330,Z1330⟩,⟨(R u45 Z2084 45),Z5511,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3181 u64 64),Z6588,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4396,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1501 29),Z5136,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),(R Z5646 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3491,(R Z6906 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,Z7492,(R u1 Z89 1)⟩,⟨Z989,Z4616,Z989,Z989⟩,⟨Z1765,(R Z5305 u112 112),Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z5989,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z291,(R Z4000 u72 72),(R (R Z7706 u92 92) u116 116),Z291⟩,⟨(R Z1170 u24 24),(R Z4799 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1962,Z5422,Z1962,Z1962⟩,⟨(R Z2839 u103 103),Z6370,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z505,Z4246,Z505,Z505⟩,⟨Z1381,Z5059,Z1381,Z1381⟩,⟨(R Z2157 u44 44),Z5535,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z6684 u123 123),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R u80 Z756 80),Z4436,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1533 93),Z5176,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2362 109),(R Z5688 u112 112),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3536,(R Z7041 u24 24),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R Z7525 u116 116),(R u65 Z127 65)⟩,⟨Z1021,Z4686,Z1021,Z1021⟩,⟨Z1824,Z5330,Z1824,Z1824⟩,⟨Z2731,(R Z6092 u122 122),Z2731,Z2731⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4032 u72 72) u112 112),(R Z7803 u116 116),(R u39 Z309 39)⟩,⟨Z1198,(R Z4820 u72 72),Z1198,Z1198⟩,⟨(R u39 Z1996 39),Z5445,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2952,(R (R Z6451 u24 24) u92 92),Z2952,Z2952⟩⟩,⟨⟨Z531,Z4288,Z531,Z531⟩,⟨(R u12 Z1419 12),Z5088,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u108 Z2217 108),(R Z5572 u112 112),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3352,(R Z6795 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4475,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),Z5209,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2420 109),Z5723,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3613,(R (R Z7107 u24 24) u92 92),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3675,(R (R Z7227 u24 24) u92 92),(R u65 Z29 65)⟩,⟨Z928,Z4528,Z928,Z928⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5236,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 Z2513 113),Z5801,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3873,(R (R Z7633 u24 24) u92 92),(R (R Z193 u72 72) u76 76)⟩,⟨Z1095,(R Z4759 u72 72),Z1095,Z1095⟩,⟨Z1871,Z5364,Z1871,Z1871⟩,⟨Z2779,Z6193,Z2779,Z2779⟩⟩,⟨⟨Z406,Z4152,Z406,Z406⟩,⟨(R u93 Z1293 93),(R Z4848 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2045,Z5488,Z2045,Z2045⟩,⟨(R Z3024 u60 60),Z6533,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4362,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1486 93),Z5116,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),Z5618,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3454,Z6839,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R Z7314 u116 116),(R u65 Z62 65)⟩,⟨Z968,Z4564,Z968,Z968⟩,⟨Z1737,(R Z5272 u112 112),Z1737,Z1737⟩,⟨(R u49 Z2532 49),Z5902,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z260,(R Z3979 u72 72),(R (R Z7664 u24 24) u122 122),Z260⟩,⟨Z1137,(R Z4783 u72 72),Z1137,Z1137⟩,⟨Z1941,(R Z5398 u112 112),Z1941,Z1941⟩,⟨(R u56 Z2796 56),Z6260,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u12 Z471 12),Z4202,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R Z1355 u92 92) u122 122),(R Z4874 u72 72),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u109 Z2115 109),(R Z5516 u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3209 u122 122),(R Z6608 u116 116),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4404 u112 112),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1505 29),Z5142,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),(R Z5658 u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3498,(R (R Z6971 u24 24) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3774,(R Z7502 u24 24),(R u1 Z99 1)⟩,⟨Z997,Z4650,Z997,Z997⟩,⟨(R u39 Z1784 39),Z5315,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2614 113),Z6000,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4005 u72 72),(R (R Z7710 u92 92) u123 123),(R Z295 u72 72)⟩,⟨Z1177,(R Z4804 u72 72),Z1177,Z1177⟩,⟨Z1969,Z5429,Z1969,Z1969⟩,⟨(R u56 Z2852 56),(R Z6404 u24 24),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z509 u76 76),Z4252,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1386,Z5066,Z1386,Z1386⟩,⟨Z2171,Z5541,Z2171,Z2171⟩,⟨Z3321,(R Z6719 u24 24),Z3321,Z3321⟩⟩,⟨⟨Z776,Z4446,Z776,Z776⟩,⟨Z1553,Z5182,Z1553,Z1553⟩,⟨(R Z2381 u112 112),Z5696,(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3543,(R Z7056 u24 24),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z139,Z3832,(R Z7540 u116 116),Z139⟩,⟨(R Z1038 u116 116),(R Z4702 u112 112),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1831,Z5338,Z1831,Z1831⟩,⟨(R u56 Z2738 56),(R Z6124 u24 24),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z340,(R Z4046 u72 72),(R Z7810 u123 123),Z340⟩,⟨Z1229,(R Z4826 u72 72),Z1229,Z1229⟩,⟨(R u39 Z2001 39),Z5452,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2964,(R Z6464 u24 24),Z2964,Z2964⟩⟩,⟨⟨Z555,Z4306,Z555,Z555⟩,⟨(R u12 Z1427 12),Z5093,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u108 Z2224 108),(R Z5580 u112 112),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3373,(R Z6807 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z883,Z4487,Z883,Z883⟩,⟨(R u93 Z1591 93),Z5213,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5736,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3617,(R Z7113 u24 24),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3633,Z7148,(R u1 Z18 1)⟩,⟨Z905,Z4506,Z905,Z905⟩,⟨Z1606,Z5221,Z1606,Z1606⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5745 u112 112),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u12 Z159 12),Z3848,(R Z7559 u123 123),(R u12 Z159 12)⟩,⟨(R u29 Z1044 29),(R Z4708 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1844 u44 44),(R Z5347 u112 112),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u56 Z2747 56),Z6152,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4130,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z4832 u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5458,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R Z2970 u60 60),(R (R Z6488 u24 24) u123 123),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z560 u76 76),Z4319,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1470 29),Z5101,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z5593 u112 112),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3395,(R Z6821 u24 24),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3686,Z7249,Z35⟩,⟨Z933,(R Z4535 u112 112),Z933,Z933⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5246,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),(R Z5810 u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R (R Z7639 u24 24) u92 92),(R u65 Z226 65)⟩,⟨(R Z1119 u24 24),(R Z4767 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5372,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R Z2784 u120 120),Z6204,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4172 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1316,(R (R Z4854 u72 72) u112 112),Z1316,Z1316⟩,⟨(R u56 Z2050 56),Z5497,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6552,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4371,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1493 93),Z5125,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),(R Z5633 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3462,(R Z6857 u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R Z7338 u24 24),(R u65 Z67 65)⟩,⟨Z979,Z4595,Z979,Z979⟩,⟨Z1756,Z5284,Z1756,Z1756⟩,⟨Z2575,Z5956,Z2575,Z2575⟩⟩,⟨⟨Z269,(R Z3986 u72 72),(R (R Z7679 u24 24) u122 122),Z269⟩,⟨Z1144,(R Z4789 u72 72),Z1144,Z1144⟩,⟨Z1948,Z5407,Z1948,Z1948⟩,⟨Z2828,(R Z6288 u123 123),Z2828,Z2828⟩⟩,⟨⟨Z478,Z4215,Z478,Z478⟩,⟨Z1360,(R (R Z4889 u72 72) u112 112),Z1360,Z1360⟩,⟨Z2133,Z5523,Z2133,Z2133⟩,⟨(R Z3235 u64 64),(R Z6656 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z722,Z4420,Z722,Z722⟩,⟨(R u29 Z1510 29),Z5155,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2335 45),Z5670,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3512,(R Z6984 u92 92),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,(R Z7512 u92 92),(R u1 Z104 1)⟩,⟨Z1005,Z4667,Z1005,Z1005⟩,⟨(R Z1814 u103 103),Z5321,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2682 49),(R Z6024 u123 123),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z302,(R Z4016 u72 72),Z7743,Z302⟩,⟨Z1186,(R Z4812 u72 72),Z1186,Z1186⟩,⟨Z1975,Z5434,Z1975,Z1975⟩,⟨Z2893,Z6420,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z516 12),Z4263,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R (R Z1409 u92 92) u123 123),Z5075,(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨Z2189,Z5553,Z2189,Z2189⟩,⟨Z3331,Z6756,Z3331,Z3331⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),Z4463,(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R u29 Z1564 29),Z5194,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),Z5708,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3572,Z7085,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R Z7176 u24 24),(R u65 Z22 65)⟩,⟨Z921,Z4511,Z921,Z921⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5226,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),Z5759,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z177,Z3854,(R (R Z7572 u24 24) u116 116),Z177⟩,⟨Z1065,(R Z4751 u72 72),Z1065,Z1065⟩,⟨(R u108 Z1849 108),Z5353,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2754,Z6180,Z2754,Z2754⟩⟩,⟨⟨Z360,Z4138,Z360,Z360⟩,⟨(R u29 Z1260 29),(R Z4838 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 Z2037 39),(R Z5468 u112 112),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z3016,(R Z6504 u92 92),Z3016,Z3016⟩⟩,⟨⟨Z564,Z4336,Z564,Z564⟩,⟨(R u29 Z1474 29),Z5106,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),Z5601,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3410,(R (R Z6827 u24 24) u123 123),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R Z7285 u123 123),(R u1 Z39 1)⟩,⟨Z953,Z4547,Z953,Z953⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5256,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),(R Z5845 u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R Z7648 u24 24),(R u65 Z239 65)⟩,⟨Z1125,(R Z4773 u72 72),Z1125,Z1125⟩,⟨(R Z1920 u103 103),(R Z5377 u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2789 56),(R Z6224 u122 122),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z455,Z4186,Z455,Z455⟩,⟨Z1323,(R Z4861 u72 72),Z1323,Z1323⟩,⟨(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),Z5508,(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120)⟩,⟨Z3158,Z6572,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4386,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),Z5131,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),Z5641,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3467,Z6887,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R Z7390 u123 123),(R u65 Z71 65)⟩,⟨Z985,(R Z4602 u112 112),Z985,Z985⟩,⟨Z1761,(R Z5298 u112 112),Z1761,Z1761⟩,⟨(R u49 Z2579 49),Z5980,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z282,(R Z3996 u72 72),(R Z7689 u92 92),Z282⟩,⟨Z1148,(R (R Z4794 u72 72) u112 112),Z1148,Z1148⟩,⟨Z1956,Z5418,Z1956,Z1956⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6358 u92 92),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z502,Z4231,Z502,Z502⟩,⟨Z1374,(R (R Z4897 u72 72) u112 112),Z1374,Z1374⟩,⟨Z2146,Z5530,Z2146,Z2146⟩,⟨(R u128 (R u124 Z3291 124) 128),Z6676,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4427,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1530 93),Z5163,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2339 45),(R Z5675 u112 112),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3528,(R Z7014 u123 123),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R (R Z7520 u92 92) u123 123),(R u65 Z118 65)⟩,⟨(R Z1015 u24 24),(R Z4673 u112 112),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1819,Z5327,Z1819,Z1819⟩,⟨(R u113 Z2714 113),Z6072,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z306,(R (R Z4029 u72 72) u112 112),(R Z7770 u116 116),Z306⟩,⟨Z1195,(R Z4816 u72 72),Z1195,Z1195⟩,⟨(R u39 Z1987 39),Z5441,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u49 Z2907 49),(R Z6440 u122 122),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z521 12),Z4277,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1414,(R Z5083 u112 112),Z1414,Z1414⟩,⟨(R Z2211 u44 44),(R Z5567 u112 112),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3339,(R Z6777 u123 123),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4468,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1568 29),Z5206,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5718,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3589,Z7091,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,Z7207,(R u65 Z26 65)⟩,⟨Z925,Z4520,Z925,Z925⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5233,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2510 113),(R Z5782 u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3861,Z7597,(R Z190 u72 72)⟩,⟨(R u93 Z1082 93),(R Z4755 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1859 108),Z5361,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2770,(R Z6188 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4147,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1286 93),(R Z4843 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,(R Z5476 u112 112),Z2041,Z2041⟩,⟨(R Z3021 u60 60),(R (R Z6522 u92 92) u122 122),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4350 u112 112),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1483 29),Z5113,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2303 45),Z5607,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3439,(R (R Z6833 u92 92) u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,Z7310,(R u1 Z43 1)⟩,⟨Z960,Z4551,Z960,Z960⟩,⟨Z1730,(R Z5263 u112 112),Z1730,Z1730⟩,⟨(R u49 Z2529 49),(R Z5856 u112 112),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z250,Z3886,(R (R Z7661 u24 24) u116 116),Z250⟩,⟨Z1133,(R Z4778 u72 72),Z1133,Z1133⟩,⟨Z1936,(R Z5385 u112 112),Z1936,Z1936⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z6252 u92 92),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u12 Z463 12),Z4191,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1341,(R Z4869 u72 72),Z1341,Z1341⟩,⟨(R u45 Z2096 45),Z5512,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z3182 u64 64),(R Z6592 u122 122),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4400,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1502 29),Z5137,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),Z5652,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3493,(R Z6920 u24 24),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3767,Z7493,(R u1 Z90 1)⟩,⟨Z991,Z4617,Z991,Z991⟩,⟨(R u39 Z1770 39),(R Z5306 u112 112),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2590 49),Z5992,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z292,(R Z4002 u72 72),(R Z7707 u92 92),Z292⟩,⟨(R Z1171 u24 24),(R Z4800 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1963,Z5424,Z1963,Z1963⟩,⟨(R u56 Z2841 56),Z6372,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z506 u76 76),Z4247,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1383,Z5060,Z1383,Z1383⟩,⟨(R Z2158 u44 44),Z5536,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u128 (R (R Z3314 u112 112) u120 120) 128),(R Z6692 u122 122),(R u128 (R (R Z3314 u112 112) u120 120) 128),(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩⟩,⟨⟨(R u80 Z757 80),Z4442,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1534 93),Z5177,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2363 109),Z5691,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3538,(R Z7042 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,Z7531,(R u65 Z128 65)⟩,⟨Z1027,Z4688,Z1027,Z1027⟩,⟨Z1825,Z5333,Z1825,Z1825⟩,⟨Z2734,Z6113,Z2734,Z2734⟩⟩,⟨⟨(R u39 Z310 39),(R Z4042 u72 72),(R (R Z7805 u116 116) u122 122),(R u39 Z310 39)⟩,⟨Z1199,(R (R Z4821 u72 72) u112 112),Z1199,Z1199⟩,⟨(R u39 Z1998 39),Z5447,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2953,(R (R Z6452 u24 24) u92 92),Z2953,Z2953⟩⟩,⟨⟨Z550,(R Z4294 u112 112),Z550,Z550⟩,⟨(R u12 Z1421 12),Z5089,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u108 Z2219 108),Z5575,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3353,Z6798,Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4476,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),Z5210,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2421 109),Z5724,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3614,(R Z7109 u24 24),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3677,(R Z7230 u24 24),(R u65 Z30 65)⟩,⟨Z929,Z4529,Z929,Z929⟩,⟨Z1659,Z5238,Z1659,Z1659⟩,⟨(R u113 Z2515 113),(R Z5802 u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z194,Z3874,(R (R Z7634 u24 24) u92 92),Z194⟩,⟨Z1114,(R Z4761 u72 72),Z1114,Z1114⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5366,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2780,Z6196,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z415 1),Z4162,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1299 93),(R Z4849 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2046 56),(R Z5489 u112 112),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3105,Z6536,Z3105,Z3105⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4364,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1488 93),Z5117,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2310 45),Z5619,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3455,Z6840,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R Z7318 u123 123),(R u65 Z63 65)⟩,⟨Z969,(R Z4571 u112 112),Z969,Z969⟩,⟨Z1749,Z5278,Z1749,Z1749⟩,⟨(R u113 Z2554 113),(R Z5906 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z261,(R Z3980 u72 72),(R (R Z7665 u24 24) u123 123),Z261⟩,⟨Z1139,(R Z4785 u72 72),Z1139,Z1139⟩,⟨Z1943,Z5401,Z1943,Z1943⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6272 u116 116),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u12 Z472 12),Z4203,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R (R Z1356 u92 92) u122 122),(R Z4875 u72 72),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u109 Z2116 109),Z5519,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3211,Z6612,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z710 80),Z4414,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1506 29),(R Z5143 u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),Z5661,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3500,(R Z6974 u24 24),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R Z7503 u24 24),(R u1 Z100 1)⟩,⟨Z998,(R Z4654 u112 112),Z998,Z998⟩,⟨Z1789,Z5316,Z1789,Z1789⟩,⟨(R u113 Z2617 113),(R Z6008 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4006 u72 72),(R (R Z7725 u92 92) u123 123),(R Z296 u72 72)⟩,⟨Z1178,(R Z4806 u72 72),Z1178,Z1178⟩,⟨Z1971,Z5430,Z1971,Z1971⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z6408 u92 92),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z511 u76 76),Z4253,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1400,(R Z5068 u112 112),Z1400,Z1400⟩,⟨(R u108 Z2175 108),(R Z5546 u112 112),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3325,(R Z6720 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z806 80),(R Z4450 u112 112),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1554 29),(R Z5185 u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z5697,Z2382,Z2382⟩,⟨Z3563,Z7059,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3842,Z7541,Z141⟩,⟨(R (R Z1039 u92 92) u116 116),(R Z4703 u112 112),(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨Z1834,Z5339,Z1834,Z1834⟩,⟨Z2742,Z6132,Z2742,Z2742⟩⟩,⟨⟨Z343,(R Z4047 u72 72),(R (R Z7815 u122 122) u123 123),Z343⟩,⟨Z1232,(R Z4827 u72 72),Z1232,Z1232⟩,⟨(R u39 Z2002 39),Z5453,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2965,(R (R Z6472 u24 24) u116 116),Z2965,Z2965⟩⟩,⟨⟨Z556,Z4310,Z556,Z556⟩,⟨(R u12 Z1430 12),Z5095,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R Z2241 u123 123),Z5586,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3375,Z6810,Z3375,Z3375⟩⟩,⟨⟨Z894,Z4488,Z894,Z894⟩,⟨(R u93 Z1592 93),Z5215,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5737,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3618,(R Z7114 u24 24),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R Z7149 u122 122),(R u65 Z19 65)⟩,⟨Z906,Z4507,Z906,Z906⟩,⟨(R (R Z1627 u16 16) u24 24),Z5222,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2492 49),(R Z5746 u112 112),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z160,Z3849,(R (R Z7567 u24 24) u92 92),Z160⟩,⟨(R u29 Z1050 29),Z4730,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1845,Z5350,Z1845,Z1845⟩,⟨(R u56 Z2748 56),Z6154,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4132,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z4833 u72 72) u112 112),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u39 Z2034 39),(R Z5459 u112 112),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z2972 u60 60),(R Z6496 u92 92),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z561 u76 76),Z4326,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1471 29),Z5102,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R u108 (R Z2290 u76 76) 108) u112 112),Z5596,(R (R u108 (R Z2290 u76 76) 108) u112 112),(R (R u108 (R Z2290 u76 76) 108) u112 112)⟩,⟨Z3397,(R (R Z6823 u24 24) u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,Z7257,(R u1 Z36 1)⟩,⟨Z934,(R Z4536 u112 112),Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5249,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z5816,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R (R (R Z7641 u24 24) u92 92) u123 123),(R u65 Z227 65)⟩,⟨(R Z1121 u24 24),(R Z4769 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1905 109),Z5373,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2785,(R Z6212 u116 116),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z446 65),Z4182,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1318,(R Z4857 u72 72),Z1318,Z1318⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z5498,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6556,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4374,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1494 93),Z5126,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),Z5636,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3463,(R Z6860 u122 122),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R Z7339 u24 24),(R u65 Z68 65)⟩,⟨Z980,Z4596,Z980,Z980⟩,⟨Z1757,(R Z5293 u112 112),Z1757,Z1757⟩,⟨(R u49 Z2576 49),Z5960,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z270,(R Z3990 u72 72),(R (R Z7680 u24 24) u123 123),Z270⟩,⟨Z1145,(R Z4790 u72 72),Z1145,Z1145⟩,⟨Z1950,(R Z5410 u112 112),Z1950,Z1950⟩,⟨Z2831,Z6352,Z2831,Z2831⟩⟩,⟨⟨Z491,Z4219,Z491,Z491⟩,⟨Z1368,(R Z4892 u72 72),Z1368,Z1368⟩,⟨Z2136,Z5525,Z2136,Z2136⟩,⟨(R u128 Z3245 128),(R Z6660 u116 116),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z724,Z4422,Z724,Z724⟩,⟨(R u93 Z1527 93),Z5156,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2336 45),Z5671,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3517,Z7011,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3801,(R Z7513 u92 92),(R u65 Z115 65)⟩,⟨Z1009,Z4668,Z1009,Z1009⟩,⟨Z1815,(R Z5322 u112 112),Z1815,Z1815⟩,⟨Z2705,Z6032,Z2705,Z2705⟩⟩,⟨⟨Z303,(R Z4023 u72 72),(R Z7745 u122 122),Z303⟩,⟨Z1187,(R Z4813 u72 72),Z1187,Z1187⟩,⟨Z1976,Z5436,Z1976,Z1976⟩,⟨(R u49 Z2895 49),(R Z6428 u116 116),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z518 12),Z4270,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R (R Z1410 u92 92) u123 123),Z5076,(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,⟨Z2203,(R Z5554 u112 112),Z2203,Z2203⟩,⟨Z3333,(R Z6767 u24 24),Z3333,Z3333⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),Z4464,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,⟨(R u29 Z1565 29),Z5198,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z5712 u112 112),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3575,Z7086,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,Z7180,(R u65 Z23 65)⟩,⟨Z922,Z4512,Z922,Z922⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5228,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R Z5769 u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z183,Z3855,(R Z7573 u24 24),Z183⟩,⟨(R u93 Z1070 93),(R Z4752 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1851,Z5354,Z1851,Z1851⟩,⟨Z2759,Z6184,Z2759,Z2759⟩⟩,⟨⟨Z366,Z4142,Z366,Z366⟩,⟨(R u29 Z1267 29),(R Z4839 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5472,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z3018,(R (R Z6512 u92 92) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z567 12),Z4343,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1475 29),Z5108,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2300 45),Z5602,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3434,(R Z6829 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,Z7307,(R u1 Z40 1)⟩,⟨Z954,Z4548,Z954,Z954⟩,⟨Z1712,Z5257,Z1712,Z1712⟩,⟨(R u49 Z2526 49),(R Z5846 u112 112),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z244,Z3883,(R Z7652 u24 24),Z244⟩,⟨Z1128,(R Z4774 u72 72),Z1128,Z1128⟩,⟨Z1924,Z5380,Z1924,Z1924⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z6228 u123 123),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z459,Z4187,Z459,Z459⟩,⟨Z1327,(R (R Z4863 u72 72) u112 112),Z1327,Z1327⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),Z5509,(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,⟨(R Z3179 u64 64),(R Z6580 u116 116),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4388,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),Z5132,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),Z5642,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3488,(R Z6889 u24 24),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z87,Z3763,(R Z7489 u24 24),Z87⟩,⟨Z986,(R Z4603 u112 112),Z986,Z986⟩,⟨Z1762,Z5301,Z1762,Z1762⟩,⟨(R u49 Z2586 49),(R Z5984 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z283,(R Z3998 u72 72),(R Z7697 u92 92),Z283⟩,⟨Z1167,(R Z4797 u72 72),Z1167,Z1167⟩,⟨Z1960,Z5419,Z1960,Z1960⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6360 u92 92),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z503,(R Z4235 u112 112),Z503,Z503⟩,⟨Z1375,(R Z4903 u72 72),Z1375,Z1375⟩,⟨Z2154,Z5531,Z2154,Z2154⟩,⟨(R u128 Z3294 128),(R Z6680 u122 122),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4431,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1531 93),Z5164,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),Z5678,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3531,(R Z7029 u123 123),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,Z7522,(R u65 Z125 65)⟩,⟨Z1016,(R Z4675 u112 112),Z1016,Z1016⟩,⟨Z1821,Z5328,Z1821,Z1821⟩,⟨(R u113 Z2719 113),(R Z6080 u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u39 Z307 39),(R (R Z4030 u72 72) u112 112),Z7771,(R u39 Z307 39)⟩,⟨Z1196,(R Z4817 u72 72),Z1196,Z1196⟩,⟨(R u39 Z1989 39),Z5442,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2939 113),(R Z6444 u123 123),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4278,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u12 Z1416 12),Z5086,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2212 u44 44),Z5570,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3341,Z6793,Z3341,Z3341⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4470,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1569 29),Z5207,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5719,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3591,(R Z7092 u122 122),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R Z7209 u116 116),(R u65 Z27 65)⟩,⟨Z926,Z4526,Z926,Z926⟩,⟨(R u80 Z1646 80),Z5234,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2511 113),(R Z5797 u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3866,(R Z7609 u122 122),(R Z191 u76 76)⟩,⟨(R u93 Z1083 93),(R Z4756 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1862 108),Z5362,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2777,(R Z6190 u92 92),Z2777,Z2777⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4148,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),(R (R Z4844 u72 72) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2043,Z5479,Z2043,Z2043⟩,⟨(R Z3022 u60 60),(R (R Z6524 u92 92) u122 122),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4351 u112 112),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1484 93),Z5114,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2304 45),(R Z5612 u112 112),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3451,(R Z6834 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,Z7311,(R u1 Z44 1)⟩,⟨Z962,Z4552,Z962,Z962⟩,⟨Z1735,Z5266,Z1735,Z1735⟩,⟨(R u49 Z2530 49),Z5862,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z256,Z3946,(R Z7662 u24 24),Z256⟩,⟨Z1134,(R (R Z4779 u72 72) u112 112),Z1134,Z1134⟩,⟨Z1937,Z5388,Z1937,Z1937⟩,⟨(R u56 Z2794 56),Z6253,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z465,Z4195,Z465,Z465⟩,⟨Z1350,(R Z4870 u72 72),Z1350,Z1350⟩,⟨Z2107,Z5514,Z2107,Z2107⟩,⟨Z3183,(R Z6596 u123 123),Z3183,Z3183⟩⟩,⟨⟨(R Z694 u16 16),(R Z4402 u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),Z5139,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2328 109),Z5654,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3495,Z6950,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,(R Z7495 u116 116),(R u1 Z91 1)⟩,⟨Z992,Z4618,Z992,Z992⟩,⟨(R u39 Z1782 39),Z5312,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2591 49),Z5993,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z293,(R Z4003 u72 72),(R Z7708 u92 92),Z293⟩,⟨(R Z1172 u24 24),(R Z4801 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1965,Z5425,Z1965,Z1965⟩,⟨(R u56 Z2843 56),Z6384,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z507 u76 76),Z4248,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1384,Z5061,Z1384,Z1384⟩,⟨(R Z2159 u44 44),(R Z5537 u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3317,(R Z6696 u123 123),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z758 80),Z4443,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1535 93),(R Z5178 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2364 109),Z5692,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3540,Z7045,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R Z7533 u116 116),(R u65 Z129 65)⟩,⟨(R Z1036 u92 92),Z4691,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1828,Z5334,Z1828,Z1828⟩,⟨(R u56 Z2736 56),Z6115,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u39 Z319 39),(R Z4043 u72 72),(R (R Z7806 u116 116) u123 123),(R u39 Z319 39)⟩,⟨Z1200,(R Z4824 u72 72),Z1200,Z1200⟩,⟨(R u39 Z1999 39),Z5448,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2956,(R Z6456 u24 24),Z2956,Z2956⟩⟩,⟨⟨Z551,(R Z4295 u112 112),Z551,Z551⟩,⟨Z1424,Z5090,Z1424,Z1424⟩,⟨(R u108 Z2220 108),Z5576,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3357,(R Z6800 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4479,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),Z5211,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2424 109),Z5732,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3615,(R Z7110 u24 24),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3679,(R Z7233 u24 24),(R u65 Z31 65)⟩,⟨Z930,Z4531,Z930,Z930⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5241,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z5805,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R (R Z7635 u24 24) u92 92),(R u1 Z195 1)⟩,⟨(R Z1116 u24 24),(R Z4762 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u45 Z1879 45),Z5367,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2781 u120 120),Z6200,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z429,Z4163,Z429,Z429⟩,⟨Z1304,(R Z4850 u72 72),Z1304,Z1304⟩,⟨(R u56 Z2047 56),Z5492,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6538,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4366,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1489 93),Z5118,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2312 45),(R Z5620 u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3456,(R Z6842 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,(R (R Z7332 u24 24) u92 92),(R u65 Z64 65)⟩,⟨Z970,(R Z4572 u112 112),Z970,Z970⟩,⟨Z1750,Z5279,Z1750,Z1750⟩,⟨(R u113 Z2555 113),Z5922,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z262,(R Z3982 u72 72),(R (R Z7673 u24 24) u116 116),Z262⟩,⟨Z1140,(R Z4786 u72 72),Z1140,Z1140⟩,⟨Z1945,Z5402,Z1945,Z1945⟩,⟨(R u39 Z2801 39),Z6276,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u12 Z473 12),Z4207,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R (R Z1357 u92 92) u122 122),(R (R Z4884 u72 72) u112 112),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u109 Z2121 109),Z5520,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3232 u64 64),Z6616,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 Z711 80),Z4416,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1507 29),Z5146,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),Z5662,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3503,(R Z6977 u24 24),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3794,(R Z7504 u24 24),(R u1 Z101 1)⟩,⟨Z999,(R Z4655 u112 112),Z999,Z999⟩,⟨Z1799,Z5317,Z1799,Z1799⟩,⟨(R (R Z2626 u116 116) u123 123),Z6012,(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4007 u72 72),Z7733,(R Z297 u72 72)⟩,⟨Z1180,(R Z4807 u72 72),Z1180,Z1180⟩,⟨Z1972,Z5431,Z1972,Z1972⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z6412,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z512,Z4254,Z512,Z512⟩,⟨Z1403,Z5071,Z1403,Z1403⟩,⟨(R u108 Z2177 108),Z5549,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3326,(R Z6736 u24 24),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4451 u112 112),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1555 29),(R Z5186 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),(R Z5700 u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3564,Z7082,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3843,Z7542,(R u12 Z146 12)⟩,⟨(R (R Z1040 u92 92) u116 116),(R Z4704 u112 112),(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,⟨Z1837,Z5342,Z1837,Z1837⟩,⟨Z2743,Z6136,Z2743,Z2743⟩⟩,⟨⟨(R Z347 u72 72),(R Z4048 u72 72),(R (R Z7835 u116 116) u123 123),(R Z347 u72 72)⟩,⟨Z1238,(R Z4828 u72 72),Z1238,Z1238⟩,⟨(R u39 Z2003 39),Z5454,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2966,(R Z6476 u24 24),Z2966,Z2966⟩⟩,⟨⟨Z557,Z4312,Z557,Z557⟩,⟨(R Z1435 u60 60),Z5096,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u108 Z2270 108),Z5587,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3380,(R Z6812 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z900,(R Z4494 u112 112),Z900,Z900⟩,⟨(R u93 Z1593 93),Z5216,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5738 u112 112),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3619,(R (R Z7116 u24 24) u123 123),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R Z7150 u123 123),(R u65 Z20 65)⟩,⟨Z907,Z4508,Z907,Z907⟩,⟨(R (R Z1628 u24 24) u64 64),Z5223,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2496 49),Z5752,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u12 Z161 12),Z3850,(R Z7568 u24 24),(R u12 Z161 12)⟩,⟨(R u29 Z1056 29),Z4731,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u108 Z1846 108),Z5351,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 Z2749 56),Z6156,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z354,Z4134,Z354,Z354⟩,⟨Z1254,(R Z4836 u72 72),Z1254,Z1254⟩,⟨(R u39 Z2035 39),Z5462,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3011,(R Z6500 u92 92),Z3011,Z3011⟩⟩,⟨⟨(R Z562 u76 76),Z4327,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1472 29),Z5103,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2297 45),Z5597,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3399,(R Z6824 u24 24),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3704,(R Z7266 u116 116),(R u1 Z37 1)⟩,⟨Z936,Z4545,Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5251,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),Z5841,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R Z7644 u24 24),(R u65 Z232 65)⟩,⟨Z1122,(R Z4770 u72 72),Z1122,Z1122⟩,⟨(R u109 Z1906 109),Z5375,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2786 u120 120),Z6216,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4183,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1321,(R Z4858 u72 72),Z1321,Z1321⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z5501 u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6560 u122 122),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4378,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),Z5128,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),Z5637,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3464,(R Z6861 u123 123),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R Z7345 u92 92),(R u65 Z69 65)⟩,⟨Z983,Z4600,Z983,Z983⟩,⟨Z1759,Z5296,Z1759,Z1759⟩,⟨(R u49 Z2577 49),Z5964,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z272,(R Z3992 u72 72),(R (R Z7683 u24 24) u123 123),Z272⟩,⟨Z1146,(R Z4792 u72 72),Z1146,Z1146⟩,⟨Z1951,(R Z5411 u112 112),Z1951,Z1951⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6354 u24 24),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z492,Z4226,Z492,Z492⟩,⟨Z1369,(R Z4893 u72 72),Z1369,Z1369⟩,⟨Z2144,Z5526,Z2144,Z2144⟩,⟨(R u128 Z3246 128),(R (R Z6664 u116 116) u122 122),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R Z745 u16 16),Z4423,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1528 93),Z5159,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2337 45),Z5673,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3521,Z7012,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3806,(R Z7514 u92 92),(R u65 Z116 65)⟩,⟨(R Z1010 u24 24),Z4669,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1817 u103 103),Z5325,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2708 113),(R Z6056 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u39 Z304 39),(R Z4024 u72 72),(R Z7746 u123 123),(R u39 Z304 39)⟩,⟨Z1190,(R Z4814 u72 72),Z1190,Z1190⟩,⟨(R u39 Z1983 39),Z5437,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2901 49),Z6432,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u12 Z519 12),Z4271,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R Z1411 u92 92) u123 123),Z5078,(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,⟨Z2209,Z5557,Z2209,Z2209⟩,⟨Z3335,(R Z6768 u92 92),Z3335,Z3335⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),Z4466,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,⟨(R u29 Z1566 29),Z5199,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2394 45),Z5715,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3578,Z7087,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R Z7203 u24 24),(R u65 Z24 65)⟩,⟨Z923,Z4515,Z923,Z923⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5229,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R Z5774 u112 112),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3856,(R Z7580 u92 92),(R (R Z188 u72 72) u76 76)⟩,⟨(R u93 Z1076 93),(R Z4753 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1853 108),Z5356,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2768,(R Z6185 u24 24),Z2768,Z2768⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4144,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1273 29),(R Z4840 u72 72),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R u39 Z2039 39),Z5474,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z3019,(R Z6516 u92 92),Z3019,Z3019⟩⟩,⟨⟨(R u12 Z568 12),Z4344,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1476 29),Z5109,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2301 45),(R Z5603 u112 112),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3436,(R Z6830 u92 92),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R Z7308 u24 24),(R u1 Z41 1)⟩,⟨Z958,Z4549,Z958,Z958⟩,⟨Z1723,Z5259,Z1723,Z1723⟩,⟨(R u49 Z2527 49),Z5852,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z247,Z3884,(R Z7655 u24 24),Z247⟩,⟨Z1131,(R Z4775 u72 72),Z1131,Z1131⟩,⟨Z1930,Z5381,Z1930,Z1930⟩,⟨(R u56 Z2791 56),Z6244,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u12 Z460 12),Z4188,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1328,(R Z4866 u72 72),Z1328,Z1328⟩,⟨Z2083,Z5510,Z2083,Z2083⟩,⟨(R Z3180 u64 64),Z6584,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z671,Z4394,Z671,Z671⟩,⟨(R u93 Z1499 93),(R Z5133 u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),(R Z5645 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3489,(R Z6890 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R Z7490 u92 92),Z88⟩,⟨Z988,(R Z4604 u112 112),Z988,Z988⟩,⟨Z1763,Z5302,Z1763,Z1763⟩,⟨(R u49 Z2588 49),(R Z5988 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z290,(R Z3999 u72 72),(R (R Z7699 u92 92) u116 116),Z290⟩,⟨(R Z1169 u24 24),(R Z4798 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1961,Z5420,Z1961,Z1961⟩,⟨(R (R Z2838 u103 103) u120 120),Z6368,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z504,(R Z4236 u112 112),Z504,Z504⟩,⟨Z1380,Z5058,Z1380,Z1380⟩,⟨Z2156,Z5533,Z2156,Z2156⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z6682 u123 123),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R u80 Z755 80),Z4435,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1532 93),(R Z5173 u112 112),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2361 109),Z5679,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3534,Z7039,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,Z7523,(R u65 Z126 65)⟩,⟨Z1018,(R Z4676 u112 112),Z1018,Z1018⟩,⟨Z1822,Z5329,Z1822,Z1822⟩,⟨(R u113 Z2720 113),Z6084,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z308,(R (R Z4031 u72 72) u112 112),(R Z7789 u123 123),Z308⟩,⟨Z1197,(R Z4819 u72 72),Z1197,Z1197⟩,⟨(R u39 Z1990 39),Z5443,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R Z2942 u122 122) u123 123),(R (R Z6449 u24 24) u92 92),(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨Z528,Z4280,Z528,Z528⟩,⟨Z1418,Z5087,Z1418,Z1418⟩,⟨Z2215,Z5571,Z2215,Z2215⟩,⟨Z3351,(R Z6794 u24 24),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4471,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1580 93),Z5208,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2398 45),(R Z5720 u112 112),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3596,(R Z7095 u24 24),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R Z7215 u24 24),(R u65 Z28 65)⟩,⟨Z927,Z4527,Z927,Z927⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5235,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2512 113),Z5800,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3868,(R Z7625 u123 123),(R (R Z192 u72 72) u76 76)⟩,⟨Z1091,(R Z4757 u72 72),Z1091,Z1091⟩,⟨(R Z1867 u116 116),Z5363,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2778,(R Z6192 u92 92),Z2778,Z2778⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4151,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1292 93),(R Z4847 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2044 56),Z5480,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3023 u60 60),(R (R Z6528 u92 92) u123 123),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4352 u112 112),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1485 93),Z5115,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2305 45),Z5616,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3452,(R (R Z6837 u92 92) u123 123),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,Z7312,(R u1 Z45 1)⟩,⟨Z967,Z4556,Z967,Z967⟩,⟨Z1736,Z5267,Z1736,Z1736⟩,⟨(R u49 Z2531 49),(R Z5868 u112 112),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z258,(R Z3978 u72 72),(R Z7663 u24 24),Z258⟩,⟨Z1135,(R Z4782 u72 72),Z1135,Z1135⟩,⟨Z1940,Z5389,Z1940,Z1940⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6256,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u12 Z470 12),Z4200,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R Z1354 u92 92),(R (R Z4871 u72 72) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2110 109),Z5515,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u128 Z3198 128),(R Z6605 u116 116),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4403 u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1504 29),Z5141,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,Z5657,Z2329,Z2329⟩,⟨Z3496,Z6951,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R (R Z7501 u24 24) u92 92),(R u1 Z92 1)⟩,⟨Z993,Z4619,Z993,Z993⟩,⟨(R u39 Z1783 39),Z5314,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2613 113),Z5996,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4004 u72 72),(R (R Z7709 u92 92) u122 122),(R Z294 u72 72)⟩,⟨(R Z1173 u24 24),(R Z4802 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1966,(R Z5426 u112 112),Z1966,Z1966⟩,⟨(R u56 Z2846 56),(R Z6392 u122 122),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z508 u76 76),Z4251,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1385,Z5064,Z1385,Z1385⟩,⟨(R u108 Z2166 108),Z5540,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3318,(R (R Z6704 u122 122) u123 123),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z759 80),Z4444,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1536 93),Z5181,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2365 109),(R Z5693 u112 112),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3542,Z7054,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,Z7535,(R u65 Z130 65)⟩,⟨(R (R Z1037 u92 92) u116 116),(R Z4701 u112 112),(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,⟨Z1830,(R Z5335 u112 112),Z1830,Z1830⟩,⟨(R u56 Z2737 56),Z6120,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4044 u72 72),(R Z7809 u122 122),(R u39 Z320 39)⟩,⟨Z1228,(R Z4825 u72 72),Z1228,Z1228⟩,⟨(R u39 Z2000 39),(R Z5449 u112 112),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2963,(R Z6460 u24 24),Z2963,Z2963⟩⟩,⟨⟨Z554,(R Z4296 u112 112),Z554,Z554⟩,⟨(R u12 Z1425 12),Z5091,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u108 Z2222 108),(R Z5579 u112 112),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3359,(R Z6806 u24 24),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4486,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),Z5212,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2433 u103 103) u112 112),(R Z5733 u112 112),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3616,(R (R Z7112 u24 24) u116 116),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3680,(R Z7234 u24 24),(R u65 Z32 65)⟩,⟨Z931,Z4532,Z931,Z931⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5242 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z5806,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3876,(R (R (R Z7637 u24 24) u92 92) u116 116),(R u1 Z200 1)⟩,⟨(R Z1117 u24 24),(R (R Z4763 u72 72) u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u45 Z1880 45),(R Z5368 u112 112),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2782 u120 120),Z6201,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4170 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,(R Z4852 u72 72),Z1307,Z1307⟩,⟨Z2048,Z5493,Z2048,Z2048⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6540,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4367,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),Z5121,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),Z5623,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3458,Z6848,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3741,(R Z7335 u24 24),(R u65 Z65 65)⟩,⟨Z971,Z4583,Z971,Z971⟩,⟨Z1752,(R Z5280 u112 112),Z1752,Z1752⟩,⟨(R u113 Z2558 113),(R Z5942 u122 122),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z263,(R Z3983 u72 72),(R (R Z7674 u24 24) u116 116),Z263⟩,⟨Z1142,(R Z4787 u72 72),Z1142,Z1142⟩,⟨Z1946,(R Z5403 u112 112),Z1946,Z1946⟩,⟨(R u39 Z2804 39),Z6280,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u12 Z475 12),Z4210,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1358 u122 122),(R Z4887 u72 72),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u109 Z2122 109),Z5521,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3233 u64 64),(R Z6620 u122 122),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z712 80),Z4418,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1508 29),Z5147,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),Z5666,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3505,(R Z6978 u24 24),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3797,(R (R Z7506 u24 24) u116 116),(R u1 Z102 1)⟩,⟨Z1003,(R Z4656 u112 112),Z1003,Z1003⟩,⟨Z1811,Z5318,Z1811,Z1811⟩,⟨(R u56 Z2647 56),Z6016,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4008 u72 72),(R Z7735 u116 116),(R Z299 u72 72)⟩,⟨Z1181,(R (R Z4808 u72 72) u112 112),Z1181,Z1181⟩,⟨Z1973,Z5432,Z1973,Z1973⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z6416,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u12 Z513 12),Z4258,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R Z1407 u92 92),Z5072,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2180,Z5550,Z2180,Z2180⟩,⟨Z3327,(R Z6737 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R Z4452 u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,⟨(R u29 Z1556 29),Z5192,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z5701 u112 112),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3566,(R Z7083 u24 24),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3845,(R Z7543 u122 122),(R u12 Z152 12)⟩,⟨(R (R Z1041 u92 92) u116 116),(R Z4706 u112 112),(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,⟨(R Z1840 u44 44),Z5343,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u56 Z2745 56),Z6140,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4123,(R Z7844 u123 123),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z4829 u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2030,Z5455,Z2030,Z2030⟩,⟨(R Z2968 u60 60),(R Z6480 u24 24),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z558,Z4313,Z558,Z558⟩,⟨(R u29 Z1468 29),(R Z5097 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5589,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3392,(R (R Z6818 u24 24) u92 92),Z3392,Z3392⟩⟩,⟨⟨Z901,(R Z4495 u112 112),Z901,Z901⟩,⟨(R u93 Z1594 93),(R Z5217 u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5741,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3620,(R Z7120 u92 92),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39387 ok39387)
