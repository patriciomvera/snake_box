import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s32972 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 66528306077753) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 17047249022) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 7895981168451274506268) (lf 8523358271) (lf 8523358271)) (node (lf 1728715) (lf 91269397528596) (lf 1728715) (lf 1728715))) (node (node (lf 40134926016521) (lf 3195139) (lf 40134926016521) (lf 40134926016521)) (node (lf 828755251310133384) (lf 918839882200670272) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8486466154191170060422) (lf 8855256902879259574312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258149) (lf 134155988795496) (lf 7047258149) (lf 7047258149))) (node (node (lf 2080497671) (lf 3440961) (lf 2080497671) (lf 2080497671)) (node (lf 29140480991253) (lf 7822338300747308433424) (lf 29140480991253) (lf 29140480991253)) (node (lf 614415) (lf 9372062992111659581512) (lf 614415) (lf 614415)) (lf 9150666052579048063144)) (node (node (lf 100615985488007) (lf 3187075) (lf 100615985488007) (lf 100615985488007)) (node (lf 66524279136309) (lf 117659421818926) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426915254295) (lf 972885282054144068) (lf 65426915254295) (lf 65426915254295)) (lf 16577896691))) (node (node (node (lf 1597579) (lf 16712114409) (lf 1597579) (lf 1597579)) (node (lf 8412490009117514285188) (lf 864780749256523806) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325151) (lf 8855401011470265925660) (lf 17114325151) (lf 17114325151)) (node (lf 1810637) (lf 9002758795676143108132) (lf 1810637) (lf 1810637))) (node (node (lf 7379454313395251101828) (lf 3326217) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 24741897609229) (lf 1080976068271767619) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745221) (lf 9150666016837537234984) (lf 57730333745221) (lf 57730333745221)) (lf 1892455)) (node (node (lf 1187857) (lf 3244369) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 117658213859356) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510190609) (lf 698139315498287116) (lf 6510190609) (lf 6510190609)) (lf 62129722466349)) (node (node (lf 1269899) (lf 864770297789153296) (lf 1269899) (lf 1269899)) (node (lf 136902151184565) (lf 109963377180726) (lf 136902151184565) (lf 136902151184565)) (node (lf 118211661586583) (lf 91268592222216) (lf 118211661586583) (lf 118211661586583)) (lf 16443662549))) (node (node (node (lf 10000343173) (lf 1941693) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360903) (lf 918828892922937388) (lf 100617059360903) (lf 100617059360903)) (node (lf 581699) (lf 7822239229252087496734) (lf 581699) (lf 581699)) (node (lf 17114587351) (lf 7969885242734605287460) (lf 17114587351) (lf 17114587351))) (node (node (lf 42334217707533) (lf 3440927) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062952877763674252) (lf 1144050657881211000) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668906121) (lf 8855401021365870575662) (lf 128107668906121) (lf 128107668906121)) (lf 16040911047)) (node (node (lf 12013723795) (lf 3440987) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 131951999451166) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 1044920335768289302) (lf 1744981) (lf 1744981)) (lf 1957999)) (node (node (lf 10551960982613777399822) (lf 12215148598) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 417835) (lf 112163608428616) (lf 417835) (lf 417835)) (node (lf 66526426882121) (lf 8560262102494514708488) (lf 66526426882121) (lf 66526426882121)) (lf 69827109511255))) (node (node (node (lf 2617368583) (lf 17114800369) (lf 2617368583) (lf 2617368583)) (node (lf 31338833158153) (lf 918833285130903604) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747289221) (lf 9371900839435329765406) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 127555697705016) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093893) (lf 3457327) (lf 112710479093893) (lf 112710479093893)) (node (lf 1071961176664260750) (lf 139647641436176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7315496973) (lf 9371954895824997842998) (lf 7315496973) (lf 7315496973)) (lf 108807751488355205487591464)) (node (node (lf 117108525670533) (lf 3228009) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 100067101294636) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307415701) (lf 13154607172) (lf 119311307415701) (lf 119311307415701)) (lf 1144045712696983726)) (node (node (lf 15101075613) (lf 14362001475) (lf 15101075613) (lf 15101075613)) (node (lf 4094074925) (lf 136353669906516) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627905638600) (lf 90169483231246) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 140204310323415)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13872496543863466033208) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 878307490923020316) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 7822230220953321111580) (lf 4228243487) (lf 4228243487)) (node (lf 6510321749) (lf 6125057705276382412822) (lf 6510321749) (lf 6510321749))) (node (node (lf 9740205152082650513412) (lf 3293443) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1044936279962468488) (lf 1008913531800387648) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933166964805) (lf 8265042157312772997160) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564517) (lf 135255903092846) (lf 7852564517) (lf 7852564517))) (node (node (lf 96216999387275) (lf 3547567) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538661720085) (lf 9372026932528314974224) (lf 33538661720085) (lf 33538661720085)) (node (lf 7449698319) (lf 9371954912317672259668) (lf 7449698319) (lf 7449698319)) (lf 9150666052578913616040)) (node (node (lf 819742003734659206) (lf 3383707) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737953542185) (lf 139649654702126) (lf 35737953542185) (lf 35737953542185)) (node (lf 103366625961301253300994070) (lf 1044943975603830854) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16577880243))) (node (node (node (lf 1089541) (lf 136905641238713) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 1080953531370700830) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 6420223629252828135454) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338135) (lf 108862657576996) (lf 6510338135) (lf 6510338135))) (node (node (lf 2885804043) (lf 3293461) (lf 2885804043) (lf 2885804043)) (node (lf 59926403915789) (lf 1144026468625399884) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973286921) (lf 7527082324569524437036) (lf 5973286921) (lf 5973286921)) (lf 7047274535)) (node (node (lf 1140957193) (lf 3539285) (lf 1140957193) (lf 1140957193)) (node (lf 134702591025301) (lf 139648446742556) (lf 134702591025301) (lf 134702591025301)) (node (lf 7584096273) (lf 882790748511567884) (lf 7584096273) (lf 7584096273)) (lf 15906726061)) (node (node (lf 10478164998020038606868) (lf 1080943082922860560) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1116998273120780468) (lf 123157516910646) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 135804116066455) (lf 108860778528776) (lf 135804116066455) (lf 135804116066455)) (lf 16712114357))) (node (node (node (lf 11074117765) (lf 14093884496544902529086) (lf 11074117765) (lf 11074117765)) (node (lf 6715398561535624495238) (lf 1080958479508570156) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630403) (lf 9371765731446508404766) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 108862791794726) (lf 1843297) (lf 1843297))) (node (node (lf 86321394720907) (lf 3227941) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049777679) (lf 94567664025616) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 9371954891426951331886) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15503777959)) (node (node (lf 29139004465171) (lf 3375457) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633159703) (lf 95668786282536) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610181) (lf 11006148635) (lf 64327403610181) (lf 64327403610181)) (lf 69826438324271)) (node (node (lf 12819095695) (lf 13087801408) (lf 12819095695) (lf 12819095695)) (node (lf 1548459) (lf 131954818023496) (lf 1548459) (lf 1548459)) (node (lf 66526963769417) (lf 101164465455116) (lf 66526963769417) (lf 66526963769417)) (lf 69826975031351))) (node (node (node (lf 9597689991) (lf 17114603713) (lf 9597689991) (lf 9597689991)) (node (lf 10920724715757726105608) (lf 1080971125033140276) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8412670170696942895236) (lf 9150593953745941037086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 135252279214136) (lf 1892547) (lf 1892547))) (node (node (lf 7526974222789667537028) (lf 3359031) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 6715371526736136437776) (lf 3691421747) (lf 3691421747)) (node (lf 130305886871693) (lf 9371900858127027437632) (lf 130305886871693) (lf 130305886871693)) (lf 136904835915977)) (node (node (lf 954848892909928580) (lf 3457393) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968418983) (lf 116559775957036) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206549) (lf 15838961772) (lf 134705007206549) (lf 134705007206549)) (lf 7584211049)) (node (node (lf 123158188507292) (lf 15033172035) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953559213) (lf 136353804124246) (lf 12953559213) (lf 12953559213)) (node (lf 778333) (lf 9076536752677232869390) (lf 778333) (lf 778333)) (lf 9372063017957968363734)))) (node (node (node (node (lf 1335429) (lf 136905775554793) (lf 1335429) (lf 1335429)) (node (lf 95119098552453) (lf 954870333855924252) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575599) (lf 8855337961075482624028) (lf 12953575599) (lf 12953575599)) (node (lf 6241755165) (lf 101165136543766) (lf 6241755165) (lf 6241755165))) (node (node (lf 110510650499207) (lf 3449251) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745468587) (lf 1144021520621748288) (lf 11745468587) (lf 11745468587)) (node (lf 7047028807) (lf 8265060171711282511912) (lf 7047028807) (lf 7047028807)) (node (lf 15638241477) (lf 8781541999571487998020) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911371) (lf 3260741) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593222676) (lf 94568469331996) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 630801) (lf 9150666047623862812768) (lf 630801) (lf 630801)) (lf 15906726059)) (node (node (lf 963870386419851398) (lf 3506559) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11511308765289750364200) (lf 112162266251316) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 119311441748119) (lf 1071975468972752984) (lf 119311441748119) (lf 119311441748119)) (lf 66528305913909))) (node (node (node (lf 4630585349) (lf 136904835801273) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 918826693899681832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926223011896) (lf 8855193846986918133790) (lf 175926223011896) (lf 175926223011896)) (node (lf 778327) (lf 130852890460196) (lf 778327) (lf 778327))) (node (node (lf 11476787339) (lf 3375389) (lf 11476787339) (lf 11476787339)) (node (lf 95119232770189) (lf 1080987066810892384) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147973) (lf 8265060173910305767468) (lf 128106595147973) (lf 128106595147973)) (lf 7986798663)) (node (node (lf 9731956873) (lf 3539287) (lf 9731956873) (lf 9731956873)) (node (lf 6936804533563976614036) (lf 98966650126366) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102158438002440724053245970) (lf 1107970729880502284) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16175177933)) (node (node (lf 14832345237) (lf 10940039198) (lf 14832345237) (lf 14832345237)) (node (lf 516157) (lf 109964048269376) (lf 516157) (lf 516157)) (node (lf 9076770979996205891734) (lf 134149546344456) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16443547829))) (node (node (node (lf 13221798021) (lf 17114783983) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 864786796906020910) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943860034904130) (lf 9371810767442782191646) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843421) (lf 130853024677926) (lf 1843421) (lf 1843421))) (node (node (lf 112710479093899) (lf 3309863) (lf 112710479093899) (lf 112710479093899)) (node (lf 96218744414351) (lf 105562780467216) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772262603) (lf 9371954894725486215220) (lf 15772262603) (lf 15772262603)) (lf 66528037642313)) (node (node (lf 46731190509573) (lf 3514795) (lf 46731190509573) (lf 46731190509573)) (node (lf 93696104703966975552176150) (lf 112161460944936) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632900) (lf 882796796832153638) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140203907735727)) (node (node (lf 10671595665) (lf 13691543628) (lf 10671595665) (lf 10671595665)) (node (lf 1564827) (lf 117661435084876) (lf 1564827) (lf 1564827)) (node (lf 12691900407449987498056) (lf 130851279847436) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 136905775538359))) (node (node (node (lf 10134610055) (lf 1974497) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402149) (lf 963877534855512118) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217821732469624815622) (lf 9372062969021915398174) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 118760544075846) (lf 1925283) (lf 1925283))) (node (node (lf 7527046286980976582788) (lf 3359035) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12148170899) (lf 7527082309176361648144) (lf 12148170899) (lf 12148170899)) (node (lf 1062970472097464516) (lf 9371954901322555981888) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 136904835899593)) (node (node (lf 1237015) (lf 3309941) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 136350985551916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406036) (lf 891813889544077368) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16175194349)) (node (node (lf 1335331) (lf 16107044931) (lf 1335331) (lf 1335331)) (node (lf 1548469) (lf 139653010145376) (lf 1548469) (lf 1548469)) (node (lf 104576584825608356753915930) (lf 127552879132686) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9372063017957162926262)))) (node (node (node (node (lf 1335431) (lf 16712130745) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 1144003926019784732) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 8855355975473992138780) (lf 12819292319) (lf 12819292319)) (node (lf 15101304989) (lf 9076626829067826954262) (lf 15101304989) (lf 15101304989))) (node (node (lf 110512261111941) (lf 3178761) (lf 110512261111941) (lf 110512261111941)) (node (lf 15772016811) (lf 954875276826345507) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 9371909852132142661672) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 8707836088069808390212) (lf 15906676901) (lf 15906676901))) (node (node (lf 783705509597364358) (lf 3211591) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 99517816152213) (lf 105563585773596) (lf 99517816152213) (lf 99517816152213)) (node (lf 925793) (lf 747682759421771784) (lf 925793) (lf 925793)) (lf 1071986469458493610)) (node (node (lf 253979) (lf 9664225296) (lf 253979) (lf 253979)) (node (lf 136901614297269) (lf 131953475846196) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804250415303) (lf 81372987424776) (lf 135804250415303) (lf 135804250415303)) (lf 112434528969722038816768052))) (node (node (node (lf 2483200005) (lf 2007277) (lf 2483200005) (lf 2483200005)) (node (lf 96218610196615) (lf 783720904101576748) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953559225) (lf 9371720695450234617886) (lf 12953559225) (lf 12953559225)) (node (lf 778271) (lf 7305793448880598712356) (lf 778271) (lf 778271))) (node (node (lf 1155085) (lf 3490077) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 1144037463741677664) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 8264961095818015064110) (lf 128106595147913) (lf 128106595147913)) (lf 16577798375)) (node (node (lf 1543675923) (lf 3293529) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 112160789856286) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 747682760227078164) (lf 16309215443) (lf 16309215443)) (lf 15906676909)) (node (node (lf 1302559) (lf 11678277678) (lf 1302559) (lf 1302559)) (node (lf 516147) (lf 123158187999296) (lf 516147) (lf 516147)) (node (lf 53332287348821) (lf 7969876220142187741192) (lf 53332287348821) (lf 53332287348821)) (lf 2023543))) (node (node (node (lf 1543577607) (lf 2089209) (lf 1543577607) (lf 1543577607)) (node (lf 57727112241189) (lf 1080959579020197934) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 7822338308443889827870) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 7305793449980110340134) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293082253) (lf 3391789) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384938639) (lf 117657408552976) (lf 131403384938639) (lf 131403384938639)) (node (lf 5167996997) (lf 9371846809433940754486) (lf 5167996997) (lf 5167996997)) (lf 108807751488355205487820872)) (node (node (lf 99516339626131) (lf 3309923) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669491) (lf 136350717116456) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400518164) (lf 1071947981182058534) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9372026984762366017710)) (node (node (lf 15100797073) (lf 14228414548) (lf 15100797073) (lf 15100797073)) (node (lf 855787295240175770) (lf 139651667968076) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 136903762043093) (lf 6051198666989325418510) (lf 136903762043093) (lf 136903762043093)) (lf 136905775308983))) (node (node (node (lf 13355901063) (lf 16175079617) (lf 13355901063) (lf 13355901063)) (node (lf 101716168319113) (lf 1080963973643788342) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023044231) (lf 7822230227550390878248) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876069) (lf 130856380121176) (lf 1876069) (lf 1876069))) (node (node (lf 3154255887) (lf 3522875) (lf 3154255887) (lf 3154255887)) (node (lf 16308920467) (lf 7896107262643771342864) (lf 16308920467) (lf 16308920467)) (node (lf 8707854107422429315212) (lf 8265105225299742343240) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 136905372803241)) (node (node (lf 10256777044238822162438) (lf 3375481) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651826838) (lf 105564793733166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 1107986671658254392) (lf 1761367) (lf 1761367)) (lf 1990771)) (node (node (lf 417827) (lf 16644595832) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 7822131141761518780444) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 7969885230639977381902) (lf 1810587) (lf 1810587)) (lf 66528440295513))))) (node (node (node (node (node (lf 155653) (lf 66528305946681) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 756694358065217564) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 8264916049926136627228) (lf 4228309039) (lf 4228309039)) (node (lf 1728667) (lf 101165002326036) (lf 1728667) (lf 1728667))) (node (node (lf 9740061023700435124228) (lf 3219847) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1044936279962468516) (lf 918841539252813888) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1035945575395639430) (lf 9371765736944066543656) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693637) (lf 135255500439656) (lf 7315693637) (lf 7315693637))) (node (node (lf 3154239495) (lf 3473729) (lf 3154239495) (lf 3154239495)) (node (lf 64324987412517) (lf 8855355968876922372112) (lf 64324987412517) (lf 64324987412517)) (node (lf 909383) (lf 8855446073854818779212) (lf 909383) (lf 909383)) (lf 8855486620552901755048)) (node (node (lf 118208171532423) (lf 3219847) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558569) (lf 123156980039726) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426781003799) (lf 972885279906660420) (lf 65426781003799) (lf 65426781003799)) (lf 16443662547))) (node (node (node (lf 1335443) (lf 16712114393) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 864777994370547742) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9371810785588483047582) (lf 8855446047466539712540) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14832738461) (lf 9076545771971115532324) (lf 14832738461) (lf 14832738461))) (node (node (lf 900812293645844612) (lf 3244301) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59926403964965) (lf 1080976073842098252) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933166948361) (lf 9372026945722454507560) (lf 48933166948361) (lf 48933166948361)) (lf 7449944167)) (node (node (lf 9346855575561) (lf 3195219) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859493557) (lf 123155772080156) (lf 134702859493557) (lf 134702859493557)) (node (lf 7583932433) (lf 698140415009931276) (lf 7583932433) (lf 7583932433)) (lf 16175177963)) (node (node (lf 1286173) (lf 918841536031588368) (lf 1286173) (lf 1286173)) (node (lf 136901614280873) (lf 112162400469046) (lf 136901614280873) (lf 136901614280873)) (node (lf 135804116164759) (lf 7969741112153366380552) (lf 135804116164759) (lf 135804116164759)) (lf 16443662517))) (node (node (node (lf 11074084997) (lf 134156258083004) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 918841537910636588) (lf 127005875364007) (lf 127005875364007)) (node (lf 614467) (lf 7896026205547059920926) (lf 614467) (lf 614467)) (node (lf 14967038111) (lf 8781695104366632828964) (lf 14967038111) (lf 14967038111))) (node (node (lf 24740957888517) (lf 3490079) (lf 24740957888517) (lf 24740957888517)) (node (lf 8707709974640019669132) (lf 85771570872336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044953874296258756) (lf 9371909855430677545006) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16040911015)) (node (node (lf 14161207443) (lf 3490139) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508503) (lf 136350046027806) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972369429) (lf 1071941933532561430) (lf 48933972369429) (lf 48933972369429)) (lf 8523751535)) (node (node (lf 10671546511) (lf 12214362166) (lf 10671546511) (lf 10671546511)) (node (lf 94905178124558540946620442) (lf 116561655005256) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287332425) (lf 78074720927756) (lf 53332287332425) (lf 53332287332425)) (lf 69827109511223))) (node (node (node (lf 2617434119) (lf 17114800353) (lf 2617434119) (lf 2617434119)) (node (lf 57728185999397) (lf 1008905283517022260) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172896167502018) (lf 9150548917749667250206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 129754720993336) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835717) (lf 3506479) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071961176664227982) (lf 7379400270195359711248) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928551661581) (lf 8265042170506912530496) (lf 59928551661581) (lf 59928551661581)) (lf 108807751488355205353373736)) (node (node (lf 117110136348821) (lf 3309929) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669479) (lf 105564659515436) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771093) (lf 13288824902) (lf 134704738771093) (lf 134704738771093)) (lf 1974385)) (node (node (lf 15101075601) (lf 14362894422) (lf 15101075601) (lf 15101075601)) (node (lf 4094074909) (lf 139652204838996) (lf 4094074909) (lf 4094074909)) (node (lf 1117015867454570708) (lf 7231862345302922264590) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 140204310323383)))) (node (node (node (node (lf 1106053) (lf 13872496543862660726840) (lf 1106053) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 900827138327379996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341871) (lf 9371765730346996776988) (lf 8523341871) (lf 8523341871)) (node (lf 6510321741) (lf 90170020102166) (lf 6510321741) (lf 6510321741))) (node (node (lf 9740205152083120300038) (lf 3318163) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1044936279962452104) (lf 1080969471201927232) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259987013) (lf 9150485872852442087464) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 7305793459875714990136) (lf 6778560549) (lf 6778560549))) (node (node (lf 87420906365063) (lf 3178821) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987297813) (lf 9372062961325334003728) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449665551) (lf 9372026969911710318676) (lf 7449665551) (lf 7449665551)) (lf 1925227)) (node (node (lf 963857191810515078) (lf 3408255) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 66524816023605) (lf 100067638165556) (lf 66524816023605) (lf 66524816023605)) (node (lf 103367511432038939215151126) (lf 1071965573368102982) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1108019665060905138))) (node (node (node (lf 872488965) (lf 16712016089) (lf 872488965) (lf 872488965)) (node (lf 30239724199943) (lf 1144003926154002462) (lf 30239724199943) (lf 30239724199943)) (node (lf 1441187619047702584) (lf 6715371534432717832222) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 794719) (lf 118758262374436) (lf 794719) (lf 794719))) (node (node (lf 9597722763) (lf 3162391) (lf 9597722763) (lf 9597722763)) (node (lf 11068316684945203691532) (lf 963886881576763476) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7047028745) (lf 7822230229749414133804) (lf 7047028745) (lf 7047028745)) (lf 7986864231)) (node (node (lf 1224988445433233416) (lf 3359063) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 103915996881045) (lf 92369580261406) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396716473472743178256) (lf 891797947766325260) (lf 12396716473472743178256) (lf 12396716473472743178256)) (lf 130307900154029)) (node (node (lf 10478164998020038606860) (lf 1080971122617221136) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1116994424628740264) (lf 131953610063926) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 9076798002144061571270) (lf 118756383326216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905641205941))) (node (node (node (lf 13221601413) (lf 14093884496544902398014) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707362447522) (lf 1080971124496269356) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663171) (lf 7822284265248361283614) (lf 1663171) (lf 1663171)) (node (lf 6510321753) (lf 118758396592166) (lf 6510321753) (lf 6510321753))) (node (node (lf 95117487743115) (lf 3309861) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142112669538808283150) (lf 95667175669776) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1044953874296258696) (lf 7527091336166825705524) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 9076870068535266164902)) (node (node (lf 46731190509587) (lf 3408225) (lf 46731190509587) (lf 46731190509587)) (node (lf 93694038668630720082395158) (lf 100066832859176) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48933972254741) (lf 11007123492) (lf 48933972254741) (lf 48933972254741)) (lf 8523735087)) (node (node (lf 14966579343) (lf 13423108168) (lf 14966579343) (lf 14966579343)) (node (lf 1548443) (lf 136352864600136) (lf 1548443) (lf 1548443)) (node (lf 103972048137830297584173128) (lf 118756651761676) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 113038991888536552793096246))) (node (node (node (lf 10134560903) (lf 2040049) (lf 10134560903) (lf 10134560903)) (node (lf 10920940896786378440740) (lf 1116991674574110772) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8412670172895966150788) (lf 9371954882630858309662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 108864805060676) (lf 1892515) (lf 1892515))) (node (node (lf 7527046280383705464964) (lf 3424567) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557187603) (lf 7895963147455695224848) (lf 3557187603) (lf 3557187603)) (node (lf 130306960629957) (lf 8855401031261475225664) (lf 130306960629957) (lf 130306960629957)) (lf 136904835915945)) (node (node (lf 954862087519248530) (lf 3482023) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015642742935) (lf 117659287601196) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 15973179502) (lf 134704470204565) (lf 134704470204565)) (lf 7584194665)) (node (node (lf 1008911880251736208) (lf 15033983072) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1581245) (lf 139652339056726) (lf 1581245) (lf 1581245)) (node (lf 761939) (lf 91268994875406) (lf 761939) (lf 761939)) (lf 9372063017957968363702)))) (node (node (node (node (lf 1597573) (lf 136905775554745) (lf 1597573) (lf 1597573)) (node (lf 99517145063557) (lf 963859940924637212) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575583) (lf 9371846795140289593372) (lf 12953575583) (lf 12953575583)) (node (lf 15101305045) (lf 118757322850326) (lf 15101305045) (lf 15101305045))) (node (node (lf 110512261111943) (lf 3482023) (lf 110512261111943) (lf 110512261111943)) (node (lf 11611234443) (lf 918844288233209928) (lf 11611234443) (lf 11611234443)) (node (lf 4899528713) (lf 8265096200508301541416) (lf 4899528713) (lf 4899528713)) (node (lf 15638241445) (lf 9002902928456405270596) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911367) (lf 3293509) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740197) (lf 95667980976156) (lf 101716973740197) (lf 101716973740197)) (node (lf 794697) (lf 9372026976508780085344) (lf 794697) (lf 794697)) (lf 16040943819)) (node (node (lf 7896026205551422750854) (lf 3539327) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11511308769138242404392) (lf 116560312827956) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 122610110881991) (lf 1108013062084804712) (lf 122610110881991) (lf 122610110881991)) (lf 13724918087124272316500))) (node (node (node (lf 1409392645) (lf 9187586568371679461560) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 918841537642201128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575609) (lf 9150341752166807830558) (lf 12953575609) (lf 12953575609)) (node (lf 8523604055) (lf 134151425392676) (lf 8523604055) (lf 8523604055))) (node (node (lf 13624270987) (lf 3391773) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125925) (lf 1080987068958376032) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 8855392013067104190508) (lf 110514274869385) (lf 110514274869385)) (lf 7986798631)) (node (node (lf 9731940489) (lf 3178841) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424759972) (lf 100066161770526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 747682759824424974) (lf 14430150867) (lf 14430150867)) (lf 16175177901)) (node (node (lf 12684861581) (lf 10603749406) (lf 12684861581) (lf 12684861581)) (node (lf 499755) (lf 112163071557696) (lf 499755) (lf 499755)) (node (lf 9076798002144061472918) (lf 135249057988616) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16443416757))) (node (node (node (lf 7231862348606289805445) (lf 17114783967) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1384489) (lf 878307492130979886) (lf 1384489) (lf 1384489)) (node (lf 97926090784102505085681668) (lf 8855337962174994251806) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843417) (lf 134151559610406) (lf 1843417) (lf 1843417))) (node (node (lf 86321394720901) (lf 3326247) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971431) (lf 109960827043856) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980235) (lf 8265006136212335362102) (lf 13758980235) (lf 13758980235)) (lf 66528037642281)) (node (node (lf 46732801187861) (lf 3539297) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 116559507521576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762089264516544363790356) (lf 891803996086911014) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 140203773485231)) (node (node (lf 12953313437) (lf 13690830915) (lf 12953313437) (lf 12953313437)) (node (lf 1466539) (lf 123158993305676) (lf 1466539) (lf 1466539)) (node (lf 12691900407449987481672) (lf 135249326424076) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 140204444672215))) (node (node (node (lf 11208351879) (lf 1974465) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335497) (lf 1008906383028650038) (lf 101716168335497) (lf 101716168335497)) (node (lf 127008023060679) (lf 8264916056523206393896) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990851) (lf 130855172161606) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3391803) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 7822230214356251344912) (lf 16308936883) (lf 16308936883)) (node (lf 990904631520952460) (lf 9150666030031676768320) (lf 990904631520952460) (lf 990904631520952460)) (lf 136904835899561)) (node (node (lf 47832447049751) (lf 3162487) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 139649520484396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9002984002601856041108) (lf 1044936279022436408) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16175194345)) (node (node (lf 303139) (lf 16107724912) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 136355548954736) (lf 12684992669) (lf 12684992669)) (node (lf 1827037) (lf 129751902421006) (lf 1827037) (lf 1827037)) (lf 2039929)))) (node (node (node (node (lf 1597575) (lf 136905775456473) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 1144021518205829148) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325175) (lf 8855392004271011168284) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 8560262110191096102934) (lf 14832804045) (lf 14832804045))) (node (node (lf 110512261177481) (lf 3211529) (lf 110512261177481) (lf 110512261177481)) (node (lf 15771984011) (lf 954875276826345539) (lf 15771984011) (lf 15771984011)) (node (lf 5973286981) (lf 8855446054063609479208) (lf 5973286981) (lf 5973286981)) (node (lf 16443547845) (lf 8560262136579375169606) (lf 16443547845) (lf 16443547845))) (node (node (lf 783713206245908618) (lf 3260743) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702322573477) (lf 109961632350236) (lf 134702322573477) (lf 134702322573477)) (node (lf 794641) (lf 10402988040) (lf 794641) (lf 794641)) (lf 1941613)) (node (node (lf 1286299) (lf 13087408144) (lf 1286299) (lf 1286299)) (node (lf 106115288719529) (lf 136351522422836) (lf 106115288719529) (lf 106115288719529)) (node (lf 119311441649815) (lf 82472499068936) (lf 119311441649815) (lf 119311441649815)) (lf 13724918087123332661300))) (node (node (node (lf 4630683653) (lf 2007261) (lf 4630683653) (lf 4630683653)) (node (lf 127005338443943) (lf 810742501865848876) (lf 127005338443943) (lf 127005338443943)) (node (lf 1581245) (lf 8264925058224903012382) (lf 1581245) (lf 1581245)) (node (lf 8523603999) (lf 7969876235535350530084) (lf 8523603999) (lf 8523603999))) (node (node (lf 24740957888523) (lf 3522845) (lf 24740957888523) (lf 24740957888523)) (node (lf 846771849111306380) (lf 1117024659922944112) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906181) (lf 9371765740242601426990) (lf 128107668906181) (lf 128107668906181)) (lf 15638257863)) (node (node (lf 10134659219) (lf 3342681) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 116558836432926) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 10403086356) (lf 14430134419) (lf 14430134419)) (lf 130307497500845)) (node (node (lf 34636696838159) (lf 13087653934) (lf 34636696838159) (lf 34636696838159)) (node (lf 516139) (lf 131954281152576) (lf 516139) (lf 516139)) (node (lf 66526426882133) (lf 8560172030501967134728) (lf 66526426882133) (lf 66526426882133)) (lf 69827109511283))) (node (node (node (lf 2617319431) (lf 2089201) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 1080959575597277230) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840344261) (lf 7896161313535881281566) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 107764488110136) (lf 1892581) (lf 1892581))) (node (node (lf 112710479126669) (lf 3457325) (lf 112710479126669) (lf 112710479126669)) (node (lf 855780147877691534) (lf 123154966773776) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241755205) (lf 8265060179407863906358) (lf 6241755205) (lf 6241755205)) (lf 108807751488355205487820840)) (node (node (lf 117108525670547) (lf 3342691) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091751) (lf 139649252048936) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470319301) (lf 12348489755) (lf 134704470319301) (lf 134704470319301)) (lf 1080995317913796782)) (node (node (lf 15101075615) (lf 14227767363) (lf 15101075615) (lf 15101075615)) (node (lf 4362575925) (lf 117661971955796) (lf 4362575925) (lf 4362575925)) (node (lf 136903762043081) (lf 6051207674188580175886) (lf 136903762043081) (lf 136903762043081)) (lf 140204310421719))) (node (node (node (lf 13356032135) (lf 1144050660901912768) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160357) (lf 1080971125167358006) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035945575462789314) (lf 7379517376979811090472) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315726437) (lf 135254426697816) (lf 7315726437) (lf 7315726437))) (node (node (lf 25840603750411) (lf 3350935) (lf 25840603750411) (lf 25840603750411)) (node (lf 8929043885775664726162) (lf 8265042144118633463824) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1062970472097415308) (lf 8855446071655795523656) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 132506789159081)) (node (node (lf 100615985488019) (lf 3424633) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 109962840309806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775720983) (lf 891820483057057819) (lf 52232775720983) (lf 52232775720983)) (lf 7986913395)) (node (node (lf 1351843) (lf 17046683683) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 8264852999531353325596) (lf 4362592311) (lf 4362592311)) (node (lf 1827027) (lf 8781623034677966864398) (lf 1827027) (lf 1827027)) (lf 66528440295481))))) (node (node (node (node (node (lf 90119) (lf 66527500640313) (lf 90119) (lf 90119)) (node (lf 29140078370853) (lf 774708756574732316) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309023) (lf 8855211860285916020764) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 127553281785876) (lf 1663131) (lf 1663131))) (node (node (lf 9740205138888510980100) (lf 3260675) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044928033423917192) (lf 963877535526600768) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1646665) (lf 8265006128515753967656) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 130857722298476) (lf 7315693605) (lf 7315693605))) (node (node (lf 3154370575) (lf 3506497) (lf 3154370575) (lf 3154370575)) (node (lf 31339638464533) (lf 9371900831738748370960) (lf 31339638464533) (lf 31339638464533)) (node (lf 581647) (lf 9371954907919625748556) (lf 581647) (lf 581647)) (lf 9150634525732254580904)) (node (node (lf 118209782210711) (lf 3416479) (lf 118209782210711) (lf 118209782210711)) (node (lf 66524816023607) (lf 131953073193006) (lf 66524816023607) (lf 66524816023607)) (node (lf 65426780905495) (lf 1044942876092203076) (lf 65426780905495) (lf 65426780905495)) (lf 16443662515))) (node (node (node (lf 1597587) (lf 16712114361) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 1008895937332641822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 9371954881531346681884) (lf 1581121) (lf 1581121)) (node (lf 1810589) (lf 101166076067876) (lf 1810589) (lf 1810589))) (node (node (lf 900812294115631238) (lf 3457297) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 33538124849165) (lf 1117004865827602499) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259970569) (lf 9372062974519473537064) (lf 57729259970569) (lf 57729259970569)) (lf 7986815079)) (node (node (lf 1140973581) (lf 3342675) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 131951865233436) (lf 101716973625493) (lf 101716973625493)) (node (lf 7584096329) (lf 747682759690207244) (lf 7584096329) (lf 7584096329)) (lf 132507057873069)) (node (node (lf 10478020865789331144716) (lf 954842291477438480) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 136902151184553) (lf 116560447045686) (lf 136902151184553) (lf 136902151184553)) (node (lf 135804653068487) (lf 101164197019656) (lf 135804653068487) (lf 135804653068487)) (lf 134706483601589))) (node (node (node (lf 13221568645) (lf 2089087) (lf 13221568645) (lf 13221568645)) (node (lf 127005338427527) (lf 954857684640227372) (lf 127005338427527) (lf 127005338427527)) (node (lf 680003) (lf 8264961087021922041886) (lf 680003) (lf 680003)) (node (lf 17114587295) (lf 9076870031144286797860) (lf 17114587295) (lf 17114587295))) (node (node (lf 42334217805837) (lf 3178789) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062952877763625100) (lf 86871082516496) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 972888033719779464) (lf 8855446057362144362542) (lf 972888033719779464) (lf 972888033719779464)) (lf 16577781959)) (node (node (lf 7748434236364146507923) (lf 3539291) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 139648580960286) (lf 30239992635415) (lf 30239992635415)) (node (lf 46734814781461) (lf 1107970730551590934) (lf 46734814781461) (lf 46734814781461)) (lf 69826572574767)) (node (node (lf 12819095703) (lf 12886237248) (lf 12819095703) (lf 12819095703)) (node (lf 1564861) (lf 117661166649416) (lf 1564861) (lf 1564861)) (node (lf 66526963769429) (lf 81373255860236) (lf 66526963769429) (lf 66526963769429)) (lf 66528440279095))) (node (node (node (lf 4764917767) (lf 17114734817) (lf 4764917767) (lf 4764917767)) (node (lf 57727112224777) (lf 1080962877555081268) (lf 57727112224777) (lf 57727112224777)) (node (lf 7822338331541218279556) (lf 9371909846634584522782) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 130854232637496) (lf 1925351) (lf 1925351))) (node (node (lf 112711552966797) (lf 3391797) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959233624260750) (lf 9150296708473952649232) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 8855337980866691924032) (lf 130305886871749) (lf 130305886871749)) (lf 132506789404873)) (node (node (lf 117110136283269) (lf 3342697) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669463) (lf 109962706092076) (lf 135802102669463) (lf 135802102669463)) (node (lf 134705007206597) (lf 14496784472) (lf 134705007206597) (lf 134705007206597)) (lf 62129856946281)) (node (node (lf 105563720745104) (lf 15033172003) (lf 105563720745104) (lf 105563720745104)) (node (lf 4094009373) (lf 123159664394326) (lf 4094009373) (lf 4094009373)) (node (lf 1117015867454570696) (lf 7969732108252646506510) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 140204310192311)))) (node (node (node (node (lf 1138821) (lf 13872496542763149099064) (lf 1138821) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 918823944650850332) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341855) (lf 7822320292945868685340) (lf 8523341855) (lf 8523341855)) (node (lf 6510321693) (lf 7231862349700968775702) (lf 6510321693) (lf 6510321693))) (node (node (lf 9740205152083120300036) (lf 3326211) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1400875) (lf 1080971125838446656) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 9371846801737359360040) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 7969885260326791331908) (lf 15906709733) (lf 15906709733))) (node (node (lf 96216999387271) (lf 3195205) (lf 96216999387271) (lf 96216999387271)) (node (lf 93089501971846011145191444) (lf 86871887822876) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 794701) (lf 9371954913417183887446) (lf 794701) (lf 794701)) (lf 16040960235)) (node (node (lf 963870386419851410) (lf 3441023) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 66524279119913) (lf 105565196386356) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311441748167) (lf 1107994370387132486) (lf 119311441748167) (lf 119311441748167)) (lf 2007157))) (node (node (node (lf 1409359877) (lf 16712016057) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 774711505823563816) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926223028284) (lf 7379454321087469649950) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523620447) (lf 127554355527716) (lf 8523620447) (lf 8523620447))) (node (node (lf 11476770955) (lf 3277079) (lf 11476770955) (lf 11476770955)) (node (lf 11068532865973856059428) (lf 1117010368419266646) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57730333745161) (lf 9371765739143089799212) (lf 57730333745161) (lf 57730333745161)) (lf 7449927751)) (node (node (lf 79724190736521) (lf 3424599) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460757) (lf 94568603549726) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 972862741059141644) (lf 5839167571) (lf 5839167571)) (lf 16175177957)) (node (node (lf 10537312397) (lf 10940022812) (lf 10537312397) (lf 10537312397)) (node (lf 1116998273120780456) (lf 136351656640566) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8191327264458147414166) (lf 127552476479496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905641074869))) (node (node (node (lf 11074183301) (lf 14093884496544365527102) (lf 11074183301) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 1144008874291871788) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 8855301933377975222302) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348696) (lf 127554489745446) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112709673787531) (lf 3326245) (lf 112709673787531) (lf 112709673787531)) (node (lf 11142328850567594852390) (lf 98965710602256) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044953874296242312) (lf 8265042163909842763828) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1908841)) (node (node (lf 46732801122323) (lf 3440993) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104730989123407855654) (lf 105564391079976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327403610133) (lf 11141341222) (lf 64327403610133) (lf 64327403610133)) (lf 132507192090799)) (node (node (lf 14966841503) (lf 13422362691) (lf 14966841503) (lf 14966841503)) (node (lf 1564851) (lf 139651399532616) (lf 1564851) (lf 1564851)) (node (lf 12691792317210438565960) (lf 127552744914956) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 140204444672243))) (node (node (node (lf 11208302727) (lf 2040033) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335525) (lf 878307492667850806) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 9150666011339979096094) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 118760409858116) (lf 1990891) (lf 1990891))) (node (node (lf 7527046286980976582794) (lf 3506487) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7717969971) (lf 7379472327789397770256) (lf 7717969971) (lf 7717969971)) (node (lf 121509793800333) (lf 9371909865326282195008) (lf 121509793800333) (lf 121509793800333)) (lf 128108608430249)) (node (node (lf 954862087049461892) (lf 3391859) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505322663) (lf 123156845821996) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406084) (lf 16375832692) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1657386792662171752)) (node (node (lf 123158188507280) (lf 16107044899) (lf 123158188507280) (lf 123158188507280)) (node (lf 12685058221) (lf 131956428636256) (lf 12685058221) (lf 12685058221)) (node (lf 1007709) (lf 101164599672846) (lf 1007709) (lf 1007709)) (lf 9372063017957968232630)))) (node (node (node (node (lf 1138823) (lf 16712130793) (lf 1138823) (lf 1138823)) (node (lf 125906229469349) (lf 1080949679992627228) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114341567) (lf 7822338307344378200092) (lf 17114341567) (lf 17114341567)) (node (lf 15101305037) (lf 134150485868566) (lf 15101305037) (lf 15101305037))) (node (node (lf 92918464454789) (lf 3514795) (lf 92918464454789) (lf 92918464454789)) (node (lf 15772000427) (lf 1008916278633300040) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745223) (lf 8265105207707556298792) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443613413) (lf 9076689904751377694788) (lf 16443613413) (lf 16443613413))) (node (node (lf 6420178585566483398790) (lf 3342661) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973740181) (lf 98966515908636) (lf 101716973740181) (lf 101716973740181)) (node (lf 925769) (lf 9372063005305799114848) (lf 925769) (lf 925769)) (lf 16040943787)) (node (node (lf 1269787) (lf 1335363) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 117659824472116) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653084887) (lf 76974940848136) (lf 135804653084887) (lf 135804653084887)) (lf 13724918087124272316468))) (node (node (node (lf 2483134469) (lf 1040507) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 1008913530189774888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581247) (lf 9371702681051725103134) (lf 1581247) (lf 1581247)) (node (lf 6376054815) (lf 135250937036836) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624500363) (lf 3440925) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125901) (lf 1117015865977405536) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906183) (lf 8855446056262632734764) (lf 128107668906183) (lf 128107668906183)) (lf 6912794663)) (node (node (lf 79724123619464) (lf 3211609) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759956) (lf 105563719991326) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 10403037198) (lf 16309199059) (lf 16309199059)) (lf 132507057627309)) (node (node (lf 14832345229) (lf 11275624488) (lf 14832345229) (lf 14832345229)) (node (lf 499739) (lf 116561118134336) (lf 499739) (lf 499739)) (node (lf 9076798001593970114710) (lf 7969822176946659196936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 134705544077493))) (node (node (node (lf 1105927) (lf 17114718431) (lf 1105927) (lf 1105927)) (node (lf 31338833174565) (lf 1008901984982138926) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 9150485867354883948574) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 135251071254566) (lf 843877) (lf 843877))) (node (node (lf 95117487743109) (lf 3457321) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384971407) (lf 112159850332176) (lf 131403384971407) (lf 131403384971407)) (node (lf 1053954476615417994) (lf 8265042165009354391606) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 62129453998121)) (node (node (lf 10182981059645553156114) (lf 3162467) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 101717107957927) (lf 123156577386536) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 972868789379727398) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140203773452463)) (node (node (lf 15100797085) (lf 13691805772) (lf 15100797085) (lf 15100797085)) (node (lf 1466523) (lf 131955086458956) (lf 1466523) (lf 1466523)) (node (lf 123709622509781) (lf 7969876222341210996748) (lf 123709622509781) (lf 123709622509781)) (lf 136905775440087))) (node (node (node (lf 13355835527) (lf 1843393) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160359) (lf 1008913531129298998) (lf 128105521160359) (lf 128105521160359)) (node (lf 118210990497927) (lf 8264925063722461151272) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990819) (lf 127557845188696) (lf 1990819) (lf 1990819))) (node (node (lf 25840603766799) (lf 3473723) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282388627) (lf 7896026197850478526480) (lf 12282388627) (lf 12282388627)) (node (lf 1062962225558880396) (lf 9372062987713613070400) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 128108474212521)) (node (node (lf 10256632915856606773254) (lf 3252619) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 98967723868206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 1071957876786708536) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16175177961)) (node (node (lf 319523) (lf 16644333688) (lf 319523) (lf 319523)) (node (lf 1548461) (lf 139654083887216) (lf 1548461) (lf 1548461)) (node (lf 1810643) (lf 135249460641806) (lf 1810643) (lf 1810643)) (lf 66528440393833)))) (node (node (node (node (lf 1204363) (lf 136905775456441) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 774708756708950046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 9150539909450900865052) (lf 12819226783) (lf 12819226783)) (node (lf 1810645) (lf 91270471270436) (lf 1810645) (lf 1810645))) (node (node (lf 756683911430455428) (lf 3260681) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633859947400709554314) (lf 954875284275494988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047028805) (lf 9150593959243499175976) (lf 7047028805) (lf 7047028805)) (node (lf 16443547813) (lf 8781623065464292442182) (lf 16443547813) (lf 16443547813))) (node (node (lf 783713206245908614) (lf 3293511) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702322573461) (lf 112160655638556) (lf 134702322573461) (lf 134702322573461)) (node (lf 925713) (lf 828747552714588168) (lf 925713) (lf 925713)) (lf 62129722712109)) (node (node (lf 1302683) (lf 702640711203520528) (lf 1302683) (lf 1302683)) (node (lf 136901614297257) (lf 139650057355316) (lf 136901614297257) (lf 136901614297257)) (node (lf 135804250415255) (lf 90169080578056) (lf 135804250415255) (lf 135804250415255)) (lf 16712114419))) (node (node (node (lf 4630814725) (lf 2007229) (lf 4630814725) (lf 4630814725)) (node (lf 100616656707719) (lf 819749701120606252) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581241) (lf 9371729702649489375262) (lf 1581241) (lf 1581241)) (node (lf 15101321431) (lf 9002893903664964468772) (lf 15101321431) (lf 15101321431))) (node (node (lf 24740957921293) (lf 3359007) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062952877763674276) (lf 1117024657037197379) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119310502109321) (lf 8265006131814288850990) (lf 119310502109321) (lf 119310502109321)) (lf 15638257831)) (node (node (lf 12013707411) (lf 3359067) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 117658348077086) (lf 1499191) (lf 1499191)) (node (lf 16309182611) (lf 10403102742) (lf 16309182611) (lf 16309182611)) (lf 15906480301)) (node (node (lf 52228882882575) (lf 12080930868) (lf 52228882882575) (lf 52228882882575)) (node (lf 516123) (lf 136352327729216) (lf 516123) (lf 516123)) (node (lf 53332287348809) (lf 7969885227341442498568) (lf 53332287348809) (lf 53332287348809)) (lf 66528440377399))) (node (node (node (lf 4764803079) (lf 2089185) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999399) (lf 819754099167117364) (lf 57728185999399) (lf 57728185999399)) (node (lf 112713432342661) (lf 8855392005370522796062) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 108863999754296) (lf 1925349) (lf 1925349))) (node (node (lf 112711552868493) (lf 3359023) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071961176664260774) (lf 131951059927056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7315497029) (lf 8855446061760190873654) (lf 7315497029) (lf 7315497029)) (lf 108807456308923179341512744)) (node (node (lf 117110136283283) (lf 3178857) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091735) (lf 95669054717996) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 12349300792) (lf 117112149942421) (lf 117112149942421)) (lf 1144046262788374702)) (node (node (lf 12953297041) (lf 14228676692) (lf 12953297041) (lf 12953297041)) (node (lf 4362575917) (lf 123159530176596) (lf 4362575917) (lf 4362575917)) (node (lf 123709622493385) (lf 82472901722126) (lf 123709622493385) (lf 123709622493385)) (lf 140204310421687))) (node (node (node (lf 7305658333200028598407) (lf 3162371) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447385737) (lf 1116999922186387510) (lf 128104447385737) (lf 128104447385737)) (node (lf 963880284776317062) (lf 7896026211044618059816) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852597349) (lf 129757942218856) (lf 7852597349) (lf 7852597349))) (node (node (lf 2080497675) (lf 3375425) (lf 2080497675) (lf 2080497675)) (node (lf 1482805) (lf 8855337954478412857360) (lf 1482805) (lf 1482805)) (node (lf 614471) (lf 9150593976835685220424) (lf 614471) (lf 614471)) (lf 136904835670185)) (node (node (lf 118208171532435) (lf 3449251) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 112161863598126) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 891820488761327684) (lf 65426915254343) (lf 65426915254343)) (lf 7986896979)) (node (node (lf 1368227) (lf 17046986878) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 9371657643955939688476) (lf 4362592303) (lf 4362592303)) (node (lf 1827019) (lf 82473304375316) (lf 1827019) (lf 1827019)) (lf 66528440164409))))) (node (node (node (node (node (lf 548871) (lf 13872496543863466164280) (lf 548871) (lf 548871)) (node (lf 29140078338053) (lf 878296495806578716) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523341879) (lf 8264925057125391384604) (lf 8523341879) (lf 8523341879)) (node (lf 999920077649821850) (lf 129752305074196) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118005452542083208) (lf 1008911880586788928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 4899528773) (lf 7527172394363048755240) (lf 4899528773) (lf 4899528773)) (node (lf 7852564549) (lf 135255768875116) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365067) (lf 3522881) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325255864357) (lf 9150666003643397701648) (lf 64325255864357) (lf 64325255864357)) (node (lf 909327) (lf 8855401042256591503444) (lf 909327) (lf 909327)) (lf 9150666052579047833768)) (node (node (lf 118209782145159) (lf 3359103) (lf 118209782145159) (lf 118209782145159)) (node (lf 66524279136297) (lf 136351119769646) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038939215151174) (lf 972886381565771846) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577880275))) (node (node (node (lf 7158066364012550996100) (lf 136905641238745) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1008913529518686238) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 9372026939125384740892) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826911) (lf 107763145932836) (lf 1826911) (lf 1826911))) (node (node (lf 900812294115631236) (lf 3195157) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 59927477723173) (lf 1117004870861127756) (lf 59927477723173) (lf 59927477723173)) (node (lf 7047159881) (lf 8264925065921484406828) (lf 7047159881) (lf 7047159881)) (lf 7047274567)) (node (node (lf 1140973577) (lf 3391829) (lf 1140973577) (lf 1140973577)) (node (lf 134702591025317) (lf 136349911810076) (lf 134702591025317) (lf 134702591025317)) (node (lf 7583899665) (lf 10403020812) (lf 7583899665) (lf 7583899665)) (lf 15906726093)) (node (node (lf 10478164980977407000588) (lf 1080953530431176720) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864792845495992488) (lf 117659958689846) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 122609976533143) (lf 107761266884616) (lf 122609976533143) (lf 122609976533143)) (lf 16712114389))) (node (node (node (lf 10000375941) (lf 14093884496544902529118) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298439) (lf 1008900885470511148) (lf 127005875298439) (lf 127005875298439)) (node (lf 1614019) (lf 8855256897381701435422) (lf 1614019) (lf 1614019)) (node (lf 1144037465621446814) (lf 101166210285606) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 81000834017446539126980612) (lf 3195173) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 92368640737296) (lf 1433647) (lf 1433647)) (node (lf 1044945627757707400) (lf 9150593962542034059310) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16577781927)) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 94569274638376) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133264076821) (lf 747687708499165220) (lf 51133264076821) (lf 51133264076821)) (lf 7584210991)) (node (node (lf 14966579351) (lf 12885450816) (lf 14966579351) (lf 14966579351)) (node (lf 1548467) (lf 123158724870216) (lf 1548467) (lf 1548467)) (node (lf 66526426865737) (lf 90169349013516) (lf 66526426865737) (lf 66526426865737)) (lf 66528440148023))) (node (node (node (lf 4765048839) (lf 17114734785) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999369) (lf 1080962874132160564) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412634141899923931268) (lf 8855446048566051340318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 134152767569976) (lf 1990887) (lf 1990887))) (node (node (lf 6346382602072256233604) (lf 3424565) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 9371657637358869921808) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 8855392024062220468288) (lf 112713566560397) (lf 112713566560397)) (lf 132506789404841)) (node (node (lf 810733704834072708) (lf 3285391) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 100617327796375) (lf 112161729380396) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330671253) (lf 15570526312) (lf 121510330671253) (lf 121510330671253)) (lf 7584211053)) (node (node (lf 123155906789520) (lf 15033720928) (lf 123155906789520) (lf 123155906789520)) (node (lf 12953559221) (lf 131955757547606) (lf 12953559221) (lf 12953559221)) (node (lf 1117015867454554312) (lf 9002749776382260445198) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 135805189939383)))) (node (node (node (node (lf 1204357) (lf 16712130805) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 918841536836894748) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575607) (lf 8265042150715703230492) (lf 12953575607) (lf 12953575607)) (node (lf 6241820701) (lf 91269531746326) (lf 6241820701) (lf 6241820701))) (node (node (lf 92918464454791) (lf 3350935) (lf 92918464454791) (lf 92918464454791)) (node (lf 3154485291) (lf 1144019869408149568) (lf 3154485291) (lf 3154485291)) (node (lf 5973286983) (lf 7822338313941447966760) (lf 5973286983) (lf 5973286983)) (node (lf 16443580645) (lf 8560181070686570725444) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938927759) (lf 3227973) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568025198314593337364) (lf 92369446043676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 925773) (lf 9372026971011221946454) (lf 925773) (lf 925773)) (lf 15906726091)) (node (node (lf 963870385950048390) (lf 3473791) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524816023593) (lf 109963242962996) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804250415315) (lf 1044953871208480856) (lf 135804250415315) (lf 135804250415315)) (lf 66528306159701))) (node (node (node (lf 2483101701) (lf 16711884985) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952419553314) (lf 900812295390167080) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 175926223028280) (lf 7895963155152276619294) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510338079) (lf 129753378816036) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624254603) (lf 3326231) (lf 13624254603) (lf 13624254603)) (node (lf 11068532865973856059404) (lf 1144031966183538774) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119310502125765) (lf 7896071249239915102252) (lf 119310502125765) (lf 119310502125765)) (lf 7449927719)) (node (node (lf 9731956877) (lf 3490135) (lf 9731956877) (lf 9731956877)) (node (lf 134702322458773) (lf 95668115193886) (lf 134702322458773) (lf 134702322458773)) (node (lf 7718215763) (lf 1044920335097200652) (lf 7718215763) (lf 7718215763)) (lf 132507057823917)) (node (node (lf 12684861589) (lf 10469531676) (lf 12684861589) (lf 12684861589)) (node (lf 1116998273120764072) (lf 139650191573046) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 9076798002144061571222) (lf 130851011411976) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16443547861))) (node (node (node (lf 13221666949) (lf 115457101795695841518534718) (lf 13221666949) (lf 13221666949)) (node (lf 8486322021408760414342) (lf 1144021519279570988) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 9150449838557864919070) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 129753513033766) (lf 1843423) (lf 1843423))) (node (node (lf 95118293049483) (lf 3162407) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328850567594852366) (lf 100065222246416) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1663051) (lf 9371909858729212428340) (lf 1663051) (lf 1663051)) (lf 66528037642341)) (node (node (lf 29139004465157) (lf 3490145) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407855638) (lf 109962437656616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 828753601303609382) (lf 64327135043605) (lf 64327135043605)) (lf 132507192058031)) (node (node (lf 8191210140077751713934) (lf 13423370312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564843) (lf 116561923440716) (lf 1564843) (lf 1564843)) (node (lf 12691900403601495457864) (lf 129751768203276) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 136905775538391))) (node (node (node (lf 13355786375) (lf 2040001) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 900819991971561526) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839069255) (lf 9372026940224896368670) (lf 5839069255) (lf 5839069255)) (node (lf 1925315) (lf 130855037943876) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980775231620) (lf 3326265) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 7822194185559232315408) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 9150593972437638709312) (lf 130305886822541) (lf 130305886822541)) (lf 132506789388457)) (node (node (lf 954862087519248516) (lf 3277173) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135801968320663) (lf 131952938975276) (lf 135801968320663) (lf 135801968320663)) (node (lf 8117540287063797563540) (lf 16510050422) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 132507192107241)) (node (node (lf 123158188490896) (lf 16107462768) (lf 123158188490896) (lf 123158188490896)) (node (lf 12685058205) (lf 136354475212896) (lf 12685058205) (lf 12685058205)) (node (lf 778323) (lf 118756785979406) (lf 778323) (lf 778323)) (lf 9150697582724241866934)))) (node (node (node (node (lf 1204359) (lf 16712130777) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 1080971123422527516) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 8265060165114212745244) (lf 12819292335) (lf 12819292335)) (node (lf 1843421) (lf 135249997512726) (lf 1843421) (lf 1843421))) (node (node (lf 110510650499205) (lf 3547567) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745452171) (lf 1080973869248479299) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964745) (lf 9150548923247225389096) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676933) (lf 8560262135479863541828) (lf 15906676933) (lf 15906676933))) (node (node (lf 711647915559436422) (lf 3162439) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702591025331) (lf 100066027552796) (lf 134702591025331) (lf 134702591025331)) (node (lf 598033) (lf 1269883) (lf 598033) (lf 598033)) (lf 15772246187)) (node (node (lf 237595) (lf 10939924496) (lf 237595) (lf 237595)) (node (lf 101717107974313) (lf 123157382692916) (lf 101717107974313) (lf 101717107974313)) (node (lf 122610110881943) (lf 78074452492296) (lf 122610110881943) (lf 122610110881943)) (lf 13724918087124272185396))) (node (node (node (lf 4630618117) (lf 1007731) (lf 4630618117) (lf 4630618117)) (node (lf 100617059377319) (lf 1080956277062393896) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953559225) (lf 7379472335485979164702) (lf 12953559225) (lf 12953559225)) (node (lf 1040479) (lf 7969822192339821985828) (lf 1040479) (lf 1040479))) (node (node (lf 7453250302387237781643) (lf 3473693) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 1144037461594194016) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502125705) (lf 7896026214343152943150) (lf 119310502125705) (lf 119310502125705)) (lf 16040927463)) (node (node (lf 1204243) (lf 3277145) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 109961766567966) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 891797947900542990) (lf 14295916691) (lf 14295916691)) (lf 15906676941)) (node (node (lf 8117414155484147122316) (lf 11544059948) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1007677) (lf 117660629778496) (lf 1007677) (lf 1007677)) (node (lf 1777753) (lf 7305793433487435923464) (lf 1777753) (lf 1777753)) (lf 9150688575524852891828))) (node (node (node (lf 1006706695) (lf 1148553160883421374) (lf 1006706695) (lf 1006706695)) (node (lf 22542605918217) (lf 1008913530592428078) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 9371846796239801221150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 7969822193439333613606) (lf 942181) (lf 942181))) (node (node (lf 112709673787525) (lf 3375405) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015105872015) (lf 116557896908816) (lf 105015105872015) (lf 105015105872015)) (node (lf 1679437) (lf 8855337975369133785142) (lf 1679437) (lf 1679437)) (lf 66527500509225)) (node (node (lf 10182981059645553156100) (lf 3195235) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 101717107957911) (lf 131952670539816) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974708232082422267924) (lf 1044926383417786406) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1144046262788374758)) (node (node (lf 12953313425) (lf 14227767331) (lf 12953313425) (lf 12953313425)) (node (lf 1400987) (lf 136353133035596) (lf 1400987) (lf 1400987)) (node (lf 119311441764553) (lf 8707836057283482812428) (lf 119311441764553) (lf 119311441764553)) (lf 136905775440055))) (node (node (node (lf 11208417415) (lf 16712081633) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402121) (lf 1080963977066709046) (lf 128104447402121) (lf 128104447402121)) (node (lf 127007083520135) (lf 7527082322370501181480) (lf 127007083520135) (lf 127007083520135)) (node (lf 8929278100447367282850) (lf 129756868477016) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2080514063) (lf 3506491) (lf 2080514063) (lf 2080514063)) (node (lf 16308953267) (lf 7527172381168909221904) (lf 16308953267) (lf 16308953267)) (node (lf 1062970472097464460) (lf 7822338331533634011208) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 136905372803273)) (node (node (lf 10256777031044682629126) (lf 3342711) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076626847213796245654) (lf 100067235512366) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834291348) (lf 1071957874639224888) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 132507124990184)) (node (node (lf 352291) (lf 16643981379) (lf 352291) (lf 352291)) (node (lf 1548445) (lf 139654620758136) (lf 1548445) (lf 1548445)) (node (lf 1810635) (lf 7305793436785970806798) (lf 1810635) (lf 1810635)) (lf 66528440393817)))) (node (node (node (node (lf 1335435) (lf 136905775325369) (lf 1335435) (lf 1335435)) (node (lf 8412526040113757855906) (lf 819744752982736926) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325167) (lf 9371900838335818137628) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 7969741127546529169444) (lf 14832803997) (lf 14832803997))) (node (node (lf 900799099506311300) (lf 3293449) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 1008918479804039244) (lf 1417261) (lf 1417261)) (node (lf 4899512329) (lf 9371954888128416448552) (lf 4899512329) (lf 4899512329)) (lf 15369543845)) (node (node (lf 783713206178758790) (lf 3342663) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916265447589) (lf 116558702215196) (lf 103916265447589) (lf 103916265447589)) (node (lf 7584096333) (lf 1044920334828765192) (lf 7584096333) (lf 7584096333)) (lf 62129722662957)) (node (node (lf 1269907) (lf 756694357259911184) (lf 1269907) (lf 1269907)) (node (lf 106115288703145) (lf 105565330604086) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804116164807) (lf 7969732104954111623176) (lf 135804116164807) (lf 135804116164807)) (lf 136905641320629))) (node (node (node (lf 9463472261) (lf 1941725) (lf 9463472261) (lf 9463472261)) (node (lf 127005875314855) (lf 878307491996762156) (lf 127005875314855) (lf 127005875314855)) (node (lf 565315) (lf 7379517371482252951582) (lf 565315) (lf 565315)) (node (lf 17114603743) (lf 9076680879959936892964) (lf 17114603743) (lf 17114603743))) (node (node (lf 42333143965709) (lf 3408159) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062944631225090188) (lf 1144046257687216240) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595131529) (lf 8265060175009817395246) (lf 128106595131529) (lf 128106595131529)) (lf 16577847527)) (node (node (lf 14161191059) (lf 3391835) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 123155906297886) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929188018558074372242) (lf 891797948437413910) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 8855504637150434525356)) (node (node (lf 10551960982613777399830) (lf 12080144436) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1007679) (lf 139650862661696) (lf 1007679) (lf 1007679)) (node (lf 66526963769431) (lf 8560181037701221892104) (lf 66526963769431) (lf 66526963769431)) (lf 69827109511271))) (node (node (node (lf 1543626759) (lf 2089153) (lf 1543626759) (lf 1543626759)) (node (lf 57727112241161) (lf 918833290969448500) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377247941) (lf 9150539910550412492830) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 118759604551736) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049477) (lf 3408175) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071952929991475342) (lf 136349106503696) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5167947789) (lf 9150593966940080570422) (lf 5167947789) (lf 5167947789)) (lf 108807751456828358694338600)) (node (node (lf 99516339626117) (lf 3211625) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505339063) (lf 98967589650476) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704738771141) (lf 12349038648) (lf 134704738771141) (lf 134704738771141)) (lf 1144046262788341934)) (node (node (lf 15100780689) (lf 14362632278) (lf 15100780689) (lf 15100780689)) (node (lf 4362575901) (lf 131955623329876) (lf 4362575901) (lf 4362575901)) (node (lf 136903762026697) (lf 6125057700878335901710) (lf 136903762026697) (lf 136903762026697)) (lf 135805995245751))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 128105521160329) (lf 1144021519950659638) (lf 128105521160329) (lf 128105521160329)) (node (lf 1035937878814244998) (lf 8264961092519480180776) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047258181) (lf 130857453863016) (lf 7047258181) (lf 7047258181))) (node (node (lf 3154239499) (lf 3408193) (lf 3154239499) (lf 3154239499)) (node (lf 31339638579221) (lf 9150485859658302554128) (lf 31339638579221) (lf 31339638579221)) (node (lf 909387) (lf 9150666034429723279432) (lf 909387) (lf 909387)) (lf 9150666052579048063176)) (node (node (lf 118209782145171) (lf 3539321) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558581) (lf 116559910174766) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106488855) (lf 972885277557686299) (lf 48934106488855) (lf 48934106488855)) (lf 111830139851395719213236274)) (node (node (lf 1400995) (lf 17046683715) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 7527028272577902870556) (lf 4362592287) (lf 4362592287)) (node (lf 1826971) (lf 90169885884436) (lf 1826971) (lf 1826971)) (lf 66528306077785))))))
set_option maxRecDepth 524288 in
private def p32972 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4012803c1f50d6a08ca7adc6bd1eb5401625d8468a00307d419f82332002233a801c44103ea1ad41198471067a15e43f75001930222640454fff835a011c0784ffd88821ac42be84708db71b6c4694ffb8ac205a27fcceff12313fde4a388d09feb17f42784ff38cda1d622cbc5970b22181a7f8c43f0d0e152422b4fef838606327f6c8510fd92c1e3f587530ced16ce5838743161516c62d885fb0b653fae03d8f1a9fd314cc2d74fe78f021a6c33b4fe58a96115a7f1c69b0abe3e2a75fc4471d7d3f8602381ad1f4d3f7e1a48fcc8db723ec4b286da82ef110423881771f92246a7eec57f17893f6e358858508e13f66044889f928e227a7ebc06b01450de6362806f09010dde1bb83cd06f13f5601f812d1f693dee0f98f7a9f9b07d47e64fd38b3612027e8c00f001606227e7c00b03153f36354806304653f2e3c088130fdd11ee224847a9f93259c4564efd80ea11fa19dc21302ca0cde19d83c7066d064603d8efc831b064400b818c843b07ec024821c9ba30ffc3178f74985303dc07c8c289b9b37343b48dd091b725ac46d4fc78d4e1b7a7e2c28f059d3f0e34f82248abb1574303435f8156039a1acc35f06b20f627e0c41706e13efe09d818a9f7b14f43034ebb859e20d475d4c178182305a105c1f3006a0aa41054fbb8f023ea27dcc13b02d93ede0b183349f6b02ac07547f18f021eda3f6c7ed0cce1fc27d9c1fd04a31b1c1284fb188223c3a7d7c119052602ac1614fad888e184c30a846a91f3264c1e1890911f123ae4be88ea9f571f1c3e08bae9f531afc42887ea9f4f02ac0744fa58342066c0744fa38a6a1e2a7afc0ab022d3a0e7af8e829f4307fc14980269f3f0d041194f9d858e1d6a4b7c96712dd3e6e17783d89f33013c0b44f9783fa1b0c33b4f958ebe22627c9c98311353e463af895c9f1f021c48bc917130222627a7c0171e9d3e3614882da9f17111c25e804508d13e2633b87870c0d3e1e25d86fe9f0b1adc380497b87fa10a2448c89112f5115621f84549f07260448b4f818bf218142794f7f83e6082a7bec43f0cfe127422a47838f06181a7bdc3050d0200e41064f798cfe128436f4f77852202c408a40f1827605a2076c0ed001a03c27bacf6b0c993dce30d845909e53dc60cc8409020a07027b7c7af0f4219da7b6c8350f82211a7b5c42d1ed3253c4a889049ecf18743d3884282df162c77d88c082d705ac007816e814f07ec021869d064e09e411140a5814e002c0524883803a005c32181169103002444188809ecb1c4c26a4f638b46181a241c07909053d864c38948890711242d486c509053cbe2d48f2e9d0739d473087fd1d053d7e7af8e5f0ff639ea7afc8050ff239a27aec41f10ad118e34884629eb707f41b08275049d3d66340820a9153158c2f1488b911622a27abc75b0e1a0b0a2b2c5990901156e2ad85650c0d3cbe1b78f2e9eab02c416881149ea71f2c32b86de9ea3070c0c58f4f803a045a795c1ed0c320792003c00700023caa7a6c2f707b13d2e30d84f69e930bbc1b94f47809e05b27a2c59b090524de1f883f50449221e44389370b9d3d0e09d818e9e830f747544f3f888e07ec02880269e7b14cc3034f3b85220aea453c983114d3ce644589709e6f1a7c02884669e6b251c4894f338386062400e81149de31fec77848c79306231a798c1c302353cbe3c087ee9e5b1aec79248cd809a0cbc0b6488f911e233205bc1a1016d3cae33f86df1dde115a794c967126d3c9e059811688fb112423e4f25889211fa788c1fd1e213c6e2248f1a9e23093c35e86c9099122f678888bc9e471d041704f218d321cfa78fc70d0ead3c7612886c30d8e215a78dc6c908fd3c66363824e9e2f07f41284f1582820622789c13b03113c464c4894882b705840ad80269e1f0a441704f0d8c3615ba785c44909053c2622486c909053c1e0fe86c904a13c16148873305813c0e2998574914725d44514f018c2a13ca77fc98312193bf6364824e9257262449548d9930a2362497c951125d3bee448892c9df3244c4a388ca9def188427c4ef5921a260c49a4ef391ce25f445a4ef1800e000433f84550dbe3bbe486898312bd3bb60ce81a1022d3bae3698e7e9dd31afc77187ea9dcf1afc3ab4ee585220b72384c6b90dfd1c1e383865b0e113b8e333866d0ead3b8632d865d0ead3b7e35f87ea9dbb103461f496982ca11842bb4893912625a276dc8350c6e1d0c4234ed986f60f4c1724ed783fe08041ec4ed585220b02754c8350e863aa2769c3f50e7a210a760c3fb1d813b4647f88b3930a22ca767c20f1d9b0fb415d4ecb91fe23964c288e49d93112c22686069d8f16ec29685549d8b0bbc761c29107da0f625c7c38b171d3b06174834e9d7f1a6c234475f9302233a3aec75d0cca1d7a08ec0f71d5d046e08d8015023925564c989078852225e44b890690ff21fc4aa86589d773aec4264ebd859e3aee4c788e192d6238246ec98911b93ae609d80269d6f14cc2b84eaf906a3aba75ac19907fe10b40e08eb391fa3ac64c488bc9d5f18e40cc8743081a21340e08ead9322230e4a888c2930f26244c34eab87da0af2754c4010c6e2134753c42d1d4b261c4c488fc91730ff444ac3df032e10b405e8905035610c644a88b8885f10c41d8842e9d47065c30683df03513a860cc862f07fe06fa74fc4d109e1) (ReplayFast.packedGroup 6 0x1b7a7b6c0371ed942ee3438456a17337848478ff2a16f38ac2c08e34a16b0bc40a250b384ee01b405050518d72204482850b185ea0512720ce411c4942be01b86a71eda3fe423850ad8ade243e30084f28dc7248448746e18dc61954370509b8ad63afa847c06f08f9412e32281cea007134c05b4ed9882e3b62800c3d306f53fde26f84549fe714147144fe7824a371a7eeceef1f0d3f6e2df8bc49f0f19fc36e4f6d89be3df27acce29104f14146f046f38de6206e40d88270f1619da064c0c9004d3cce7718f529c8338b412e8e1c9c771b0c1264e399c7239042438e3a9c73126c2478e389e3b21dc5e54ec18d921202583c6bb090126260339002930b3b247f949838d7e2c1a0bbc06502ed1e4e25187929303096c80045678d7e159a4bec4971fb925d60388f3292db07f478e496b80ee423a4b4c4471fcd256e0338ff692b311047ed495180ce412a4a7c1f31eb1251e3198f6c928b1a447c349438c3625a20d4c197035107060cc81c0841b07cc10641ab832e06aa0d2c1970349069e0cb81a688a310fc2284453887e114a49fc37f1d8106fe0cc81be846b07d411a4471888211c2118c1f5046108be0fa822e909320d4424484f906a213a425c8351095211e41a8846909b20d442649098942426a45dc9091175248e4a8892291f725444a7488d91f62232477c8fb11dd228647d88a09113251c4444939928e24e248ec947123923564b588d4914b25ac45248e792fa239a3bfc9850efd23de4c288f6910b2614442492593122492474c98911d124864ba892091eb260c47a487d930221f23bfc96d0efd19664ad8658927b256432c45f1928a17c2492c93d0be1248e4a185f091ef24fc2f84531924a14c247ac9230a610f0e47b83c291e723d41e1488591e60f0a004c885001121f643e800891132224004488d911a0022812c06b2085401e03390069f87125c8124efd88923bf2342c1fb1f85082e342820a9ecb112c7b24f718c723dc27bdc2631ef524de0fd893688c7111c2314f5580e63d520a2c19f02890a760ff829c849b07f4126424b83fa092a26ac44b09a906de0cd81b6844b07ec112422383f6088a10fc1fb043d08860fd8220849307f41244465888e1192235c44708d51206224848085f7080417d453f889a14fa0e7c19d039d119e22384669e3301dc78c4f5b80ee3d6a783c07b1e0d3cde2238f369da7188476950ab87a60f3c1b950a985b21d72853c5330b5515a60d8856901e13cc60988f30a0fb128483e50a58f4e21ea851c27320cd42862d4909f8d8a3e461b28fca84671aa40fa8f9104650b1618e83d8857f0afc1e482c4a12b17c41e1909512853f962508fe4a13b01bc792509b80763f9284cc6c11e49425e3528f911fbd0de625b84490b320de2817c697205d3b1620b8ec4a12b254447b508f8276423a849c06d04e6405a469c8fb11a540fe12e903ea12310740f6508f86de063a846c13b01e2009c06d86232117134c27b508986aa0f62843c43d03d9421604e9083801a04627a9c6bf1ea5420635f88510acd41fe3868676a0fb00ec7bc8eef1fc93e467c886de9e3307f41b78f189ea301ac0988f50915f22bc0bc507b83fa0d8c363824aa02f07f480b50798aa241de4a58927930a249a7cfc8131f3d3f9621f867f1fc941d60188088a0e73b44213494188822502838c6c706c63f2a7f9c7830c0e050c29f45679fe61fa22aec5670ab92596352896488af10fc22b506f83ea08ca81fc1f50d5240fa836c3f107b13d4e42887e892ef048c043425180ee07f41b7825092cb25944bb8f52a0cf07f4833506b805a02224a0c57f08e106460fe8363032124b62c385f1125a25f44a05069865210f41d7506786c20642832c0751e15233e4c088cf1f993e7e3c0869b1f3d405e3639016a0c71c3442887569e8b11243648f44a0c311642f1505f80f63c2282eceef1f8d167e2d2859e9fa701e47e9505b8c3615c282cc5c317c1415e21281e4a0ab1dcc37f47998d0e153c3cc50058082028a4b3c6910ac24012478c98911e20f0a456c8ad12ce227280cc6bb2031414e21e83aca0a31e043f4504f8e1a1dbc39f504d8cda1d6a825c33f200d11fe22486bb097211fa824c1fd032140863e5902111a515de020809c8ae715cc2fa8576915f22bc47d893a88d3111c23450478d721c02822c6010bfa16aa821c03f02660272820c03f0266027a80ec4bf203922ae4c088aaa07f0cfc119502f888e012c817503d86ca0eb281dc321062a0f62486c90d0a96260c49a85d2a07304e40bc4fd38d76112425a8fd2a06f19a433580269fef11041a48fdb200e3fdc48e503583863d7a819c90d1306226c044503188921a3402584b1205f13bc233502d89da139c30350198d2240622cfc59f0c0d40ae05581188acb112435c84b50ac940a60d6804701d1409e3ab87cd0ced409602e8ffc86d30da41b683d8a0471dbc809502191f625da4abc98312ae196279cc68d04a6403a127c1fd049d1e4e01885491fe21e4c489cf39122525ce4c08972a03f1aec258901d8d221c1280dcf9301093e7e2b583290f6d02360fa805b0d663e7a045c08b0002023280cc4b10dfd405e1b1824ea02b10fc0188456a0271c343ad50118ede1adc3ad5005888e4012807c7750e01403614c83d89f273e4c486500b80623fc2804c1f50d660d241195005809e)) (q (ReplayFast.packedGroup 6 0x1e8c3d88676a3ab18b48a891d39ec2193275dc28f01f23aea8e8c6670cb61eda8e7c4cd098a473635d8f0a9d77102c3a58ebaa2a3101c8a851cb836e426c27a51c98dca11cc26151c781c206da8e2c6010bfa16ba8e1c1c1117b22f432651c187ca02f40d551bf8826108443d51bd87ba4652171c69d04490b7e17183cf05bd46ee39884f0a37308dc1bb51b7846e46d685582dca2d70e2c8b54429885246ce752884a9d7b1d2c75e884e8597235c46e82caa3631b1c12551af8a7605128d6c8dd11ad46ae0398248a353103431d884ca34f1b4c40651a59cc620e473351a387c208141c68310a3431a64110519f906a1f0c17488f9109546763c3853e8f130d8403b8f1285f71e2417d4f2381e63c8a471c8e3059d466e34c821e91c7230c47148498e8a21228ccc8dd059d465e34e8699108545463169150a32b0a3c157458b8a5a16ec2c551938e36210a49ec2411f812226444893c8e4b1cbc3928676a32310048b9c63322e5463e200884aa2eb18dc8ba40cb81aa032a8c6c7451099032e0658026a317083c140518985de0cd28c3c5fd09ed46163698e60a30713cc8c0c69708d145fe11e8370a2fb180427b517b844e0d328bcc987109945de12b8e4c925322ec494497f912e25fa8bac743109945ce3e0884aa2e3083c8b78839057945be1078332a2db14cc2d6516b8f2220228b4c2290699459e1c38e60a2cb01cc01351638e6a458606e82c0a2bf2384166515d881a212c8adcead038145663a5884ca2af0f4c15e4923924626428aac7c91095454e20391518f86212a8a7c10f05c124be4978990a29b1354303514b82e21ee41ba5149846e0b6a8a3c693043d245e02d84970d6a022448b8470a28b2b2c0828ac4a287010c1104eb980e23ae28a0c6b5046141b63db82ef20d90bee09e82faa1bb01cc86e513f827e059a89ec681005e226c44c88c70ebe253c10690e307c20a3c479513b9196227c89248f38d52016c871906f05d2100c16788e111e544e634786b70ee62084380509980ea4262819d0331fe13f96016906b1f263f9285dc54f2175436e03990daa26f1aa44028f78a09b199c82651358092088234fc8fd0859164e34f8592a24301348905133809204d2898c07706c2093a897c04d0d3a0cbc111512d8a1a2fb2895c5a71e1544a634f805108d53d960578f648e2b1c5414e51278cda19743db49778056015c4bb51258252022a891c59b095e3b022c9c05108d116362c9858d0c0d40d60979034a137013c84d50f184e243c2890c27b0d260c941115119860e446288fc68f10421bfa88ec0791e59446e3458454a2271abc015812322254466344820c9fef1a2c7fb471989a21c6288bc2ef06e94456357805b024e444e1648f95810e3e5411851118d7620c425a8704a21f01dc878510d8d920932885c9170109442622a8eef0db9441e01d830504194416031833f20dd440e34e8222a20317cc2d750ff87da3b5287ec0dd09e943ee03680a2a1f31a4c11050f7807a1a2c87b8305122a223c10650f78a96115a87ac1ad03cd43ce2bf848f08e1415635b9054a1e31af4349824f049a088c7628220a1df1a7c11150ed879e0b02875c69f044143a6037847ea1cf01bc79650e580860272871c6a904be08c227dc05b04be41aa27ac4f50bee13ea870c8511e65437e39a8776a0bb19fc82e8f6ca1bb0b643618f16a1b70b6471d4fdd9fba3db286cc41906e9435e4af8eff0a223df286ac2fd02d525060328940a1a706e40f44007800e3782860c7112181434632688f71295001e2828006a19f1da471850cd85de0cc2865c6c70499432617b8fa2800f001c71450c7853219da3e5c5810f9543161b0818c9e1315ac2354007800e01b47844439864610e41d750c38e2a4306056829ca1733bbc36c4007800e378284fcbf30b7e2f9a721c7ad0ad9001e2828e1d000e42e47148485096e12e403784b3208638ac0378e2d1c4e371c3548e431c5a3db477f895f0cfe1b643b48de91c61425e0dc903f8c9207a27f9cee11f093fb635b868d0ede1c027e5c41903d9390e0378e429c8b13747be4e438a0e390c78587f90d8a1b047224f598d1e1ae440887009c7f106c1ec4e3d9e52246a704cffd0afa3822711c06b013938860358fbe9c1b3a944264e0992363ca42e84de98d823c2a6f2c063207d2436194856c919f24344844007a172001c25c8f58800f38b46f090b90506001c6f28ff3090a12dc2598e1d1c56094c3fc87ff1c1a1aa47138e351c663e1c3628fcb12ba0cf44674de59eb2094c24284b7096637846f28e1c9bcf10f40f74de580be1aa47158e270cfe3de484b823312ba38d419e875f04620b247188ddb90323fb2003cde121720a0c0038ddb1fe5378e2df8ad89bb7024c1298485096e12cc7048de31bb637943fc87ff1bd2427c6f34e099c12387c3fc87ff1c46427c7104de39c561aa403087f90ffe378c33f8e0d0dba257c4ae8eff0ebe2424860906e9c1b1da47188e351ea638ca6f1ce0d1c7e427c71e40078506001c7ac4ddf9c5e376641c8e32800f024c04c8253090a12dc25990c31bb6377c6f28de30d5219fc83e8dd902763d0c19e8397046605b42a08006a187094c70e8e2b1c4e1aa4030867f20fa08cc860c33d1c163d0c6ff50bf835a05aa7a9c781101e3d4a721c5071e161b0472150bd82ba0512400c67d1002) (ReplayFast.packedGroup 6 0xf5c15d808b000a1a34231890b0d5609546ae87791fee35823bcc20b0bf2180c80e84bf105211a480285708d5718140cd85f9145a280c51780c5097e13cc518446383fa353403386b503f6352c0cf819d0ebe3e0c4a08ffd08e234f46b7857903260d9419e8d5d04aa401a182cd2703f6352c01a81fd1a9a0f2c1eb82bb0116082c002819b00fe095c02d8a2d1406118c06280bd090a28c44cf81351f0212c47768d628417067c0d09036818f128c44d88991dfe3e0c8058fc31ada20446b7408b811635841828d1b0416359425180c704a600a40088013000a1a346938f8109be20c4355870d1fda19dc3f987790f3a35b434387928d5735946b0843f0d1a17e41ea86031ad61dd43808821102a35b42b6878b1ade1a1c2a48ff10ef619dc3558a9912161c2c43f4565915a358a105c0c704a600440098005041612d46b185650d6e206e2818d6a8acb1a341ea86030a0635ac386881b1fd9082e1828d1b0116358400280c7093e349c26f81291f02094c3468af7026a082c1eb83d10342067435b86bd05ba047a182c0050116031c12983051aca13046b080431a9601041e583d705761a346938f8109be2d9c10285651ac6121c5e0456587960f441ea8fd30aca444469e83751ade3574198834319950c166b08043008234ec1e583d70576349c0cd85f90c0616dc2a5856f1f02137c24d8b67182a33dc05e80971601031e04580050d1a18141eb83cb0bf2031c3b7870d060a346c02182bb11450c1606380050d1a1c343b78305011601fc6b28d611a4e17e43018f8109be290439f8d3b00a615bc108854b191d29062518029009a352c7fb8915114244923c4cd3d0f123532063c08b1ac20c146b280c71a36128c0028d27224a226c77f900b119320e46b640c7811635841828d65008234ec2a586030bf215bc0218d271f02137c0638c8e860b022c6b08d2707ae0f4418286b70d7a1aec6b58d4d05ba358c4648d1b008601042608f8109be121c0638c869193019c0d0819d091a444c52043058116358401480051a4e0f5c1e583050082013468d82bb1a9623246b58129093e140c7fb8d63122a3f4c4508d3d00b2021a4d1c5031ac5232634686050bf21dbc38688a389e61cfa182c08b1ac200a4002868d1a4e066c69d83050ede1c344648485096a13046b18f811a36014c02e812909be1cfc04382170422226c63b8bff1dfe054c22943059a7600a4002868d1a4e35ac18280431a3620ac09485031ac612d438288a304e23532182c08b000a1a3402984c113461dd400240c79a9634ec1eb83cb07a20f540d0819d012a09dc13f82dd1aba0cc408a83051a6a0494578408b800a1a3469383d707960144022804f0576352c68d8d3b018e022c25d88310eea268e41586fe91930044009868d07aa180c379c76f0e1a1bfc3798702915b141469a48a380b63f4c58385651a7a15e46b78139240a0d24456817890630f5c1e881a1033a1adc35e86bb1ad60b746b1850b1481138e0cf819d0315022e0228d1b00523594271808b0d7a1aec35c8d4d1ac635bc2be891689c71a3422e84b11ac6140c8278d6a8117011468d80511a963594014868d025212a4045889b118e1dd437f911f105a35b488c8d5c88c71a34105c7750e05031e2ff860304a6098412b8d5d1a9a405c7ad86bd049e35bc69e833d00b2031c6b285af0b0240e47e4891b1f86358c2588b06818f12ec4188704800b0f5c1e582c1134635a469384e31ac201440228d4b1a363cb4002825304ca098412b8d671aba353434884bb10621af4382400587960f5c16089a31ad2349c2718d611e5a01446a582a9008a346c014820b1192232c451889f08c6359c27081290956031c002808688c7014402784bb1a4e35a46a582a91a760f2c1eb82c10c0a17e41ea84f708c613842af8d6d06720c2c6544f2d808a346c6b28f45090a125c2568f2c9e8b011468d8d6500a2352c15485ff0c063d14129826504c2095c6b38d5d1a9a405c7ad8d6f0b5e47f469e4f45a276082a271cd271ad2268c30285f90c06113c34184e309f247c41548d4b009a34ec7a28d650ade152c5e74f458086346c0148f45090a12942468f2d9e5a359a7a2c455122a22840cd8b1d017a021402e805b00b2358c6a68f451a7947c62fc8605089e13e46938d6907960f5c16091f09e5b3cb46b1520580b2020a901c4850115480648a88a101153bb635a8eeca3ff121425590991b1147f62c08b6aa3f70d847e851f98c5e470a8fbc059207147c62718b66849b1af41264a438342067408f4a41823e34d24d1c3cb07ae0b0430285f91ad2349c4d184f71a960aa42708a409347349c6b483cb07ae0b04302819f033617e40d081fb1e7e47dc01384f91ac2094c22484e30d0600dc6b18a43141e02f44d191f91526115404d89151a3622848f851f9891612346b3827d1a3547de0cf81a123ed3bb60d0819d023e3bb416381211f2947de11081fb0cc2009a8fac3ff085529060cf81a11482290c0134f259e4a47ce25984b1050947c602e8086a3df03140d551ed8d2e1a542b6434b87f60d2c8f5c42b23d323ac48051e78e26181a8f2c1ff03fa0b6a8f1c17d0306009a8e4c7310c4214cc2eb8459239215b474f8f6ea3c318b441a81970c1a23da8efc5330bae15ba171c32f05c5477614b82e0a3b7111c22584f0a3b31cb43918676a3af))) (q (q (ReplayFast.packedGroup 6 0x1aa41198a2f0dbe28b44af895d018a3bfc23184551ac612cc6b042a58116359c0c980611aba129c15285b7033e068401384470892130c2238d610116359c0c984a71a4e18142fc84f309be2a4a152c045008601046b08d4b1a76098c87b4233833607ec501822f84b2352a030c1930116359c0cf819d0a9e062c0c4833d06c20d946a68d6f00c21e543bc85610ff208cc2af805b12be346c77f82a480c3180c2db85ff0b5611246b787f90d5215e40cf81a1033a129c01381fb1a961a0412c823312ca016c03088d31a3634d411782c7026204522a7c193033e06842a7879d088e1e4c01381fd1a991e762db819f0bf2180c0d08d610f3a34ec2b7854b13ba2764013479d833e066c2fc860302d224340b347938116359c11381930a9e129c69383d7033e0f2c0cd81a1088e3cfc01382bb1a9609644e589b7136a26b405e82850136265a2a7c1930116359c69380050a9e35343c98795895a128468d80451ac11e4e3bc86a90ac2349c3c986df0ffe23223c9c95f12c63bfc44f82a5224a346a3bcc25904be352c0218d1a8a9f34f46b3854f008a010484982a51ac234ec6b789110942152c3fc8581110d153e2a78d630d92359c2b080291a7a16dc2ff86031a3612b43bc8d610f2616bc7854793a02e094c13691251a96226c77f88c71fe2115c1068d6d0a820bf434a88130fe11de602c84ad0ac200a4028804f1a9634ec132906b1136231c106830b1191157e35287f90dbd153e0148d3d0b6e359c0cd85ff0c0611b435384950afe250403285ad1232247c77f88a1054a346c4be8b21010a132422e80bf17a10a9602280411ac2242469d41938116359c693819d054a064c2a78d630d4e157c68d8045008635846a5848b04c609646ae8d4d21263db48fd8d6f121634f47c180650b0a11c22afc25304ce126412f8d5d1a9a405c6b7805d0052067409491fb1a7a442c4ac454f83260a94014808b1ace349c2af854f1a35157e0c982a51aca022c6b38043096e352c12c8f1b1a99153e129819f034209941338d4b1aba3cfc3bc8d61094a3db4094901a8327022c6b382a50326153c2558d1a8a9f011424e8d6088ff067c0ce859b0315064e1528d270c0a17e40c980451ac213cc26f8b5101322f020c9c08b1ace0a942b0847f0052359469380051a36064c3c9854f0abe35723c9c129010d158633f86811ac201446a5455f9136231c77f80290f2635bc40f855f0f2a35842b0804d1a7642ec6b68781064e1eda2b0c0290336352c2b080528f2b00a4028804f1a9634ec10682fd06161fc46b6455f918e3bfc014854108ae35840288d4b0abe08323c9c89f12c61a9436f87f511911e2610b82ba8a9f226c4638eff09023db46b0448180a2013c6a58f7b1a75064e0cf819d00ba016c02c8d631a9a34f4891859b03260dbc6b083611ade137c6ae86a51de111fe15280290116359c693800507ae0f2c0ce86790d2e1a6434a8d610576352c6b6847f0902346c02984a50a9e150422b89151142223c88c8d5d0252021c02d80590f111de602e805b00b2358c6a690671a79153e6b38d1b094a352c0cd854f1196158686a820c8a9f3cd47fb44819ada352c6b083cb033617e41ea8603008234ec2ba83390a9e0c2c63c8c091956025405e8af288ff352c6b08d6d079617e41ea860304ca346c0208d3b0aea0ce42a7830b17250a961528d64860b067c0cd8168854b022c6b38d171a4e00141eb819f032a0f2c0d08305004e07ec0fe86630ce20aec6a58d4d006a1a04354825908fe1de424086dd12be25744b188c70ebe227c7bf820d054a0a842af91811f1612bc68d8d630a0625dc479455f8ac2157c69d830b1ad912060fd8d4b0cc6082c1e583d5090a12ac24884691a36358c2b0855f06f2120469d83391ada35bc2ec830b0fea29aa3bcc0050116359c0d0819f060a009c331867107960f5c0fd82bb03fa35343548d4b04b211fc10583d5107235b43bc848509221b442348d630ac2120469d83390bb20c2c53547799ace1da40fd8d4b03fa353412c8d27006a345c0ca87791a360a14094805b133e021c09a80f322791de66b381fb1a9607f46a682590336067425e8a2f05061aae329843d03d111fe69386050bf23584279849d1fba1d8c39f43058116359c69380050c0a0f5c1e585f9088e1124330866f1ac213cc6b18f6d093a137c35389111dfe2a4c4b7895f098e0c143b1873f057620e46b6847f04a609e44008d5c88ff111c6b0867f0cc228cc11186d305fa2a9c3ca88170ef635ba182cf6d1dfe257c353849d1f0e094c04e81311159022e69380050c0a067c2fc81a101160c140138447089235846b184f309be11fc355876f10351aae69384471ac2137c5518d650ca6146454f447f888e35842fc86030b6e20e46b6856d0a922a72182c3051aca0f2c1eb81fb057619c404580050d1a18142fc847f09e61dd439f447f83f6352c1e583d512ce12ec69d84690abe35b419c830b13790c1669381fb1a9600d41e583d7057619c40fe808b04160014346830504a611fc24286fb0e7e3e048f984bf1ac6346c02e846302522264043447f83fa35340fd8d4b07960f5c15d86710d1a0f441ea87750e7e1bfc7c084690f4e35b441688151aba0dcc1998d6f060e0d0452e4305860a346c355847f1ac51aae24785b7060a346c69381fb1a9600d40fe8d4d0796) (ReplayFast.packedGroup 6 0x25bc44782230142066c0d080ef1f4a0a7c09088c9129e232c44f808700b6015c0978d32919335a40d0819b01de0ae46a5488f844600bc6b44801844602846b4819b0342358c02e8801005e021c44d8eff118e205c43f80ef0096011c6b08d3b2176232243fc4d709de3df46b04817814235a414f82b9129e352a017c19b034200ba400cd69033606840908801005200c407484ef1ac1200609080a11ad2066c0d0880101d2039c26b84ef053e0ae46b08f7d1a962454447894e9003012c6b086a70142435c28e8f868d570a7c077402f805200c40178d611a9613bc15c80ee88c713bc2634223800a2aac0398d4d1556118c111887f1ace29ac4d1800500aa0284354879d00e601c46a1880113021aac6ba446395e635a43868005155601c403982230142243457a84631b12355c6a0895b1462364a231c22315562434002807100aa002c3ce80a115e2234444f891d010e118c015802d1a56348c69088170d4e25046964af18142088c5558af3121a2bd46b4870d000a01c40398a3115e2354c69f8fdf1b192bc60028aab00e201cc02a879d01422bc4015808711323e0c4accd3d12b235ba57ac00500e601541638af71b12354c57a90e295ef001402a879d15ee34bc6ab802b0d6a3e5257bc00500aa2bd48718d4c95eb001402a879d11a2227c535808695e71dc46b44af19a5e348c6928d310932256a555c2230ac92a9e1ea860310721e2a535c02b1a4d25de6b384a51ac1204e3578231059234d2111c3d1000a01d41eb807b05b601e400c80a11ad2353469a8d671a4e34f4354802b095644544bb8d6b1136226444f870d0d823bfc3af89631eda3f7c6b08d6f12d235b433e86dd0ec621443ac40a19ad2094c11180a1102629ac08d800500f6088c050881304a629ac08d800500e61592535cd6704ca352a050c0a11a35290e6b382671ab9088e129868d148607ec08d80050036088c35c8a6b0e1a1dbc8138fec94d735ac05082531486046c68d8aa7000a29ac03d8d6300e6142e2858d34954f088c35c854f84a6280a111c2230142094c521811b1a36001403b807900e2153c53542238142346c55386bd14d61aac55386bd1556290c129868d0236001400582230142346c53583272242180c35d90f90bf215c43ba87071da644a42624aab8142346c35e882d14d52a9e1298a0304a61a34521811b000a002c111801b0142346c0fd83d707a20f5430183751e7229ac039824b05c21c3433b879f0f1529ae6a6825b1ab9046e024811a9487028468d80a11226290c6a54a038d1a280a521c6bd0d1a094c1308d5d140720b480749139a9a352c12b8d1a845f08bc68f8d1904ba34723f8c7e506f51e664898798845f08bc6b9825f1a9d08be133825b1aad046e34c82b90441028612980a100d6409400240a194d602841298a4304a608bc129811b154e029208dc19b033e01040b3816904a617e430184bf097215b43d68fed023613060488a3282370f5c1e882dd033a046c41840a194d6094c050822f898202940998a2c814328bc11785ff0c06357405084bf097216b43f88d631a7a180c2fc856f1aca06840cf806d03fa009c2bf8aab1a76152c6b047f18bfe180c2d6822f07a20f541b88d3d14060cfc6b28d630afe2e9a050c253045e28bc6ae8aa721660284034806f1a9a34f42ff86030b5a08bc1ea83d106e20f5c19f82db1aca358c69a857f0fe22bd2553c5ff0c0604cc002806f153316b46b18d651a7a15fc2478bc494d7359c11782531486353412e8d5c948701b45214a5d825a0012521d0430009290640e9046845f08bc517c00b007e0012117ca2f04a608bc129809d146704cc002422f80d201b4037822f0a9f153c418c8311a6908be6b3822f1a9928be1298699145e0882518c6bf0eb528be15c8a2d800a01a403785649407180c2fc856f0bfe05c42d68d551aa6354469c857f0a962f6a0ded1fb1c4506ee0dd81bd212925f61eb83cb0336068407480ed00920af24b7c19f034207f403d802692cf0d8c6ed46ab833606743554085890a02124b2c63b0381243624991fe91e71b8c22a48ad80e6047a36cc6d91dde3db2400cd8b1a8635644008d90914705cc3e48d44910f3acc215487f9ace12646b148318a0e14146c5481f80f6443240dc8db120507ae0cd819d03d5205e0cf819b1ff5204e6a6825f1acd153e00c801b0d6e153a379c68d0032006c1ea86030d6e1bca400c57f122d1e760028d270f3a049469a47f19a9a34f41e883d5033a35741b8833f188603d465b479d80d204a468d47958f3a1e5424584a11b0d1e766be8d85092a36023cacd890912363a3c9c43d03c91de677c84548d2b1c34808448187ae0f44240468182620b6a2afc76f20c5153e34683d50c061c347f68677105220743c5448185ba290a231c02b006234a2171c19b033a079a152c82d0e0108ce02682e2832701747c78fc281171adc3ab40618ee21afc83140358e1a3e5a002c0051a4e022c6b3819300c2357440280351a3600ac13384ad224a226c44f8eff118e258c1198447089235846b186a71ef108ce40282331ac219fc7f891371ef2157c6b68d4d0d421a8c6b786950f0207f483f8d6a8467067c0d08f3f0902352c013868103fa1b7c3548d4c806b022c6b3819300c235744028d2707ae0f2c25382a503f607f415d8d4b1a9a0a0c01a868104c6)) (q (ReplayFast.packedGroup 6 0x1f463e887d70ced2bc60d6833095570bbc86c4aa7841e0a2a54cc3ed043229ae14882bc94bb1d343a786769467188c8e54a3189224172517c271221d28b624e8fdc9347124485748cf8942233a4cfc40b231906f613981bc930318dc75d49778c7645724b7c3ed22dd13ee25684fa92b701948794439904a10e247ac5c91fb520de22288f48a631114298477f906e1dfa43fc3e510fd204e31d88129003101c400495980ce45024a7c4a32015250601d90ba921b1b0489542238d36088a468c44912dd232602890ea918f01ec760468580a21a12447c19b07ee210c39b87270c0e14e433b4881881a3ac44c3863b102606fc3dc81710b5d21fe30891ee906318442158ed123dd205e0b081b6902710344254811846e3f02400c63322a91f361ee84268f2b183c8e0476f8c763ac44c381bf0686212a26cc61109b11c26316864c8de71eb42b846ab85e21572344c23b0e9e3b9232ac6290c1a19320b7c16f037d15962038edc8ac319347b0884a8abf105c8a443c787a60f1c10782bc8abb0b7417080ab22c915161f691570665142e0398fb289c7013c2ae918089b719240f644d9817e06aa260c4212095120627284eb0c0d11fe136901686a704bc7f0435186a60ee41a8430980b6438a111c04f1e1107ce25f90e683771b1c1274193807a1a2c22b414d80d63d0a054c19f03420532050c70d0d821d5a017c071023d00a60148d1b015200bc0348a5c805f064c6b280a9014228cc03784851ad2123c2538d371b1200bc2838d8a832b06546c3849b1af90656243848f1b01028605480a1146602440478b4e815328bc6b480a9090a06ec0ca8004837702a42428a2f014235a40498ac70f3a06567d284ef032902a60c985ff0c0606ec002879d00de01ac2d680a91ace358c69e8d6503e615fc57c41f38922129c6c340a9837600146b4802f00de02a20ddca2f032635a481781bb041601bc03481950f2a1adc41841959ad207cc0ca41bb832617fc301909d037601ac54c41bb945e027a0c9c193037601bc25b82228377064c0dd822300d21592111d041000906ee0c984bd145e06ec260822283e7066c0d081f2844735a40cd81a1145a07ce15c80e6837728b42428133032b352c6b0803d0611064e0148d1a818f1ad4033875f1f3a08c2054cd631ad601a4285402f8032006c346870d0ede1adc33b86ff0eae0f5430187cd223e1e2a014c0a9014235a40ca8d63092600bc1118d6b005200140f981ba805335a4054868d044635ac35b81930ede1bfc0178029032a358c24980a1205e35841848121018e20ac6b24309814235a40cd81a101d2039c26b829f0572352c345847e844706544d1402f805600bc6934193805206546b18493015202840c984bb1ac200c411186b90376082a111c0a9032a088c184855f1ad111fe22a8ef91efd088e0ca82230613268c6b54223814206546b1805d1ad2124c0c980a90976358401881bb04461c343b785050eb60b6469a42239ade1ac40cf819d1a9a256c69e84e30af211c40c4891f067a234c80341bb9ade06ec0938d3500e601c46a6895b1a7906ee02e8087113214147c18d3500e225620c9cd69032a358c24980a900fe02846b284c503761e74693802b0a06064c6b58d6f03e71dbc35b90628377111c6b48029032a358c249805d01521a3403f80a10336068401784ef01de3e9414f82b90242352c0438193113622646b788c71f061ae47bf86550d1243cc2388d6d1a7a268c2bc8781102235ac7c887750e021c347cb8280818f00c402e80870326031c3848d6e832b06ec0ca84a91ac906560dd8485032a01d403c8d3d089200a44b78d4d00b602a40508d690de635ac40988d1113e07cc3ce8d27005648120f9d031093e35820ddc19500ea34d41e88449005225bc1eb82db1a9a016c05486bb014235a40f98d27222606ea0f9c19507a21124014896f07ae01d416d8d4d00b602a435d8d69014200bc04488990ebe204c0ddd0231ad50656224802912de353402d80a9014235a40cf819b03420014013802f206207ec6b08d4b0d16127c044889b1dfe231c88d8f7f09ae1aaa014c00b000a012c6b0849f001600140238d3b0092352c0258d61005202a40508d690446358c0f981bb1aba43dc0ca8d6500b23f4c69e41f38446358c0058005005202a40508d691a9a07cc6b59115119234d20f9c6bb0022004c346870d0ede07ca111c00b000a011c69d80491a96012c6b080290022004c6b480a90d1a028402e81951aba06ec1118d6b0902142a0ddc6bd037506560ca8fd91195088e386876f0d6e07ce33b9063154d06ee13a8a02832b1a2c88340a99ad2088c0548485205e25da054c0a91acd05360fd8049004d02a61118801111e205c005804b10fe012402380a1032a066c0ce8d171a9635842b08d3b03e610fc4648d3500ae021c7f2889b1aca3bfc4638f7d08ae083423f84d909b61514184830102a6053469e8b0d110202a40dd48c9825e06747af487f833a04840938f5f1a69205e44788010892088c0508d6912de232440b887f121a2504043490d833e068402a805b004e07ec6a3487f8446223c4648817100211244b7807f0142080c142894f010e015c48648179ad2066c0d0812101ce205c77c887e921b2434043494f9ad2250644d8eff10fd24360cf81a100aa016c0138d33025e267a464c8010892) (q (ReplayFast.packedGroup 6 0xb2689b8ba884930fb4124819d082621bc4398c2905de3f6c5c182c91bea159c5f78bf117da1d1477545678d861d62164cc2917060bbc090837322ba070c0c290d522fe159c7aa8e47059239927aac56721022fc45f687451ca130a65c18ba9226e08a407c8f9c84930fb4090843510de21cc0f3819b04920bbc1ec8b831eee45947aa8df518513dde1f6812103ce066c17783d922ba43547bb80f922fd09268a091371706452c7238d2d049137d635e8df4a3e31af438051ef8c761034177837322ba3fee3dc81711ff5477e20e90f8837701b40dd51678e8246a27fbc7c112ed1e7e29c87cf0f3e250268dc40d0c763fdc8d44a439486346a633cc67188a31a43699166a3972fc459f811d17d946f60d682baa333311466e8d531d5d464e005801507da086415e82bb0e7603a2887c40d221d444e1f69112a2bb0bbc1b84d3180d634c286cc2b307b1370e01f809c9b2f365c0948dc2985303e46ee4249844e092c8d8824923561af403b8b83185203e48c94df58e020fb48ae4ddd9b2e43646f64c2998fe30a46ee8f9d068637d26cacd97024a36528b2c06d22c9464e6cb8f9d21b3099c6f85081a326420412d825d21b2464e12d8d97059236ba8c6cf850e02461e35c8856a2ff37ac6cb825b1bd945be3e18976a2cb0fb42bb9043013a085c19883d305752f0630f8bc0a2bb08643478332a283450465c515997da2cfc8888bf0a2af14fc303515591862644409514b845245028a4c635081a20040b98ff6a28333746228ce1227b1024888513b86320f6289bc38717dd43561f6806b013a085c86a512b87da085c0af8330a10b01a4842512580d6063a891c8eb06a1444e889809c9eef01c47bb510f85220b6c77280f30e82443c4b2512180d6388c88dc00f031d446617082db0d864456036824ea227410c3c450f5866243d47674def9b9636ac0918dee8ecb39e473a87651ced1b7e24286dea2231d14483910f9d5a46a2886c23f06e5442e0c0917ea073107c81c51078c66267a87cc12103d92a6620e8ec28e5f1cbc54c50f781be0aea879c18506e943ae072904aa1cf23f4871c987201d345e30f8d16a1b31dcc6d650d7824207ba86ac0410661431e5d4838316a942ee0408bc6a1671914210896ca15f1f9442b4ef19de22fba818c3dd206142560cd8af107b141fe3dc8812a0d70f7c1ee8c02a0c7391c3e191b11cd13f061218fc0a0c317e48c9802890931f0c424505d8e660f1a827c63710953e567ca82aa95e70fb45798330a097083c15f50418eaa3d7281cc7550ea636023d5c7ab042a0cda81bc735057d3f668de83dd11b23f62681c51d0a22340a818c33107b2080c14682aaa04f1f3440d91bc89b33ce426c502584260cc2811c3f11cc6210c8eb87551cca34643b286b91cc140761f8841f07a60bcc80d8d650ea619dc8eb87371085406e20f875505ba1b1c68c4d9190720cd24b6c96d1b22346280bc839066d404642d8d14a01f18dc8ac500b87fe348a355d0490b61055e1e683d30d5505560ab800302a93fee4098ff79d5a06fa7f8c813229606fa7f2c5f50c0213e27f0c203066d3f7e1008d849e4746a479189649fbb17cc8c34fdb852a0f626a2c3ed04321eac19949078c7635123b7c76f120d35d60728d749fb323fc2164fd3881207027dbc19f05e23b0a6c4c1131b113ebe3f283749f4b057c8e34f9d9bda46ac7234f9584060cc27c7c0f5081232a27c0c07302313dfe46d88b69ef711648ef4d3b8e5e34ea578c3ed05622bc27b0c21905793d160ac815f004d3cfe5f7838517513ce6768842c9e5b3acc2164f1b88b213d2784c3ef1f6d3be675981c09de30e3c5aa4eed87da0f4c18c82ba9dbb058c0f7496d84a225b4760c0730981364686e896d00ee073a65fccdb197e36446484ebb851a0f626c9ccc519ba326c6c8c2290706391a6c7c3d307920f5c6aa4d8d97ca05cc59f4d8b87a60f241994d898222009a4a0c2f30f151e663cc894095670ccc19a804d04412ac65588ab30ced361e1f681630c3e06dc15c83369b0b0bc40134d8187da3b0c76b82f30ced238e7b8840911c535f68cc88b09aeb188c0db4d73817206da6b6c11b067132de3f18cb69ad70a5c0134d698472044c16f4d679a5e002c0228f0b0995359616e8d5105c1355e1f7819b05de355a6b1c4d109a60a726b0c6c50fc2357626390610995356614b82e49aaf107c3f187dd1aab3b5c86383d89aa703dc6224d4d87fa35326a8c073049d353e15c83389a9b0fec65c4d4785e60f626a2c0f50381350e32f865b0fdd35061ec8ed7052a19da68fc3ed1a3d34fe03b896c9a77086415f4d399d923e8269bcfaf1a6e01d42654d3780d23eba69ac04b08d534ce00e818e9a6301a42604d2f899a130c0378f0a9a5b01b41244d2b87da066c0db83151d85340e68180e5184534a61e082cc9a4f11642784d2581620a72691c0f70c720702690c217057d347e15e8d1d86260f6268cc6450842215a68bc163036d33de1f6862301ca06dc19282be99971d5433b4cb78fba19da655c2950e312be62ef8af8995318d40e04c8f87fe0702643c3f301ca0b0263cc7530e3131de20c83d89887083c1e38330981305cc5ffc635037d2f061f6816301ca06da583c2911d552c063a082cc95f311642b94af78cee1f44121837295eb085433b4af387a60b0a3ebc3190585) (ReplayFast.packedGroup 6 0x2fb43ca840b0e8a35f252bc02116d928d63218185039d25b6201840b19c121263a388e290771b1c3f54431886226422fccf7f055515161318e4c84d310242058c6a80430084769851117a505de5f6852317a500860bb820f07da008441c8a6a804315140bb80210e7a43aa010c5450c4a0fb41348021065206dc558854480431ec43d187b30f5215140cd8177041e00841f681210bf20bbc198912b02b207b44f5841922163e8483645f990721ea413485450c4a066c0bb8021024221ec0f685f90f33191476445f98f5221ec3d887a30336068c10783ed024207b48df864512da3b5c2fc83d31a060b0a2fcc6450842066c10783ed066244ac1ec8fdb02b219dc7d08d31050e159e35b918684d305dc42d82690ace0df41cb8d4d085e23f44c38b83201e1444682456782ee083c39983ed057a412c82e8af10a8b008486b431388360bbc3d891d7196e4432135c7c70a5a05be31a816e82ef05dc01083ed02420b8c0f781ed0c4a09ac1488ec5083a0f641d68fb71dae34ac18a831706261fcc40c882d105e037c06788430e721ca42b385f9146a36046c48545004d17e617982fd049241242fc8447006a055a2fcc4c9217636646d38dad1b6636c424e877b0f3109ae090802103de18940f682e302ee0fb413587390e661ca441d83ad05de10641ec8ed70bf220e443d83390c8a057c0ac8ec914ae32dc7d08ec106f520ee135873d0e661ce4010812103de1894171817707da1ea41cc882d105e20ec2fc884918ea06dc68b815f08d631fc1248f072356132485d8d9498ff029463f809c98eb00841358733024207bc558c1a31a05212664d8523192109261248e2d22ee36b241dc3ed079a0f3c41d82bb064a06da41dc3ed035a353a135c021024209a40f7862503da0b8c0bb83ed108633dc135878d0f521ecc3d187b1064e0c5c06f83ad057a10640ff829514ae20ec43d86451d9232dc1bd8f971a3120ee1be842f11fa261c42d884918ea20ec64f48d58a7616d2424c37d085e240444888fd130e1064235812110922ac436686d7190a207c83d88d51926131c2f34c9389922f1a642c6cd06f61ee440485b7190a0926124825f04ca3872642c121014a370c63fc06f09852ac6403880d0f7216dc1bd881f0b622f742dd8be494af071c0c0817b1a7123567118dc300da0dea424ccc7202220ee1fe900e8ff7201c2a6880a8d43071c8ae4247a3ae009c123818122b9159e1489113041701a403682da82ef0084090817705c6082a2a2c24505b505de0bb802123bd05de0bb812105c60084105c1ef0416189441c83ed04d642541a9c3d306360af2135c3ed057e0cbc0db420b8c4a0fb4421826b07a6082c8de833684170fb418c820a84d70fb41ec82b3066509a60108bb884973bc45dc422fa2b22e0a0bbc02102423f2c5aa83ed079a048401081ed079e10840e28177237e1ea476981ef0c4a210c19982b9039208bc1258d2d17721af48638ddd1b92048e0918da4845f2ee46c98523197d05de090802103da06e40f7862507da1ccc4358353057a0b0464388431e7e080c10c81ad0f1a1ecc2178e631c22380c11789010272396c448817718fe324c64e8c9f0a961f0c4044177885e240c46a8545044e3c1c12591b104d609a472e86a11cd212942c281768a8b137465f4353990a334c65e822910d6216c6778cf1070e418a105c2b9036d00861f6812104160e7c107854508220a448b88ecf057a0bcc39c873d10720cdc1a9902905c20b6c01080348a8b0fb4105839f041e21cc090884910de217c2a282ef12de0cc48b887b30f461ec441d883907ae07fc14a82bf1ffe45741ba823f0cee2ac43f48a5715723b2420586432222289a2a2c3ed04160e7c090884910be21bc107887305c63b5c2a287390e521cf441c896f1b160cdc1798ecf008e40a400a80210cee37d42b38fb31ec233742918cda8a8b0fb4090820b10920e7c1718ed710be21bc1078873078e0af42a282bf06623f6c3d987a30f622bc40238169004a005c33b8df50ace3ecc35e8f611972338466e8cdf0e8a399474487fb1cfd3d865f68b8317e22fbc3e187451d1137d614182810dda027a424c20f073e0fb41e683cf082643d23cec4031091082e21e820a8bf30fb418990d88493367412c8da0845f11ac894804b0575082e090824905c63b145aa83ed0492104442f887310de0a44090820b04020bcc2fc822f03a61e7416c86c3049e006c03b9193039e00d42f98f6105791e761f684111f6e0a447d88d650cd237d2117c24908220fb4437887310be17e43ce820b05e60a4409081e70c4a08bc361824f00363d8415e873900693d8617983ed04320c6c01a88429eab0fb410b90f68bf3082c1008fb705220fb477282db0bf2319c6facd89042e0aec15e80e306a6405a633c6690cde1d5a117cc671f6203cc1178f551bea25dc3e191989eab3d5468a422f845e46641c38f559d5e34423cec2910d7a1e746b245f985223b942fc879d18ce443c68a8df5a30a344a3cec3ed1f0a3fb47b045f9845e443c6348387188908be68a838719c1082e7db829107da04841ec80290f3a1c6c4be82bd01c607ec10c820b045e37d4521422f9dca3e14117420b8bf201b4105824e8bf300a438d85f903420a4416d806923b6009a124c85f04913bae009802502d109261248b54985315dc020801702d1))))) (q (q (q (ReplayFast.packedGroup 6 0x478c54f4f09880218dc778c42b1d4a454a54fc41d0c86073c08981110bf22a7c0138159235d3b063a08ebd81e60b7a75dc66d0cca1fba731c5d70a6637d622c8f0c9bcf379c177893d082e0fbc0cd833502be05640d88df30cc22acc40881c71d9137ce013829707b1379e20b81fd23ca070c8ae493d830224f228bc51719f537760e58a9f85e2080426b85f9153e362210dc21b066d365e07b89769b2b25544264d7d9aa6057c0ac8d8923ba0b7c1228026982f214460b4d5383fe07f416e4d2b848224f403882de99ef0b247338e631cd23fb43fa8e6099e3224c3b642c985922d52677ce631c4a0aa46e44cdb87de345c0b18d12988b33846228d532352103431d915a998b0b8416e80731ebd09961328da4997b0cc467b822099630fbc0cd8d4705ba08ec33b4ca784760b7a639c7c9109d305e1698372980714cc2eb861b08b215b21afc98722ce20d420281991d62261c4b2835f01e623c414682e092db0c9418a483b90760b7a3bcc18102f6009a38ac31300ee0b6a350c3d305e6406c63c86768b47186c63f435f880e18ec4098347037d0c960238049066d0c4e18982e0862b0d7c0738015052e4774189c2db059f1b0c12742cb8ef2083214dc61b1e7908be3508c03017e32c2058c0b10e2902d6117802102420fc44b6829b033618940f683130c8a108442c80b505de0e5c1ec82cb036e0ca419288430e220a7400a80b10aee130481e836110ae3fb41248b54859704844b681ed062610841f8829b033602d417783d9051a08bc1cb802110b619145c1862506fa02e486080ad2186210c14e8857064e1ecc3d187b10e2e0d8c1b287e51482181c260853f01e62ee400b83fd085e370c47e824911ba31cc64d82cf0ece3f6205ac31307e20a6c090896d03da066c210864517061894010822f06fa0b2c1fe842f11fa237460b81b706520c5442183d90e360a34388829d002a02c405a84c10c0e3d0c2d188570e820b3c1fe8b6d024a3f6260bc22f06fa0fc414d802105962e0c1fe86250172329c60b807f045e0df41f8829b024225b40f683130336108401082cb085e24044488859075a42cc42d86450f1a0c9c18b828507b21b3486188570f72201c28e8d10982f02e4117837d07e20a6c090896d03da0c4c0cd842100420b2c2178903114a2e0c1fe88590c8a189409580f30982305c653c8430e36409c5b64c1787e21e8c18b83d9015a430c14e88570cca1c5c7b187ee94af36540938d96945f2fbc8b98be492db10f411746a1817a305a165c29b0596074c5dc45f98c460fbc7d2431380422e0c6628b6c859708bc0909086853704846f3822f9a560084350822f084217e431283ef033625b417783d9051a2db414d8bb907ba10bc47f88d917060ff46be88430e3632e214dc85905de353c52b85e308420fbc0cd83d9051a3b5c31286451d92092c6c9829b10860ccc38d8711042a32dc42b837506e61d041138a2f1d0633bc66383dd07fa0b348d68cb885370bbc42c824b1b26334c6a78a5708420fbc0cd83d9051a3b5c31286451d920c4c38b829b130a009c260915d02b203cc11381b701722ee45c1903107fa0b2a52bc421030a3eba4b6c5f9045e066c1f786a1084234ac01088590c4a2db44b688430e362ee41ee8d4d18763cfc47f8d5b1abe236465c82e7110a0a3c5c1496d804217e43508859045e2db421083ef03361e344b683dd1a9a30ec79f88ff234a35f414682a307b20c6c712496d9a562ee240dc5330aea15c42eb902e8d4334ac11785f90c4a0fbc0cd8b8314ae25b435088430e362ee41fe83dd1876206c65e46a18bf2066c1f7822f12da106476b82ef07b2353c5c186251a5600846538a57051e33c41fe83dd187623fc46c8cdb036e057c0ac8d7d0f461064177824b13d6334c01380b1053602d451a91d70a7e08fc35086069b6724bc2c34da78a76181a6c9c3ef02be40924b6c96d17e135f66af8d9292db34ac5c18a5712da35f46ccd0e71875364e3c688d90c4a0fbc6ad91a5110a0b9c66d81b71b9208cc1548e249afb33c452b4cdd9d4a30ea653cca714ae33164c08bf0997b0bbc66e4ca7804234ac65e8cc9194e0f744358ea9198934ae695822f824208bc0f64c3b87ba10b2117cc3b10e6217c1174c3b90be332461d8873023a33126a7c7b31e112c061138b009a731bf404f4a9f83363b243118a9e84d31eb430f82689a57074c2fc4d1399ee44d41984d059ac613da678c98119e1340e31d840d1d62261c7f84cf786621a7419a4cdf88320dca66ec4191971336e1f780b9035a3e52669c419221531de1778c76997f0a3c4244cb986660f64101828d05592bd60b18f09066e0bcc57a426982c631fa117c269045d327e19986991565321631b8ebc9563358c1ec48db9be60aa46f048d781ea25da2fcc12103de17e460380211806217c64248b78c4222da2fcc5f921ad22de39888428bf3065c1f88ab110e62e0c42f8a5707ca02f414788d70bf20b9c177896d11e220d42f68d13238222dc46d91950e361c8442186211a09324e75d85f89923261c4094c859302309263ac401085908ae116822b1111235e1f288b111ae069463a82aa8bf30f9419983350406051c2fc4c7f8bb23ada2fcc5f9034931d60a38fe098d7190c0e74ab1a1ae217c5588b2295e30bbc8794ab18f6600845c180f916da21cc1478bdd17e2) (ReplayFast.packedGroup 6 0xa2441980930bc1055e1f88a270c4a01fc421802101da091c08d819b016a04840f6841d1dae06b4350887b0c8a3b2415182f302ae0c5c39b817682af055c2fc81768547066c31286451d9206b435083f11086107476b812107b20a8c19c8335052e17e439b84ef09d23cf413c827b0c0e1b9c3aa8851062e3e8c2f18d2f0a2d1b9e68c87870fde358428b46a187e2210c20e8ed710b20e8c3d58335064a0f4c17982f1045e0b84386896c80ff091c07687a91e7e01fa143cd31050d0c5e3a98cca82573f2c88d80ea80ff289c0cd8625024203b40f687a910f6191476488390f621e8c3d983f1016a107476b812b1aaa01fc3aa8d7d1ae504ae3d886a102ed01fe513819b0c4a048407681ed10f61914764811b016a10741f88d550eaa08ec2b38d1905be1f8436280f30bc62ee42178903114a04ac03f84cb0a2d091e08d8a2703360fc405a812101da07b420e8ed70c4a0084435885b048e22dc421872d0e461dc46b48317054606dc0af815914ea37ca151c19b035a0a8a18bc41d03360f4c17882e11962004c11742a387b20ce414b821301d5091e076886b1e7e216c05a8a2703360fc409081ed083a3b5c31287a30f6229d452e8247036e0c746be8d54848f289c0cd83f1016a048407681ed083a3b5c3d887a314ba20e43d9886b0236008411991d71b1e355438c82e1062e0c6c7ea82a30df60a2a119c6e70eed048e4c3918e8237289c0cd83f1016a048407681ed083a3b5c3128021048e046c177812310f619147648233108628bc0db815f02b208bc6f98181098108ce0cd86250c8a3b241f8841d05de403476b87b123ae355c3aa8d1882471ea41cc8de6823704840768021048e289c0cd83f1016a07b420e8ed70c4a3d8408d81b702be0564117823310f60eb42608dc91bda388c091423390b22fc40768f61177210bc47e8987080245d41238bec82370fc43128233108604840f6841d023628bc1d683d305e621640bb87270e6e37744b642339ec204840cd83f103da107476b86250f5220e443d83ad0c8a3b2454481b704660c7465a900d20452a260cd86250c8a3b241f8841d1dae0a9c80e8176848f03b4513819b07e202d409081ed083a3b5c3128a8905de091c4218771145e06dc0af8159045e0b7c52b82410aed28be0d68d6c848f02d409080ed03da1074513819b07e22a2417783d9052e403476b8625145e06dc1948246945f2ad426b8a8901da21ac125885b024207b451380b5177210bc47e8987145d2ad63d887a30f6602d409080ed03da1074513819b07e22a2417783d9052e40340108ed70c4a03ac26a8013001e355452e824305be072c0e1860706f61f9c29f4a7594ea2ae2544c85b17e203b4435824b17722fbc6778ba885971a2c1654a75956a2a2479f8cef14e935661ee82ae848f057c0ac89eb048d33be1fd87c30c6e46cc2174a27a1ae03b621e885f01d90b26005816881db02d420883f102420b8c76b8873004203b417783d9052e0b2431281d319de204411b8d9306e621bc5138d59036e05640138d2b030e43826acc0b5046e289c17783731b26048417183f107b20a5c8068ed7035a0cd48eb8d590d7e005c7af82de9ab30bbc01391d70d7e34aa677c0ed05de008405a88730592104409082e307e20f6414b900d1dae0a9c6774a27944e47bc55c4cef80420bbc3128cf7016a10446774cf787e2327c4214cef87e218940db815902be0bbc05a89eb004e475c1208d2b0d7e0dca18ac0f119790b26177812103ce24f41f8841105c6403476b886f062a33141648811046e070c0c2817b1ab20dca662c3f10026475c649c335009a0cca18ac2ef048645741b981c30d7e0b7a164c3f105de32f41648c9f108618840bb42c985de0fc43d987a30f623bac0788fc11aa903b607681d310e6472a151c5e70b8e397a076c2a302420b8c43980b5082200840f382c9062a0f4c17982f101da20fc0bb83f11dae1cdc393896d039608bc76482130cee0cdc11d8c4580820a024b6c2db05c2319c7cb422f83963b246c440ed82420fc4421862101da08bc5f68b6d1b9e1c845e94315859202d420883f100422db459180bd19250b263d9802117da2db45918ba917e22f742038795086245d2151c86f016a10441f8887300420b24151862516da0c5473388430e36327c1e982f3023637240608bd30e6e2fbc4b68edf19ed25b616e8d6523e21b1c73087f51cd1046e0d6811b066d0c56010886f05920a8c0e98b6d0c4a02d420883f1024220e411982a707a62fbc66287411f76311473487c317e108ce0db823319dd0a9e0d68d12854721bc164802110e602d42088121054625b47d98dc885470084439886f0592356c6af80b508220fc43c691a5062a0b9c18d8e251f2a2fc415382a317522fb420388f922e90c560908b6d164602f46e48315008e344a7e5c015001603aa7d9cf95017a14746114fafa01a0ccc10a873e9f4b18ec20681be9f3b0fc43d9861d1085259620689649f2b147465a4f0d88c2059478644f98c3613e430085748a2f147428b4f77808a13d27b1ccbd00860cc22e3cbef17ba171c5e34f3f9e7e2ee27b0d0c7177128be4f38a2e9ad717ec0e74a2f97e210045174d599ab219d433587e89ab335643f486731ad6351a6acc6690d7e35640134f4388e6132a54fc29701a2400a517c9eb17a628bc0c28a9e9e7b)) (q (ReplayFast.packedGroup 6 0x1ea48e05211884a446a38cc7270e31483e39b87af1085483620691729b9f0f6c6e748f9906a0a3c47c899ea41718a42df864c90930414424520987c606a2903c40b0ac13f8644b842e9f77203c7dd4c79853231e217cc2f91fc1243603c890c87970f5c014871b07960b02447c625111d15766a9855ca40b0fbc7a28fdf06710d761ae91c4a0e70f7c83951798c5a45e43264cbb88020ff41fd8cbaa3ff36e424e8dc0a3fb45445a250598b9241628fdc3e5035547ce316862f186941ce83981aaa3df18b4317862918c943d607a90f4a3d701dc7df4fd381ea3f4a8f4c2231b15477e5fb85c9179934d62778d34a3b73c642d551cb9cea36ac1338e5ea32b12346dc91951b81470e30085f70ae147061f88842a2f345e44a451bd8c5a463a8dac3cd078a0cca8d9cf69085d46c600e800f01d546b61798fa2827f04fc0b4519983f646628d5c625108535961e982ef1ac9469678382889a2f0fbc68b50bd8a6e42f23d2c2f30f4931de0ce8c76a33f1ccc7ce519b817212661ef81aa891b126474b848d1d3546660ff82bca32b122c6de4499893212947465193864a3ed2875c3ef1e8a3f7c87551878e3600a28c2c68f0d260cca8bfceb3187545ee5da85b9176d45de20784111e0d3056306860b0c123052631cc630b7e171462d4c6398be16e4631435387da0d4a54ec60b0c122a72418c3e5106145c61f891d7108515863168560a2d71884278516987de3f7c19a833303f63d128b3c19b0c4a181a8acc1fb22b1459608d80eea2b7035c01350bd85e242f28a1c69922851e963d28fa29bc7378c56f4d4187da35028acc1fd0501454e20d88569a6b1a5c69a514b88361f7480748bd8c5e22f40df4ef987fe3be28a0ccb710ad39362e28b1e9a3b39342df85c517b50c7e18f8d1c9c7f0bbc71f51378c5219325a5cb4b16b20e145a64e4d97d216e45f04da187a60f2419c425f84be391c72682671b41097e12f8dad04ba369212fc25f04b6398288dc64903dd444e038807322b944361f7819b1b0b3b5c6c283d89cef2d0c2e28b3a9b9739dc6e582a91c55442e2e28b52a1ef221c0e050f5881247e2879c0d903d943ae0db80270bea0512873cbb50b8a2ef2871cb710b7e2daa86cc62f07fe470a47ac8f517d216f45e550d78c52161a699c0151a651e6e4c38eb10522105c3cd50d590fe3b4461d4955880225548b94cf199e2263a818c28f0599237e464919b043a13d2151c7910545213e3a2863b03320ba42038835110a0a3c4c588bf11be213c81882cc9ff71e347fd435587b20d5416d4d8d9b1a2ea2814c39d046e42ac2af4eb587b63ad245ac3fb116902060409028822b007400b81149f133b247c450c785a20dea694c229070e34a48b450c38c3a15b2860c955100135d61f98d74846b0cf411a50bb87b63aa240bc61f07e6037c40b50af836e44bc15d4c73880e31ca483c40b120d42563218fe8a10f105c4b6508185d20a8a83dc425192332445cb506387b60c3a82ec04d057540c61a481bea05336ac6d4cdad092a36a2813c405081a3382442c28f07c222127fdc147061d35ce0798d728607105c11b840d0c7620447fd8372855b2364442830305590d3617483fb0f5647a41a6502587ea0f62811c39d06e522d61bf88b485470f8c15188a490131f1c2dd8808816702cc26a501d803a005c08c4ded8fa637b280dc5350fdd40463e180eca01f0bdc1b94ff1846e105c8874d95880236527f0c53d0f150d2e174834a9f83107433586710eae354a69ccd3905010d2e1bf834a9f670f7c7544faf8cd619c43ab4f95803a03a27b0ceb1130e1e6a7afc98722e93cf61ed8ddc98e718cc6394f23a0a20a2226cc3df09b13bce3d38ed29dbf07ec0fe8282956b0f041738ab48547054c1514df3807e03a26f6c5d91fd1379e20590e2944f289c47e4ddd8802373e1c5842a9afb23f44c391729ac31f0c6b04c9199222ee26b9c1710f721d0476c4d61880e0e0417481990c76204c4bb919f131a03cc14688eb22f60b6a045c28901160b7a6adc7810fd5355e146822705b533be20d90ae999716ec8b54a35883228d2180c78123a21faa155c3010555305e11b855f05be0f4c60b4cb58dfa0a221cdc417046e0e6c65a88c31322204c8d487b90e8246d265ac39b081a18ec4b281bf01e605c4658c55f07a62042648c38b17dd30261bf8ce095730fec3e640b185aa02c255ac3731513089c1664a7584820b6a517c2f507b1289e758896492db3ac44c38d0307a61e6a49fcdf50c023dca473c40b201d22d68f5893e914b0f8c307815303511eae1fd842a8f3710347914797880a3022373c40722e91a8645981a88caf01448774517916a239c18642a39de60c3a123c00f002e0272117c2c1057a01248814177803e0044074411b8092011c19840ed992223f205ac79b0cae1e5a010c3f1016a04840768a27033618940f6841d1dae046c01082ef072e334c40883d91b26071c0bd82971d92009a0abc40122e901fe1ee82ac80430fc4513862500fe008407682470236066c05a812103da107476b8157036e057c0ac822f054621ec3228ec90a2e009c54f81768a2f21ec6988a5685470fc43128843083a216415183d305c20b6c386823b0ead0a8e1d181b702b2057c0cd841d1dae0f647d7829713d610740cd900d0746345c6f98f3d047235a43ab86eb0d7e) (ReplayFast.packedGroup 6 0x6540ec89eb0c5618348e9801286eb071c4e4819503a2006c223844d1c8615ba009c19503b227ac30681d10036071c4e487990c560674223844d1b721e9c2db85d90aea0dd40a3894b11663a8c00941c7939206540ec89eb00361e6431581d1033a3b2432189f906ea25240e389ba86eb19343068a0f1252285a0e3c1951392067476481cd0396006c0ec87990c86071c52789eb0c56074443d8953112e252c4598949130e26ac78786690ce61fa452789290cde286c1708401231e0f4c538837506fa10ac52583dd140d272630e801a92db043c20e8f0e8f3318743cc4195832a25b46fb89eb10b648cc551496d832a293c42e81e8832b006c527819512da175c2ea89eb03d248cc549496d949e29ec0f489eb24663e4a330ceb1130e3a8472c918e832b25b400d866113d617740ca89ce8cc3293c324866092db293c53d866183d2191c768401b803624a491d8aae8897141c8bc401ba47627ac00d88592112198200dd23b149e006c4e44449883a453a00dca4f13d6112c0f4844900362802224d2331539006e527844b03d218944f590050e1216dc224801a889727cc4f581d114220674500862d08022a8c3108ec90c8627747af8948804b225c20b91f506fa25b2009c1a3149e00940098447089a2a14548886b0c3a15d4546814702ce20040d4910714da0f945298ec5147d11262238449098a112c551813309e540164a48987248d3e3633f900494970f7c4f14661954648cc7c68a170cc202e43158a4aa48f293c4e489f302ae28026d6c40f1b5949161ca8f48a48718b44cf524188223b92720c0d9057526ee4c389ba803716dc00d4dad872a445a560c43d1c5a36b41308e60955310f414545459c82490412a854491f3102c47c49bb9402239c4dd4a4f949e21cc4f94a4f90ea14644f546618896111c279866109e9286e50d8aa910fe293a1adc2d106b52abe7c989ea955b12442558db694e32abc5388ac10f922ab2920ce4704b239824d5c9ab247f27ac91dc65314f53bae0878a34952714342898a92935726ac7c94c678c4a1e9c4eac16d036d26ae494844b088e3bac2db8c67247627ac4ea862122d613cc39e89ab0172036c3158a1714971834326894b116606ac1f28519149548ce225844724652a0e097800494130ffc61d466f941228fc43f8a828cc319bc33086210e7d48f605c8134a477194c7754aaf94e21f0c3e38aae834f051c05c81a69dd719bc334875714f648ec4f54e43804a004c223844d1dd6390c0b352338c4648ca91dc85b0a3227ca4d5c85b0a3226aa508c60d0c122842917c41f245d48e67b4842a8f3306743cc4a0f8c1a182c5074ec78f223b1a765cecb084d48de1d78e39840a3892494c6211c71155645289290aa948d614788e3820a238a919c0db09e548c606d8d16a45f1d44170522d8e6629aa915c62301b606da6bec4011af946ee1fb81b6a23f088419b4e9387ce3a4a861c7a920470fc419a4d7d87b635f46ee4f8d8896111c39e80dd1ded3b460cd86251d913a5676881a89d270bbc1ca83349d230bbc1ca840f06e13a2e20591789cf709cc1274e718802158272cc1710f7216c250bc519142d26ae28d89aa93bb27743264a7b90e229ea71cc44b088e46ea53dce3910da29ec33486610892111c37f87010136131271cc99b0a3a27ca6fbc19b0c3239ea53dc4470892130c00dc01b139d16162c28e7094d310447c6401b9d2a123c9158e9514f6121433486610892111c8118e911d16065400d87030dfe447c13e8277102a3a4c71c8a691cb1006e915848514f63a54811801b002637dc04f4e918cd219848614df7888e11243b98e910262141c6fb522b89363a52861c27f105a1c12811c449088e123c2538e8e9d2b111c74a922c982f106c60b4e95890e39b271cc449088e38e2746d0770aa512362468497095a128c74744958c82181a244c489092a36ea6dcc7a7088e11348614a7ba45611242238a7b1b72121c6de4a7b8892111c249849f1d190656224844b088e113432986510c9e06543034a699d2a0c1c1a08a690a4a27aa534ca6914f646d41779022a45712a42248447245548b62248e70a457126c2478db6a45303dc4b250b98266131a4f1c401085527564f9850f13a927764f185b913b927e64fc85bf13c542264ee85c513f13e4e28689d49547143428c8aa29cf718fc76445859cf616147094c9b895619fc01884551f26326a802cf6d093a42e21adc35b21113c46386871105c1344632d86650e7d33ee35c88150dfd327603690049937015c09384ab010d3226788841704991b5e512810514a91b5636b8c9d1a221b5467e46d78dae326c3688c888daf1b4c36b8cfa807b00f422b52018d8a25a27c3c12d1b8530a60d68c288db31a9c33f86d89c8b391477786a70ed63e1a046c25b011940569008454894b19fc2529014a0eb15e47f74a7f8d760a2253ec4a520e929c653f8a710f8229f23b0c6bf0ec123ce26e868311e614aa7e3c67f09163f1a487c90f0ae9489e3848f690f5548962e286090e1132fe0828cbea283105c8a05223870a1eaa910c3ed1d863f6c3ad521f81b613d2733ce670a92396a79ccf391d4517de30085f70ad948765ef8bed0b862f2290dc13309e9486630d856c918f231c3ec90488593005c164521781ba0afa90ac619036d3ade30985d51d6d289e513842ea427))) (q (q (ReplayFast.packedGroup 6 0x29ee39e83f52331104e20983eb1dad29a64de81531359290e0fe8019004608040c58cdf031d28ae5248abf1302296250ec37f085d26ee75489fc914707f4008801903f634e476f483f87fe100451547d983fa080420c81850fb20dea3ccc7a718fd1b5630492268bff218c0f445c78c8237b22aec19b07ee3b5a246c66b03fa19d4100837106ee106c3f443199df210ba07ac41b0832105c5268a1d147203d451342e386fe420215cc75110ad099635d90648417144c28c8afc834308dc7a4411b833e06840138a8323c901ce20883e705223edc1328073033a180c1ea85ff0796046c19883350aba07ec10780a9137644e410583191f76290c15c81e301ba04bc16d80770b6a0b8c6c68d3c85c714345a842b980e60f2c2088fb705220f9c1ea811b0aba099419a8331041e44e4054820b063207ec4dd8fbb1ade290c171885f0572320c64c87c710de3292171c5ff0c0616ac32982e285733eec2ff8603033a0ae461587c30f9230cc61788230b550ae63a085ff0c06346c8d48171132216d446182b9114648a457442b9a4522baa039c4111d860ae41a98ed300e5020628c851b15b901ce20883e71dae0a4415c8eab0432351c0398fb700921574529808108cf192428c912d17a90ae6039826505710f1e170803505b50206039826501020ae615c9016810310441f3887510de21cc0398ec51d860a446a38ed71f6e3aac1e383531f3a210c10c804914d23b4c23585f50be618942ae80811f52075c099812f01960b6c18c8077098e16d436a85c70bce363470d40819f4e03a4189407388220f9c1488ecf057601cc10b8ec315ea3b1418981091dae43fc23380811f6e2a3441f4467842e1a6420890f124821c3435b8a7a810310441f3829105763b3c10b8ec300e62bd476283130212439420883e71dae0a4415d82171f6e3b3c762807306262a347618af502120c6c87f8699091a354482486c710be132c2338873010116ce0108afa8103132c41980f30f323a0c54285b301022c2a542c08115c916ce4b288c3132246a404085b28f333a0c57f8d0118aa047467f446781e620cc3cc873d08ce12223cccc8d18f630b48b78c8a891b10441f38ed705220aec10b8fb71d9e3b140398313151a43fc34c924104be2a14721407387ce0a4415d8217082243fc34c8ecf1a8e3b5c7db820b063201cc6c7870d0f322a14546810d14f61adc12f883f091a132c7078ac1091230b241fc3e704ca43fc329883f036e079a039cfb100e64902560c41105220c6410590ff07ce0aec34c8ecf1e6e132c3ba886f14d347c47c29240891b1044148820b07ce0aec10b90ff0d323b3c76b8fb70e5629ec1228a6924822a3454286b704be390a132c29107ce10441328eed07960f6218cc07500f60b6a132c4110522099475583e706320f641979060891312348ca849b091236da132c7391ca9098e5608e5904c6099272ccd9d04ce389272ac4110e3600a414883e71a8e3b5c0238fb70aba0ae43868a7b150a282c35b8a690a8a0a0c5468e4388222cac707d10f16b5354e1708d53151903a600a800b01d109ae2dd826a910f221c0df4e098c26116478085dd0c0215ba05fc611017e41ca643c73d190d37ee1fe90d48e330a6438c4d878f66361c7ce4df98c5235526fbc53b02fa16ba6ebc01d002e330a423c7e10fb619da27ec83509fa140c47b898b108d37563178fd282c30fdc3128161238d363e1488d8e9b730a447878d8f85b63b543cc82ba9b130f7c74a8a4a9b0b3ac47b845558c1e054c2aa4d2d9eb6428c26142b786c234b2159c2b3056e0f6252ec343067e39521a0ce170682383a08cc4d30231199e341849f2029004e055804700251996332839905de199c32d8a5c8d1723248a184f4807b1a2c2a5803c88fb01d423e4d818e1a1b0433b4d558c1219324c4c63d214d1c3e3c0880f0fdd031e35f890b1dfe1d7c7c180c712be19b47e387f31311012e0258d3508d61a6c42140af8e1e02bc26a401380263ae26a0c0132281330e00991689983004c9024cb78026350257bc01322e12bd60098fde955f004c8754aa38026361254ec01322192a4e0098f448ef3004c3bc431780260c5a548c01315e92a360098d88950b004c81c4a7b8026360253ac0131aa929c60098d8e94db004c65b455d80261572054c013015100d600980348e4b004c3924a5d80262bda447c013111d294e0098a5c8fa3004c3e84a4f8026478a51fc01323b1286e00991c8942f004c8eb415b8026056a065c01301952846009908c9307004c4c14a0f80263e82505c0131f2d281e0098f6e8cef004c33b40278026009a500ca011bf6141474e4a018a06141c6fc49f98d7a09dc88a49f380ba125c70449eb910a23fa4eec9dd19821d0c66149dd8e961d1c68749cf8a6617542b649c987ee189484d84e5108526ee009841705220bbc7628fb703420f2c08d8027222629d24d5c3d307920cc24cdc051119243fc87740d3802603348ad40c98026034c0644929a2f62ee23ccc0130d3200d2339c01301520012337c00f1f9d138633784e109ba3752337cdd709be3a62334c389085d177e4738ead1ee111361be9086888f0e3c217437590463b4a0e3c3df244506563e0918e802748fc28d80131335006e30687091ed2292a009c1c700360dd42ef819503b227ac0e880130a26282a009c3750b6e) (ReplayFast.packedGroup 6 0x1d2444443598876271404f8117072e03d409181df03a20df43d9835907ba26da1acc61308560b8e48288fb13ea279c4ec89b10c5e1982091c12313ea10ec08b878d013e0e8c1ce87a7138a26f44e089ad05c62762135c19d12fd048e483809f04d60e5c1ac8123087607a44ef89bd1afa0492135c359120e048c08b809f0876184c2b787b3136227044ef89d902e609aa2b7c7f307510d6621d8123013e045c3f981e90c7a241c1be866b03fa00640118675107a2174329883f06b20e5c0c487eb0b5e180c76b8423135a0f7c21588fd1d62261c4fe89b106bb259476091a886b3048c483843b013e045c3f981e910ba20fc3298871107a18f430b878d06fa198c0fe801103fe0064011867503f60c843db83a902ce10ac29989010ade22441ae8285185a001476b83590c0d0d763f986cd2032201c3dc8988824710ec4e280f50b8e076408b809f06fa26dc4d689e713720f7430683fd1bf610ac79c89d1120a051c31088fb2416277c09185c90b8a272c7bd89d88247067400d89fd107a25fa08bc0bd06ba045c4cb81d913cd045e1ae80bd0fde0d740ce811707e23b5c1fc820103f60ce40a3897f013e0e5c3d5890706fa048c1ee842b11fe22cc75189ac822f045c04f843b0752241c19087ab0c920d7404f837d087607f410084190aba07bc2e388db0fe225544898185146a0dec07987b9136e26e44fe828f07fa32123f8c3210832157446d87f11226255630689ac9227482c4ef48db92a6225c21583fd13711fc620c81fd040206143f847ef83a2265a3e6c62b0c991eae08b89f48cc317146aa461387fe0fec50f435d920e045c05e809f06fa10ec4db89b1132e0f748fa890511f60d740f489b707ba21c442e89bb13dd0d760ef89e70c5e15741fb86251086184c3268d550c1627644e8835d0e6221ea309c9e713ea07f40fd85c90b8a272c4ec809b06ba0a1437d887a86bb0f1420d861307510d661ac835c8c2708040fd81630671045e21d81171389171e0fe81ff083a2bfa08bc0f5013e0e8c436839d06fa10ec3388663002200640118117031207a44f38321138226c41fd87ab0c5e23f4443817313be171c0b683f70c4a210c435922b0e7d171e317866b03fa00640fd861f0a6617642e3856d13fa3c94330432187b60f7451d4117936e027c42c886d073a0df443589e707ba3f0465d842b11fa261c4dc89ef248627f207ac997017b048405e843b10da07b40f7855d10d6216420e851d134d030622c85f71ee502f604f80f50fde241c08b89b7017a236c1be89f501822ae447e898710ba27f43e188131361030650f83ff0f9a23f47588d22817b236c1be832113ea051c0908ac10cd600440118675003e25fc0ea87eb01ce05a409189c107ba0754190897f028e0df455c88ff1166030450c80bd034903061ee861303aa0ca41be81ff0f8625546e980bd018240ec3298a13141a244c0e291c509ed048e51e8a05149a0fec1ef87c30856362447e85e90245236e0908ac1087607b4190897f06fa10bc47e89871382273c4fe412590ba27f208bc7ef145221c43f789b70876048456080f5145219c433581fd003208040fd801f07e20ce476b883910ba1d5c09281d5022e0b7c21141258ce219ac3ab843b0242027c00881fb003e039c0f281c9083a295c4d3827f1b9a049446d4a5d898a09fc2614a4387de4852514c51b004125fe2108ed6920f10ec4e247ef81ea027c21d83a881eb10ec07a89c48fb3106c20b865194422a3c2ef8a5081eb027c090843b01ea19443ec885d03dd1f6620c855c8ca3027c1cb89b701ea1f6420c8121158210ec00881ff004608040fd801f10f60754329865101ce059c1ec883d10821fbc40591c309ee14444e8480b94d227623f7cdff1b8a0aa470347d981ea1064090843b10e215740f746f9880238346ee40f5887604840f2855d06fa0fe420d841701ea1f3447e8eb1136227f448389b8813f027c8ac8edf1396026c37d89970a3a27ba246c62523750d061a0842a813f456424286f9087627144db848d013e1f621a0c97f1015027e8ac80110032027c098866b1dbe198c37f81fd03fe008c10081df03b226b44d883ff068205c40c4855f13721fbc1b9841b13fa45fc7d247ef8fca177c4fe434187fe27d41a087b90fde0e144e087e513fa337440947ef8f721fbc3f289fd114703b452547ef8cd619d443287ea868307f41bb8341138112364fa80110032121404f866b004619d44ef87d903b2062c4d8848d13821fbc1c287c702e638623ecc51313cd1be676f86fd102a1be400c8023114629743ec818903b229bc4f747d991463b7c40a86f90dfa45640988a5d148607f40ff82010abe0dcc3ec841b10da29bc55f8a590bbe28a2537c5150a322a5252ec1fd06ee0d0452e8a6f10da14945394a5d83fa0ddc1a08a76945700440118c66868328ac52e83411c2129761a48a5d1c8d28ae7348a5d1c2d269e51589a6985f0e94451443b886a10ea4e7c9f522a2279a489c61b07a214cc4e7863d090110ee489843b03fe006410083d903360014616c011003e04cc0734aeb95d63672489c1ff040210ec1ec843d03f607f4489915913692c2e7198e5304ae36c257fc10f05b52bf624e910895d7096c70e4ae99c4a369412b8e4695cb0e344fa4ac18022006400f819b01ce0012542c1ff04020fa48cc918707b1)) (q (ReplayFast.packedGroup 6 0x440ff801903f6092404e812507da04cc15d412582ee017c010825307d20eb44168125031607f451c8a49147a08a43a38e5082ef00640108253002207ec02f83e9075a20b40fe82490146027440c8825105e0e9c338866b0cc6008c100829f02ee0f1419c81eb03a207340e281691f3a3fa4209873e83d7017c010825307d20eb40bb882d024a062c42c8422832700840fe81fb1cfa38bc12c8e4e82ef008402f825307d20eb41d3801103fe006400f8a9d02ee0084129805f07d20e9c0ce83f11dad062e00880190042094c0fd81fd0492027416f802103fa07ec0988248824b017c010825307d20eb441681fd002200640fd8249013a28642e381251f5d05de43681e8824b017c010825307d20eb41d381eb0bfd017e21d81fd0402062c1b9805f024a05da0c5c1fd004207ec2a28433104210ec12980110032008c1e291b510da017c21a817708320ddc0c581ed03d2064c37b80a3060e26f20c9c1ff03f60d0421981fd0042151441082530ce219ac331801100461c0c4dd873f2456300c0b6405f83fa00840fd854508662084415843b04a6004400c89e71cbe38947238e69014612fc25c8e67090a396c02f819300ce3fe47fe443b83fa00840fd8545102a10ce0fe802103f6151433582530cc61c043ba81ff13ea10ec1c78ae5137a10cc4e2443b8042094c4f381fd03f6151433586630e0a12e438087731cca140c02f44339d5610ea183c02103fa07ec4f38b0b060e2baa1fcc02103fa07ec7198e5304b23a021f4c43302490d664c086011be90bae3a5923484d700840fe81fb1bfe380412c8e0483d700440ff8019003e107c54e4177804227044e2405f804207f40fd8e291c92095472e4021936a017c0ff820100420fa48cc871b005210d48124021804205dc0f481eb033a00844da805f03fe080413591bf204907ae4da805f03fe07ec0f583f5057507ae0f589b503fa07ec0998281105a0a120f5c177004226d461781ee82ef07ec0ff89b500be0d041ac4021804205dc0ef899682ef07ec4da81ff00be0fd415d8a7b02ee21b413581eb06fa21d410091990e3600a481283f9017227144d682eb13a11a7e31e8f0a87673dc44248eb107661a7a510c3f1075d287e7528a08943319c4335875a9427106c76b49c187062702506c5df144128161f68e3e8bab14cc2ea85ae93cf07f40fd8ae893bf41248ed436b8c42210a1b3c36b06ce0f624ecc2f5235d273e03d90f09397011425e90fa93770fdc8d549b9864e440a4dbc031094640ca007c00f0016063a09cc139068605e24d8c04321f5032e20b829105b609041fa89b10196067c51749b187ea105c14883cb1e9a36e24d3c3df1ee926561c586508daf1cf436b8ed293131cc490f434d87b60d324c0c61b1a4d0656316819492ff067454c47998c3a1e624aac5d51311244e3218df68573107c15c4907801e375a46dc40f248922d6310920e91130f3c53840af89d202ba156c72b195508ae1f082ac83eb07d41154355882e0d5241fc4031a510ee61dc8ab4869b0dfc1a6483d87e642ba153c3ef054d04ae699812a8fe30ff47ec43cd879a35923f7c3db11690d2e1ed834a8f7f004466247bb8c823d7438c88468f570bdc3c547499da61cf40728d750daf44bc15f46758ae640bc2464651a4721932309cd851291180e1fa873d22c1157606e903686b300844cb434187e6390207dc0fb23e90bae3089072854b19ac33182a483d719ac3318edf22b2026c37f4125950a10ea073c37f05d2418a05ec3f5245900860928121017a0fd40108ed7150a07aa010c0e707f200841ac841110e6180a0f8c3df1e7100860f8841d08320fe4175834100410bae05e826b87ea1ccc8cc4021824a29cc0738ab70042298c54383db06fe109c47e89870c25039e05e83f504d6049409080e7082a0baa073c0bd07ea09ac0f840bd824a0484008801f017a039c0d9843b0aba09ac0f6455d8aba049428d8a4714aa260455b461391ce29522aec1210022007c05e80e70aba10ec09290908827116469742eb8aba079a0f8c12521f102f60908011003202f404e843b024a04840f781ed0aba072452b412590e2104c092855d10da184c20e8417083e0bac21788fd130e27f44d881f11025184e09281d510ba04942ae83f90c0727bc4fe89b9222226c22b7c3290751104e09281e1138908261f88c76824b21d409289c482af104c7b9412590da21c44d683df024a055c7548aba82af0484438887510ba26b41ef8125080210b447e89871f5e07940fe81ff040218dc0ab82091096107417287b90f86070c1bd8a76882700440118e0908b2059c3d985f686b3067420943418a5227ba190c3df0c2206a2188ccf123510bae4fa8385138106861cb81a08413055c4738a58840f065c47e88ff11e222cc15091fa83e327d43e189c082471ee41a04117884a434a07dc8fd01eb3ac44c3835c813f18ac7ba405f83fa07ec04f811701ea048c02f83a310520a1409983f71455017e07a812303be074404f837d08760d641d4855d0836105c328805f144a2adc36b8a2680bf048c07a81d1136227d421d812301ea07441ac8117013e0fdc1d4855d07f2106c20b865106420df421588fd1d623a8431781c100be23fc47289870f1a07c428689d12456051c4de89b7132a27f44dc90630622463c42687bb0f7e03ec1758209040e) (q (ReplayFast.packedGroup 6 0xede4ce89bd0c5a0edc4df89f6940f100424686250c5a20d40cd87bb087e111422084430216088c86891791afe35ec3a085e70b1a12d40578776934b18244d249fd87ee48ac4dcc51b133124fe3058521137224fa4d2c51b134927d621f84450c123a346aa49e990721dda2b8c5330c3e15c43d98f9d02c6345c8178574933b1eec4ce89e890371234312881b137507ee3208cef08361f941fb819b1c7e0bbc88b837b06521b0c1698ed31ac607ea4f7c6410a6610840e28d19039e42544f3c5b50bae42622b8c6250a661ecc0b185d70ae126fe1c589be93a30fec32849c588421f9457849c1830a26ca4dec7bb13d126e62228443033218bc86849ad8a7605f40ac90b4932f241447d8708821718243058a9a820f042c08380228aa71eec4f489af0aa627dc3e5c86b1361154e2a981d10aa615e44cc89ad0fe61eec4f487cb13fe14a44cb49b58a5227c22a9c553136517a691581ec8aa71eec4f48553088217a44cec99d13fd26c628c89f0935b074c4e3480b936607444cc45538f7627a422084450aa6435c77d894d226d154e3dd89e90c5215e440589ff10b227dc3e389c310b227dc42f89c70f7627a41db855306fa0e2c4ed89bf05de353a405c7bb13d218a441a880b13ee21ac4f883bd136607442948998933b14644cbc85b13e10ef62228443033243421dbc445088619341de8949076e0ed449249838ad620e490f49818e7a3b4c2b590fc877b11142218651077a0efc868496998762912111c3f70c4a012c246804f044611ac34b89ba8e070e64381493f944607444d0492d84520d422a9c60907ee18942a087bb087e111422188591aaa178c4a4894b124e154c2a881470f1a06dc4dd8d351b0635fc492480b925a0ef4405492d906a111422084430c661f04496492fa352223e2838964909327c408e89fe908f159c37f45d58c7a1752410c7b31da51f462c088128643051c19047cb904227da3ddc7cb03b21eec4d987d103aa2674438851d14291f4642e88710fa20f7c4ff8ea913e12086200880b13c115563c885549017111422086330f8236cc8b947d9817224fa3e8c9c703b61f2e4d987bb90ba27fc43a89c70fa21eec7d987ca8fa321c44368875081a03dc28e8a8b157a177c691897714b63ac43dc87c311fa29e479e841714ce06842238a368f9721c44f847bb935e077c4cc416f8f8e10140b9816e8bd317a4497920c8ef3190c8b6455987ce3e6a2abc5570bd61562392c1ad20ba05b2198c201039d02b61f782ef02c6345c05687588563345c0b183ef19b60ac419840ad9a2e0bbc1f783971b2631dc0568725054a42f23accf9d0f6635b2392c2ef072e364c66980228e0b0bbc8c48339072e44d233ac7a713762be433a470385de408a37bc443088a23da340c417236d17a62f585e90f82161a33bc727004d19c61c28381171919ae5cd837f1779199616c80ab1f01198e06d83f70c4a1cc445b89891fba13dc5198601238a17fe25785b48b8f10f403945b3801e3f5a12bc5b31999095612a8db504ae38da12ac25504b6367a130ce1f04c2395a21dc41f1dc910e608782de886b1dec3fb87ca819709bc4d840118022032a219c0110f75004e0088012882700446c043f98022211a1f4c0110cc9032600880c881a700440694373802248021aac0111a810d060088cc0862f004457b430b80222aba183c0111f110b8e0088a92854b00443bc426b80220c5a104c011152108060088a8c83ff004453641fd80221c920fdc011111d07ae0088a52839b00443e841c58022293a0c9c011147d062e0088a1a82ef004450b415b8022056a0abc01114210496008898280bf00444b440518022281a013c0110ced008e008802680430acc110401f80c6402200cc0511371004602f802104a607ec0fe80110032007c04e8249054a21c402f802104a60fa40fd81fd0022006400f809d049220b41d7812503fe07b40f783ef18ed007e092805f07d2008412981ff004620b41d78157003e08240f4401f80be008412983e9004620b41d783ef0046017c416802104a619ac50181ff07d20ebc0928c7706fa004400c801f153a3e740bb842f0fb105de011805f105a0b8c0abc02300be008412988710549008e0bb887102ee077c010805f04a60fa40bb886d075e04940ff81c5003200440fd81fd0492028c338866b0ca604c482180051c7e0d543ac8023032607344f7402380be0fa4436802104a60ebc0c586710cc60044011820103f61cfc41c833902ae05a20e6c7670ed639fa0e2c05f0042094c1f4886d144105de00c802104a600440fd81fd0492028c092805f07d2008c0bb8131208600140e281e9083228d476b800708720fe40e6839902ce09ac405830b15f2298c52f851f14c9073602f83e90042094c51041c5803200840fd81fd0492017c1299043000a05dc09283e903fe0d040e2887b07ee284a0e2c0190042094c00881fb03fa0924051812500be19c43318023105e20941cc848d137605b4060873e831707fc0fd8ecc82ef008412981fb03fa09240bb812500be0fa40ff801910d60ebc8218005031607a41f78d171c7e27f402f837d038a0b8c21741c580be0fa45068a508317008402f825307d20ebc09281ff041105de01081fb03fa092409281ff082e1a02092c02100be094c1f483ad10d6008402f825307d20eb441683a703fa) (ReplayFast.packedGroup 6 0x3462059c713016528be3ed87e113860c5c3eb8fda823326b421086250c820fcc0728d750e7a3b4c2fc8119119a1ec4260829509c60fe4517466b947219ac5cf4a398cd628e251dc18702fe008a51ccbad07162e2a51bd0db0e7528be8be85b4817b02f4515c51b1445289e28c8adc944b146c568476f880225243b789529447143456a4a218bea440249fc74122f119c65108ad68cd719c433547d787a61f5a39dc2ef06f502f6324873b10f6286405e473b9da635d449f832f01791cae39d872b004d28862e28ade9437070c0f644e39aea05642fc83f30336138a466c73d1da6233416144e380ea138c5078d4694331ea476944e38bf235d4072862307e6066c03a82e3141e134c89d82c30e761cac013847309e6138c27b469788d644a434886971a6d208e411882f0669285e4de848c942b060c0e28a0f016d28360678a0c94272ebc1bf8b9c93ab17d429d89d493ff3d1c02084c88bff1ba4378802686631074198456393c240744ff4375801a05b2180c45f243104660c181c3038a283c80140bd9aea039431181ed0c861cf4769847913c2158c1ba887b017a04643bc85e709ee18042ff84f482334744893830100be28d408c8ef68ef3190c3bc43759da61cf43218375101e1de648985af1e8e3f922b1cd7503da11e4769873d01ca05f446682be88f33b4c6ba86230c86066c29988170ac6181c26984d1038a056c02884790ef12846304860b179d283606f81c4940f1c9424649ffa10605b23c5c5390f1527f600e853b22991966067865893ef2fdc2e28be293eb312c2e28c4e93e318243058c58907f1f0c41f49e99072362a4f3c23b0509278600b800b02d9276e8a88ba68e4b066c1488725027a40924dec19b05c63bb41499024910b26f44388be70a3a2b623dec3f71da6039439e8a328f1f2fa41c58b948d131eec16d40bd9da602f434e83f50e623b540248291033a260c20e9103204a1a243c281eb055a009a3bfc3dd1ee90aae46c83db07fa0a3c15588848cb3037c01142f585ea008a297c14b111a19643c7852f0f7a1dfa004c1791f9200224e9c4c1153e0a924e6c7471f89271e28c8be693871ce43948026937f0e5c10782ef137e31da4e0c3db117d26fe4d58cd322560a4c0ac8022937b2f9428d8ad8937303b40e349b598fa325c3e18c989367448c4c649b187c606aa4d7c6d3071a20324d4c6371b2907d61078eaa81c303840fa400981c20022446c0e1111921f6070887c92af03844ab465981c219624c1c41d033a1cd41f682910e5e43fc6a380e31305269626189a18d8a34ba2a8c44f0aa1267e39a8f1a8b87170c5ed499d85ea08024ccc29107e610740ce872f1a8e3d544c1c1eb1f6e354a49ec5f907de0bbc1cc9189127a241c1718201153d24fe07290368e4336b48f588da8777261c83f40c5a1aa1c84062887f07763dfc6ac420387e21c6c41c8202917f1004753899e91771ce4135488fa14a3b4a3ddc141031d0e862008d98831f01dc0c74073874201ca2a9c3ff22fe3dc2181c2ef072e0c0a1dfc291190d080e19c820300fd0ef61e78d02876f186c0698461215903860708553077a26f428c850d076e03844de85530b9227c44e9818b13990ede4de80e1077e0eda2f8c6c5127d154e1df89f6888b0fe44f74443817241ca070c553138e17c407043bf90b21eea070c0e107be26f43068197088a110c86883bf1ee917c631589bc8aa7154c2f847bb8aa627fa2f8c85f13fd0ef61de89bc8aa7154c43789828aa703844de860d088a110c41a81970c5a43442db85f1117647844a583b713ee482c2e489e1139a14cc3dd83b10352051c6fa85528f7703844de860d088a110c41a81970c5a43444fb91e11296482c4f083b70b6e22fc4c5884d111e1eea4c1c9c7137a0384222844323c223fc4b4c3df18e917c607089bd0c1a065c2228443106a18b42f8493f9e16120c03a84c08f9f1f543e7802685ef0bdc135484987be05cc31a88868fbb106c3ee8856903714e44a0480b8c72041418c42a385d20e0415147cb9a3214cc32284c113ce16ba37bc3fd09b110fe1f980d9036d038607089bc8217190c0e281ce81c326bc085843f01c20edc43589b481c3038421f899903ba271c0e884010c5a20d44ed89b30c12066437b898b117e223c42640e193fe042c21f8859076d034606880e100451106347868d137510fe3e589f70216110421f47bb936618b442591510f72270c4e090948883042c2e489cd0882154e28689d28883062c4d8443f93ee0ef62df89e0876f276c2e289f68217154c08589e0876b21cc0f6410b933a26f44d7810b03a626cc0ee8873108a212428c89a8821726744de862d135e042c0a383b513ea26e44ed83f7130622dc60185190a262a5a1dac9d30c5a20d43058521077a202a085c9af07ee26744de8835137e042c545893f150248ac29489a0821726fc4d789bd133a21143dd810b076a429440d43b587ee48ac6ba8401091a18943168835033610fc2228443134a1934868894b12a6249c44b83b513761e342a88968876b10fc22084ef09d235fc2c68d7a8217267420089bd137e18b441a844508860edc08590d1076a3dd21dbc9bd135e15c43cc83b70c16146455049bf935e26744de862d10d6271c4fe8a070ae2206c3c683b70c162a9453089bf07b63cf46ca89010e82224440686cd13d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc418b4aa584260a2a550cc3b16592a6e064804c95332eec5f98bab038e2c9254bcb7110fe2c9a54ac64910f52a4e3a78ca69523100461d46ab846e157c16f829921561f9c3ab435d930e3ac47d2835d02e21aaa547c4171f352a3612282de9517068467b4a87821204340114a85950a0424086830a950b0b7c8ee82390615281e11b90010abd0bd617a83f7082e066c06c8ec5140d0bd620b819b0522004481288170212043417a4a8183260c5a382c19b07ee105c17783d9052e4034312824304820c5c0bb804d05c61cb43824a7f8482056a51cc0d914bd28864c388130f7246a43a08eb11f4a05c44b280f306ba105c51c9087048208dc7b091dd075e0f241718695019206dc2fa85f3144216d42f384b7026928e620b861f1d62261c7b0835d07920a5c120815b147206da53dc6e718551efe62091d518bd100e0c3817f0f7e008a114c403045240c253ccb710b8a2da23dac7431709086e3da8165043529de04a813494e72dec2e48b8694e3192490e4a6f981621fc656425184a216aa522ca4514db21cc233494182ee2502534cb891ee22d12533d059179617145e145218a3e148456e4a65945e2d9a4dfc3f3137d212620288488eb30fc43ac40218d320082131c43d04c506c62cd81b094c7146c08c432b865644ea3ebc3ed0fad29862dc8df885630f4c1584559881e156252fc3f51e09296e0598884939f01a47c349cb91a2273a245c27313950ade13982b68343105c0d043e9882e0fa2038c0712069081e1f28206818f122c06344fd8c6e13f2443c67f15f90f461ff888682370f4408d4a59883a354a36cc4910db129562438e4494a70fd439988428eff18243bf4a5187fa10041ff8c3c949f051c65e4a4d9d4a4542522ca450a1a2df423385df10b62f62522c50d167214345228a478a362b52522ca450a1a291a524c60d07be1942523c62b0a32074451f8b7d17ae2f5458e83fd0c1a0f7c42d8bd90e960e848bc8d9516ce17141c58733179e3e745c84a4590d6119a51fc50d176528f6594887f16e528e634a80c8945f0ff461d4a1b96ba21fc5894a17870a45447528a1587ba25ea506c3dd15910136171848c809308940268049091925f62eb8fe88f9706143f287ca8dd300a44be83ca8d9711cc37486ca8fab1d1474546cb8faa1b2a45dc8bb0e0109666f08df104b237aa4ffd1d519011596629856518ad27662868b388acb15948ba49d580e23c524bec71b12f926f68858b58917711cc35c85b08fa717cc7fa40b381661eae43980808e57404c39547798c8233ba3b0c4cb098a1a447c2475ba25247a2160c2c10eee0a543b047258bae1c92395c7790eb51ca6035806f22d91c9602884730dda1322130c53904c1094612885ac8de312d437841fd9fd607f2378c4b723491a5e07b8b2e8d2b05fc4ec41fd94fe07f2130c7df0f5507f614481fd050103a67e880e904c119667158e4b04b239d2130cf950311095632c825504c11a4e1078d8b1d9d196612a8da28bdf17fc26542bb85821a6415d45db8c5a2d122c8c7a90b22430a2cec4c3008a132a2cbc3350b23324c078458f9fa203c22c6c3ed1885158e36286b90995138e0ae8df4855b214415644798f6a0c021bac5330b5601e47f443318bde198217dc621062d0ab615683f8858709ac21942238b8a1942071c46101c613d20fec6930dfd06c62cc8a3882bf067c6d340b38166446a08cc5190a1a2c0a067c1fd004e086457940bd87fe373a059c64903da02cc28d8479144502ce05e885b0c9207b40af80bd0c820fcc0cd842109820bec08c81b10166033c0da82230fb61f842c789c30c0e26ec26a82c3224d088e32480bd02be130417d8119036202cc11181b501be179c210864107e6066c68c8f650b1a369c32c83311a62131c35b86950eb626ec39482c386a63f6a059c2fb0c9202f40af84c1023206c42f3842107e6066c3128223091a0dd40598a2f1a3102ce05e88bb091a189421083f3033602cc2c68a171a62131c35b86950fae488208ccd7502320efc2b141b1817a057c17d851b0c82066c0d880cf01be06d411182c3004626b439489fc858713046988075098a082a0d8c0bd02be0b0c260842107e6066c24681b1145e0dd63928562858719041f986970b6216bc489847308ea14e432c89c30586123217dc15f017a146c17d85db04150bee3e984e30d2d057e05e885b02bd0b0e16082bf009a283a0afc64903da1bc405e8641033610840be8a0d03061cac0af859d0b223464312859723ce26f40b6800d09aa0efc76991d10eb5057e3958183030a28340be80bd0842146c1f9819b0c92082c1ba89d50fb61f8417d815f141e44ec4e182c285f70fcc0cd82fb02da27fc7ed844107f12756506817d208a286c50a8041009e13121bac17d0c82066c2d085a908e63464312860723ce1d6c1df88bb06ea1352395ca0d09191bc642c80bc8d2f28e42d844e390c21f4c4898d19084219041f98a210b5e16c426085390d8211d432c81b709c61cac378804f06621a5a378c4cd0de217fc2098779852a0b02395c65907e615dc02089d5141e0cc41078f5689c70fcc51081b70b5e14e42d884e30e561de251ccd1921321302394c729224e26ea392c42107e61c924bfcb870b8a2dfa45dc9ad0c8222ec06f8a0d066122ee1f9819b08420a446a3897f0c4a123451787d71176) (ReplayFast.packedGroup 6 0x1e445ee81fb9806056e28a8bc68247106c5b683dd07ee074459f80db2456066c5f78a0911fa3ac40ad896f1c7e2f745038297009a09040918be5030e07ea091c3ff0c6a16ec0df817122ba2b9439d837d02462d52503c1d119062cfa0adcb6d03a22cfc5f78a0911fa3ac41ff8425172e01241c5815b17ca1f946418639038206fc0798171140e48dc5aa415b972e0e2c1fb8b6d03a22cfc5048901112223fc47288fd1d620ffc91581470c6a32a40df80f302e2320c54f8c8717ba22d40ad8241156a26ec63c87a103fe09ac76c4ab591ca236438d8727156a07fc6424c878f22332c8d187b9190b281c5aa4c8396da320665f8b8298ff17cc0e74a07882e281a024c3f70c4a465c0244c7d828e362263dc3d318eb0bcc1e3421d85fa38e410e8dc898e71b4c283876c98cf100486043bb9072327a1aec3bb06b90ef61e983bc98ab042401141238da6048a21dc1530875270e36987fa88771e4407342bb8522107c1fa8011025e04345418ed505763d344e1826b048610ea629c38b21ed30266048cd0901b0fe440d45818a5a16ec2aa41f9901a160440341f783ee07e4478469781f21a5a5e9c7c9175920fe4c788e1131a23ac41f4ab7962e1f245904a5f96e21f045b54a15964e1f04590439d882e08dc1ce81cd201d20c65878389162910ae1c7842a89b313645df447d87062eb209fcc93027d11ee23e847a889b21fc4588401089a20c2491cf3d16850c8641a852d124645ca05fc32110e202fa190c32110e602fa4f5c3fd06fe0ba44f58a1486430c8443580be864302fc5e983210a222b6a308c637231d10c65f890111e790c86218832117de2ee451c8a5f164602e430888b111663ac447f8ab7167e216c0878bf100223cfc5254ab794722c8c1ef8ab724462ea255bc01110b603cc4b28bf088632ee45b68321156e216c0878bf1080210c479f883118ad10c65f781d1146a2c8c5f2887f086245ca55bcbb916da0f745f78b3f07fe2adc5d48f3f10b62fc431d8ef0956f2cfc19081e901f72ee45b683dd10b62fc455b8b9706061c1412580fa956f2ee45f78d7d1e7a2adc5f2432197722fbc6298c5516da216c5f881d116460f7c3998b8318be2e5c3a588e70c6e36544c5837d049622cc190858c98bf2ee479e8c599bce23f262acb83177231546294c5783a22c8a62ac1d11bf62c8a629cb3f1706177c627c85b17e12ba63cb874515d12a667548bf0818b3d045f840bf817e2fb42878bd2817f21d405f885d018a2eec5fa840116de2f5454c90d516492a660628a9917a91bde5cc830316ad031606286f695ff0dfc58b40c590ba03140ef8aff188714745704aff83aa2bfc7a08b2c95ff3d0408e8ac8818b21740628b671e822f62308c611093103160628afd9d523d041ef8b10818b2dcc0628b288f370e2c5b846f78a1e2eca05fc0bf0f362f5437b8a9983be144456e46f797762e1459286f715ba2bf442e85df17e91e6e05f850f16fa1e6c0ef8ad510ba2f6489e8afe8f372ecc58e83df10ba3aa45ec44d98bbe2de205fc79b017e2a6456e886d16ae2eec42e8bf508022f545f9844709b223f45928eb103aa402c5a04a9990da02fc42e850f17662f645a88bd70802111c374cf5f11f902fe3cd86e915322f545dd8add017e21b45f940bf87ea21745fa84010522310c05f8b2503aa2d047f88bab0f86365a621c38b070a2e645478baa953321b462781d510ba143c5d98bd916722f5c7f88a991746264c1c28fe095333fc440987c317451e6e42e81df03b221b454c8c5317762fd45928b4116ae2fcc1c78a4b11fa261c3cd88130f862eaa54cc86d03b2077c42e8c4317ea2a645a049b98f8626e2629c1df189f21742878bb317b23ecc58e4a9997e63fc45d590111531310e0ec81df10ba143c5d98bd9163a2ce431b83df1fe21d0c6ca8ba3070a21b45eb422f86a608ba620c0af026930f61fa87390d1e210a619c3af151e0eb223ec47d185930be58c8bb502a62e32616c6c118573fac16f4c0b97ee0e3c5ad4b0b899a1aec2624b038016047a580c1d516492bfe0ea8b3895fb07645a04af78836215c580837a8e233e743d9871106660acc7904af18c3a1ecc67b4aeb852e008a574c8c3132231ca51bc41b146d2b961cb915c958343cc68b4abf8c8a0ae43a8810f08720dbc2604a3787ea28da55ec4210d1213020c7c421033a0a447db810f1d8a13040c782da946f0bbc7ed87e281bf003400580df009925be17781631a2e353c1cb87588fc70bbc20d83970fc5086610783ed18ee0a4c20d82ef033a3f6c10c821703fe0a9468c8a3709811f8e4b781770fc608fc7a44abb81b20e5c1078ecf13560a4c171808f047a462a536c2ef08320674812829307da3f6c53641a78746069a55ac3db040a01fc1e0830c8e071ea438146939b5a236c33780771f7e32f20d3c20f0d26069c19b4a6d87321ea46a28c93039a0a9488b492d8f8e24b2523cd4703d529163e09206804b119c42d802494433aa45ea40258a1a291c233850d17b221ac522850d14da2ecc5eb8ab514722d9c1ee8abb0a1a29140e88b3917ae29b45d984010c92288401288fd244a373c5e7857117212ad62868bd714da2ecc58e83df156a2aee5268ba2956b29147758ab4957323f461d4a4d949a488a55bca2111f900964a4802512a52ad6536903e8897103422591f8955f)) (q (ReplayFast.packedGroup 6 0x2fbc5ee860f01f62f941738ba9061f1f0c91188fd130e1842173cc77146a04bc0878d0481f718cc2dd852d22e60c844c584cf124e15448b540ed81da068c03f887303d103b603f887317720b9410e807f017e1884398921307ba03ec5d48bef167e1f0c076922281f70b9403f8873167e2c8c07d82e6830f061c0bf8a9a861b014445b42cd82124772150c15f01a5087603f887316da2e5c5dc830d059a087403f8b23054221ac5f742a197520ba41fd819707c2216c5f888351e7a1f0c15088fd069a043c20e8d5711e10c360f482cd80fe21ac5cb807f043a07445dc8bef17522cfc42d8430843b01fc4398bb916da0c3c5cb830d075e092c03f80bf16aa1cc471c821d05990c3e435807e861b01fc4358bb9061e41ac186823719220d3c1a284390e8226a21a7c30f061a08dc03f885b19a234546128345021e10e4549855f146a1d341e48d0d0b02342430e80510ee2210a1a2c1e9061f0c3407dc07f03a221ac07d8b3e861b01fc43582e505db2e5c5c18c5f17dd0b9e5b682eb17050b96627807e859b1a1427a407f80fe2fb2157c39505de461438091f10d72236a147cf191b160b92115c3f10f663e7445a821f021e030a10fc061235a09aa061c2c309820fc468c82df12d60f5a03fc0c303ae01fa0fdc39d004d056e73091471c49030e5b68b3f00fe21bc03f81fb082208ac10f82af017e07745d48b2307ca45241af8be5116225e40618bef0f8625dc07983e517ba183c8fd81a90172056c5aa83871385056e0ad822d813604d20fdc1fb043e01fc8138ba917e22e0c0ee8b2307ca08b43a2828f0c7606643ce8d1b11f2263c1a2915e8457087c03f81fb04562fc42088b9717520f846b0822d90de2fba115c21f04562e5c5d4884f1705087e03f83eb043e0bbc1ca822d03ba0abc1cd8af1077602fc84388b116462f741f2860f035206ac0a380b9219a266c27a42af83f62fc2155c39505de0fac3d98f9d1d26324c030813b1a56315416f422d80fe087c115863b081a2e0c14787451a3621340b8898f1d222384544422b83f608b210fc07f03f608ac640886f17e20e6c05f8b9717de2d54102838d07d60aac45a821f087a3892155cb97164605ac5ee8153087a380a116ccbf199108ae0ee807e845318840d083970c6a03fc8e0420390be2ee20fdc85f00ff2ee45f6807f16d905460a88aa2834b1ecc60141518c421ecc0b28461121d053608782370abe40a421c82991dcd052e31091c105f61ec43aa83548247358c31084c11a4a04bc39384f6822f0e641554103a42621ea07fc41f0f62214a062c1510a5d01fe0628117024641ac03f8425017e21645918b3f17de043c260817102060b0c5f2863101fe2ea479f842f07f61f1c47e88ff11d224ac46c834f0b160f041738bdd1f3a1c6c10182af029a48f207fc425017e0b0c5f283f1021e13040ce88591c7e03fc14b85e317ba0a940a58931112e10bc1be8c170495052e5f785bb0a5a18c408784c102e2162c2c487b908da11bc68c81a1178e025c3b04103821e13040b8819710b22fbc3108b9720f610bc47f88b3114a2f7407f8ba907f60ba43f7822b0f721f1c0a38d1917ca0f540be81831082034c18740ff821e1304310818102f6034c18780e18c8a1c9c39b863506aa09ac41c90c880ff045c05f812320d6069421289e516462e0c59f83fd10b22fbc61d88fd11fe237418682fd0e8e2734079810301fe28d45d48f3f00fe2f74061c7b303f501fe1fe8c3b11fa237414782cd045a08a4481889311fe2364459860f20e606a4061814b10fa231403f871d0e3e0384176852e80ff01fc3b686cf04190c364598197084a2e5c83d88a517ba1f2c15083a91abd069621280bf034a21641f88117024641ac5918be517062cfc5f7819707fa06742108a2f11fa23fc46e88e9125623641868ba91e7e1f1c31889cd01e613040b88d33069e162c1738bdd07b23e74393829c861b23742108645033a2e0c14783f10c420bbc71f8d630c0e273407984c1030205ec06983570a7e3e743d9830d0e360df465c4357a09a1f720d2c12320d6045c5918197084a02fc5f28b83172e2cfc0d282a117520dfc42c8bef07521d1c3e38d7721c235e20d2cb83051e0ff45cb8be5032e216483d8bef084e160447e88ff17ba23740d280b90e8e3f14186c0f3098205ec0c08b8308420674310830f061a0d5c28a884107b22f1c6b18f72861f13d427b846109a6008a186c8dd0e8e0b34113914b08421c9c39b8635004e34641dc85050d8235c447842ab8f520bbc0e68a8a843b0e2405c821c834b22cc8fd81a50bda0aaa180cb83117e2fc2161c3010e4e1cdc16183f90f46206a180c621238231e417d87b10eaa10ca154c7af060100260a5800885432ea45c189eb172d08ae47288b303520694186830f0bda0aa4150822a90a71e8c3ed826b1e921c64121817687ab22d431087530eaa214413580510a6a3e8c42a836b0aea0f5424043d7916a107c310871905c20b7c1e983d7047629d402885351f460dac2ba885309011f6e428871903fd045e09181168c6b1c9c39b81fe824702fc5b683dd15320fdc0e88b3f16da0f74915814710b22fbc0918ba9244623f447f8eb111ca1e5c5f286410c6a2e5c65f8b830fb63d743aa875305f605dc39b881b05851f6e3ed87e110a20b0c38c8a078e6e0bea31ac0e70f1a) (ReplayFast.packedGroup 6 0x87404f820285cf21fc5b54203804a080c1af8629055b2f4428f8be6840700943f985bf213e147c5e8409f843a080c04f87f3042f146484f4203840608741fe8425042e0ab43158300858318841db42ad8c1a0ff42db8519034e0e0a10ec85b0405027e1ef860d07fa027a101c7f3084a192443d87f3055a07448cf8203004a305468e82c1043a2ca2160c7f3233e009468e81d1182a0ff410e8beb0c5229241c28c0b03ea2eba10ed2070f82109a101c2ad0e6608748cf81d107e21fcc32480dd0c423b4c2ae91631fba13d427b904b1a761e8c10183530b260c9c1e782950c02009c0a286e50bc60b0474142ad855a0b9c21f82ad05ce009421388e70b7e264c1eb88970c1629921ebc7f3240e074450a42e787ae0b9c2c443d7804a1fcc2df90e31bf62f42173c62d06bd0ab60e8873107ae3e7431083f10fe60ff430683df055a27dc04f42ad8c1a1fcc29782e71a3a0e84156452f8c5a0ff418087f30b8a29e450b8ba4855b297c90340cf8a5e033a10bced301ba1cf482585a30f62216442d864508420dd415683ad042e34622d1c0dd0dad085e06e873d07e22bcc10b86030e560a4c36081068a5f216423cc85b0a322fca1dbc7b31f3a14cc2408f0286eb108451a8779138a1f940c2873b072e436a1afc3fd0601069e322819d0536134c268853308f20fe44f78375122605941db40cf81be1924212852f019e162c0d3835e8b17188439e810286bf2f641a6c51f17e9069e067852f03a2069c5938a190b15069e31683df117e2fcc31683df117e183450c8a6d0f5200945d58be710020d344c58b571166069a067c52f10d62fdc8cf81d110d60d7c1fe80cf083314345eb40cf8e6608748cf886b07e203743108ed30aba458c87e8d3b20963f7436b87a306a60c9c27b83cf052a11a40678601028a1b9468e84188a5f14bc2a8843a8b132f646fd8b728aa321ac5fb452f8a5e15442c4458d96ce147c5b7458b963a147c592458983a214642c0c3a118091546297862d07be22fc29fc3a116dd14be43583a116e111be5b88dfb17ad10fe0e88b28887714645fa44338f5a14dc0ae882320b5041e08581c50b6a14ec0834431828e07c2213c0250a1a2f4220cc93f21bd0f5e58883a116510ee63d988b710f5037e28d80df15950c662df86551292261c0ca8b8881bf037c143c51b1599037e28d8319084a0a1c324921101be0ee4511428787fa48441e083d7110a18a4143860915ae3e7468b871b01721fc456443d78ae20f5c3048ad687af0ff43158286865f0ff419743d595de0e8458243c18ce215c46f1432f850e18b45704287941a3dd2072c7c10ac1037e53180df0c4a0fc40ce873d1da603946ba8bc10e92040c3d187b1237e05643eb8329065e26fc3228cb7119a42cc2b38287141d0ee639980e5076735d41ced04b0dad0e0e5b78bdf07ba171404f435f8c1a182460e434d8706319a18cc319069a2dd41af8a190a3e2df21afcb5d10b20f741a7cea917110d3618c8763069a146c5668a1902310d3618c88590a362b84564862d068b0f7445f43218f5a168a18cc86b17322e1418c852117a90c6650c885916de0e845fa43018c1a269a176d1ff05cb126c25384a91b750af60068b028577025c0488022856704ec7cc424b85661884125855d041e1cf487e83f522c60a4c06e8ed51da626044f0909b023e08b2159c74903d1092e21f81e8828b06748128145052607120a2c145020e073a101d12f01e20af415f83cf0405087606a8d20840704bc0e741ff87ea1ecc7ce83330e3600a415941f58e6607d414a83cf233e1ccc825820f072e03542c68d8b01e205dc11f8ae482cf002c0b340e7854a073a03fc07f07ea039c42281ff0e6602fc06e8ed310d615748b18ed5079e0a5487e8203233e412c0bb83270b261b9486f82c10e821b0c7a48bef17062d545d4883f11cd080e0ff807f017e1ccc06e83f51daa21cc43582ed01cd07fe03f83f5017e037439e8ed501ce21140ff886f14322ee45f68b970c6e0f6c18041ff80fe07fc05f83f501ba1cf476a80e71706239c4c888c303ae3dc459f41ff81ce211443d40e781ce080c5f840e780fe0fd40ff821d03a2092c05f8a1901ba1cf47698ed51ece1e3442c8d4d1a1233846128c0919a2054c1ef8ecb01cd092e10e81ff017e313c62b83df00fe109443d86451da61e341fa873d01ba3b543108bef17da2e0c5d48f3f12f623fc48088e5112214545e390fd09ee1a6c22e84590c02134c2688bdd101210ec5f28b97055a07142da847305f5087617281ff017e01fc1fa80dd0e7a3b5459f842517063cfc40541ff85ca087405f8c4f00fe1cf406e81d1084a21ec15d8b2317060f7c0ff897b0496412c64841ff80fe109443d8bed05762e0c1fe86210e7a037432283571da610640ce88fd11ba14545e390fd09ee1a6c22c845d09a613443db906d054a07fc177828d15ed08761728319043a0f7c03f8d1518d20aec1ff82f5198d0c6610e87f3189e109403f887b05762cfc1ff83df17060bd67968f70843b0874172c85917e1087603f821d184a2fec42d82bb07fe308c1d98c06843b109403f819b17e22cfc17a885b0c722e0c5f68747020a238c18c828d140a3242076c1710f72198c0f4407f96da01fc4398bb901da074417283dd1646065c200807f043a0fc405f88b70f1a188439892131f3a))) (q (q (ReplayFast.packedGroup 6 0x3ac4475894914c20bac3d98d1702c642f470a81331bfa03246cd815500aa00b4453888b113625c404180b5070e24b2175c6491a3a178c70942879756147c5d142518af20634324845f1a3a178c7098173173e2e941438b60838321640e081e79f3a345c38d80b9166a1fc459641c18af218a468e8187966a2cb459d83fd0efd041606e899e806700cc43980ed013e00cc08281e7167a061c2878be6830f296c0ee8bd110be20840e089dd030e14647458d0e83cf027c0768033020a2cf443781e70c1a102428c909f0a5d079e44281dd184232fc6004105806609440f3887301da217c08241c190de20841e0410583ba041401284090c5e0704461899105d6009443783c1034a239c8ef43c18bbe27da175c62f08120704461899123f218340c388e7034a304c2928c2683cf00cc076809f10e619240f3857110de217c17586090a321622175c2690a360f02134c4090a5d0946019809f10e602ca0cac60d0fa902ce28c8b4080671434059803317a102ee783825081670094019c0bb10d602cc0ca80bb01da027c1348649110a00cc1ce885b05d50e761f888b70c421cc491580db0bc6056427b8a3309a6134415d804d05f611dc37284ca84d302cc0ca80bb01da216c2ef8cec816702ec4358269032a02ec076809f0165061e30686090bbe307a059c64910b6048c059818705d7092c19782eb07390cbe3068609163d02ce059832f05d729e417589f6865f0cbc304851b07a90cbe87a832e864302ac0114269832a03b413484090c92048c19086090a5e17142ef8cf48643177c674426990b602ea101c3cf078a458c52d4195817603b404f886b032a19240198c5b18c61824315864d1292261c473885b18c906560ca87311f3a216c73b8269168a080c18ec60d0c122fe2101c649063a092c101431d81661574101c997040509a632481ed030f066c1f888b710b6188439889890496036c915909b1fba13dc18e860109a61344558804d05f6108c23a87e7030e16d20cac7311f3a216c6258c5113ea1824745885b0e96314205dc9c7004a027c07680bb0a322eec5a082690f3e0fc43d48a1910b20dac3ae87370e4e009c3e781950b020ff43cf858708620c822c0c581184d09a604f80bb0a322eec5a0826907de1e7c07687a910b20dac39b8727004e1f3c3ae85870b1218241ce45898bbe342a2c3c5b714e211cc2ff86cb0b62132c15b88328abb2b9c5fe88b918710ece39e9216832b0ecc0ca81051832182c86c43b38c1a0e7608290d8832b3dc40828eb121b223f43048a2f1836208460240bb813e03b40ca903f01760e741d982ac8a5f04148fc439d87de009491580d9073902ee29780bb0aba0ab4204862f2462347428c8d070c123dd41ee8b6a8abb32bc65f8cea817702ec2b884090c5e14646c288fd129230ec53c8d55196502ee2b8862f0a32184c05d452f967a0fbc012922b01b614bc1cec73d073914be2b88e770a5e080c48288fb0aba146462e455d8c563552297c5191899080e1fe8aa08177339c3308cf28067216c091400987ca47ec05d81a900660022076cb7501da21ac101445fa46207b2076c0ed10e6080a222c6ed0126131a07dc7e7047e236a076c09f032a080c5bc80ed004a2e045978b8716fa0ffc30580e510b62e22076c64904062de41f8873110b63e74528897f165e2e1c5bf8b890332182407d8561117a03b45c043b381ba1cf41d9428787ba18246e8419589b6027e04f8287032a075c5bc43538e86251a143c28703ae0d4c04f8b8c850f0d4c143443f8be237a468c43d7929629821a9c353013e0f5c0eb842190b60d5a1ebc35310be027c51243b98b7e2ef207dc731116e1e3407d43838c1a065c29685b909fa161a072c5bf01c90d4e04f83530706075c0e88b18876f147c5dd438386a6027c51281d3158621cc2948b2486a70654306809f06a6075c1bac86b06af14645dd43538c56075c5df88e7132223ec51f86490246439c326431990022e7a0cac09f03290c062868bd8832b146c3d58ad081bf16e45f1409f81be027c5ba40df813e06ac42d80de820f118422f844481bf027c06f8195020e027c3068301004a2e545ce85bf14890c061ef860d020e0ff404f862b173a1d2c6ca91790a2616fc2e28b8f172a062c5c9421990d62e6a083c09f020e2e6c43081ab8a322e62083c107013e037c0cac1d11629041e04f8b9b173a18ac1ef88bf10d62e6204fc0df013e0d4c1c1810703460674012831917022df432a8949129625344a989871166224444b819514363a8c0e38b8907da051c5bb842105de08647ed90cd06721f8c42d837d0f1a2d248d38b84820f07440838b1282470fc41dc41078c1a0f7c083830106320b044a589531166225c0d58ea3038e02e40a3837502461cf45bb8219057d048e310885b07e219140ce8b7706ae38fc0918d6302f6455a1bac3f1084206743d98f9d1da61c9c5bb82ef1c7e462419c829d072e003401043198b7e2e02180c10706322e02083c3b706ea041c5bf85c516ee18ac1fd8300876f10943f9864910f62e2431684010e623e745bf85c506010e0e0e88b1286a7027c10e42c18c1a1f3210ec0cf040714645c240cf90d62e1a04fc0df019e074404f821d0363146459241a78a32306a083c3f10c8a10840ce87b31f3a22d414d82c11806069c39384d302ca06c41fc8106813f) (ReplayFast.packedGroup 6 0x403414e91c10e6e003c11f814b01e20ce413d82790456254c28c889703fe11a48ca8cd719ca30440e38cfe8457298432a81a682970bf400a8649063621ec0a584230981052e0e181230af20bf400a8649063621ec070822907e210740ce83bd201a0a7419a814b04563b720a5c1230af20bf400a8649063621ec0708229083a0ef4007814b05970744040429d8f621e8c0bb826b194d052e1f881ef01e2364414e40e18c920c6c43d864507e2067417e801501c20b2c1d68c3305320b540a5873706a90b2e0898111021e07bc2fc8749009a2bd415340ff8c420bbc07f8cf681c30bf400a8649063621ec32283f109ae048c2bc819d098208fc1e783ad207a30cc177817b06c2060468c82970532008c3aa814b0bf205dc50180e103de178c68e80d307aa196419c82b30082465416543d5808604d21e7c64910f6130431083f1083a0f3c3d98f9d116a208467b80e10f7610fa1e7c64910f613041f8841d0bc634741ea81d1047a0a741e782ef07750f56260864507e210740f785f90e92274c71183bd054e10241ea4445842631144d5443f87a60bcc13582dc8847043c040440f84761bb41444409a30a46321ead1cb1bde2b1a1e7c00f062a0ef61e986888247048c43983bc8783472c345865884c710f412f82632092232426343bd82460c6e0eb8080820f14cc0ce861b092a134408342cb9b5639b471580310595063e18d91c08247109c17e80150246063c08781ea876f043c3228abf245e1d4415c84c107a60f2416f896b0d8e01dc387833908fe0cd20f5c3f10e6222dc3d887a303d61c6416f87770d7a05da1cec10f083a417c21c828f85b63b8c77086c1111108f6087841d033a0a441f6896d01ba351c6c741f585220fb43c441959b160b6a0c7c1f5055a192443d81f507e20bf400a8123021e1074260818f032a1ecc7ce88b5043e038468c800f04560eb48d0828e832b07d409182fd002a0fc40ca86490bc60a7441c87370e4e08f45f3851517890a7631091c118f21ec43d1817704d60a721cac3ad19790cde02284f2847b08f43aa829d9a321b1c21c423d821e130411f8645083a0674013823d05e607fa11fc079087d08f606b8a77231a359a0ffc0f106720cd4010827b04f2132a0fac2fd002a192401282c310f5070614b9002832b0744091c2fd002a19244428025006607ba06cce4d164d03462998f0c80ab146428d8b08806710744d685f904022a7c085401580aa21bc02a803301da027c068812310e60e5417783e70af2192406c87b31f3a3a4c19986990e42065400a873f1a2219b43f44195872a0bbc20781fe81b315e42078395032a077406c8d1d038225245308655163d07061ca82ef081e3ac46818a6881b3077406c419585de07d40ca894914c208f40e0896f16522b0c89e8b2483832f7c56b913d17c506567588d031f1e2b820aac6972289034604f80ed00660154091887301a2077406c81550c1a06542df8bad22922fda0cac4090c52193445e894902e6261c5d59107175d03665a08b43168a2c342df819481a315e40c6864903ea0364758894914c2070485e823d02aa14840f38bc101a108f62bc8655213e14a46f141f5968214a4562412390be015206cc7971baa2b3a00ac39505de186c1f38f9d0f6622d467b871b0e4e3a4c649833302ba1c8406c8e911f7e005414e80290ab1036611e823f004619cc2698647060d034668b80d10bf2058c68b83e71f3a1ecc45a843d0e4e13bc19b8221041215cc2f286f10889015606c886b00a903661db8055006603b404f83c1079e03640fa8bf722922eb4324919f024625bc2378b2683eb03b40198055076e027c1e083cf0b7e036432483d50246183430581e712de2c7206cc5791a3a0e745f08bf70c1229848a48dd1240e43d44a491b3175a0f7c1ee8adf06fa2c9c52f81f5077a189452980d910790e762bc8d1d0c920f54306860b0c122c7c5e78be3073a1f0446b8ad687ab0ff431490f501ca193445e8ae112a605cc44b8baf145e111c5b98b5b03eb2aec0fa43cf90b601521e0c3fd0c922d0c42d8b4501ca18343058609161a2ce422f8b3a876f03b404f8b3508120154019828790d60a1a1a2cb9f22922efa143c649177a0a1c5da885b02462efc5d982eb8c160392143c60901ca216c5df425187de17a20c3c6fd0515015602a803301da027c324818703d1073659a8797173d061e3248ac1030e102428c8bdf0c1216e429741878c922b0459a8b411676066c3048a610b72254c3ea8897168a10bc42c8b43071e0e145958a371665015604f864900aa07a20aacb29164a2ba458b405580aa00cc31480ed02aa061c128896f050e16e40e6428797c62f7c5b48345176907361cc86490c4a040c1f882ef077610243048a61117a47e44a9817101e6225c0e6826918761632134c3b7176507361cc83f10f520bbc1998699120e1c0c39381cd222e0ddc1e7823d05c60344801425181da061c20480550c9200cc04f80830382117c28681e7974645245ec40838c1216e404141c1974a45245f14187806603b404f81e70c52061c2dc8b3a82ab2a5402ac09f0c9201540f440838c52193445e895302e6225c5cf8a0916c1015604f803310b203b40e0805510b225bc0418609016b14645ef40838af234741344055813e00cc2bc84db0242068c076818d04a20a1c3cb81731182)) (q (ReplayFast.packedGroup 6 0xb6c3618043029644c42608169839e1d5c2f98f112425052e17e8015051e003c0198279004a1124087841d033a0fc463b83d906260bc4070800b03a205a4770911e801f0bf400a8299051e043c0198043083a003c1d187a91b16085439f83d3033a484c4dd85f30296073a007c04310b2010c14781c7006609e401282fd002a07441cc810f083a003c32d8ee10872093c898800b0592073c6d085f32342484a007c29907920f4c087841d0e7e484c2f9800f039d071e13c82fd002a043c20e83c907a6327c4dd8cf7038e31fa158c23b0dd60a2214ec99903dd0a3e11f803314c509e63d4804284df124c74d423f90d6010a019c04310d600ca119c5f522f9060e46484c702661a2a085c10f083a31ac0c1817d0216034c0e0422b812a2a92105c2df05b61adc444412b87a60f2464941038c9a18b421d403380860bf400a86490066075c095885907320bbc11e83f10c42040c0a683ba838f324c18a412b8256216402141959aaa19343068c0c8257192401981d70c42040c39b82fd002a010c3d483f1047a0744087841d18f604ac1ce823306fa20bc1d1882d032a003c0e785fd038e08ac105828f047e2f12115c8c92302013c19c41c78266071c8c1400f801e03c41108338832b0bf400a823d03ae074432484cb02661a2c19c8147032a24a413c85b901be09bc58f419588760a7411589491296261c4598195237a3a8c55b429d9642006c5db427997d62c84137c60d1b1108ce17e8015006619240eb862102560e7420e81030e6e043c63d872700861ea41f8823d03a20eec8618333192605a411985e1230209e44198061087209bc147851917910a3e8ca85bd0b8509e640a86eb05f2009a119c6fd0136118c116412b85fa005420e86490066075c0ce83f10c42040c39b810f18f60f6414b8727008607443cf8c6b0f9e042c444817d0b22035c417882d025630b482281c70269082e8ca8b1b1762006c5e641c781ae0cda095c2bb1e8500ce02182fd002a1924019812b0f5224f20cac319177d00ce021885900860bf400a841d0c9200cc2bc81c70bc2084c0e986230bf21ea4909858b0e6e072c54f8c7b047e08cc1d18cc3218635a40d6820b032a37ba119c2fd002a31ec1f780a502f608841be8339035a08ca11fc5b90b7a2f0a119cdef15a22b845648ad7159e0f7436a4195832a0184419419593f209f40ca41c78066010c17e80150c92084c0e986230bf21ea4909858b0e6e071c0e5c1110226330c1a083a30441071e32481d30086188c90987370b161ea42fc857905fa005420e8a9f038e20bc1d1882d103208841a081cb224201bc2c285b91252037c5ef8f4116d1084e02186490255072e20e81ff0995071e3d483ef198605ec11c8093196905ee11083bb1b1631d2019c04305fa00543248885006604ae43781ee824710740ce82910e5e0fb4523896c81873eac5e98bf6815b05ec0c0404382560bbc0618233024615e417e8015083a0674021899903a20fbc056900d151e0a5c0e381130396070c16884d50e7601348b391b12339071e1f7819d083a0bbc80689990c4a1c1413c404382560bbc17e8015051e043c021817b072e2042021c2fd002a04ac14786490186048c2bc83f1033a2a3c14b810f002208cc31481c704260d8415282df0ee23e742f18d1d182a1934021894b116608fa109c19d083a0bbc1f8900d021e073c2fd85f304260d8c13cc2df0e9e2aba109c73b04862504540404385be1dcc32c80432265071e17e801502560a3c32480c3024615e41db83f1033a2a3c14b810f00220bbc119862922ca0eec57885e31a3a30543268949125604d47b180410eb60a942708aab163a2f645e787b9070504ae11980c3024615e417e8015083a06740e38279053a266430f8d1703a204ac158811103963ed47ea821305960ae475d8d4309aa0c1c2b389e685971fb47ce87a50eea279c0c942b195261304158429d84f2071c06181230af20bf400a8649053a07bc08783b715260ac63f68f9d0f4a064a13cc1c70466030c17e8015083a09e44cc81d31a2e07441d68fcb05620c4c3d9919284f3030c17e80150c920b2c08782788597071c06181230af20bf400a841d0c920a741d681ef076e1fb47ce861d233e1e94396877505960f1a1aaca9717ad0c6e5758312838f08cc0e381d114550c2e14c82e0838f0a7409185791a3a08cc3148c150c9a254c44b850d163a2f5c5d181c717650b563a78a8c854f0c4c1e98297054e0c2a165c3f107a60a641dd83170e9e1dda04ec06d013908ce17e801505aa044c08881230af2030c20e819d03860c6c1f785f915ea403454e82cb05a208cc39d885b0e6222dc828877684670bf400a82d5083a044c088831b0bf2074c061819d07de2bd480682cb05c6188c4c183950e6208cc18b431b85fa005416a810f051d0b5606182fd03d60052165c74f0ee20bea14ec87301850a3e061864904f321cc0f7423f961e2d4443f8b46843f068411b8f3305bd06061cb8cb082f708dc2af8181072e05ec14b8445004507fe82f828f05bd052e1f887110b2d030e061846681c30f4c1778abc81870bf400a842305fa0054324831b10f60384114862107e2048c2bc841d033a13041de900d053a470439b814b043e030a0a5c2cb024615e468e86490bc60c6c31082fd002a21ec070819d083a0fc411484c1077a) (q (ReplayFast.packedGroup 6 0x1ce06580a9001e010c3f68649029621ec21e808103ba0bf400a841107ce47bc07a86ff20aa08ec14082df05ba164c079812f07a613d441c833500e6051c07d860d0c12069a07dc64d23f2252c1d8840d1166144c0d48c1281eb052c3108021081e1c64013817705e6250409f8334819702a402187ed0c92052c310887b087a02040ee82fd002a10441f3800f045603ec098808f013604cc0e0846915ea13d441c8333019601cc197800f23de0bf400a864d12923ac407a8beb0f2e2eba039c31d0a3201ca07dc22b05160a2411c823b0236044c16680fa815319240a5887b087a02040ee82fd002a010c00785e301521c1c7f991f105be03cc08681310256473c4648255018626d2054c0430c9221ec21e808105fa005420885e30152472c098813303fe44641e082d3140102a65a986090a3202a207dc22b0512008c57a8aa304764034444853d128102a665189ff194101ce6378c4723aa31b2021c2fd002a0b0c324814b10f610f404082fd002a010c03980050d5603ec11b81310dfe0a22002c43d000901ce177814b0c4210f420883e7000a008407d823715ca0b3438c8402800b0bbc0a5862103ba10441f383bb19ee1e8c00287e714ea009c0cf86051d3e13dc7cc8d12800b0bbc20883e711b636b4121824102fe29d40698004808702a4324814b0c4221ec21e82fd002a1044021807302ca33ec37f90550d7a1aec16e82df208a16c4222807108d213ca0b2c2fd002a192443d84110102077421e80a9008601cc0a5862107ce003c115846902ca04c40478133038213d42798af510720ccc19a80cb0b1e0b7c77491c482cb19240a582fd002a21ec21e822b08d218840ee841107ce003c0fe82891552122411c823b0236044c166871915ea008c0bb8027066a14ec3c5858f0b5a1ee431381951292261c2b28813179901ce040800f05fa00543838073239604c4099868b22320f0464e89aa80e747cc5a98d551292261c039835d16b5010e05486490296188443d843d0102077417e801508220f9c00780430136103c0108719062e05dc013871b10360bcc29c80290f720ccc0b182711d7a04aa0b1c4cd0996169424040218136103c7718f1f0eae22242688e9f09ee117409780cd0042046c55141139dc63c7c0c78a74808702a4324814b10f610f404081dd05fa005420883e7001e038402181130b62411c8e5818303761512089c47320921c0412f8133078102a604086490bce052c310887b087a077417e801508220f9c00781130136103c0548719062e05dc013871b05e61e2c0148595060e1f7c3dc8c4101e604ae095816312ee2f8a0b1c31d0f7e3182095c609025625dc8fc8405175d04ae2ed8d551292261c09591fd18923b6c623412b98e23b6c63640a98136103c7718f1f0eae22242688e9f09ee251422e812f019a0a2c01080a91545044e32485e70296188443d843d07ce020417e801502260bbc15783bb02561c6418b82430fce236a095c2ef03ba0f9c095845d062a32f47488dad060a0b4c1b4412b825642e427a414b8cb61974503411385fa0054007864910f60f9c208808103ba10f407085e70c42010c089814b19ee058c7c584bb04c5052e20882cd07a60bc416e82bb23e2098a089c43d08223fcc0898f8b04c5010e17e8015001e192443d83e7082202040ee843d01c218848f98b531aaa25244a58987124e01cc0a5804307a633dc3c68163089e1174527855682c71c6441c87a302ee45ac3e984f508e61804097883b0b69052e0078b530e8247cc6aa8949130e01cc8d48b5a82273fcc7718113044204ac2638131012204cc18989e909e904ae23980a102473a7c3ab411381ae025c27a8413098d03867e8831507a6275438a4073986a29ec61840439ec22d6a010c2390126082c144400f8086008417e8015001e04ac0128073021e048c4b6819d1d8a0a44070407380e6067414887ad083a19240a581110226058c18f81ef102e0d020b1c113022207bc40b8cc2829701cc0ce8291083a192416d82e10d86052c1d18d1f22620a742608f1e829701cc3248d8703dd04ae17e801500860084039800f0c922f0411e81ee80fb023c11c807c804308fc01040338c1a182c58e40218086216401082fd002a010c019800f021e1eb420e8f9d0c3a3c44688873f1e3e1a6422484391b160e8c41791311ad647b2068c6a1129502b622c84c28043010c05683a307320df417e8015001e00cc06881d103ae043c3d6841d033a0fc47ce8859116a1c9c417814b103220b40ff8c7b12860c6c3d283d90042009c6d08245028e04ac03e80910a262d3c32c864b08762c6c6c48bb082574494265813509de12241248b4e815b0bf400a8043001e00cc20e87ad021e02b40ce83f11f3a216445a814b18f605ec1ec82970046023c6b482b11e3d02b630d846102ca086c09580ad0aea14d41e340d18bb20344085414b85e210ca056c46102ca0c9427c4033801e010c42c8f9d0f5a0bf400a82131a2e058c0198d1123623c7c05683a30676082414c8a58815b0f343ac403382c63e741f887ad083a22d42fc8675039631ec411400f808621ac17e8015051e00cc021800f033a0a44087896d1d8a0094070400f85fa0054147810f001e112401980250086052c05680e1883a0b6c361819d07e20f643dd80e102d1052e14782fd002a003c224810f083a) (ReplayFast.packedGroup 6 0x684072886b177907ae00281eb17220f6c51081eb000a2e440128bd11afa21ac5eb41eb82fe07ec0ff8a3903ce00940f5816316d507ae0f3840d0c1603940f541fb8602079c002862f041209a40fd8b7d172227045ea41fb83ce177c0fd420983ce177c01280ed10d6073a0ffd09703cf27640eb81e702fd07ee28f8b8483cf00140f3850d172107d65b58b731afa2dc20f5c86b0831079e42d842710d6143420c8bd91afa2eca0e7cb8116f22e246be8b86839714642898ce4838f0f8c3068164837718bc1ff8c52834f142408080fd124a22342c1877d0a6103263e480c8801f16e400741a1804a2eda0cac3d3045d05de26e81768327298c05f418f807e3dda0c1c65f101905fe23380be81ab03540fa401585fa00520bdc19f13f905de018866682e722d422c8b0b0e0213320b7c3e30c12054c068c62f01a219320b4d04904910566316815882970ffc317814a82cb18a42df899482c70ffc61d815d827e23f20acc4010ca1054609f88b082970e2c11140b7816e402a09fceb1130e24ba095c4d309e5045e75889870fa23e92089c3891c71043620d837a820702e44d840ff8d8a419207dd0771d8d03d645288b312961714198855481e320047528a1c81c30ee45db40cda0ce3d6c26440cb87ba10aa064c9b3100101ce2df8072816f3acc50440b185de2042041c40d01c901ce202817302de17ac45e404d865a0b12007c60914c214b483c4005809a001417e801500da003c0398a39207d01f601282ac80e7001417e801500da0a44301846680db003c32481ed009b001417e85c700290016002885b000a21ac03e8025009a438c0368005001e0bf400a8873010601cc4b780b10b7e2d0c5eb8bf7089a2c9a058c025167a2f44590844d17d501ce002807d00da21cc012800f05fa005432487ed031a1e9485e80b103d10136039806d12de0132039c07d004a003c036800505fa005432480730fda06343d290bd0163345c4398f9d03da064c064812f05a901b6002885b00da21ac002406d80fa009400791ef000a284417e80151a3a01b4041864d1292254c758889701622d145f58b7307fe436445e879707ba03cc0b88baf23ea060460540b1800a01f417e8015001e009468e806d010601348f78a11080202c405b870522f215848fc8d73117902de01280cd0c1619342b089490186261c4ed8be8816300945a18b3d13e20392036c8730009013603e8025001e47bc00280330c9a252c459806d009a21cc04183ff06aa039451e8bd881172cf42de8b368107003c59a8bb7050e10345df407d800a0bf400a8873001e192403e82510106003c32483b480fb0014439807c8107010c0f5810d05c5001617e8015001e001404180250116216405880b717ce2eac0658b40816f038405b40b18f5226ec0cd83f1082e0bbc1cc8333201a1a6405840e18a3e033601281e717a102de28f8b3881630fa41cc82ef0f520fc40fd8ab2810700143d483f1001e0bf400a864910b221bc310814b06d61c9c08b808b08be02c4066808301c22eac8a48be6810702dc1ff8beb01062f8a070c0e116d645245b040e19e8202da066c649001e09440ac845f000a0bf400a879f004e0d5c28c8bab16de2fd45ef83dd0c12146c3b7810315ba16dc90e8043057611cc2f740b1801e02c2065d14917e902de1a28bb681632cd45a080a9965a3d045a2408b800a21bc03ec00f207d0016002846680e700cc01291ef0c9a25244a58eb1130e22cc026806d0186079c3cb881314dd01b60128bd105ce2c82026cb39161a21fc59640218a6e138a002c64905fa00540408005001e48c40f4802105de10f42088af1046e06841558ae480870a5c08484d3019a02da010c649001e0204002923103d20bf400a83e7082210f4021818d10be42f47ce87b300421c6c5788c93066a0ccc014832b052e008c08681ff00f9010e17e80150c92003c0408005246207a41f38411087a0b0c7ce87b30e361c9c014802115e2324c19a83d902ba0a5c011810d011e08e404540219f3a1c6c01488b507a631ec084810d025e0542002c0810086008468e82fd002a0b0c68e800f1cee192417e801510f627dc1cd80048043003c0218d1d01020bf400a804d0586299c04d82fd002a34740078e770b6e192443d89f707ce10440ee843d0c42052c207802101ea1c643dc8d5b0fd61e1c17d897705e61c6c079833300520b7c1388162809b299c68e85b70c9226f4161887b07ce10440ee843d0296038445d804d04c6412488a86c70b61013612f8545012e0882021c2fd002a01cc0268229009a020417e801500e6107c3248043001e0fc442f814b01fe07a43ed819b0bf2036c9158a8f04420ca414b8341021a090439d8e210269013604082fd002a01cc021800f0c920634036841f07e2217c0a581e9033617e406d8a8504d6351c14b80b1009a08b423d807c80db020417e801500e61924021800f083e188442f814b03d20eb42fc80db015201b4084810d05a22a72036c0db0bf20634153806d026902a60cd83f1083e10fc67b83d90f460a5c135804d021a0b7a039c6490c4221ec21e808103ba0bf400a84110086003c03980a9046e0684572821f0cde03c47a88f231d2502a617783e719ee1e8c05487e904863a44337831481530bbc1f3869280e7052c04082fd002a02a406580730262026c4fc905505bd))))) (q (q (q (ReplayFast.packedGroup 6 0x2de41ed8051069d03b607180150af2015404f805117122de40e783db1d5221ac5c240e59596015602a80e3802a075c3d540b381662fca02ac51b002a027c02a80e502fe03b4316819b01f600440a6860d02ca1c24071862d07b622fc29f886b0e960e843cd8d9481c7046410180dd0e6a3d2c30080e31fba041443589810c0623d41e98144829b0f6c0f3886b0e961be459340fb8336005404f805501ca05fc07680fb029a35f47798ade8337005404f805501ca05fc0cd80550c5a005404f83db117e239c4c589931166225c4528f3d17c206864358bde8337005404f83db01ca0154205862d03ce2c7c304874b22f239344358b2682ff102c17e8ad116321d2c47380330c1a45e44c585130b6e22cc5d892091362051c3ec8c2e82330144324888e81db102c0198025023203b456c416587b6102c7b540e58a3600540e98055002a03940e8814d94b603ea072c055002a027c0f580e515a221ac086cd7d15bd03ee56483a115a103b6435817e81cb01543168015013e2b444e08adc80ab039400a809f00a203b4594860d01f601545df83fd021a2dcc44a8ae103e200440a38beb0297398c0e3410d80a22efc594860d002a027c3248ed31de642945fb81651b9e2fac482818b0c5623ec8ef864c80ab00540eb805110e6015207dc05101ca2ca400a809f17c603d40a98bf710de2efc1fe81f080e701cc45240ed80a20c02072c01500a2146c0e88ae0802b03b459780fb01da043400a8b31029600cc0a68b0d0c1a0f8c0728b3d0a262cdc28c818b16810396205862d001e03945a08b43117e21bc59a414d8c5a00cc0ee81bb166a27045a0414b96762cc40a58b0d114a379c458414b966218b401981dd166a0f6c45f8b41001e055c59e40fb829a03b607d819b01da0434019814b162618340d0851902a22e144d8873110d602e478d8a73089506860768b7f02a222920a5c0ed0c5e00cc0ee8b7907b6052c5bf81bb170a1ed47a08d9516ba0e2c7798b86829703b40ee8b7907b618240a5821c81f703ec0cdc5df021a068401980510c9221cc0cd824b0aa62dca105c0511651055e06d873113120fdc435848d116e278402791d1224e055c02f86628377036c3988989091a3c6c4e48f4a8343014421d419b80a22efa0bfcadf05d62b52086c51b021905360288b44821b2b1428d8acb0bbe041e0288ae081f701445c440bd947616ba028c85b000a06ac42c8050810313441fc405180a211e2039c8b307ad014603980bd0102084c01981d110b606840a6890511f603ec2db89c70c8a0674299829b0552134426983f9020e346482285f70d82014207dc1d110b614641608b24817b01cc040885b03a21464059cb2501ea2f7a040c85b010101ce42f864903d201cc109820b10b602cc1fb803310b6066c1c583db0c5e0f440b880bd116a14645f38641053613441fc897d0a262f2205ec62f017a241447d8661016901ce109838b0b7e01cc07d817f161903ee105821300e616fc007862907160ffc52481b080e7082c007821300660fdc91580fb01660fdc01988b52456003c314838b07b602f40dd83d100e623f407981711d6214647b88bab170a010c3ed8a7f021903ee314814701f6003c05a421390be1082086ced905ee043207dc60901f61982105c85f09b501b60368acc841304c400341ff8a2e48220fac73d21f907ae0088005001e06aa008c1d10022068642c800f0af2085c0d0800f10be0d5a0d0c00f036219544a988970a32003c5f9814d871610ba041c0dd0e7a0fd476a401183a2075c0d082fd006618840088bbf165205342db85bd01be020c5e6414d801e18a432a8953112e28745d7835f0cd22e240a68b5a802300cc31082fd0af207ac2db85bd0b7200448bd8bb101071e9c041401181e2100400781f5021e004428c803317be2f243d381fb88622be20fac00f006614645ef8b851de614fa0f5c00f06ae03c420083db106a003c0f5810f0022065c3068655003645e44a588fb0e8222cc2249209051a0bfc1e14011964a2c5c7a08011162107ae200862903ce183432a91791292379c3da41e7964a22fc58941a1801e2a520bfd1b30ca9020e060845915f2035c89f856c801f21cc0418005001e216c5ce400f810605fc01980db000a1cc44c489bb091a113c3c6856b001e2e4a0bfc083000a2e342008b150c1a039410c40e789b22cd2041c86b10b6020c002857900661924398824b00fa039c06d89891376012424688a90ad634746e540e78c9207a4041c85b10d600cc39880330106043c021841d03a205fc5de8b19177e0ee407a860d23aa2ed45cf80e70a262ec20bfc10f0066010c20e817f03422fdc0b280f507f62f8c5d780e7038f144c5e641a18c1a18a42bc8033080235f40788bad0a262f2c0738d1d17c219348bc852d129613fc8f040e79e36116406b87d301cd05fe5948d7d164d020e42d886b03a215e40e7817f07fa020c0b283a100f905fe5de8b19177e0ee43e0860d240d020e1fe808302cb2ca40e38bf6810700cc39a90fd089e1884529878d001e35f45f08513020a2f2a03ec1f516c500ce0b2885f02ca05fc03e886f0a1a05940f3808303ba00ca0bfc87302c9020e5ec808317ad05960b2885b02fd05960d08bd9177e0d340f3802517d600145ce83db17b2182c1ff81650aa106860f5835703d6079c2068bb30c16) (ReplayFast.packedGroup 6 0x21cc03e801100e60fac20885b70116027e28c8bc90b922fca045c8b50086398c60181730f420aec0cf813b027a29d445d8473015901f6008801b10e6085a039c0250a3202ca02ac7ab0037004400a801b013e04140198083016a0154435807d00e61834081808b0f32051c6c4837f0a322eaa045c60d08020f6c41a851916de2eac5ef82e9143a0dfc0a9820703fd01ce00d8105016a015400a803310d6020c012807280fb00540198083004a16e40788b17174a1e9c0454055803602d420083db020a00cc310809f0c5a20d4008866b13c623f447f8987116646f403e800f0e6201540cb860d20e6362445280b9029213dc2678513124a1df441b89350b9e29345d28ba103162e9a05ac1050066027c00d8011004a2c641f180b510d6030406887a7176e300c0e540d18c1a009461781a91162261c5cf86e7177503060f580c0816b00cc87380e100fa062c5de85c91761027e00d8011002a034430683e3020a00cc04180d9016a037c43587a70116040c77587990a32051c5a081510351022e20080330af207ac04f81fb0115027e306811701f6027a06fc0b501b2034400d8105006600540418011004a192406f800f0e62056430685b711ea1e3c63e835881bf005406f81031dd614645f98b4102ba3cf2081cb6b1e822f9a06fc579042d02d606c80d10036100400a81050022009432480df10d602d40ac8bdb02a607c205ac5b90169037e01280150c92056468e40d9820a004406c837501bd03ee458810281bf0ee40198bbd176e17245d8818b06ad036601280150c92056449440d1803600440128015020a00cc041814b00aa21ac58c807396223d04592405580aa009458c80150066020c0128b1116422c9c2e48b1b1e82062c5924055802a00cc041802501b221ac5928b19004a051200dc011020a03ec00d805117d60154019805113ee477c0c5843a803700cc02885bf03d616f406f8bbf17ee2d145e687a707fe07ea008c0110c1a0344316864d129622cc9048147114a25244c383e3032e20d4039801b022200540838873021a101c174917911e21d04146844910de058a086c1d71665041e008860d01a218b4326894b116648240a388a512a6225c4a489870036044408391d5100228745de8bb50f322eda083c0150066020c316860d0c9a254c44b8b9f15222d82008c111003601cc0688033002a020c3168025162e04645868b11163200441f08a4d15fe36545909227164e1d0c0a6860903410346088801b00e603ec1f1860d00a22ebc5a281d70c562efc50989d080e701cc083862f033218341f1816f01a219340a7814902b62522083c11100e6006c01980150106009458b8b1107c2041c58c84111ac20432083c02522922c8400a803301062c441f0862f0ede05346aa8b1e80e7006c317805101f618343268953175e225c50e8bbf10e610ea00dc015022201cc3168107032e18341f1864d1292252c45988a52412053c0a4815b12a6225c0198083003621bc00a816500223bac5db8a9116d5059659a8a911659006e08880730c5a041c0cb860d07c619344a4894b11662294904814f0292056c0a38987003621cc0eb816380662cec5a18b4106a62cf47318525166d006e00a811100e618b408381970c1a0f8c3268949129622cc4529209029e05240ad8953112e058c0088eeb176e1e3c00d416392462cd20adc9871d6220d420689651f4a46a440981f7034d0466012811882b33bac0f44157804a40fa083c11100e600940838b1f02962c840a68b1910e606c20a6c025006600540418b111e822c940c585131635052e01280150066020c588800f03d62c94586814b163221bc1cd8b27161e1b4c1c68205087a056a0a5c025001e2c9400a8033010605167a08b10820f01cc3168111004a00543048d55020e253458c889110e621bc5928b270f2226bc587839b0233075c58640738232044407d8073002a00cc1f1860d00a22fac7758b4501a2051c0a5411982220144007843a80e70054039805117c62fac0b78eeb168904463d58104821b21bc593410788020f6c01280151ce205648bc87b906fa20c43a0868080e701440394105804a446a07dc025041501ce0398be281eb107415282431db226741bd40ed82222a7a072c3f70619038e7318ffb1805033e8638f4c81832cd48a48b9e80fb014454a40258a360092024c70d1d3d009603e80490066009400a886b0106074406780c100fa033c00a80490066020c012886b0a32058c5b740cf8092009443581dd06ad03065968f411681027e20680330b6e16f408b80c115722d9203ec051004a0156435843a809300944378051004a2b845688049159221ac7a08adc8093009400a886b077e064a012c01500a20094024803303ba00145ce8b9b010607445988b8d16be01545ca8f41173206ec0ab405580a200145ce8a1f24190126036802580a21924012803303ba01240dd887a80930bf400a80330106012406d81dd00a2192402a81570e6201f468e85e31b95015602881dd152900960128873144d009604f810700aa296c56c8ad1159200947a08add0316144c569409f820e2b4456b8adf0ce20f6c1c5860902b10156083810d15a1005607180ed00aa2e0401280fb170a144c5bd801503162dfa00ac05501f62e140728b13002a027c07a80ce81cb00540e8851b01c903ee00a809f00aa)) (q (ReplayFast.packedGroup 6 0x133405d80730c2a116c816815f087a13440f2802714860be441283a880e73d6c02a802509960324044836100ee06247a78f130072169c05d824f04da3c5c04f8793003a186490a815f078a01ca04fc0e9036a46c40d9815f015e29aa044c3610192009402a8f5b099a132c2d385a100fa00e4028845d0c2a40b4240908b038900e61b08f5b00aa0094265807d019216842d384cd00ee02ec78b805108ba116c816803902fa071410081c080730d8403e85a90b4e01dc1278f171e2a3c4c0c480390c46057c0db84d1086e0fbc01383a9104a1e2a01cc0391e9e295c0454039807208b203ec19d1fa22342039c4d50e260c2a01cc2d103d210dc8bb83d8804b01547ad80f11fd602ec1b08077049e00e41138171013e009405281a3011201cc002807c8113075c1d280bf011102960648025013e0d8402a803906fa076405289550386076c5d08bcd15a62f0c5d8840714ae183c22140a58072089c0b8837d0f7202941a888eb131a2f34203904e814b0d845d0402586c201dc01c80c9044e05c405287b901be30fc0128cd881bf0df41a888ed11862cdc2028639037d027e1b080770176093c13680390192027c7e88189014a007405a8b1b03c220641d48d5b0681027e06f80eb013e074403e40eb83aa076457140df86c2089c0b880df01d601ce514807281d7075458d40df83a6037a05dc055007203247ad836100ee0df47a186c90d8e064c052843d0175037e0ed809e817702d40ea81d917422f345d88ad316360f7c28e8f091e3a2f22052c189028616ac31e80b480ab03241b0807704e644c432d805513be17cc31e8643037a3f447898fd71a5a029421e83ad0de6063c23540a5887a0e9a02ac36100ee09cc0a1818900aa0d8403b81430312032429982732262196c15b90a31eb6167469681c5028e010c235405581aa029201cc0c906c201dc32080bb00aa39ec01c40bb8c8201dc85980bb0286062201cc0c901be19047ad841f0072067408184cb099a16a442b82d30ea603ac505845b00a1040e7ad814b01be00e406a82fd028a2194081414b890a03c67f5819281d7060c1918d468073037c1b080770192107c0788f5b1fa23c4c0c4801d033e050c01c803d85a20fc45514039883e3edc0cf801d0c8200e40f481ed02962a7409a8299036a05ea01cc64100aa093c136825305fa2194075813503be03bc8168615002a13343038feb09a213a4822885107f219e45e487650406066401c820d11963cd401e8e6b0a0639ba075c1e51e56290c30380eb09ce0054266810395a614745e440f18c820d8420a839f1a7e015489840df887a0d8442c83a880e7040c06f834b00e5032682f90c5029a3d6c0f784cb01e20d84113817106fa2e845e6815901922212078cf5b03de132c0a6821510ba03c41b0810302e20df411380890f8e0d444758901087a10bc06f42159eb607bc265814d10c602d20f7c36104e644940c680d5048d05367ad8361090a064c13985b281c7379412e86da81ab076400240bf81aa07bc045814d01a21f0c05f87f30702038c3f6843d1cd1038e1c082a305d20f8c3e184070116014407d86371096262c47280e3016a149c10a421780ea37a210ac0c1041628a4109c87301c2036406a83fb10b621ac06880bd143a1f0c47e8987209d082e002808a833730b484e41999c0a1dac70341938332064c0cd8dbc840f3a1c3b38e888407433c71641ff9cfa1d9c73f41fb8c2e00120fbc1e3000907c626f8f6d0dc6042a0f5c28505160d8c28541e7824225d452b407f8a9601fa0eec7370ced073e00281ee8397037402841c790ba29420ddc70116161c1a00dcbb116f62cdc00d8b1a8363111c21683df164d06ae758898717fe45d45a241a797ea2e142ef8b4083431c4c27b419b833212446e041999b52064e25584a904dd063e0a581e8831712dc847417f976e2cf4590801b170105ce5958b0f1692006c5a6416f82de1274556416f82de127c2438dbe82df36ec2498e8e82cb46042328ebf06d5058e59281df01810576200842882b714cc29d816c82b3076405a41579452022a0a9c8050209048e78f812282a300140a7c0e1017a022c1c5814d945203620a5c3ef245505264028118825b127c096414784e6027203fc4a112123bd40874005800a01fa0a2c00504ad04f600289f2825b00144794119800a233a08bc005167d04460028b82821f00142e6410d800a1742085c0050a55041e00285ca820b00142e94103800a335207dc00517b903c60028cf881c300145dc40df800a338a06cc005172d03560028ba881a300145f840c1800a2fb205fc005164502f60028bee816b00145e340b3800a2d52056c0051929027e0028c0e8117001456d4089800a33f203ec00515f501ce0028ccc801b02ac0968df28017003400580d5023d01b63f280bc80ab1f848204051800a02fa019c3c521d900968aa8fa480370ffc1ef82f4802b0bb417284ab093e3a5a008cefd1855003e2428088800b001402a887300a20054008802500660154007815700da006c5c68b9510d60f7c7758b9b149a2e2a036c10f199e1cc408580d7031e04d202ac011035500960828873002200942948b98804b0044036401b8022009458a4011803621bc008801b00aa00cc4398073002a01f4045809f0093188422c8c0301361c9402487188117015400a80330036) (q (ReplayFast.packedGroup 6 0x38b46a582530492099c712800d1bc2049c045813503ee03540f480db00a10036824881f21b60d6c86780c110821dda000c04f1c4e040c23680550076001c000800d0126273c6e340938002028c0818e2d1eda242c3af80010d4e38742a2806701261b6406187f3024242140ab82c7046a0eaa049c51d0412022a006c04f1c4e040c23680550076001c0008e2d0d4e02b40068dc71eda28b4518890b0ec6080c3af90db1c3a401c06387c71c69003601d804f1c4e040c2368055000e273c000c069020638b4353804504a6026c04c808b0126257c4ae8eff0ebe3db46e380ab004600042818e31203a199416382311c3900067b68dc704a6352c000806500ce29547be8e0b1c3a38bc26b8141001a3f541f982b506ce0f640e4818c8127094c0818e2d0d4e19fc022851d029500ee027810308da015471380451c5a15e407582530136024c04c808b104e03d448c8eff1eda371c0558023110600ea07ac6a7023e0004288851d110d00ee29d8045020638b4353846d0cfe246448e8eff12c6052c101876b0a4638bc7be803b1bfe04ec03085b481d7013c081846d00aa389c4138579020638b44e78dc71346019c70e80a3a1b60562027c045020638b425e8d9d009e389414582670165013e4178045097a36742578e2900ba040c71686a7014615e42eb811f1236247c7e488d301d6209c07a828505b243740f5833d06c20e5c70591f71bfe013c7a3815b000a220c2da40f58206436c70e8249200e0cf405283aa81d7011425780e382b238a2051c045097a12bc0818d5d00a1011602281031c5a038c6ce404582ce38940818e2d01ea03ac7138e291fc60114245837900de38cc0518e1d1c6a1fd43bd82530316040c71686a90af2166c705801f069240820b3c37d020638b407a80eb1c4e38a4022806f01463fac14140d9814a0362081c65302060596060851d0415058677f812c8207040c714815d8ee605662818e3082a706b41644103a1d2054c6f0882b096a36740818e2720321dcc2838e3082a71aec25a8efc829f12cc8748e271eda38b2036c53b00d9053635f805e810f1214043414b890a1b72087c485021d0436242810c821712140854147890a11420a2c48508ad050e2428452825b121422a4107890a041a082c4850209047e2428470823b1214370401b8946006a088c5150035040e24f801a81eb127400d40f18952006a077c5c1003503b624b801a81d7124400d40e9891e006a072c4ad0035038e255801a81c3129c00d40df8da2006a067c6a901c501b6320806c818712740f840bf895a054a05dc0310259027e04f8316814f21c405240098c1e002200bc01702cd025624d801a811f09843ef8783238a134c51d407580ea07fa041c5a10b4e120203ac7690ed63a12025c6c900f61a7a019c095011e008a005c00b026600140ec81e30192077c43881fb10ba014439e81f501063b4c8458233242e1d7407380a7034e071c01980b50a2a006c04d82bb02e61b5c0448695216206c40bf8171035623f2019c4bf017500be0dd80148017002c0fa805080330a048238376801701d40fb800b039604d2005c005003207ec0ec885d0192077c43883f501be002c02580e1019e02fc39e80830c063b4c27b908b00661d7401783d3052a4744456837100be030a05fc1fb08d644a461e828a809707ec1fa80dd0095002e06f800503f6076400c83f50016059407280bf08d644a40258739057d02fe00281fb03b2002c42e80c903be21c439e80831da6037427b908b00661d7401780bf023e444c2b180c3a38a030a072c1fb041e2a9c61e83b308d5037e06f882100a1037e06f812f01c3195c15f873d00a1037e097800503f6076442e80190192077c43880510e7a020c30184591fba422c019875d07a607f4456802f06e245b43f680c382fe069c0618206819f084479d82bc8033006476980508033006403ac653000900660e580190c06014200cc005026a07641488293023e01d403b8839057e09ec00c4015802a133400d40c990da001205ac0b51cc102fe1e583f510720afc01981950d3a440c3d18cb6817709f438340b58ed23992052c00502ad027e0fd861702ad02265a5808908fa2ef2044c38f070e2e7a03ec1d5004b074c01240778996064c00d4055898e05bc00d402587ee06740ab80d900a203841ed805502221074076807710b621ac10988b701a2053c05e8d7d0c6e26a4442815d0e8228d40c287b90e32022403e802501c901f61fb88b710d601f43db40898f0a033a03ec73108821dda03bc07301150156045805500e71474060405581c2055c06c83db10b621ac068814f18b225ea012c16101e9006e00d8bb1016a076c05a8b3700aa009456980b5023a21e45e4405590d22f32012c1e30169006e05a885d179a02d44388bc90802006c58d86e912d1006e028801b023a00943de8f41186d006e3de801b1e822bb2012c1d50169006e028802500aa068c0ac84250036020c5b240559e820152012c025016901565e48871016900f626b80508073183c8cd402583be2c6a00ec3611eb6015401284cb00fa03242d085a7099a01dc05d824f04da3c5c01c80891fa23c4c0c4801d00e6077c0f1886d0752027c09a82d70079027e81680ef160e34d4057855b1d6d01ce1b080770112062478980391eb6015401284cb00fa03242d085a90b4e) (ReplayFast.packedGroup 6 0x417c02e8e288083001c6ce80011c56039422c805b09f60c2483780871bfe0b1c19e82b3035a079a01fc05109ae001c6ce80011c560394713803f008200c433f8f791dde04b2020c0071b3a000471580e50d9a094c1248267019a389201fc6cd000e00046ce8e2b01ca13243528037890638d2009cfff1b8d001e04a8007096638a425f8e2d0d4e004c0008e2b006e382c01f8e25100a04344998f8300c100fe01b8e0b012a001c2598e29097e38b43538013000238ac00e8e1d00ce056408f80a5123638cc794810d0ff238d41b28fba806f025400384b31c5212fc71686a7002600047158d4900ca256c052891b1c663ca434d810d021e1fcc40287f90a82389471a804f10723e7c42e88711c5e37fc3b585430a8e13f45fa4007802602540008e2b1c4e00fc3f98007097238b4402867f0ffe1fe47128e331c6a42848498e0b1c3a1aa4031807f1bfe010419488391c5e13743b5803704a6026c0a5895f12ba258477f875f1242051c7e682310216150419e82c701f205ac0b683a91bc2074c08a4037800238ac01f8095000e12e471687ff1c66201471280131c4e01fc6ff87f320d1001e01f8e29000202542618007000238ac35886ad0d6a38d47188e1d04ee424c7128803227238ca003c001012a130c714803f0fe6389c71580071b8e00dc26f806b1c16256c48c891f1dfe234c09680550d0638bc7f6815880d7389c6e384df006e02540008e2b00d6018448c8eff025a050c343854b1c6637fc0288041027615a4095802280c3004c04a811f0a0a140c0338de11c62387416c8f30800f000404a8e291c4e004c715806f12363ca40038e0b021e005e2a0854b1ffe37fa003ce2900de247c469891b1e5204cc7138013012a00047158055013a37fc0d6904300c2273c00b800702ae18f4394409d8a96043a030c1331851015600080950986094c52e82771c4a441470e403f9c4e004c04a80011c5601846e380551c5200fc03780e1123501be0008e2b12b6382c282806980e2378201fc001012a389c0308dc700aa130c714803f01d61ad470e8277013901560098095000238ac25c8e2d0cfe01a41298051021a135c49a89391dfe258c0a3811d0a920152034c06f2085018671380eb002602540008e2b006e137c0508de100d202642a58dff0aee094c06184b91c5a3db477f895f023a3de4101876b0d4a38bc0308e348187389c07580a11bc201a40008e2b012a004c01b84df0132152c6ff857704a638a42618a5d04ee389470e80670d6a047c48f88d3200e25644a8833d058e25d470540998132041a050c0b9012a3f9c061850501161d8c71484b91c5a080c3b58e2f10ba0282075c013012a00047158121026204cc6f08dc70186141471484b9029e38b4488876b1e5238bc08385491bb1030e04a8505018638a425c8e2c81c33ca408640138af2082400940db820a026677a81428027026400080eb1c4a03bc705801d1c3a15e400380e1002638a435782171c6102660778e0b012a03ac7128579000e12cc71480991fdd004e0568579000e025471380131b8e038471484b9042e036c71640e181d6389404a800108da29740704013815a03bc70580eb1c4a15e40038069000238ac0098dc31bfe094c13f907d1c5902b63f980ac81df02540008e2b0afe38a425c84b3216e15e44d040eb8af2001c04a80011c5603d471484b90966085c7168e271c62080c40281490d463e346ff8dc70026382c4d290b681c3000471585790afe038404cc0011c5615f42bf80991c6903868908e0a812b0004715809501d238a204ac0011c5602540708e2703e638b206dc2031f1902b62bc80011c5602b471681410ff21ffc71a8e331ea6001c07f80e2815b000471580ef0b7615e405680db097212fc714857d0afe38d470586b901f6014430d81611c4a200c7198f5302b102b60008e2b0af205340008e2b01de014426b85bb0af202b4705857f1c5212e42588d9d1c4e01640188143122a22840b340ad800238ac2bc80ad1c66200c71283651bb603aa06dc141000238ac07785bb0af203ec02884590c36056c35c816f1c1605847128151100638cc828870f10ce0dbc06d416f82820004715805109ae03bc2dd80fb08b2389c6ce80310286245445085790afe01647148167810a049c1328de082c33e441b2901b0ad9056e0008e2b0af2053671a90b70afa382c7148079239905066ce80011c5603bc2dd85791c5a1fe43ff88051c6a38cc71290711c3a0a14124805b00a22d4c02284591c4d040e0c8824881eb0004715857f1c1615e47a8800681d738c42bc80eb0a0638a2075ce310d7241942838de081b70a047ac40c792663e0c05540a58d4e1ffc052403b867a0dbc01d40ad8af2217482840ab823e1ab435a85051c6238746f0877310a242a2052c10d1c7a047a027c781009d028e2a4894f1dea041204cc3651c15024e09e8e34809f02943db4045806219fc53e80511136135c0b0403ba00e3872006c70d02990006329804f1c4e01140008e29096e367401881031c5a00344af8eff007a3df2006c03b001a000471481031c5a013c713867f008a024c71a8599042e433c71886a30295024e0818e2d009e389c33f800d008a1a9436f814b0fea01563b58dde8077378402281031c5a013c71380011c5212dc6ce800d007a326a006c045000238a425b8d9d0206)))) (q (q (ReplayFast.packedGroup 6 0x217430b83f1065241446ad85a910e2167c00c871706d1004e0068e2d000600047158253002e38944018e331eb2004c0068e2d000600047158253002e38944018e332272038a00bc0171c520034716801d0d220574520401d800e006e00084c4802f00347168003015a001c6ce80011c5612c471380171c66253c2a489111e52043a00bc00d1c5a3d64009c871001a38b435c87810d1e009c0038d9d0962389c0188003015a1fcc0008e2b009e150408789351dfe051434187231c5d00360018007000238ac36688050ff2389471a800d009a000c0008e2b0ff238d400686c50ffe38cc3c087f3000e36746a58051008a389c34d837308ba116402784d11f5a167c42e87e8801b0004366800700ed000e0038d9d000238ac0098e0b00b2003471280171c5a0a2c07282670036000c19e833f1c3a4124714857f014a2d644078e328007001c6ce800d1c4a005c7168267000238ac07280131c160164001800f113222743af8f291bca043470e85790afe417c7144003800e36740068e25002e38b40008e2b01ca004c7058059000600ac0188dc71c4e00742bc857f1c5200ec05f85411a6a38bc33d876b019e417c70e403b80b2039400e857b04ce24cc49d88ab114223bc0ba920307260e440938eb4803b22bc086401b800e36740068e25002e38b413380011c5603940098e0b00b238d485b8343021a24cc49d88ab114205e4001800e802f003471280071b3a004c7058059000238ac00d8e35216e04f41a18e29002e043425889331276389c3af88ab114200c4046813902f2021470e8dff026e04a4093807b1b8e378402383208037003471280071b3a0004715801d04a6096c70e803b01da006c7148e27118e407a01dc0071b3a0034712801d04b6387412986b9000238ac6a58815007612c4824881f1c4e0db401880a31c661a3c3c08889007a41b200ec01d102a2d6200ec017000e00341408187007600742bc905e8077000471580071b3a004c70580591c5215fc063810c802f001c6ce800101e238aa006c0071b3a000471580f10026382c01d8dff000e367401680171c5201640008e2b001a1aec2588e270a96041406d893b09ba2284717854f001d00360038d9d007637fc01680171c52004c7058059000238ac71681191c4e00fc85b804d001e227444f8f2912c6041408e854d0ed6080c719800d1c5d00fe0038d9d007637fc01680171c52004c7058059000238ac0868933127622ac45091f70082003a01dc007002e38a401d803f009a38b400080151f3e38cc33e86c51b3a38ac072805100a604342bc8055113e258c08e86df04061aa44b38e1c80ab001c6ce9203024e41946f04053800e36740008e2b01ca004c7058059127624e44508963001e0474015876b1b8e13bc717404d84a6040a01fc03f0a82001c6ce80011c5600ec71680e5002e38a40098e0b00b242dc086893b11420134719832902d606b46e3802b02520212026c0071b3a00047158e2d01ca004c70590b7021a24e44b1893312e638d4352867d086a1b7c020c33d04a605a201fc0071b3a0004715803b1c5a03940098e0b020a24d477f84a51c4e014422c8be1103220947168e330cfa001c6ce80011c5603940288eff094a389c22c80fb10c6275c71a90b710ee1a943bd8bdb17be255c7a182030e161d5a01dc0011c56001c6ce80f1002e38a40038d9d000238ac2588e270062028c719868f105200ec01ec541007900ee19480071b3a004c7058059000238ac3db8781216e043449d88a1010a04a485f8dc6803b000471580071b3a014405e861509ae12c471380310d76352c04c8be90a92167c71984d10d1e1e040134017800e36740098e0b00b2000471580ed0afe04f40868e3512663e0c08f86a70d6a38b470e881d06c609d48294013800e367400980011c56007471384c50035004e0008e2b000e367400e8e27003601e401880171b8e04a4009803b0109004e01f8253000e367402b8de1002638b435d805b1c3a35446a58079049a0b441b3801d000238ac713801b1912005c6e3812909be00c4020810920be15e451d809900a615042a481af1c6601340b54041838601e404580511e4e3c0200bc0011c56001c6ce801d1c4e006c0188017007b041449a8eff007a050a00bc001002e38aa01fc0011c56001c6ce801d1c4e01e400d803f1b8e473c2bc810d12762284901812700d100fe00d8129240600ee44e8f29021a15e48e7401d802638b40038d9d000238ac01f801d000e3674094812700d2371a00ec0071b3a004c71684b11c5200740008e2b027a480c71a8899113a1d7c794803b0a0a043483a8de0803b004c71680071b3a0004715801d007f03b488e8e28803b094c0098e2d0d22001c6ce84b11c52007470e825b1c4a00fc71a881d06ca290405383aa807f001c6ce8001027a38aa00ec0131c5a12c471480071b3a00047158f190125004e0038d9d000238ac366801304a609241338f191c4a38d4833813d1c51004e01f801d00a201544ae89630ebe004c0204055807e00740038d9d000238ac072805108b21b346a586df023a19f433d8e331c5e132c04184e509d626144868202803b001c00086cd0d521a9470e8e35003a0a2c78c4013800e36740008e2b01ca1164016802b002637fa020c939113e00fc02880071b3a000471580e500823874086800f0af2) (ReplayFast.packedGroup 6 0x1d8c02880110002003400bc4b110ba00f2006c0050002004401b80510ec6005c4368f848003014401f80370022000400b87190019005e22d868d002d0036002803f001a0b7c35e864f0002004401b8051008618543b18027019247c404d822d0472131406b84e70046046c7de4017a4361312006c005005a001407981e301aa21140064001800a078c008803f01aa014430a86bb0962005c31e8475000203cc0978a8309ea1a34017800f001b002c757800680030014008803f0d76005c23a863d21d2014430a82df026a035c08d8001002600bc3bc86f520910006002803f0d76005c028801108ea43a409a80d30a760b7c06b89cb01ba00dc31e84b103c603543668615108a001c44088fd0e861c640af80af013e211409083111b5e39bc00681771522000200bd06520be0b7a008c0050ec6004435b886d0065004601b803f0022005c73c80e91ce5005e01f87630e86001400980170c7e0092008c6bb0021010659a8cbf16c500fe002885d0075009620f8024807b001430a86b7024500ee002800f03be078c0ec803b01ce18dc45f85df07be2c3201dc00503c62de47a0800b16b900e642e8004806f194c00240338e0e007437f4031802a23241244005841600c40028116806306e40398121076900be7ae80810b3d0096423801d0e0d001600280250032073a015c1d100f9007e27682a0803b1bbc00486f50221006e1ef83dd1621006643a887302c90026060802d00322eac004801b177603040ea886d164a2fcc1ef830e8033002406081d900120304580801f17e6006c5dd840107be00645f38ea72321006656e80190c6e006c5dd8009033a03040c2801d11fa261c8c788e70f722e142ea8bdf114a1e545cc8ec516dd007600d89691775006600f8bf30c6e002400d8bbb116222cc4c388ff231e46444738a4b088e1ee45f38b8506fa2d5c0c291b8801300ac5b78019067a2d0400e802f108a15e431c801b177627b406081a7016e2b740ef886d164a2fcc01888fd11fe3ac44c388b31f4a25948c7817102021ee42ea800917bd00c600d8bbb07fe032c79e86f6805700645a0802f108a006c5dd80c1001621b456e8bf32452069c7588ff111fa111c5ab4019975600ac5a0802f00362eec06089b90f8625dc59281df003100be01680c0803b030400e802d90ba004a00ecbe7003a00ae5f9801f90da030200ec8451682006c5dd8d7d0f823fdc5cc81a7229200645d581630606228c1c78b56803721d40604019968203dc56e401790b2004e0098bf51886003e0078b4503b20342007c00f16e6002c0098c4317e9004e43880d0801f0344007887117e9003e068886d001e2efc02880d1002e077c594863900262e2414f83ff17ee30ec47e88ff1d6222cc64780f300322e744528be300362d6c46f83af0225006e3b181110c2a01242ee845901361314585905f02460b7a00cc0131712003c5df83ff0c7230ec47e8eb1037e05c400c8c8f01fa040407989011122240c44988ff11660144068801703be2ca41ee801b175e21245f5801d16b6007c06f8049045a00e45f1401f81a218f40288019001e2efc0ef8b29003e2f8c0d28110803f010c3078499035202e43fd822d026a1ee40cd88d5006500761f888b3001e2efc1ee805101a218544fd8c730da61c6c38f871d10863e743c68be3100e183c3e28347018a06a200dc3f102e20064079805101a2077c594861513f60cf40c08b5b18e61b4c38d88431f3a1e345f181f9001100660078bbf06fa0e2c1c78385173a2d6c0588bae802f003c5df80b715c1004e0078553177d003e43a80d0801b2d7c5b190bb16e5001e0548b3480072d345b18001971a08140008e2b000e3674078800d0006001c6ce80011c56016402d805d1c163874714800f1c4a3d6c71687f9006d003e0038d9d00b6387402e8e290d92016470580030fe6000471588030ffa38cc7978e34801b003c002800f0116000c0008e2b002638d43fe8e25001a38b43f98157087a0ebc28e86fb0181003e00180011c56004c71a80ad000e367400b8541021e24cc7c18fc3001d005e00b800f9c5201440038d9d001a38b42588e2700621aec0008e2b0006004c71a87f71c661ff471287f309ae00641298275001e387444d88990d663bfc3af8143003e41bc2a58e0b067a37fc09d80790312076c2b740198c2a389c0008e2b000638d43fb8e330d1e1ff471280ad0fe6001c6ce802f14061d8c71784f109ea02ec0908127110a378403891c4802f00047158003002638d43fb8e33001a38b40038d9d08da3f0c028891f1142131422e801704a644e40ac4017800238ac00180131c6a1fdc71987fd1c4a02b40038d9d001e480c01681211bfe22141948fb90b61004e0068e2d0026005c37d88710165005e028800d1c5a1ae400187f300321a4422c87010036185400b8e330f02017c3db84d110ba07741f884f720a2356c31e815f072e43340d68f98802f001c6ce80171c5201440068e2d00321a4422c8003015a004c3f986b90e02000471588031c4a09d40558e1d123e245c46988a1005a00ac2828959240637fc6e38de1058e04840a9902a8037000c3f9804f01f638cc3c880d88033001c00d80178026003471686b9000602b43f980071b3a00047158d4b0962389c01889b7001e38cc44e868f0f023ca4013810f0a82152c02787b71bfe)) (q (ReplayFast.packedGroup 4 0x4fc4c588b111ee150c0d44015800a077c0028afd00590036002800d169a2d1c7a0802c800f001442e8005001e014401b80010136005422d845d00220a2414281d903c6002c49b8007044a3abc19380f306d613bc1164011800a194c008809b002e006c002800103c621b404483ad0169006e00280170022024404d801b0076432c31f9152803700140288001002e01d438d8029002204c404880970c2a010c20b824300460b8400d84c31a5e012c04781dc8037001438d802900a2116c444853d0c9e120200bc0050022024404d80970002014430a87630d8638ec16780430046005c091806d1a5d005e008805108b6006c0998016803700143b1885d1dc5005e00286c30c2a00d40d080268023001400080510c2a1d8c00a807708ba116c02586c920be01ec4688011002e413429c808f05b240b411682ce802f001430a8413004e1c4c00f84f68023001482f804b0002014430a807509de139409a815f150e00ec3bc8f06801b094c01840018016001442e8005001a000435b80510c2a1d8c3ab8f1f0e2604bc27b400d800a000435b8741002200dc01f80d50ec6077c0f1800d0dfa007400b8039001e1d5c0038ee30532346c8d4840d0abe05c44c88993024a16c44618897003607345db401b803610b200bc00500a21d8c00b400d800a) (q (ReplayFast.packedGroup 2 0x482b8004800f001401580011586000c00083df15ba3aa400940058002006456840018002000e438800480030024088800b000a001c01b81d903c6077c008800100a2003409981310d16005458c8b35169a2d8c00180410cb209641f28b790a0e140402182bb00422ed401c800f106a183c31c81972352) (ReplayFast.packedGroup 1 0x30a3a0002001c003001100060288039000600040038add002600140058ac51d5e0efc0aa4005800a000c0008add1e820004564400b800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32972 : (runProg 6 (evenMask 217) (s32972,get4 s32972 0) p32972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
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
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h12 h24 h39 h40 h64 h76 h80 h88 h103 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s32972 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3067,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4120 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),Z5096,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2322 109),(R (R Z7215 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z160,Z3319,Z160,Z160⟩,⟨(R Z1036 u88 88),Z4519,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1815,Z5359,Z1815,Z1815⟩,⟨(R u49 Z2526 49),(R (R Z7675 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u39 Z318 39),Z3616,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1315,Z4869,Z1315,Z1315⟩,⟨(R u40 (R u39 Z1981 39) 40),Z5787,(R u40 (R u39 Z1981 39) 40),(R u40 (R u39 Z1981 39) 40)⟩,Z2676⟩,⟨⟨Z555,Z3866,Z555,Z555⟩,⟨Z1417,(R (R Z4973 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2199,Z6542,Z2199,Z2199⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 Z3089 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,Z4210,Z932,Z932⟩,⟨(R u93 Z1595 93),Z5179,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7498,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z190,Z3359,Z190,Z190⟩,⟨Z1101,Z4607,Z1101,Z1101⟩,⟨Z1832,Z5412,Z1832,Z1832⟩,Z2575⟩,⟨⟨Z353,Z3691,Z353,Z353⟩,⟨Z1345,(R (R Z4915 u12 12) u76 76),Z1345,Z1345⟩,⟨(R u40 Z2045 40),Z6034,(R u40 Z2045 40),(R u40 Z2045 40)⟩,Z2750⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4007,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1452,(R (R Z4992 u12 12) u76 76),Z1452,Z1452⟩,⟨Z2230,(R (R Z6806 u24 24) u88 88),Z2230,Z2230⟩,(R u126 Z2978 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 (R u126 Z3199 126) 128),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z979,Z4334,Z979,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5251,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2420 109),Z7532,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z263,Z3463,Z263,Z263⟩,⟨(R Z1145 u88 88),Z4728,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1864,Z5573,Z1864,Z1864⟩,(R u113 Z2613 113)⟩,⟨⟨(R u65 Z446 65),Z3737,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R (R Z4933 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2136,Z6270,Z2136,Z2136⟩,Z2787⟩,⟨⟨(R Z748 u16 16),(R (R Z4074 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z5012 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2250,Z6863,Z2250,Z2250⟩,Z3005⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 Z3295 128),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1003,Z4435,Z1003,Z1003⟩,⟨Z1756,Z5297,Z1756,Z1756⟩,⟨(R u113 Z2509 113),(R (R Z7637 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z291,Z3540,Z291,Z291⟩,⟨(R Z1198 u88 88),(R (R Z4750 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z1940 40),Z5701,(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2653⟩,⟨⟨Z503,Z3795,Z503,Z503⟩,⟨Z1394,(R (R Z4954 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2177,(R (R Z6454 u24 24) u88 88),Z2177,Z2177⟩,(R Z2839 u103 103)⟩,⟨⟨(R u80 Z819 80),(R (R Z4099 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1505 29),(R (R Z5039 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2290 u76 76),(R (R Z7083 u24 24) u88 88),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3075 u64 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z901,Z4148,Z901,Z901⟩,⟨(R u29 Z1567 29),Z5120,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2330 45),Z7307,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z165 u12 12),Z3325,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1040 u88 88),Z4536,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1820,Z5377,Z1820,Z1820⟩,⟨(R u49 Z2531 49),(R (R Z7683 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z329,Z3620,Z329,Z329⟩,⟨Z1324,Z4900,Z1324,Z1324⟩,⟨(R u39 Z1993 39),Z5846,(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z2680⟩,⟨⟨(R Z559 u76 76),Z3881,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1424,(R (R Z4978 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2211,Z6578,Z2211,Z2211⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨Z35,Z3093,Z35,Z35⟩,⟨Z941,Z4238,Z941,Z941⟩,⟨(R (R Z1628 u24 24) u64 64),Z5194,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2383 45),(R (R Z7503 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3418,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1114,Z4620,Z1114,Z1114⟩,⟨(R u40 Z1836 40),Z5434,(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u49 Z2579 49)⟩,⟨⟨(R u40 Z366 40),Z3715,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1349,(R (R Z4920 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u40 Z2050 40),Z6062,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u126 Z2769 126)⟩,⟨⟨(R Z694 u16 16),Z4035,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1462 u76 76),(R (R Z4997 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2235,(R (R Z6820 u24 24) u88 88),Z2235,Z2235⟩,(R u126 Z2985 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3233 u64 64),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z983,Z4354,Z983,Z983⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5257,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,(R (R Z7569 u24 24) u88 88),Z2435,Z2435⟩⟩,⟨⟨Z275,Z3491,Z275,Z275⟩,⟨Z1167,(R (R Z4736 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1868,Z5580,Z1868,Z1868⟩,(R u113 Z2617 113)⟩,⟨⟨Z465,Z3758,Z465,Z465⟩,⟨Z1380,(R (R Z4938 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2150,(R (R Z6353 u24 24) u88 88),Z2150,Z2150⟩,Z2802⟩,⟨⟨(R u80 Z758 80),(R (R Z4080 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1486 93),(R (R Z5017 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2259,(R (R Z6971 u24 24) u88 88),Z2259,Z2259⟩,Z3018⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 Z3300 128),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1010 u24 24),Z4456,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1762,Z5304,Z1762,Z1762⟩,⟨(R u113 Z2513 113),(R (R Z7641 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z295,Z3572,Z295,Z295⟩,⟨(R u29 Z1255 29),Z4787,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1960,Z5737,Z1960,Z1960⟩,Z2662⟩,⟨⟨(R Z507 u76 76),Z3829,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1401,(R (R Z4959 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2181,(R (R Z6474 u24 24) u88 88),Z2181,Z2181⟩,(R u40 Z2846 40)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4103 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1528 93),(R (R Z5044 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2297 45),Z7093,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3080,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z921,Z4164,Z921,Z921⟩,⟨(R u93 Z1581 93),Z5153,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2338 45),(R (R Z7332 u24 24) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z174,Z3333,Z174,Z174⟩,⟨(R u93 Z1070 93),Z4552,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1824 40),Z5385,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2551 113),Z7737,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z340,Z3637,Z340,Z340⟩,⟨Z1333,(R (R Z4906 u12 12) u76 76),Z1333,Z1333⟩,⟨(R u40 (R u39 Z2034 39) 40),Z5863,(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z563 u76 76),Z3885,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R Z1437 u12 12),(R (R Z4982 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2219,Z6638,Z2219,Z2219⟩,Z2962⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3098,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z959,Z4278,Z959,Z959⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5204,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7508 u24 24) u88 88),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3451,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1127,Z4694,Z1127,Z1127⟩,⟨Z1847,Z5476,Z1847,Z1847⟩,(R u49 Z2589 49)⟩,⟨⟨(R u80 Z384 80),Z3724,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1354,(R (R Z4924 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2107,Z6094,Z2107,Z2107⟩,(R u126 Z2774 126)⟩,⟨⟨(R u80 Z710 80),(R (R Z4054 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1468 29),(R (R Z5002 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2239,(R (R Z6826 u24 24) u88 88),Z2239,Z2239⟩,(R u126 Z2990 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 Z3242 128),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z988,Z4378,Z988,Z988⟩,⟨Z1733,Z5267,Z1733,Z1733⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z7574 u24 24) u88 88),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z282,Z3505,Z282,Z282⟩,⟨Z1186,(R (R Z4740 u12 12) u76 76),Z1186,Z1186⟩,⟨(R u109 Z1905 109),Z5646,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2645⟩,⟨⟨Z477,Z3763,Z477,Z477⟩,⟨Z1384,(R (R Z4943 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2157,Z6410,Z2157,Z2157⟩,Z2822⟩,⟨⟨(R u80 Z805 80),(R (R Z4086 u12 12) u76 76),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1491 93),(R (R Z5023 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2267 u12 12),(R (R Z6978 u24 24) u88 88),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3029⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 (R u126 Z3304 126) 128),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1019,Z4492,Z1019,Z1019⟩,⟨Z1789,Z5311,Z1789,Z1789⟩,⟨(R u113 Z2517 113),(R (R Z7653 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z299,Z3589,Z299,Z299⟩,⟨(R u93 Z1286 93),Z4829,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1971 u104 104),Z5746,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2668⟩,⟨⟨Z512,Z3848,Z512,Z512⟩,⟨Z1407,(R (R Z4963 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2185,Z6499,Z2185,Z2185⟩,(R u128 Z2868 128)⟩,⟨⟨Z830,(R (R Z4107 u12 12) u76 76),Z830,Z830⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5050 u12 12) u76 76),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2312 45),(R (R Z7112 u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3085 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z927,Z4186,Z927,Z927⟩,⟨(R u93 Z1591 93),Z5161,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2359 109),Z7351,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z183,Z3351,Z183,Z183⟩,⟨(R u93 Z1083 93),Z4593,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,Z5407,Z1828,Z1828⟩,⟨(R u113 Z2555 113),Z7749,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3644,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1341,(R (R Z4910 u12 12) u76 76),Z1341,Z1341⟩,⟨(R u40 (R u39 Z2038 39) 40),Z5978,(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,(R Z2731 u125 125)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z3975 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1443,(R (R Z4987 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2223,(R (R Z6752 u24 24) u88 88),Z2223,Z2223⟩,Z2970⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 (R u126 Z3195 126) 128),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z968,Z4314,Z968,Z968⟩,⟨(R u128 Z1645 128),Z5221,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7522,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z247,Z3456,Z247,Z247⟩,⟨Z1140,Z4708,Z1140,Z1140⟩,⟨Z1854,Z5527,Z1854,Z1854⟩,(R u113 Z2603 113)⟩,⟨⟨(R u1 Z408 1),Z3730,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,(R (R Z4928 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u109 Z2121 109),Z6182,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u126 Z2778 126)⟩,⟨⟨Z724,(R (R Z4066 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 Z1473 29),(R (R Z5007 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2243,Z6841,Z2243,Z2243⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u128 (R u126 Z3291 126) 128),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z993,Z4406,Z993,Z993⟩,⟨Z1749,Z5278,Z1749,Z1749⟩,⟨(R u49 Z2505 49),Z7588,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z287,Z3528,Z287,Z287⟩,⟨Z1193,(R (R Z4745 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u40 Z1925 40),Z5671,(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z2649⟩,⟨⟨Z491,Z3773,Z491,Z491⟩,⟨Z1390,(R (R Z4949 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2162,Z6434,Z2162,Z2162⟩,Z2835⟩,⟨⟨(R u80 Z812 80),(R (R Z4094 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5028 u12 12) u76 76),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2271,Z7039,Z2271,Z2271⟩,Z3035⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u128 Z3310 128),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1029,Z4499,Z1029,Z1029⟩,⟨Z1811,Z5345,Z1811,Z1811⟩,⟨Z2522,(R (R Z7669 u24 24) u88 88),Z2522,Z2522⟩⟩,⟨⟨(R u39 Z310 39),Z3596,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1299 93),Z4862,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1975,Z5774,Z1975,Z1975⟩,Z2672⟩,⟨⟨(R Z536 u12 12),Z3858,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1411,(R (R Z4968 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2189,Z6527,Z2189,Z2189⟩,Z2893⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4112 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,Z5066,Z1553,Z1553⟩,⟨(R u109 Z2317 109),Z7138,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3068,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z883,Z4126,Z883,Z883⟩,⟨(R u29 Z1564 29),Z5097,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2324 109),(R (R Z7227 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z162 u12 12),Z3320,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1037 u88 88),Z4520,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1817 u103 103),Z5362,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2528 49),(R (R Z7676 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u39 Z319 39),Z3617,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1316,Z4872,Z1316,Z1316⟩,⟨(R u40 (R u39 Z1983 39) 40),Z5807,(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,Z2677⟩,⟨⟨Z556,Z3868,Z556,Z556⟩,⟨Z1418,(R (R Z4974 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2205,Z6543,Z2205,Z2205⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 Z3090 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,Z4211,Z933,Z933⟩,⟨Z1604,Z5183,Z1604,Z1604⟩,⟨(R u109 Z2364 109),Z7499,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z191 u76 76),Z3375,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1102,Z4608,Z1102,Z1102⟩,⟨Z1833,Z5414,Z1833,Z1833⟩,(R u49 Z2576 49)⟩,⟨⟨Z354,Z3699,Z354,Z354⟩,⟨Z1346,(R (R Z4916 u12 12) u76 76),Z1346,Z1346⟩,⟨(R u40 Z2046 40),Z6038,(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u126 Z2762 126)⟩,⟨⟨Z671,Z4016,Z671,Z671⟩,⟨Z1454,(R (R Z4993 u12 12) u76 76),Z1454,Z1454⟩,⟨Z2231,Z6811,Z2231,Z2231⟩,(R u126 Z2979 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u126 (R Z3209 u125 125) 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,Z4336,Z980,Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5252,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2421 109),Z7553,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z264,Z3465,Z264,Z264⟩,⟨Z1146,(R (R Z4733 u12 12) u76 76),Z1146,Z1146⟩,⟨(R Z1865 u104 104),Z5576,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z447 65),Z3739,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,(R (R Z4934 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2140,Z6278,Z2140,Z2140⟩,(R u39 Z2795 39)⟩,⟨⟨(R u80 Z755 80),(R (R Z4075 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1483 29),(R (R Z5014 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2253,(R (R Z6889 u24 24) u88 88),Z2253,Z2253⟩,Z3006⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u128 Z3296 128),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1004,Z4450,Z1004,Z1004⟩,⟨Z1759,Z5300,Z1759,Z1759⟩,⟨(R u113 Z2510 113),(R (R Z7638 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z292,Z3542,Z292,Z292⟩,⟨(R Z1199 u88 88),Z4758,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1943,Z5712,Z1943,Z1943⟩,Z2654⟩,⟨⟨Z504,Z3799,Z504,Z504⟩,⟨Z1395,(R (R Z4955 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2178,(R (R Z6458 u24 24) u88 88),Z2178,Z2178⟩,Z2840⟩,⟨⟨(R u80 Z823 80),(R (R Z4100 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1506 29),(R (R Z5041 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2291 u76 76),Z7085,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3077 u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z906,Z4152,Z906,Z906⟩,⟨(R u29 Z1568 29),Z5137,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2331 45),(R (R Z7308 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z166 u12 12),Z3326,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1041 u88 88),Z4539,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1821,Z5379,Z1821,Z1821⟩,⟨(R u49 Z2532 49),Z7688,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z331,Z3632,Z331,Z331⟩,⟨Z1327,Z4902,Z1327,Z1327⟩,⟨(R u39 Z1996 39),Z5849,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2681⟩,⟨⟨(R Z560 u76 76),Z3882,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1426,(R (R Z4979 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2212,Z6586,Z2212,Z2212⟩,(R Z2942 u125 125)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 Z3095 128),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z953,Z4250,Z953,Z953⟩,⟨(R (R Z1629 u16 16) u64 64),Z5196,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7505 u24 24) u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3422,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1116 u24 24),Z4652,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u40 Z1837 40),Z5436,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u49 Z2586 49)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3716,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1350,(R (R Z4921 u12 12) u76 76),Z1350,Z1350⟩,⟨(R u40 Z2056 40),Z6066,(R u40 Z2056 40),(R u40 Z2056 40)⟩,Z2770⟩,⟨⟨(R Z695 u16 16),Z4036,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1463 u76 76),(R (R Z4998 u12 12) u76 76),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2236,(R (R Z6822 u24 24) u88 88),Z2236,Z2236⟩,Z2987⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3234 u64 64),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z984,Z4356,Z984,Z984⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5261,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u40 Z2446 40),(R (R Z7571 u24 24) u88 88),(R u40 Z2446 40),(R u40 Z2446 40)⟩⟩,⟨⟨Z276,Z3495,Z276,Z276⟩,⟨(R Z1169 u24 24),(R (R Z4737 u12 12) u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1869 u104 104),Z5589,(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2626⟩,⟨⟨Z466,Z3759,Z466,Z466⟩,⟨Z1381,(R (R Z4940 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2151,(R (R Z6354 u24 24) u88 88),Z2151,Z2151⟩,(R u39 Z2807 39)⟩,⟨⟨(R u80 Z759 80),(R (R Z4082 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1487 93),(R (R Z5018 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2263,(R (R Z6975 u24 24) u88 88),Z2263,Z2263⟩,Z3023⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 (R u126 Z3301 126) 128),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1011 u24 24),Z4458,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1763,Z5306,Z1763,Z1763⟩,⟨(R u113 Z2514 113),(R (R Z7643 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z296,Z3575,Z296,Z296⟩,⟨(R u29 Z1260 29),Z4793,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1967,Z5739,Z1967,Z1967⟩,Z2663⟩,⟨⟨(R Z508 u76 76),Z3830,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1403,(R (R Z4960 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2182,(R (R Z6478 u24 24) u88 88),Z2182,Z2182⟩,(R u40 Z2852 40)⟩,⟨⟨(R u80 Z827 80),(R (R Z4104 u12 12) u76 76),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5046 u12 12) u76 76),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2298 45),(R (R Z7095 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3082,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z923,Z4166,Z923,Z923⟩,⟨(R u93 Z1582 93),Z5156,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2356 109),(R (R Z7336 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z177,Z3335,Z177,Z177⟩,⟨(R u93 Z1076 93),Z4556,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1825 40),Z5398,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2552 113),Z7738,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z343,Z3639,Z343,Z343⟩,⟨Z1335,(R (R Z4907 u12 12) u76 76),Z1335,Z1335⟩,⟨(R u40 (R u39 Z2035 39) 40),Z5865,(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,(R u113 Z2719 113)⟩,⟨⟨Z564,Z3886,Z564,Z564⟩,⟨(R Z1438 u12 12),(R (R Z4984 u12 12) u76 76),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2220,Z6666,Z2220,Z2220⟩,(R Z2967 u62 62)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3102,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z960,Z4280,Z960,Z960⟩,⟨(R u128 Z1639 128),Z5205,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u45 Z2394 45),(R (R Z7509 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3452,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1128,Z4696,Z1128,Z1128⟩,⟨Z1848,Z5490,Z1848,Z1848⟩,(R u49 Z2590 49)⟩,⟨⟨(R u80 Z390 80),Z3725,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1355,(R (R Z4925 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u109 Z2110 109),Z6118,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u126 Z2775 126)⟩,⟨⟨(R u80 Z711 80),(R (R Z4055 u12 12) u76 76),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1470 29),(R (R Z5003 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2240,(R (R Z6827 u24 24) u88 88),Z2240,Z2240⟩,(R u126 Z2991 126)⟩⟩,⟨⟨⟨Z87,(R u128 Z3243 128),Z87,Z87⟩,⟨Z989,Z4380,Z989,Z989⟩,⟨Z1734,Z5273,Z1734,Z1734⟩,⟨(R u128 (R u80 Z2480 80) 128),(R (R Z7575 u24 24) u88 88),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z284,Z3506,Z284,Z284⟩,⟨Z1187,(R (R Z4741 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u109 Z1906 109),Z5658,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2646⟩,⟨⟨Z478,Z3764,Z478,Z478⟩,⟨Z1385,(R (R Z4945 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2158,Z6414,Z2158,Z2158⟩,Z2828⟩,⟨⟨(R u80 Z806 80),(R (R Z4087 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1493 93),(R (R Z5024 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2268 u12 12),(R (R Z6980 u24 24) u88 88),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3031⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 (R u126 Z3305 126) 128),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,Z4494,Z1023,Z1023⟩,⟨Z1799,Z5322,Z1799,Z1799⟩,⟨(R u113 Z2518 113),(R (R Z7656 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3591,Z300,Z300⟩,⟨(R u93 Z1287 93),Z4831,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1972 u104 104),Z5747,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2669⟩,⟨⟨Z531,Z3850,Z531,Z531⟩,⟨Z1408,(R (R Z4965 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2186,Z6510,Z2186,Z2186⟩,(R u128 Z2871 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4108 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),(R (R Z5051 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2313 109),(R (R Z7113 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3086,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z929,Z4188,Z929,Z929⟩,⟨(R u93 Z1592 93),Z5174,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2360 109),Z7377,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z186,Z3352,Z186,Z186⟩,⟨(R u93 Z1088 93),Z4595,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u40 Z1829 40),Z5408,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2556 113),Z7776,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3647,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1342,(R (R Z4911 u12 12) u76 76),Z1342,Z1342⟩,⟨(R u40 (R u39 Z2039 39) 40),(R (R Z5982 u24 24) u88 88),(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,Z2734⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z3976 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1444,(R (R Z4988 u12 12) u76 76),Z1444,Z1444⟩,⟨Z2224,(R (R Z6767 u24 24) u88 88),Z2224,Z2224⟩,(R Z2972 u62 62)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 (R u126 Z3196 126) 128),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,Z4318,Z969,Z969⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5230,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2398 45),Z7524,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z255,Z3458,Z255,Z255⟩,⟨(R Z1142 u88 88),Z4710,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1858,Z5531,Z1858,Z1858⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z434 65),Z3732,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,(R (R Z4930 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u109 Z2122 109),(R (R Z6186 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2779⟩,⟨⟨Z741,(R (R Z4068 u12 12) u76 76),Z741,Z741⟩,⟨(R u29 Z1474 29),(R (R Z5008 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2245,Z6842,Z2245,Z2245⟩,Z3000⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 (R u126 Z3292 126) 128),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z997,Z4407,Z997,Z997⟩,⟨Z1750,Z5292,Z1750,Z1750⟩,⟨(R u113 Z2506 113),(R (R Z7633 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z288,Z3531,Z288,Z288⟩,⟨(R Z1195 u88 88),(R (R Z4746 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z1935 40),Z5675,(R u40 Z1935 40),(R u40 Z1935 40)⟩,Z2650⟩,⟨⟨Z492,Z3774,Z492,Z492⟩,⟨Z1391,(R (R Z4951 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2170,(R (R Z6449 u24 24) u88 88),Z2170,Z2170⟩,(R Z2836 u103 103)⟩,⟨⟨(R u80 Z813 80),(R (R Z4095 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1501 29),(R (R Z5036 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2276,Z7054,Z2276,Z2276⟩,Z3037⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u128 Z3315 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1030,Z4500,Z1030,Z1030⟩,⟨(R Z1812 u103 103),Z5353,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2523 49),(R (R Z7671 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z314,Z3613,Z314,Z314⟩,⟨Z1304,Z4863,Z1304,Z1304⟩,⟨(R Z1976 u104 104),Z5779,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2673⟩,⟨⟨Z550,Z3860,Z550,Z550⟩,⟨Z1412,(R (R Z4969 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2196,Z6533,Z2196,Z2196⟩,(R u49 Z2895 49)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4117 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),Z5068,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2318 109),Z7154,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3072,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z894,Z4130,Z894,Z894⟩,⟨(R u29 Z1565 29),Z5098,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2326 109),(R (R Z7232 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z163 u12 12),Z3323,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1038 u88 88),Z4532,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1818,Z5368,Z1818,Z1818⟩,⟨(R u49 Z2529 49),(R (R Z7678 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3618,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1321,Z4888,Z1321,Z1321⟩,⟨(R u40 (R u39 Z1984 39) 40),Z5810,(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,Z2678⟩,⟨⟨Z557,Z3875,Z557,Z557⟩,⟨Z1420,(R (R Z4975 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2209,Z6546,Z2209,Z2209⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3091 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,Z4234,Z934,Z934⟩,⟨Z1606,Z5186,Z1606,Z1606⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z7501 u24 24) u88 88),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R Z192 u76 76),Z3395,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1112,Z4611,Z1112,Z1112⟩,⟨Z1834,Z5416,Z1834,Z1834⟩,(R u49 Z2577 49)⟩,⟨⟨(R u40 Z357 40),Z3706,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1347,(R (R Z4917 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u40 Z2047 40),Z6050,(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z2764⟩,⟨⟨(R Z692 u16 16),Z4023,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1457,(R (R Z4995 u12 12) u76 76),Z1457,Z1457⟩,⟨Z2232,(R (R Z6818 u24 24) u88 88),Z2232,Z2232⟩,Z2982⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3211,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z981,Z4343,Z981,Z981⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5253,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2424 109),Z7562,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z267,Z3488,Z267,Z267⟩,⟨(R Z1147 u88 88),(R (R Z4734 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1866 u104 104),Z5577,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u113 Z2615 113)⟩,⟨⟨Z455,Z3741,Z455,Z455⟩,⟨Z1374,(R (R Z4936 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2145,Z6286,Z2145,Z2145⟩,Z2796⟩,⟨⟨(R u80 Z756 80),(R (R Z4078 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1484 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2254,(R (R Z6905 u24 24) u88 88),Z2254,Z2254⟩,Z3008⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u128 Z3298 128),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1005,Z4454,Z1005,Z1005⟩,⟨Z1760,Z5302,Z1760,Z1760⟩,⟨(R u113 Z2511 113),(R (R Z7639 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z293,Z3564,Z293,Z293⟩,⟨Z1200,Z4781,Z1200,Z1200⟩,⟨Z1956,Z5713,Z1956,Z1956⟩,Z2660⟩,⟨⟨Z505,Z3800,Z505,Z505⟩,⟨Z1396,(R (R Z4956 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2179,(R (R Z6466 u24 24) u88 88),Z2179,Z2179⟩,Z2841⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R (R Z4101 u12 12) u76 76),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u29 Z1508 29),(R (R Z5042 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2293 u76 76),Z7088,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3078 u64 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z907,Z4154,Z907,Z907⟩,⟨(R u29 Z1569 29),Z5150,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2333 45),Z7310,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z167 u12 12),Z3327,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1042,Z4540,Z1042,Z1042⟩,⟨Z1822,Z5381,Z1822,Z1822⟩,⟨(R u113 Z2549 113),Z7734,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z332,Z3633,Z332,Z332⟩,⟨Z1328,(R (R Z4904 u12 12) u76 76),Z1328,Z1328⟩,⟨(R u40 (R u39 Z2032 39) 40),Z5856,(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z561 u76 76),Z3883,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1428,(R (R Z4980 u12 12) u76 76),Z1428,Z1428⟩,⟨Z2217,Z6594,Z2217,Z2217⟩,Z2946⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 Z3096 128),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z954,Z4254,Z954,Z954⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5198,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2385 45),(R (R Z7506 u24 24) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3427,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1117 u24 24),Z4684,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1838,Z5453,Z1838,Z1838⟩,(R u49 Z2587 49)⟩,⟨⟨Z380,Z3719,Z380,Z380⟩,⟨Z1352,(R (R Z4922 u12 12) u76 76),Z1352,Z1352⟩,⟨(R u45 Z2084 45),Z6074,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u126 Z2771 126)⟩,⟨⟨(R u80 Z708 80),(R (R Z4050 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1464 u76 76),(R (R Z4999 u12 12) u76 76),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2237,(R (R Z6823 u24 24) u88 88),Z2237,Z2237⟩,Z2988⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3235 u64 64),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z985,Z4366,Z985,Z985⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5264,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7572 u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z277,Z3496,Z277,Z277⟩,⟨(R Z1170 u24 24),(R (R Z4738 u12 12) u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1870 u104 104),Z5612,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2628⟩,⟨⟨Z469,Z3760,Z469,Z469⟩,⟨Z1382,(R (R Z4941 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2152,(R (R Z6402 u24 24) u88 88),Z2152,Z2152⟩,Z2817⟩,⟨⟨(R u80 Z760 80),(R (R Z4083 u12 12) u76 76),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1489 93),(R (R Z5020 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2264 u12 12),(R (R Z6976 u24 24) u88 88),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3026⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 (R u126 Z3302 126) 128),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1017,Z4472,Z1017,Z1017⟩,⟨Z1765,Z5307,Z1765,Z1765⟩,⟨(R u113 Z2515 113),(R (R Z7645 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z297,Z3578,Z297,Z297⟩,⟨(R u29 Z1267 29),Z4803,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1968,Z5742,Z1968,Z1968⟩,Z2664⟩,⟨⟨(R Z509 u76 76),Z3835,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1404,(R (R Z4961 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2183,(R (R Z6482 u24 24) u88 88),Z2183,Z2183⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4105 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1531 93),(R (R Z5047 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2300 45),(R (R Z7107 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3083 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z924,Z4175,Z924,Z924⟩,⟨(R u93 Z1583 93),Z5158,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2357 109),(R (R Z7340 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z179,Z3337,Z179,Z179⟩,⟨(R u93 Z1077 93),Z4570,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1826,Z5403,Z1826,Z1826⟩,⟨(R u113 Z2553 113),Z7739,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z347,Z3641,Z347,Z347⟩,⟨Z1336,(R (R Z4908 u12 12) u76 76),Z1336,Z1336⟩,⟨(R u40 (R u39 Z2036 39) 40),Z5867,(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,(R u113 Z2720 113)⟩,⟨⟨Z618,(R (R Z3899 u12 12) u76 76),Z618,Z618⟩,⟨Z1440,(R (R Z4985 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2221,(R (R Z6719 u24 24) u88 88),Z2221,Z2221⟩,(R Z2968 u62 62)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u45 (R u29 Z3121 29) 45),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z962,Z4296,Z962,Z962⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5207,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2395 45),(R (R Z7510 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3454,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1131,Z4700,Z1131,Z1131⟩,⟨Z1852,Z5499,Z1852,Z1852⟩,(R u49 Z2591 49)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3726,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1356,(R (R Z4926 u12 12) u76 76),Z1356,Z1356⟩,⟨(R u109 Z2115 109),(R (R Z6122 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2776⟩,⟨⟨(R u80 Z712 80),(R (R Z4058 u12 12) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1471 29),(R (R Z5005 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2241,Z6832,Z2241,Z2241⟩,Z2992⟩⟩,⟨⟨⟨Z88,(R u128 Z3245 128),Z88,Z88⟩,⟨Z991,Z4402,Z991,Z991⟩,⟨Z1735,Z5274,Z1735,Z1735⟩,⟨(R u49 Z2490 49),(R (R Z7576 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z285,Z3512,Z285,Z285⟩,⟨Z1190,(R (R Z4742 u12 12) u76 76),Z1190,Z1190⟩,⟨(R Z1920 u103 103),Z5667,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2647⟩,⟨⟨(R Z482 u12 12),Z3765,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1388,(R (R Z4947 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2159,Z6422,Z2159,Z2159⟩,Z2831⟩,⟨⟨(R u80 Z807 80),(R (R Z4088 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1494 93),(R (R Z5025 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2269,Z6994,Z2269,Z2269⟩,Z3033⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u128 (R u126 Z3306 126) 128),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1024,Z4496,Z1024,Z1024⟩,⟨Z1800,Z5335,Z1800,Z1800⟩,⟨(R u113 Z2519 113),(R (R Z7667 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z308,Z3594,Z308,Z308⟩,⟨(R u93 Z1292 93),Z4843,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z1973 u104 104),Z5751,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2670⟩,⟨⟨(R Z533 u12 12),Z3854,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1409,(R (R Z4966 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2187,Z6518,Z2187,Z2187⟩,(R u128 Z2877 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4110 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5053 u12 12) u76 76),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2314 109),(R (R Z7116 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3087,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z930,Z4194,Z930,Z930⟩,⟨(R u93 Z1593 93),Z5175,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7489 u24 24) u88 88),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R Z188 u76 76),Z3355,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1091,Z4596,Z1091,Z1091⟩,⟨(R u40 Z1830 40),Z5409,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2557 113),Z7778,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3649,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1343,(R (R Z4912 u12 12) u76 76),Z1343,Z1343⟩,⟨(R u40 (R u39 Z2040 39) 40),Z5986,(R u40 (R u39 Z2040 39) 40),(R u40 (R u39 Z2040 39) 40)⟩,Z2738⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3979,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1448,(R (R Z4990 u12 12) u76 76),Z1448,Z1448⟩,⟨Z2225,(R (R Z6794 u24 24) u88 88),Z2225,Z2225⟩,(R u126 Z2973 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 (R u126 Z3197 126) 128),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z970,Z4322,Z970,Z970⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5234,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2409 109),Z7528,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z261,Z3460,Z261,Z261⟩,⟨(R Z1143 u88 88),Z4711,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1859,Z5537,Z1859,Z1859⟩,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z440 65),Z3733,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,(R (R Z4931 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u109 Z2128 109),(R (R Z6246 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u126 Z2780 126)⟩,⟨⟨Z742,(R (R Z4070 u12 12) u76 76),Z742,Z742⟩,⟨(R u29 Z1475 29),(R (R Z5009 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2247,Z6849,Z2247,Z2247⟩,Z3003⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u128 (R u126 Z3293 126) 128),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z998,Z4422,Z998,Z998⟩,⟨Z1751,Z5294,Z1751,Z1751⟩,⟨(R u113 Z2507 113),(R (R Z7634 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z289,Z3536,Z289,Z289⟩,⟨(R Z1196 u88 88),(R (R Z4747 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z1936 40),Z5698,(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z2651⟩,⟨⟨Z495,Z3793,Z495,Z495⟩,⟨Z1392,(R (R Z4952 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2171,(R (R Z6450 u24 24) u88 88),Z2171,Z2171⟩,(R Z2837 u103 103)⟩,⟨⟨(R u80 Z817 80),(R (R Z4096 u12 12) u76 76),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u29 Z1502 29),(R (R Z5037 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2279,(R (R Z7056 u24 24) u88 88),Z2279,Z2279⟩,Z3038⟩⟩,⟨⟨⟨Z139,Z3317,Z139,Z139⟩,⟨Z1031,Z4504,Z1031,Z1031⟩,⟨(R Z1813 u103 103),Z5357,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2524 49),(R (R Z7673 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u39 Z315 39),Z3614,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1307,Z4864,Z1307,Z1307⟩,⟨(R u40 (R u39 Z1978 39) 40),Z5780,(R u40 (R u39 Z1978 39) 40),(R u40 (R u39 Z1978 39) 40)⟩,Z2674⟩,⟨⟨Z551,Z3861,Z551,Z551⟩,⟨Z1413,(R (R Z4970 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2197,Z6534,Z2197,Z2197⟩,(R u49 Z2907 49)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4118 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z5072,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2319 109),(R (R Z7176 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3074 u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z900,Z4132,Z900,Z900⟩,⟨(R u29 Z1566 29),Z5110,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7233 u24 24) u88 88),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z164,Z3324,Z164,Z164⟩,⟨Z1039,Z4534,Z1039,Z1039⟩,⟨(R u40 Z1819 40),Z5373,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2530 49),(R (R Z7680 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z328,Z3619,Z328,Z328⟩,⟨Z1322,Z4898,Z1322,Z1322⟩,⟨(R u40 (R u39 Z1987 39) 40),Z5839,(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,Z2679⟩,⟨⟨Z558,Z3880,Z558,Z558⟩,⟨Z1422,(R (R Z4976 u12 12) u76 76),Z1422,Z1422⟩,⟨Z2210,Z6574,Z2210,Z2210⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3092,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,Z4236,Z936,Z936⟩,⟨(R (R Z1627 u16 16) u24 24),Z5189,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2382,(R (R Z7502 u24 24) u88 88),Z2382,Z2382⟩⟩,⟨⟨(R Z193 u76 76),Z3413,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1113,Z4612,Z1113,Z1113⟩,⟨(R u40 Z1835 40),Z5426,(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u49 Z2578 49)⟩,⟨⟨(R u40 Z360 40),Z3708,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1348,(R (R Z4918 u12 12) u76 76),Z1348,Z1348⟩,⟨(R u40 Z2049 40),(R (R Z6054 u24 24) u88 88),(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u126 Z2768 126)⟩,⟨⟨(R Z693 u16 16),Z4034,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1460 u76 76),(R (R Z4996 u12 12) u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2233,(R (R Z6819 u24 24) u88 88),Z2233,Z2233⟩,(R u126 Z2984 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3232 u64 64),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z982,Z4350,Z982,Z982⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5254,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2433 u103 103),(R (R Z7567 u24 24) u88 88),(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z270,Z3489,Z270,Z270⟩,⟨Z1148,(R (R Z4735 u12 12) u76 76),Z1148,Z1148⟩,⟨(R Z1867 u104 104),Z5578,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u113 Z2616 113)⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,⟨Z1376,(R (R Z4937 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2149,Z6350,Z2149,Z2149⟩,(R u39 Z2797 39)⟩,⟨⟨(R u80 Z757 80),(R (R Z4079 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1485 93),(R (R Z5016 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2256,(R (R Z6947 u24 24) u88 88),Z2256,Z2256⟩,Z3009⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u128 Z3299 128),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1009,Z4455,Z1009,Z1009⟩,⟨Z1761,Z5303,Z1761,Z1761⟩,⟨(R u113 Z2512 113),(R (R Z7640 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z294,Z3566,Z294,Z294⟩,⟨Z1254,Z4783,Z1254,Z1254⟩,⟨Z1957,Z5734,Z1957,Z1957⟩,Z2661⟩,⟨⟨(R Z506 u76 76),Z3823,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1400,(R (R Z4957 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2180,(R (R Z6470 u24 24) u88 88),Z2180,Z2180⟩,(R u40 Z2843 40)⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R Z4102 u12 12) u76 76),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u93 Z1527 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2294 u76 76),Z7092,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3079 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z920,Z4156,Z920,Z920⟩,⟨(R u93 Z1580 93),Z5152,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2336 45),(R (R Z7320 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z173,Z3328,Z173,Z173⟩,⟨(R u29 Z1044 29),Z4550,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1823 40),Z5383,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2550 113),Z7735,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z334,Z3635,Z334,Z334⟩,⟨Z1330,(R (R Z4905 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u40 (R u39 Z2033 39) 40),Z5859,(R u40 (R u39 Z2033 39) 40),(R u40 (R u39 Z2033 39) 40)⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z562 u76 76),Z3884,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1431,(R (R Z4981 u12 12) u76 76),Z1431,Z1431⟩,⟨Z2218,Z6630,Z2218,Z2218⟩,Z2949⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 Z3097 128),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,Z4274,Z958,Z958⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5202,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2386 45),(R (R Z7507 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3430,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1119 u24 24),Z4692,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1846,Z5458,Z1846,Z1846⟩,(R u49 Z2588 49)⟩,⟨⟨(R u80 Z381 80),Z3722,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1353,(R (R Z4923 u12 12) u76 76),Z1353,Z1353⟩,⟨(R u45 Z2089 45),Z6078,(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z2773⟩,⟨⟨(R u80 Z709 80),(R (R Z4051 u12 12) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R Z1465 u76 76),(R (R Z5001 u12 12) u76 76),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2238,(R (R Z6825 u24 24) u88 88),Z2238,Z2238⟩,(R u126 Z2989 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3237,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z986,Z4368,Z986,Z986⟩,⟨Z1712,Z5265,Z1712,Z1712⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R Z7573 u24 24) u88 88),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨Z281,Z3498,Z281,Z281⟩,⟨(R Z1172 u24 24),(R (R Z4739 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1871,Z5642,Z1871,Z1871⟩,Z2639⟩,⟨⟨Z476,Z3762,Z476,Z476⟩,⟨Z1383,(R (R Z4942 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2156,Z6406,Z2156,Z2156⟩,Z2820⟩,⟨⟨Z776,(R (R Z4084 u12 12) u76 76),Z776,Z776⟩,⟨(R u93 Z1490 93),(R (R Z5022 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2266 u12 12),(R (R Z6977 u24 24) u88 88),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3028⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u128 (R u126 Z3303 126) 128),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,Z4474,Z1018,Z1018⟩,⟨(R u39 Z1770 39),Z5309,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2516 113),(R (R Z7648 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z298,Z3587,Z298,Z298⟩,⟨(R u93 Z1281 93),Z4806,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1969,Z5744,Z1969,Z1969⟩,Z2667⟩,⟨⟨(R Z511 u76 76),Z3847,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1406,(R (R Z4962 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2184,(R (R Z6486 u24 24) u88 88),Z2184,Z2184⟩,Z2867⟩,⟨⟨(R u80 (R Z829 u76 76) 80),(R (R Z4106 u12 12) u76 76),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u93 Z1532 93),(R (R Z5048 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2302 45),(R (R Z7111 u24 24) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3084 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,Z4176,Z926,Z926⟩,⟨(R u93 Z1590 93),Z5160,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7341 u24 24) u88 88),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z180,Z3339,Z180,Z180⟩,⟨(R u93 Z1082 93),Z4575,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1827,Z5405,Z1827,Z1827⟩,⟨(R u113 Z2554 113),Z7748,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3642,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1337,(R (R Z4909 u12 12) u76 76),Z1337,Z1337⟩,⟨(R u40 (R u39 Z2037 39) 40),(R (R Z5907 u24 24) u88 88),(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,(R u113 Z2726 113)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z3974 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1441,(R (R Z4986 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2222,(R (R Z6736 u24 24) u88 88),Z2222,Z2222⟩,(R Z2969 u62 62)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u45 (R u29 Z3124 29) 45),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z967,Z4299,Z967,Z967⟩,⟨(R u80 Z1644 80),Z5212,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7515,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z244,Z3455,Z244,Z244⟩,⟨Z1139,Z4706,Z1139,Z1139⟩,⟨Z1853,Z5526,Z1853,Z1853⟩,(R u113 Z2602 113)⟩,⟨⟨Z406,Z3729,Z406,Z406⟩,⟨Z1357,(R (R Z4927 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u109 Z2116 109),Z6134,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u126 Z2777 126)⟩,⟨⟨Z722,(R (R Z4062 u12 12) u76 76),Z722,Z722⟩,⟨(R u29 Z1472 29),(R (R Z5006 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2242,Z6839,Z2242,Z2242⟩,Z2996⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3263 u125 125),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z992,Z4404,Z992,Z992⟩,⟨Z1736,Z5276,Z1736,Z1736⟩,⟨(R u49 Z2492 49),Z7581,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z286,Z3527,Z286,Z286⟩,⟨Z1191,(R (R Z4744 u12 12) u76 76),Z1191,Z1191⟩,⟨Z1924,Z5668,Z1924,Z1924⟩,Z2648⟩,⟨⟨(R Z485 u12 12),Z3767,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1389,(R (R Z4948 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2160,Z6426,Z2160,Z2160⟩,(R Z2834 u103 103)⟩,⟨⟨(R u80 Z811 80),(R (R Z4093 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1496 93),(R (R Z5026 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2270,Z7017,Z2270,Z2270⟩,Z3034⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u128 Z3307 128),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1025,Z4498,Z1025,Z1025⟩,⟨Z1801,Z5343,Z1801,Z1801⟩,⟨(R u113 Z2521 113),(R (R Z7668 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3595,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1293 93),Z4859,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1974 u104 104),Z5754,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2671⟩,⟨⟨(R Z534 u12 12),Z3857,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1410,(R (R Z4967 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2188,Z6519,Z2188,Z2188⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4111 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5055 u12 12) u76 76),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2315 109),Z7128,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3088,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z931,Z4206,Z931,Z931⟩,⟨(R u93 Z1594 93),Z5177,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2362 109),Z7494,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z189 u76 76),Z3357,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1095,Z4604,Z1095,Z1095⟩,⟨(R u40 Z1831 40),Z5411,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u113 Z2558 113)⟩,⟨⟨(R Z352 u103 103),Z3651,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1344,(R (R Z4914 u12 12) u76 76),Z1344,Z1344⟩,⟨(R u40 Z2044 40),Z6006,(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z2747⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3986,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1450,(R (R Z4991 u12 12) u76 76),Z1450,Z1450⟩,⟨Z2229,Z6799,Z2229,Z2229⟩,Z2976⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 (R u126 Z3198 126) 128),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,Z4328,Z971,Z971⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5248,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2411 109),Z7529,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z262,Z3462,Z262,Z262⟩,⟨(R Z1144 u88 88),Z4718,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1860,Z5554,Z1860,Z1860⟩,(R u113 Z2612 113)⟩,⟨⟨(R u65 Z441 65),Z3735,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1368,(R (R Z4932 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2133,Z6258,Z2133,Z2133⟩,Z2783⟩,⟨⟨(R Z747 u16 16),(R (R Z4071 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1476 29),(R (R Z5011 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2248,Z6850,Z2248,Z2248⟩,Z3004⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u128 (R u126 Z3294 126) 128),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z999,Z4434,Z999,Z999⟩,⟨Z1755,Z5295,Z1755,Z1755⟩,⟨(R u113 Z2508 113),(R (R Z7636 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z290,Z3538,Z290,Z290⟩,⟨(R Z1197 u88 88),(R (R Z4748 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z1937 40),Z5699,(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2652⟩,⟨⟨Z502,Z3794,Z502,Z502⟩,⟨Z1393,(R (R Z4953 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2176,(R (R Z6451 u24 24) u88 88),Z2176,Z2176⟩,(R Z2838 u103 103)⟩,⟨⟨(R u80 Z818 80),(R (R Z4098 u12 12) u76 76),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u29 Z1503 29),(R (R Z5038 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2282,Z7082,Z2282,Z2282⟩,Z3041⟩⟩,⟨⟨⟨Z141,Z3318,Z141,Z141⟩,⟨Z1035,Z4512,Z1035,Z1035⟩,⟨(R Z1814 u103 103),Z5358,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2525 49),(R (R Z7674 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u39 Z316 39),Z3615,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1310,Z4865,Z1310,Z1310⟩,⟨(R u40 (R u39 Z1980 39) 40),Z5783,(R u40 (R u39 Z1980 39) 40),(R u40 (R u39 Z1980 39) 40)⟩,Z2675⟩,⟨⟨Z554,Z3864,Z554,Z554⟩,⟨Z1414,(R (R Z4972 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2198,Z6541,Z2198,Z2198⟩,Z2916⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4119 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),Z5079,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2321 109),(R (R Z7203 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3066⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32972 ok32972)
