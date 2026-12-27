import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s39218 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523751489) (lf 738671705970737172) (lf 57349)) (node (lf 1384489) (lf 1144021520621748288) (lf 1384489) (lf 1384489)) (node (lf 106115624304824) (lf 9298077839840896450600) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892547) (lf 828747553654112278) (lf 1892547) (lf 1892547))) (node (node (lf 1188989884648439812) (lf 3391789) (lf 9076689887159191650340) (lf 1188989884648439812)) (node (lf 1062952877763674276) (lf 98967321215016) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5167996941) (lf 9298122879135705120814) (lf 5167996941) (lf 5167996941)) (node (lf 1925227) (lf 10402529328) (lf 1925227) (lf 1925227))) (node (node (lf 3422724115) (lf 3539291) (lf 8560262136579375169606) (lf 3422724115)) (node (lf 101716973740197) (lf 131954281152576) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237781) (lf 1144046255204073550) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946281) (lf 1098997066737025112) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14832345229) (lf 15033720928) (lf 14832345229) (lf 14832345229)) (node (lf 105565532897460) (lf 9371954881531346681884) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056415) (lf 1044920335097200652) (lf 2056415) (lf 2056415)) (node (lf 140204310421687) (lf 8707691939896383438856) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1204363) (lf 3350935) (lf 6789140491931134230550) (lf 1204363)) (node (lf 57727112224777) (lf 1144026468625399884) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736550504854519879) (lf 8264925065921484406828) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 958565) (lf 1107970730551590934) (lf 958565) (lf 958565))) (node (node (lf 2885804043) (lf 3359031) (lf 972868784883105830) (lf 2885804043)) (node (lf 131403384971431) (lf 109962706092076) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523139599) (lf 8855301946572114755638) (lf 44535523139599) (lf 44535523139599)) (node (lf 110016382146554406048989228) (lf 1130512370469748792) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339626117) (lf 3195245) (lf 9076861061328427384936) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 138552156323916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215052822) (lf 1130480481410842632) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129454063665) (lf 1108015258624950299) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1843359) (lf 1080971123422527516) (lf 1843359) (lf 1843359)) (node (lf 1466539) (lf 9298077834343338311710) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 1130494775464869902) (lf 6241755165) (lf 6241755165)) (node (lf 974937) (lf 9076842994153359736840) (lf 974937) (lf 974937)))) (node (node (node (lf 303109) (lf 3211535) (lf 1062931982679932950) (lf 303109)) (node (lf 828755251310133384) (lf 92369446043676) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 4899528713) (lf 9298077842039919706156) (lf 4899528713) (lf 4899528713)) (node (lf 7449927719) (lf 1044925283906158628) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887797121271134789636) (lf 3195205) (lf 9076861025044543668262) (lf 9887797121271134789636)) (node (lf 35737416605737) (lf 117659421818926) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192783) (lf 9298113881832055013440) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167116) (lf 138001997496390) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10256777031044682629126) (lf 3391869) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107957927) (lf 139652339056726) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 85221278613512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 7305586267904576503816) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99517413531813) (lf 1080956277062172707) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389107741) (lf 7527055300772736909352) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 1130534357884059662) (lf 8523604055) (lf 8523604055)) (node (lf 1024123) (lf 828739302619283468) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2617434119) (lf 3473695) (lf 1044925280483147812) (lf 2617434119)) (node (lf 26941055131661) (lf 94568603549726) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906183) (lf 7527172397661583638574) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584161865) (lf 1044926383417786406) (lf 7584161865) (lf 7584161865))) (node (node (lf 9961593105863866925062) (lf 3539279) (lf 1108015258624950320) (lf 9961593105863866925062)) (node (lf 8929043885775664726162) (lf 105565330604086) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 1144024264971239496) (lf 16309215443) (lf 16309215443)) (node (lf 110621361578709332567638062) (lf 127553751547984) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 237595) (lf 13087653934) (lf 237595) (lf 237595)) (node (lf 9076653868811560468630) (lf 8264916049926136627228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311374647496) (lf 698139315498287116) (lf 119311374647496) (lf 119311374647496)) (node (lf 1135041812513980596) (lf 7969741112153366380552) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 88859811120685952419553314) (lf 95668451000366) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8523341871) (lf 8265006128515753967656) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095064) (lf 137998642053140) (lf 123709958095064) (lf 123709958095064)) (node (lf 2089087) (lf 8781388847497343172622) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 155655) (lf 1024065) (lf 9076536755975767752724) (lf 155655)) (node (lf 57727112241189) (lf 109964249645128) (lf 57727112241189) (lf 57727112241189)) (node (lf 5704884297) (lf 1080956277062484008) (lf 5704884297) (lf 5704884297)) (node (lf 1925283) (lf 1130512368188047382) (lf 1925283) (lf 1925283))) (node (node (lf 1188989886728839172) (lf 3522863) (lf 1071946878650286116) (lf 1188989886728839172)) (node (lf 1433647) (lf 112161460944936) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 7379562419573154644020) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 138003205521456) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 3514795) (lf 1044953867785797712) (lf 12013707411)) (node (lf 103916265447589) (lf 13422411848) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406036) (lf 9298240000213807661152) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913489) (lf 1062977065811017832) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302559) (lf 16912769148) (lf 1302559) (lf 1302559)) (node (lf 516147) (lf 8264898036627138740254) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 1071941932861472780) (lf 1728667) (lf 1728667)) (node (lf 140204310192311) (lf 8707754990291166740488) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1597587) (lf 3547567) (lf 8560027923010472411158) (lf 1597587)) (node (lf 57728185999369) (lf 138551552344142) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027736550504854511622) (lf 9371756731943835041836) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16443580645) (lf 137999715532836) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3277113) (lf 828753596270444582) (lf 13624254603)) (node (lf 855780147877691534) (lf 117659287601196) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61029271347279) (lf 9371954895824997842998) (lf 61029271347279) (lf 61029271347279)) (node (lf 132507057873069) (lf 1130522266074546232) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 954848892909928580) (lf 3162479) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638441930775) (lf 15033172046) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110881991) (lf 1130484879457419272) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507124990184) (lf 1099009161364930670) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 123158188507292) (lf 107212987547678) (lf 123158188507292) (lf 123158188507292)) (node (lf 2056363) (lf 9371954882630858309662) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 1130504671069667342) (lf 16980386013) (lf 16980386013)) (node (lf 7986683961) (lf 6789077436038792790028) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 10000375941) (lf 3277077) (lf 6789149506826970382372) (lf 10000375941)) (node (lf 1044936279962452104) (lf 100066027552796) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57730333745223) (lf 9371954890327439704108) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214782563847118569510) (lf 1098968479434702884) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 13758472325) (lf 3342661) (lf 1098979471933243440) (lf 13758472325)) (node (lf 11216124826914795126824) (lf 139649654702126) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12396716465226540220488) (lf 9371954901322555981888) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 9298226494919463764140) (lf 1130531063107223622) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118208171532435) (lf 3383707) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802505339063) (lf 138554572243056) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288983) (lf 1044920334828765192) (lf 6510288983) (lf 6510288983)) (node (lf 8389566549) (lf 738665108900970504) (lf 8389566549) (lf 8389566549))) (node (node (lf 125906229469349) (lf 878297596391964716) (lf 125906229469349) (lf 125906229469349)) (node (lf 12685058221) (lf 9371729708147047514152) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 1130538755930636302) (lf 15101321431) (lf 15101321431)) (node (lf 2072827) (lf 9076861010750892507148) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 1107975676205858852) (lf 10134560903)) (node (lf 33538393350157) (lf 105563719991326) (lf 33538393350157) (lf 33538393350157)) (node (lf 127557845983430) (lf 8855337970971087274030) (lf 127557845983430) (lf 127557845983430)) (node (lf 132506789404841) (lf 1071947981182058534) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11745222795) (lf 3342673) (lf 8781541992974418231352) (lf 11745222795)) (node (lf 29140480991253) (lf 116560447045686) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704933397) (lf 8855392030659290234956) (lf 5704933397) (lf 5704933397)) (node (lf 140203907735783) (lf 130852286480464) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269907) (lf 13087801408) (lf 1269907) (lf 1269907)) (node (lf 4362543159) (lf 9371729701549977747484) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 747682759690207244) (lf 761931) (lf 761931)) (node (lf 2023543) (lf 9076545756577952743432) (lf 2023543) (lf 2023543))) (node (node (lf 100617059377319) (lf 1144021519413788718) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114341567) (lf 900812289685913640) (lf 17114341567) (lf 17114341567)) (node (lf 827427) (lf 1130533258775068692) (lf 827427) (lf 827427)) (node (lf 1148555360443678942) (lf 747675608838094862) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1138821) (lf 794689) (lf 8707691946493453205524) (lf 1138821)) (node (lf 31338833174537) (lf 1144024269602144328) (lf 31338833174537) (lf 31338833174537)) (node (lf 1459212463857270788) (lf 9298113868637915480104) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1876069) (lf 1044920335768289302) (lf 1876069) (lf 1876069))) (node (node (lf 13490004101) (lf 3309873) (lf 8781623046772594769956) (lf 13490004101)) (node (lf 26941189316623) (lf 123156577386536) (lf 26941189316623) (lf 26941189316623)) (node (lf 129757137707210) (lf 8855301945472603127860) (lf 129757137707210) (lf 129757137707210)) (node (lf 1941613) (lf 138004547862576) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3342691) (lf 1062977062656868432) (lf 1220629)) (node (lf 134702591025317) (lf 131954818023496) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 90170356359204) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856716849) (lf 1099005862830047336) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10551960982613777399822) (lf 878294296783290396) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548467) (lf 783713201815928862) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 1107970729880502284) (lf 1810525) (lf 1810525)) (node (lf 1112522164304265398) (lf 972852292208951304) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409359877) (lf 3260681) (lf 828744798566744086) (lf 1409359877)) (node (lf 128104447402149) (lf 1080987068958376032) (lf 128104447402149) (lf 128104447402149)) (node (lf 963880284776317062) (lf 7896071249239915102252) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 891802894427799588) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 3473723) (lf 7969885243834116915238) (lf 1155085)) (node (lf 1071961176664227982) (lf 139649520484396) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100949364644900102929465414) (lf 9371846814931498893376) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057823949) (lf 1130533261190987832) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 954862087519248516) (lf 3342703) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 30239992635415) (lf 117661971955796) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 747682759421771784) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175169768) (lf 1130538762775740532) (lf 16175169768) (lf 16175169768))) (node (node (lf 1351843) (lf 878296496611885096) (lf 1351843) (lf 1351843)) (node (lf 4362575925) (lf 7527046293573482151976) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 137998239399950) (lf 16980353229) (lf 16980353229)) (node (lf 7852597337) (lf 7305649320498383061004) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1105927) (lf 3391773) (lf 8560036937906308562980) (lf 1105927)) (node (lf 11745468587) (lf 10469621788) (lf 11745468587) (lf 11745468587)) (node (lf 7047094345) (lf 819750794927980590) (lf 7047094345) (lf 7047094345)) (node (lf 15638257831) (lf 828753601303609382) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835717) (lf 3260743) (lf 1044943972181000240) (lf 112711552835717)) (node (lf 3691421747) (lf 112162266251316) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 918844280381472840) (lf 1728595) (lf 1728595)) (node (lf 69826572574799) (lf 1130534361642156102) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 118209782145159) (lf 10940022812) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968418983) (lf 7084261378811794538524) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288969) (lf 1071941932593037320) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576213) (lf 7969732104954111623176) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8412526040113757855906) (lf 918841537910636588) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9298023808193998979228) (lf 8264952085320225423400) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 14967038111) (lf 1130494775867523092) (lf 14967038111) (lf 14967038111)) (node (lf 2072701) (lf 6125057700878335901710) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208351879) (lf 3162407) (lf 8707691955289546227748) (lf 11208351879)) (node (lf 90673421238059478307651596) (lf 116558836432926) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 8855355985369596788782) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 1107976778201088038) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 783713206178758790) (lf 3424599) (lf 9003074058645175894072) (lf 783713206178758790)) (node (lf 64325255864357) (lf 138550679928886) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610133) (lf 9371954907919625748556) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203773452463) (lf 135250333057104) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51129237020685) (lf 13691543628) (lf 51129237020685) (lf 51129237020685)) (node (lf 3825639465) (lf 7896071240443822080028) (lf 3825639465) (lf 3825639465)) (node (lf 104576584825608356753915930) (lf 828747552983023628) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800631) (lf 972852292208689160) (lf 8523800631) (lf 8523800631))) (node (node (lf 100617059360903) (lf 900827140743299136) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819226783) (lf 8855337967672552390696) (lf 12819226783) (lf 12819226783)) (node (lf 13060808272824844976162) (lf 1130537656821645332) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 9408965512754617893054) (lf 8781478919489890746382) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 9002983966861419020308) (lf 1138823)) (node (lf 26940786647049) (lf 1008918479804039244) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 9372026945722454507560) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1071941933532561430) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3391797) (lf 9076861023945032040484) (lf 1138699)) (node (lf 25841409253391) (lf 95669054717996) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097464460) (lf 9298167918430513791028) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930605) (lf 138005084799024) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10182836931262867980292) (lf 3228009) (lf 1108015258624950352) (lf 10182836931262867980292)) (node (lf 6936804533563976614036) (lf 116561923440716) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65427317907527) (lf 129752774959212) (lf 65427317907527) (lf 65427317907527)) (node (lf 7584194609) (lf 1071986464089030764) (lf 7584194609) (lf 7584194609))) (node (node (lf 8191210140077751713934) (lf 878307490923020316) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564851) (lf 8855256897381701435422) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 1130485979371716622) (lf 6510321693) (lf 6510321693)) (node (lf 7986913385) (lf 1098953083654373384) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2483134469) (lf 3195149) (lf 828744800177422358) (lf 2483134469)) (node (lf 101716168319113) (lf 1144046257687216240) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 8855337969871575646252) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 90168208523300) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217805837) (lf 3375425) (lf 1062940778772955174) (lf 42334217805837)) (node (lf 62125695688749) (lf 109962840309806) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750412365) (lf 1135012667535769664) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057627309) (lf 1130537659237564472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832446984211) (lf 3424633) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104730989123407855654) (lf 139652204838996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191327264458147414166) (lf 828747552714588168) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662547) (lf 639585919246123016) (lf 16443662547) (lf 16443662547))) (node (node (lf 1351717) (lf 918826688060915747) (lf 1351717) (lf 1351717)) (node (lf 4094074909) (lf 9297933724652820332584) (lf 4094074909) (lf 4094074909)) (node (lf 6510338127) (lf 1130531059349127182) (lf 6510338127) (lf 6510338127)) (node (lf 860217) (lf 8781388846397831544844) (lf 860217) (lf 860217)))) (node (node (node (lf 4764803079) (lf 3522845) (lf 828752495148138532) (lf 4764803079)) (node (lf 15772016811) (lf 131951865233436) (lf 15772016811) (lf 15772016811)) (node (lf 7047028745) (lf 7896071250339426730030) (lf 7047028745) (lf 7047028745)) (node (lf 16577781959) (lf 91269867634726) (lf 16577781959) (lf 16577781959))) (node (node (lf 43432789794827) (lf 3457357) (lf 130849266335792) (lf 43432789794827)) (node (lf 16308936883) (lf 123157382692916) (lf 16308936883) (lf 16308936883)) (node (lf 5839151123) (lf 9371864833728054919240) (lf 5839151123) (lf 5839151123)) (node (lf 69826438291535) (lf 1130538759688732742) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 963870385950048390) (lf 13087604776) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 7527028272577902870556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509769) (lf 1107970729612066824) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664461493) (lf 747672308155727880) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1368103) (lf 878307492130979886) (lf 1368103) (lf 1368103)) (node (lf 4362592287) (lf 8264961092519480180776) (lf 4362592287) (lf 4362592287)) (node (lf 6510288977) (lf 1130504671472320532) (lf 6510288977) (lf 6510288977)) (node (lf 1139548161054703804) (lf 738668409583337486) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 8560181053094384680996) (lf 13356032135)) (node (lf 103915460010125) (lf 138549069316126) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 1135002771931119662) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 101163324604464) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155209) (lf 3391835) (lf 1062958370958999622) (lf 1155209)) (node (lf 93091568025198314593337380) (lf 12885540928) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632852) (lf 1080980466318344270) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144046262788374702) (lf 1062968269717995608) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 85837127663780156267462668) (lf 14228414548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101717107974313) (lf 9298077833243826683932) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056413) (lf 85221547048972) (lf 2056413) (lf 2056413)) (node (lf 65428660084791) (lf 1107960283043069960) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 8486322024707362447522) (lf 1080969474624847936) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362543153) (lf 7822338313941447966760) (lf 4362543153) (lf 4362543153)) (node (lf 1876163) (lf 747682760361295894) (lf 1876163) (lf 1876163)) (node (lf 8523849793) (lf 1071934784022380558) (lf 8523849793) (lf 8523849793)))))) (node (node (node (node (node (lf 90117) (lf 8523620417) (lf 7305649324896429572116) (lf 90117)) (node (lf 26940786663461) (lf 918844280247222307) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630403) (lf 9371864816135868874792) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 828744803063103510) (lf 1892515) (lf 1892515))) (node (node (lf 9740205152082650513412) (lf 3457325) (lf 972867685371740196) (lf 9740205152082650513412)) (node (lf 1062944631225090188) (lf 100066832859176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6241787981) (lf 9371954891426951331886) (lf 6241787981) (lf 6241787981)) (node (lf 7449976939) (lf 16844980272) (lf 7449976939) (lf 7449976939))) (node (node (lf 5570207763) (lf 3318163) (lf 9002983994349209714758) (lf 5570207763)) (node (lf 101716973740181) (lf 138551351017536) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771093) (lf 1144052852273938510) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946257) (lf 1130537661385048152) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 103914386137229) (lf 15033983072) (lf 103914386137229) (lf 103914386137229)) (node (lf 101717040857256) (lf 6420223629252828135454) (lf 101717040857256) (lf 101717040857256)) (node (lf 1826971) (lf 1130531059214909452) (lf 1826971) (lf 1826971)) (node (lf 135805995245751) (lf 891787498379329544) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1335435) (lf 3449251) (lf 7305649325995941199894) (lf 1335435)) (node (lf 31339370061833) (lf 116561319460942) (lf 31339370061833) (lf 31339370061833)) (node (lf 12027664488512367419398) (lf 7084360466799689891884) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 7852564517) (lf 1130538756467507222) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033287691) (lf 3408183) (lf 1044926379994775590) (lf 5033287691)) (node (lf 131403384971407) (lf 112161729380396) (lf 131403384971407) (lf 131403384971407)) (node (lf 52232238784583) (lf 900819986267308086) (lf 52232238784583) (lf 52232238784583)) (node (lf 110016824881924623227781164) (lf 101165472284728) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 117110136348821) (lf 3244397) (lf 9076870068527682142312) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 139651667968076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 698136016694919176) (lf 119311441748167) (lf 119311441748167)) (node (lf 7583965233) (lf 1108015261108060268) (lf 7583965233) (lf 7583965233))) (node (node (lf 1581213) (lf 1144021518205829148) (lf 1581213) (lf 1581213)) (node (lf 1466523) (lf 963857187447881758) (lf 1466523) (lf 1466523)) (node (lf 8389369885) (lf 85221681004558) (lf 8389369885) (lf 8389369885)) (node (lf 974905) (lf 9076861008551869251592) (lf 974905) (lf 974905)))) (node (node (node (lf 9463472261) (lf 3244303) (lf 1107967979624726550) (lf 9463472261)) (node (lf 1044936279962468516) (lf 94568469331996) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933703852103) (lf 9371864818334892130348) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798663) (lf 1044925281758674980) (lf 7986798663) (lf 7986798663))) (node (node (lf 11610988683) (lf 3227973) (lf 101160438923312) (lf 11610988683)) (node (lf 62125695672361) (lf 123156980039726) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750395977) (lf 9298122889031309770816) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167084) (lf 972886381565771846) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10256777044238822162438) (lf 3416479) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802102669491) (lf 131956428636256) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 137997836746760) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 8707538817509052563464) (lf 2007157) (lf 2007157))) (node (node (lf 95119098552453) (lf 1135014319756378152) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559221) (lf 783718699374067752) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 1098963530759962638) (lf 6376054815) (lf 6376054815)) (node (lf 1040507) (lf 891789697402585100) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4764917767) (lf 3490079) (lf 1062939679261065252) (lf 4764917767)) (node (lf 33538393350181) (lf 95668115193886) (lf 33538393350181) (lf 33538393350181)) (node (lf 119310502125705) (lf 900815588220796974) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047028777) (lf 1130531060959739942) (lf 7047028777) (lf 7047028777))) (node (node (lf 9961593105864873598986) (lf 3178833) (lf 891813886658396216) (lf 9961593105864873598986)) (node (lf 1482805) (lf 109963377180726) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 9298167929425630068808) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332299202606) (lf 138004279394384) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 253979) (lf 12080021539) (lf 253979) (lf 253979)) (node (lf 1515577) (lf 7084333436405832597532) (lf 1515577) (lf 1515577)) (node (lf 123159866687688) (lf 1130484879725854732) (lf 123159866687688) (lf 123159866687688)) (node (lf 1135041812513849524) (lf 8560036922513145774088) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 88859811084653856798556166) (lf 107214061289518) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8523341855) (lf 9298023796645367906344) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 1044920335634071572) (lf 843877) (lf 843877)) (node (lf 8523800687) (lf 9002749776382260445198) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 155659) (lf 8389402689) (lf 7305739396888977145876) (lf 155659)) (node (lf 31339370061863) (lf 963880277192015907) (lf 31339370061863) (lf 31339370061863)) (node (lf 6778691661) (lf 1134999473396236328) (lf 6778691661) (lf 6778691661)) (node (lf 1990851) (lf 85222218137622) (lf 1990851) (lf 1990851))) (node (node (lf 11342520455) (lf 3178801) (lf 1098968476817162276) (lf 11342520455)) (node (lf 26941189349415) (lf 11274928168) (lf 26941189349415) (lf 26941189349415)) (node (lf 7315496973) (lf 864790089736650804) (lf 7315496973) (lf 7315496973)) (node (lf 16040943819) (lf 127553751547952) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161191059) (lf 3162467) (lf 1062968266563715152) (lf 14161191059)) (node (lf 103916265447573) (lf 116561655005256) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653364884) (lf 9372081019704308629600) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856913457) (lf 1130533264412213352) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 34636696838159) (lf 16913031292) (lf 34636696838159) (lf 34636696838159)) (node (lf 417835) (lf 7527046288075924013086) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 1130534357749841932) (lf 2056395) (lf 2056395)) (node (lf 1144050111280365782) (lf 8781541966586139164680) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 7158066364012550996100) (lf 3178761) (lf 747680004737122326) (lf 7158066364012550996100)) (node (lf 89464347826474012186542088) (lf 139651063988302) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 118210990497927) (lf 7527091331768779194412) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 828752501791981604) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3309881) (lf 8560118003799113007142) (lf 11476787339)) (node (lf 1071961176664260774) (lf 123156845821996) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 52232238784527) (lf 900825483825446976) (lf 52232238784527) (lf 52232238784527)) (node (lf 139104127639757) (lf 1044936279022436408) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954862087519248530) (lf 3244399) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 31339772698647) (lf 16107044942) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 698140414741495816) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507124990184) (lf 1130537662861443182) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 303139) (lf 1135014319085289502) (lf 303139) (lf 303139)) (node (lf 2056347) (lf 6420241649148895789096) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 891797947900542990) (lf 15101304989) (lf 15101304989)) (node (lf 958569) (lf 6125057699778824273932) (lf 958569) (lf 958569)))) (node (node (node (lf 11074117765) (lf 3162391) (lf 7305658340891777351716) (lf 11074117765)) (node (lf 1400875) (lf 105563585773596) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 9372026947921477763116) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 1107975678689460260) (lf 16040927463) (lf 16040927463))) (node (node (lf 11611119757) (lf 3162439) (lf 1107986671322202160) (lf 11611119757)) (node (lf 11216124835161333678124) (lf 100067638165556) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12396716473473078771788) (lf 9298239982621621616704) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 9298240007367613317292) (lf 1062958374113345606) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118209782145171) (lf 3408255) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 139654083887216) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 1130531058946473992) (lf 5973401673) (lf 5973401673)) (node (lf 8389566517) (lf 6789140484234552836104) (lf 8389566517) (lf 8389566517))) (node (node (lf 99517413499013) (lf 878300894926897196) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091061) (lf 7379508369780556333096) (lf 16980091061) (lf 16980091061)) (node (lf 17114603743) (lf 698140415546802196) (lf 17114603743) (lf 17114603743)) (node (lf 2089211) (lf 6051198666989325418510) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 7305739405685070168100) (lf 11208302727)) (node (lf 59926672416781) (lf 109961766567966) (lf 59926672416781) (lf 59926672416781)) (node (lf 118760746303624) (lf 9371846805035894243374) (lf 118760746303624) (lf 118760746303624)) (node (lf 128108608430249) (lf 1130534359494672422) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671480967) (lf 3375445) (lf 972878680488017976) (lf 10671480967)) (node (lf 64324987412517) (lf 117659958689846) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158293) (lf 8855401037858544992332) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192058031) (lf 138004682096720) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269899) (lf 13422362659) (lf 1269899) (lf 1269899)) (node (lf 3825655849) (lf 7084360458003596869660) (lf 3825655849) (lf 3825655849)) (node (lf 1007709) (lf 1130494775330652172) (lf 1007709) (lf 1007709)) (node (lf 8523800691) (lf 828737101985349640) (lf 8523800691) (lf 8523800691))) (node (node (lf 96218610196615) (lf 918841538447507508) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819292335) (lf 7822320299542938452008) (lf 12819292335) (lf 12819292335)) (node (lf 876647) (lf 1071941933398343700) (lf 876647) (lf 876647)) (node (lf 1148555360443678910) (lf 78070694674446) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 9002839851673342902292) (lf 1204357)) (node (lf 57728185999399) (lf 112161125417036) (lf 57728185999399) (lf 57728185999399)) (node (lf 1459221259950292996) (lf 8265105207707556298792) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 7315726437) (lf 1130531059885998102) (lf 7315726437) (lf 7315726437))) (node (node (lf 110512261111941) (lf 3326257) (lf 9076770951952484466724) (lf 110512261111941)) (node (lf 61026184060967) (lf 131952670539816) (lf 61026184060967) (lf 61026184060967)) (node (lf 120960038027404) (lf 9298023803242437673012) (lf 120960038027404) (lf 120960038027404)) (node (lf 68727060930667) (lf 130852286480432) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 46731190509587) (lf 3539303) (lf 1071984262045827152) (lf 46731190509587)) (node (lf 134702591025301) (lf 138551887888456) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254295) (lf 10402881584) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129722695761) (lf 1130537662458789992) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86441664369572064459407374) (lf 783715955829489692) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548459) (lf 9371729702649489375262) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 1130538755796418572) (lf 6510321749) (lf 6510321749)) (node (lf 1144050110474928310) (lf 1044909887320621064) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 2483101701) (lf 3293449) (lf 972859988790083606) (lf 2483101701)) (node (lf 101716168335497) (lf 1135030262339436640) (lf 101716168335497) (lf 101716168335497)) (node (lf 1035937878814244998) (lf 8265006130714777223212) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 1130512369127571492) (lf 1892455) (lf 1892455))) (node (node (lf 24740957888523) (lf 3506491) (lf 8560181054193896308774) (lf 24740957888523)) (node (lf 8781505959233624260750) (lf 98967723868206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100948774286038799349235726) (lf 7896125303430559924288) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823917) (lf 1071957876786708536) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 123159530176596) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116164759) (lf 1130494775062216712) (lf 135804116164759) (lf 135804116164759)) (node (lf 1990771) (lf 7305541231908302716936) (lf 1990771) (lf 1990771))) (node (node (lf 1368227) (lf 783718705078321192) (lf 1368227) (lf 1368227)) (node (lf 4362575917) (lf 774711500119310376) (lf 4362575917) (lf 4362575917)) (node (lf 16980353181) (lf 972862741193359374) (lf 16980353181) (lf 16980353181)) (node (lf 7852597305) (lf 738667310071709708) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1006706695) (lf 3440925) (lf 8707610890496253411364) (lf 1006706695)) (node (lf 11611234443) (lf 116558702215196) (lf 11611234443) (lf 11611234443)) (node (lf 5436416009) (lf 7896026214343152943150) (lf 5436416009) (lf 5436416009)) (node (lf 16577847527) (lf 1130504672680280102) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980775231620) (lf 3293511) (lf 118753162035248) (lf 7527046286980775231620)) (node (lf 92487031301390908245950482) (lf 12080234548) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839167571) (lf 7822338331533634011208) (lf 5839167571) (lf 5839167571)) (node (lf 62129856700463) (lf 1098987171132375110) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 819742003734659206) (lf 10940039198) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322663) (lf 8264852999531353325596) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691792317210438565960) (lf 1130534357481406472) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104664576181) (lf 8560027915313891016712) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8412490009117514285188) (lf 1080971124496269356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564735) (lf 9297969753449839362088) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 85222083657748) (lf 17114587295) (lf 17114587295)) (node (lf 8389566573) (lf 738668407435853838) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13355835527) (lf 3211559) (lf 9002839860469435924516) (lf 13355835527)) (node (lf 90673421238057828838834188) (lf 117658348077086) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302231115) (lf 954858784151945262) (lf 5302231115) (lf 5302231115)) (node (lf 132506789159081) (lf 1130538757541249062) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9597722761) (lf 3490135) (lf 9076861034940148318264) (lf 9597722761)) (node (lf 64325255864341) (lf 139650191573046) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241820693) (lf 9298239989218691383372) (lf 6241820693) (lf 6241820693)) (node (lf 1144046262788374758) (lf 138005219033168) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10478020865789331144716) (lf 13691805772) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362543145) (lf 8855301932278463594524) (lf 4362543145) (lf 4362543145)) (node (lf 1827037) (lf 1130504670935449612) (lf 1827037) (lf 1827037)) (node (lf 7986667575) (lf 1044909887320358920) (lf 7986667575) (lf 7986667575))) (node (node (lf 127005875364007) (lf 918841539252813888) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325167) (lf 9298059825442386935848) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 1107970730417373204) (lf 1892581) (lf 1892581)) (node (lf 1040509) (lf 891790796914212878) (lf 1040509) (lf 1040509))))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 9076861015148939018260) (lf 1204359)) (node (lf 57727649128485) (lf 1080976073842098252) (lf 57727649128485) (lf 57727649128485)) (node (lf 47834058006599) (lf 9372080988917983051816) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852630117) (lf 1130534358420930582) (lf 7852630117) (lf 7852630117))) (node (node (lf 1006739467) (lf 3424565) (lf 9076870031144286797860) (lf 1006739467)) (node (lf 34637770711055) (lf 98967589650476) (lf 34637770711055) (lf 34637770711055)) (node (lf 129757137707148) (lf 9371954894725486215220) (lf 129757137707148) (lf 129757137707148)) (node (lf 62129722466349) (lf 135250333057072) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10182981059645083369476) (lf 3309929) (lf 1108016358136594512) (lf 10182981059645083369476)) (node (lf 9002857885867424759972) (lf 117661435084876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 130852286586990) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129722499121) (lf 1130534364192292972) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1302685) (lf 900805692213190684) (lf 1302685) (lf 1302685)) (node (lf 1564843) (lf 7896071241543333707806) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 738675560569667598) (lf 6241820749) (lf 6241820749)) (node (lf 7986913369) (lf 1107960283043332104) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 106501) (lf 3244301) (lf 8707691947592964833302) (lf 106501)) (node (lf 128105521160357) (lf 1144052854756982908) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436416071) (lf 9298059827641410191404) (lf 5436416071) (lf 5436416071)) (node (lf 7047274535) (lf 137999715794980) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887652997285959254020) (lf 3408193) (lf 1071947978161913894) (lf 9887652997285959254020)) (node (lf 35737416622121) (lf 112161863598126) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843434573) (lf 1144019866924728384) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127590605) (lf 1107986673805738040) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 30238650327047) (lf 3449251) (lf 30238650327047) (lf 30238650327047)) (node (lf 93696104730989123407855638) (lf 123159664394326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 1130504670667014152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662515) (lf 8707502788712033533960) (lf 16443662515) (lf 16443662515))) (node (node (lf 29140078370853) (lf 918841537642201128) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107765) (lf 6715398561528040243240) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 1062934733740933134) (lf 8523620447) (lf 8523620447)) (node (lf 729145) (lf 9076536751577721241612) (lf 729145) (lf 729145)))) (node (node (node (lf 1543626759) (lf 3359007) (lf 891802890870849572) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 138548935098396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 8265006131814288850990) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781927) (lf 137999850012710) (lf 16577781927) (lf 16577781927))) (node (node (lf 43433863667727) (lf 3359055) (lf 135247849717808) (lf 43433863667727)) (node (lf 12282388627) (lf 131953475846196) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 963880277192065096) (lf 14430150867) (lf 14430150867)) (node (lf 69826438094895) (lf 118757658394704) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 963870386419851398) (lf 11544059948) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653869361651925142) (lf 756690504540028956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622493385) (lf 1130538755527983112) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104664330421) (lf 6789149491433807593480) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 30239724216359) (lf 900827139535339566) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309039) (lf 7379562412976084877352) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 891797948303196180) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054572732) (lf 7969732108252646506510) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 7305658333200028598407) (lf 3326247) (lf 8707755005684329529380) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 139648580960286) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053954476615417994) (lf 1144009971320078382) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1049465172316979368) (lf 138001057775664) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9530605704) (lf 3440987) (lf 1071965570347958342) (lf 9530605704)) (node (lf 93091568025198314593337364) (lf 116561118134336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771155) (lf 1135024762163740750) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144046262788341934) (lf 1130533263338471512) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10537312397) (lf 14362632278) (lf 10537312397) (lf 10537312397)) (node (lf 106115288719529) (lf 9371864809538799108124) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810587) (lf 137998105182220) (lf 1810587) (lf 1810587)) (node (lf 69826975031351) (lf 7305739390291907379208) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8486285992611741450374) (lf 1080971125838446656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11806208975238779568176) (lf 7896125290236420390952) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876131) (lf 1130494776001740822) (lf 1876131) (lf 1876131)) (node (lf 1040497) (lf 1107963581578215438) (lf 1040497) (lf 1040497)))))) (node (node (node (node (node (lf 155653) (lf 1024113) (lf 738671708118220820) (lf 155653)) (node (lf 31338833174565) (lf 918844288233209928) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 963862685006020648) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1130504671606538262) (lf 1990891) (lf 1990891))) (node (node (lf 9740205152082650513412) (lf 3457327) (lf 1044925280483409956) (lf 9740205152082650513412)) (node (lf 1062952877763674252) (lf 105564391079976) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7315529805) (lf 9372080992216517935150) (lf 7315529805) (lf 7315529805)) (node (lf 109412288176133265261412394) (lf 118757658394672) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3422740499) (lf 3375457) (lf 9076843028238220197958) (lf 3422740499)) (node (lf 134702591025331) (lf 139650862661696) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098999269854716114) (lf 9298167936022699835476) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 62129856946225) (lf 1108004265991782488) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 121506572181645) (lf 16107462768) (lf 121506572181645) (lf 121506572181645)) (node (lf 105565532897448) (lf 7379454321087469649950) (lf 105565532897448) (lf 105565532897448)) (node (lf 1728715) (lf 1062934733606715404) (lf 1728715) (lf 1728715)) (node (lf 140204310323415) (lf 7969885227341442498568) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1597579) (lf 3482023) (lf 738672807629848598) (lf 1597579)) (node (lf 57728186064937) (lf 117660831105102) (lf 57728186064937) (lf 57728186064937)) (node (lf 12027736546106405347334) (lf 7527082324569524437036) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 827429) (lf 747687708499165220) (lf 827429) (lf 827429))) (node (node (lf 9597722763) (lf 3424567) (lf 1098969576328527910) (lf 9597722763)) (node (lf 131404458746023) (lf 11543363628) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028331806791) (lf 8855337975369133785142) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104396091627) (lf 138001057972280) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117110136283269) (lf 3309933) (lf 9076870070726705397868) (lf 117110136283269)) (node (lf 1499191) (lf 14227767374) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 1130481580922486792) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507192107241) (lf 1108015258960576620) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1843357) (lf 819744752982736926) (lf 1843357) (lf 1843357)) (node (lf 2056371) (lf 8855392005370522796062) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 137998239137806) (lf 15101305045) (lf 15101305045)) (node (lf 7986815065) (lf 6051171644292049518604) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 10000343173) (lf 3326223) (lf 9076861016248450646038) (lf 10000343173)) (node (lf 1044928033423917192) (lf 95667980976156) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874311) (lf 8265096202707324796972) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 1062939682415673380) (lf 7986798631) (lf 7986798631))) (node (node (lf 13758472331) (lf 3260741) (lf 972878680487821360) (lf 13758472331)) (node (lf 62126769446957) (lf 131953073193006) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192781) (lf 8855446067257749012544) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 1130522267014070342) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 84023517546408279781031942) (lf 3539325) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 138553498501216) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348821) (lf 972862740790706184) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566579) (lf 9076473698983914684424) (lf 8389566579) (lf 8389566579))) (node (node (lf 125905692598437) (lf 1144021519011135528) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559213) (lf 7895990182247599030312) (lf 12953559213) (lf 12953559213)) (node (lf 6375989279) (lf 1130537656418992142) (lf 6375989279) (lf 6375989279)) (node (lf 1007731) (lf 7969885229540465754124) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4765048839) (lf 3522847) (lf 1071946878650023972) (lf 4765048839)) (node (lf 26941055082509) (lf 98966650126366) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 7822320302841473335342) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 1062940781927301158) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9961593105864873598982) (lf 3211601) (lf 7969885253729721565240) (lf 9961593105864873598982)) (node (lf 31339638579237) (lf 112162400469046) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309182611) (lf 1080976068271784012) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735787) (lf 129752774836304) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1286299) (lf 12215148598) (lf 1286299) (lf 1286299)) (node (lf 35737953558581) (lf 783712102304301084) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159866671304) (lf 698140415009931276) (lf 123159866671304) (lf 123159866671304)) (node (lf 1103514964915290292) (lf 8707610875103090622472) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88859811120682653817520134) (lf 954870335063883822) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575607) (lf 9371810772940340330536) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 1130531059751780372) (lf 876645) (lf 876645)) (node (lf 115457101795695841518534718) (lf 9076536752677232869390) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 9518673074317735018500) (lf 925793) (lf 828743700665794580) (lf 9518673074317735018500)) (node (lf 26940786663433) (lf 1080973874818842696) (lf 26940786663433) (lf 26940786663433)) (node (lf 5704884229) (lf 1144006672785195048) (lf 5704884229) (lf 5704884229)) (node (lf 1990819) (lf 137998776270870) (lf 1990819) (lf 1990819))) (node (node (lf 13490004103) (lf 3211569) (lf 1107975676206120996) (lf 13490004103)) (node (lf 26941189349391) (lf 116559507521576) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947084) (lf 7822284277342989189172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 138004279394352) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 3195235) (lf 1071975465952673872) (lf 12013723795)) (node (lf 134702859493557) (lf 117661166649416) (lf 134702859493557) (lf 134702859493557)) (node (lf 1761367) (lf 9372081028500401651824) (lf 1761367) (lf 1761367)) (node (lf 7584211025) (lf 1071984265065775208) (lf 7584211025) (lf 7584211025))) (node (node (lf 52228882882575) (lf 17046986878) (lf 52228882882575) (lf 52228882882575)) (node (lf 94905178124558540946620442) (lf 7379481342685233922078) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 1098963530625744908) (lf 1663131) (lf 1663131)) (node (lf 1144050111280365750) (lf 9002902895471056437256) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1089541) (lf 3211529) (lf 6789149499130388987926) (lf 1089541)) (node (lf 101716168335525) (lf 1135023667417153620) (lf 101716168335525) (lf 101716168335525)) (node (lf 127008023044231) (lf 7379562415175108132908) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443613413) (lf 891802890870751259) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 3359035) (lf 8707691956389057855526) (lf 13624270987)) (node (lf 1071952929991475342) (lf 131952938975276) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028331806735) (lf 8855337980866691924032) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 1130531062167699512) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087049461892) (lf 3285391) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424767508519) (lf 16912449614) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415303) (lf 1130485978969063432) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175186156) (lf 1108016360619688046) (lf 16175186156) (lf 16175186156))) (node (node (lf 319523) (lf 1144021518340046878) (lf 319523) (lf 319523)) (node (lf 9224227824150015983770) (lf 6715389554328785485864) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832804045) (lf 1130512367651176462) (lf 14832804045) (lf 14832804045)) (node (lf 958553) (lf 738667307924226060) (lf 958553) (lf 958553)))) (node (node (node (lf 11074183301) (lf 3277079) (lf 747687703466000420) (lf 11074183301)) (node (lf 3154485291) (lf 109961632350236) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 7084369475098456277038) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 91269867372582) (lf 16577798375) (lf 16577798375))) (node (node (lf 13758603405) (lf 3211591) (lf 108857020432432) (lf 13758603405)) (node (lf 11216124835161333678120) (lf 105565196386356) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12396716473473078771784) (lf 9372026958916594040896) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1957999) (lf 1130533262130511942) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488007) (lf 3473791) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802102669479) (lf 139654889193596) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288981) (lf 1062934733338279944) (lf 6510288981) (lf 6510288981)) (node (lf 7852433461) (lf 7305649318299359805448) (lf 7852433461) (lf 7852433461))) (node (node (lf 125906229502117) (lf 878307491996762156) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091053) (lf 7527082322370501181480) (lf 16980091053) (lf 16980091053)) (node (lf 15101321375) (lf 738675560972320788) (lf 15101321375) (lf 15101321375)) (node (lf 2056435) (lf 6051207674188580175886) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 828752496758816804) (lf 13355786375)) (node (lf 59926403915789) (lf 112160789856286) (lf 59926403915789) (lf 59926403915789)) (node (lf 127556839325832) (lf 918829986730311726) (lf 127556839325832) (lf 127556839325832)) (node (lf 132506789388489) (lf 1098969578946330662) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745222791) (lf 3424597) (lf 1044936275599687736) (lf 11745222791)) (node (lf 64324987412501) (lf 123157516910646) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852466261) (lf 8855446073854818779212) (lf 7852466261) (lf 7852466261)) (node (lf 140203907735727) (lf 134150821412944) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1286173) (lf 13423108168) (lf 1286173) (lf 1286173)) (node (lf 35737953542185) (lf 864776895597117468) (lf 35737953542185) (lf 35737953542185)) (node (lf 778323) (lf 85221546786828) (lf 778323) (lf 778323)) (node (lf 7986896983) (lf 891787497708060680) (lf 7986896983) (lf 7986896983))) (node (node (lf 127005338443943) (lf 954870335466537012) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819292319) (lf 7896107275837910876200) (lf 12819292319) (lf 12819292319)) (node (lf 843811) (lf 1130534358286712852) (lf 843811) (lf 843811)) (node (lf 1148555360443547838) (lf 7305739393590442262542) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 972858889278717972) (lf 1335429)) (node (lf 57727112241161) (lf 112163272900684) (lf 57727112241161) (lf 57727112241161)) (node (lf 1459221260487163908) (lf 9371954888128416448552) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7852597349) (lf 1062934734277804054) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490266249) (lf 3162419) (lf 8781695104366632828964) (lf 13490266249)) (node (lf 34637904994319) (lf 138549740404776) (lf 34637904994319) (lf 34637904994319)) (node (lf 129756131049612) (lf 7527172400960118521908) (lf 129756131049612) (lf 129756131049612)) (node (lf 68726792478797) (lf 138004682096688) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 46732801122323) (lf 3178857) (lf 1108013059601662032) (lf 46732801122323)) (node (lf 134702859460773) (lf 139651399532616) (lf 134702859460773) (lf 134702859460773)) (node (lf 47834326425623) (lf 108862054031430) (lf 47834326425623) (lf 47834326425623)) (node (lf 62129722695729) (lf 1108013062084804712) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671546511) (lf 878297595318222876) (lf 10671546511) (lf 10671546511)) (node (lf 1548443) (lf 7084360459103108497438) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 698139315632504846) (lf 6510321741) (lf 6510321741)) (node (lf 9372058511608756486326) (lf 1062924286098538504) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 73733) (lf 3326217) (lf 1107967979624464406) (lf 73733)) (node (lf 128105521160359) (lf 1144037461594194016) (lf 128105521160359) (lf 128105521160359)) (node (lf 8486466154191170060422) (lf 8855301941074556616748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 90165322481691) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143932939) (lf 3522875) (lf 972868784883367974) (lf 42333143932939)) (node (lf 26941189365801) (lf 100067235512366) (lf 26941189365801) (lf 26941189365801)) (node (lf 100949364644900102929465358) (lf 963875879145553984) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091597) (lf 1130534360702631992) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 30238650327059) (lf 3252619) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633159703) (lf 131955623329876) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 85221278351368) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913395) (lf 630578719991365640) (lf 7986913395) (lf 7986913395))) (node (node (lf 1400995) (lf 810740295393411107) (lf 1400995) (lf 1400995)) (node (lf 4362575901) (lf 7822194198753371848744) (lf 4362575901) (lf 4362575901)) (node (lf 9298167940976408625308) (lf 1130522263255973902) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 7852466233) (lf 7969732107153134878732) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1543577607) (lf 3473693) (lf 8781397866791225835556) (lf 1543577607)) (node (lf 15772000427) (lf 117658213859356) (lf 15772000427) (lf 15772000427)) (node (lf 7047159881) (lf 8264961095818015064110) (lf 7047159881) (lf 7047159881)) (node (lf 16040911047) (lf 891803996086911014) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3342663) (lf 127550328799280) (lf 1171471)) (node (lf 12282405043) (lf 116560312827956) (lf 12282405043) (lf 12282405043)) (node (lf 7718215763) (lf 8855355999663247949896) (lf 7718215763) (lf 7718215763)) (node (lf 69826438324303) (lf 1130537660177088582) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 963857191810515078) (lf 13087522846) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135801968320663) (lf 8855148809891132719132) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 1098963530357309448) (lf 123709622509781) (lf 123709622509781)) (node (lf 134706483601589) (lf 8707601867903835865096) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8412526037914533249156) (lf 1135014320024813612) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592311) (lf 7379517376979811090472) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 137998641790996) (lf 1843297) (lf 1843297)) (node (lf 114852565098911132447113276) (lf 6789140487533087719438) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11208417415) (lf 3227943) (lf 891802891542118436) (lf 11208417415)) (node (lf 95119232770189) (lf 123155906297886) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214667) (lf 963865983540903982) (lf 5302214667) (lf 5302214667)) (node (lf 1080992019110461640) (lf 101158828245019) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1171597) (lf 3277145) (lf 972886377069412422) (lf 1171597)) (node (lf 33538661720085) (lf 109964048269376) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327672045589) (lf 9372026965513663807564) (lf 64327672045589) (lf 64327672045589)) (node (lf 9372026984762366017710) (lf 1044953871208480856) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10478164998020038606868) (lf 1335374) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11511056563710617616424) (lf 7527172387765978988572) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1810643) (lf 891797947766325260) (lf 1810643) (lf 1810643)) (node (lf 69826975260759) (lf 1062924286098276360) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 127005338427527) (lf 107215269249088) (lf 127005338427527) (lf 127005338427527)) (node (lf 17114325151) (lf 9371846801737359360040) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 1130538756333289492) (lf 1925349) (lf 1925349)) (node (lf 8523849841) (lf 7969885230639977381902) (lf 8523849841) (lf 8523849841))))) (node (node (node (node (lf 1335431) (lf 3293443) (lf 6125057705276382412822) (lf 1335431)) (node (lf 31338833158153) (lf 1135019269370642508) (lf 31338833158153) (lf 31338833158153)) (node (lf 56630687948871) (lf 7527055302971760164908) (lf 56630687948871) (lf 56630687948871)) (node (lf 893029) (lf 1098963531296833558) (lf 893029) (lf 893029))) (node (node (lf 2885787659) (lf 3473717) (lf 828753594659766310) (lf 2885787659)) (node (lf 61026049777679) (lf 100067101294636) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523139655) (lf 9372080995515052818484) (lf 44535523139655) (lf 44535523139655)) (node (lf 68726792429645) (lf 138005219033136) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 99516339626131) (lf 3342697) (lf 9076861052532334362712) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 123158993305676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 134150821470324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584161873) (lf 1099008061853302892) (lf 7584161873) (lf 7584161873))) (node (node (lf 12953313437) (lf 918841536836894748) (lf 12953313437) (lf 12953313437)) (node (lf 1564827) (lf 8265006123018195828766) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 1130493675953225742) (lf 6241820701) (lf 6241820701)) (node (lf 7986913337) (lf 8560262102494514708488) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2483200005) (lf 3293453) (lf 9002839852772854530070) (lf 2483200005)) (node (lf 128104447385737) (lf 1144052856904466556) (lf 128104447385737) (lf 128104447385737)) (node (lf 5973286983) (lf 918828887218683948) (lf 5973286983) (lf 5973286983)) (node (lf 7986864231) (lf 972867689868099620) (lf 7986864231) (lf 7986864231))) (node (node (lf 9887797112474035109892) (lf 3547567) (lf 1107976775717748774) (lf 9887797112474035109892)) (node (lf 62125695688745) (lf 11677581358) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750412361) (lf 7896161332227578953792) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590573) (lf 1130538758749208632) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47832447049751) (lf 3187075) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104703966975552176150) (lf 131955757547606) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076770979996205891734) (lf 891797947497889800) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880275) (lf 6789068426640514777096) (lf 16577880275) (lf 16577880275))) (node (node (lf 88255274378863047984037892) (lf 107213658636328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094009373) (lf 7084333443002902364200) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 1130533258372415502) (lf 6510338079) (lf 6510338079)) (node (lf 7047159865) (lf 7305658327697637818380) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 2617368583) (lf 3408159) (lf 90165322580004) (lf 2617368583)) (node (lf 1417261) (lf 139648446742556) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 9298023799943902789678) (lf 48933703852041) (lf 48933703852041)) (node (lf 15503777959) (lf 972868789379727398) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961448981879698046982) (lf 3408207) (lf 1044953867785797680) (lf 9961448981879698046982)) (node (lf 16308953267) (lf 138550545711156) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 1080973869248528456) (lf 16309199059) (lf 16309199059)) (node (lf 110621361578709332567834670) (lf 118755510911056) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7896026205551422750854) (lf 13087637548) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 8264898035527627112476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627905638600) (lf 698136016963354636) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 134705544077493) (lf 7305658325498614562824) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 30239724199943) (lf 918829992434565166) (lf 30239724199943) (lf 30239724199943)) (node (lf 4228309023) (lf 7527136365566029725736) (lf 4228309023) (lf 4228309023)) (node (lf 15101321433) (lf 1130512368053829652) (lf 15101321433) (lf 15101321433)) (node (lf 1139548160517701820) (lf 8560027918612425900046) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1122313) (lf 3457321) (lf 8781541981979301953572) (lf 1122313)) (node (lf 130303739076749) (lf 94569274638376) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 8855392014166615818286) (lf 1679437) (lf 1679437)) (node (lf 1080992019110232232) (lf 108862053597232) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1204243) (lf 3473755) (lf 1098987168514834502) (lf 1204243)) (node (lf 93091568007182266614972436) (lf 117660629778496) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311307530389) (lf 1144031961552699470) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144045712696983726) (lf 1071975468972752984) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12684861589) (lf 14362894422) (lf 12684861589) (lf 12684861589)) (node (lf 106115288703145) (lf 1008892084881047580) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827027) (lf 972862741059141644) (lf 1827027) (lf 1827027)) (node (lf 113039213249465437307715638) (lf 828737103596027912) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 8486322021408760414342) (lf 1135014321366990912) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575609) (lf 8265060171711282511912) (lf 12953575609) (lf 12953575609)) (node (lf 1925351) (lf 85222217875478) (lf 1925351) (lf 1925351)) (node (lf 1040481) (lf 9076861011850404134926) (lf 1040481) (lf 1040481)))))) (node (node (node (node (node (lf 90119) (lf 1024097) (lf 8560027921910960783380) (lf 90119)) (node (lf 22542605918217) (lf 109962102161480) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 1008898681950814248) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 891797948437413910) (lf 1925315) (lf 1925315))) (node (node (lf 1188989886728839174) (lf 3506479) (lf 1062939679261327396) (lf 1188989886728839174)) (node (lf 1062952877763625100) (lf 109962437656616) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436448781) (lf 7084369478396991160372) (lf 5436448781) (lf 5436448781)) (node (lf 16040960235) (lf 118755510911024) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 3408225) (lf 9076861042636729712710) (lf 10134659219)) (node (lf 134702322573477) (lf 112163608428616) (lf 134702322573477) (lf 134702322573477)) (node (lf 990910679573217428) (lf 9372081013107238862932) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7584211049) (lf 1130538760896692312) (lf 7584211049) (lf 7584211049))) (node (node (lf 8117414155484147122316) (lf 16107724912) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105565532881064) (lf 7527028273677414498334) (lf 105565532881064) (lf 105565532881064)) (node (lf 2056403) (lf 1130533258238197772) (lf 2056403) (lf 2056403)) (node (lf 140204310323383) (lf 8560181037701221892104) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1335443) (lf 3514795) (lf 7969732112650693017622) (lf 1335443)) (node (lf 57727649128457) (lf 131954482479182) (lf 57727649128457) (lf 57727649128457)) (node (lf 12027736550504451858438) (lf 8264952087519248678956) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15906709733) (lf 90170355744804) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3506487) (lf 1107976775717486630) (lf 11476770955)) (node (lf 131403384938639) (lf 116559775957036) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523106831) (lf 9371846809433940754486) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057873101) (lf 972878684984377400) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 810733704834072708) (lf 3342701) (lf 9076897092324469669996) (lf 810733704834072708)) (node (lf 31339772796951) (lf 14362001486) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748119) (lf 698139315229851656) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507124990184) (lf 1130538762238869612) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1843393) (lf 878307491057238046) (lf 1843393) (lf 1843393)) (node (lf 1400987) (lf 9298122870339612098590) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 828747553117241358) (lf 15101305037) (lf 15101305037)) (node (lf 7986815033) (lf 6051207673089068548108) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 11074084997) (lf 3195157) (lf 747687701318516772) (lf 11074084997)) (node (lf 1044936279962468488) (lf 98966515908636) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535120453641) (lf 9298122878036193493036) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 1071946881670430756) (lf 6912794663) (lf 6912794663))) (node (node (lf 11610988677) (lf 3293509) (lf 1044936275599491120) (lf 11610988677)) (node (lf 11215908654132681343016) (lf 138550143057966) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12396644407632502292552) (lf 9298167925027583557696) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 9298240007368015970476) (lf 1044943975603830854) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 100615985488019) (lf 3359103) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091735) (lf 139653010145376) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401685) (lf 1130522262853320712) (lf 5973401685) (lf 5973401685)) (node (lf 68727329415253) (lf 6125057697579801018376) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 99517145063557) (lf 783720904101576748) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980123837) (lf 8264925063722461151272) (lf 16980123837) (lf 16980123837)) (node (lf 8523603999) (lf 1107970730014720014) (lf 8523603999) (lf 8523603999)) (node (lf 1007723) (lf 972854491232206860) (lf 1007723) (lf 1007723)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 1098968476816900132) (lf 9597689991)) (node (lf 59926672416805) (lf 100066161770526) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906121) (lf 7896107279136445759534) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789404873) (lf 1130533259983028262) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10671480971) (lf 3244369) (lf 8560181064089500958776) (lf 10671480971)) (node (lf 31339638579221) (lf 12214452278) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 1135019264605536332) (lf 1744981) (lf 1744981)) (node (lf 132507192090799) (lf 138004547862608) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302683) (lf 12886237248) (lf 1302683) (lf 1302683)) (node (lf 3825655861) (lf 8264925057125391384604) (lf 3825655861) (lf 3825655861)) (node (lf 778333) (lf 738675560435449868) (lf 778333) (lf 778333)) (node (lf 1135041811574325428) (lf 9002758780282980319240) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 88859811120685952352403462) (lf 1080971124630487086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575599) (lf 7527172394363048755240) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 1062934734143586324) (lf 942181) (lf 942181)) (node (lf 140204310388927) (lf 6789149494732342476814) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1106053) (lf 925761) (lf 7969822183543728963604) (lf 1106053)) (node (lf 57727649128487) (lf 1135017070347386952) (lf 57727649128487) (lf 57727649128487)) (node (lf 1459221260487196744) (lf 8855392010868080934952) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 8929278100447367282850) (lf 1130522263792844822) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11342520453) (lf 3244337) (lf 8560262117887677497380) (lf 11342520453)) (node (lf 34637904994343) (lf 117659019165736) (lf 34637904994343) (lf 34637904994343)) (node (lf 130305886871693) (lf 7896071253637961613364) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 129752774836272) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 3309923) (lf 1098997064119550032) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 123158724870216) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254343) (lf 85221278965768) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584210993) (lf 1130534363923857512) (lf 7584210993) (lf 7584210993))) (node (node (lf 10551960982613777399830) (lf 17047249022) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564861) (lf 7527055295275178770462) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 1130537656284774412) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1144050111280234678) (lf 9076689871766028861448) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 872488965) (lf 3227913) (lf 7305658333195195957270) (lf 872488965)) (node (lf 92919941079177) (lf 1080987066810892384) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575462789314) (lf 7527136367765052981292) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676901) (lf 891802896575283236) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 3391803) (lf 891803991053746214) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 138550008840236) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61028197523471) (lf 9298059838636526469184) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091621) (lf 1062950677531951160) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7822230220957683957892) (lf 3309935) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424767508503) (lf 17046683726) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 738675560167014408) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175186152) (lf 1130538762373087342) (lf 16175186152) (lf 16175186152))) (node (node (lf 417827) (lf 774711505823563816) (lf 417827) (lf 417827)) (node (lf 1548349) (lf 7379472340983537303592) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 85221681266702) (lf 16980353237) (lf 16980353237)) (node (lf 958521) (lf 6789140486433576091660) (lf 958521) (lf 958521)))) (node (node (node (lf 738671712145571973) (lf 3375389) (lf 7969741127546529169444) (lf 738671712145571973)) (node (lf 3154468875) (lf 112160655638556) (lf 3154468875) (lf 3154468875)) (node (lf 5973352521) (lf 7379517380278345973806) (lf 5973352521) (lf 5973352521)) (node (lf 15638257863) (lf 137999849750566) (lf 15638257863) (lf 15638257863))) (node (node (lf 13758734477) (lf 3227975) (lf 972886377069330480) (lf 13758734477)) (node (lf 11216124835161333661736) (lf 109963242962996) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12396716473473078755400) (lf 9372081002112122585152) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826572574823) (lf 1071965573368102982) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 118209782210711) (lf 3506559) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669463) (lf 6198817663272125448220) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385289) (lf 1130533257969762312) (lf 5973385289) (lf 5973385289)) (node (lf 68727329169461) (lf 738665111048454152) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6641602578041397330052) (lf 918828892922937388) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16980091037) (lf 7822230227550390878248) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 747682760227078164) (lf 17114587351) (lf 17114587351)) (node (lf 2056427) (lf 6789077437138304417806) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134610055) (lf 3326245) (lf 8560118002699601379364) (lf 10134610055)) (node (lf 90671650296583557193433100) (lf 10603839518) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127557845983368) (lf 7822338317239982850094) (lf 127557845983368) (lf 127557845983368)) (node (lf 132506789388457) (lf 1130537658029604902) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11745353871) (lf 3539285) (lf 1071957873766563896) (lf 11745353871)) (node (lf 31339638464533) (lf 131953610063926) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385237) (lf 9298167931624653324364) (lf 5973385237) (lf 5973385237)) (node (lf 140203773485231) (lf 138005084799056) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 33537050976269) (lf 13423370312) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543157) (lf 7822284264148849655836) (lf 4362543157) (lf 4362543157)) (node (lf 1007699) (lf 137998104920076) (lf 1007699) (lf 1007699)) (node (lf 8523800663) (lf 74772159791112) (lf 8523800663) (lf 8523800663))) (node (node (lf 127005875314855) (lf 1080971125033140276) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114325175) (lf 8265042157312772997160) (lf 17114325175) (lf 17114325175)) (node (lf 942187) (lf 1098963531162615828) (lf 942187) (lf 942187)) (node (lf 1148555359906676926) (lf 828740402130911246) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 1062930883168305172) (lf 1597573)) (node (lf 31339370061861) (lf 963882483530252364) (lf 31339370061861) (lf 31339370061861)) (node (lf 1459221260487196676) (lf 9298239969427482083368) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 860261) (lf 1130533258909286422) (lf 860261) (lf 860261))) (node (node (lf 900812293645844612) (lf 3375413) (lf 9076843009546522525732) (lf 900812293645844612)) (node (lf 61026184060943) (lf 139649252048936) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097464460) (lf 8265096207105371308084) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930637) (lf 134150821412912) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46732801187861) (lf 3211625) (lf 1071986461069115472) (lf 46732801187861)) (node (lf 134702322458773) (lf 13690847308) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003799) (lf 127553751703656) (lf 65426781003799) (lf 65426781003799)) (node (lf 7584194641) (lf 1130538761970434152) (lf 7584194641) (lf 7584194641))) (node (node (lf 105014031999119) (lf 878300893853155356) (lf 105014031999119) (lf 105014031999119)) (node (lf 2056381) (lf 8855247890182446678046) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 698140415144149006) (lf 8389402717) (lf 8389402717)) (node (lf 974965) (lf 1071931485487497224) (lf 974965) (lf 974965)))) (node (node (node (lf 1409392645) (lf 3178765) (lf 7305739397988488773654) (lf 1409392645)) (node (lf 128104447402121) (lf 1135039060579942512) (lf 128104447402121) (lf 128104447402121)) (node (lf 1035945575395639430) (lf 7527172396562072010796) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 90170356006948) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143932933) (lf 3350935) (lf 1044926379995037734) (lf 42333143932933)) (node (lf 35737416622125) (lf 105564793733166) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535523156041) (lf 1080969471202017344) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091565) (lf 1098979474550980664) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47830836371475) (lf 3309943) (lf 47830836371475) (lf 47830836371475)) (node (lf 93694038668630720082395158) (lf 138552693194836) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571270) (lf 137997836484616) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896691) (lf 7305550239107557474312) (lf 16577896691) (lf 16577896691))) (node (node (lf 1466531) (lf 900827139132686376) (lf 1466531) (lf 1466531)) (node (lf 4094074925) (lf 8264916056523206393896) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 1044920335231418382) (lf 6510338135) (lf 6510338135)) (node (lf 860249) (lf 8560027917512914272268) (lf 860249) (lf 860249)))) (node (node (node (lf 2617319431) (lf 3490077) (lf 9002758795676143108132) (lf 2617319431)) (node (lf 11745452171) (lf 123155772080156) (lf 11745452171) (lf 11745452171)) (node (lf 5973286921) (lf 9371765740242601426990) (lf 5973286921) (lf 5973286921)) (node (lf 16040911015) (lf 1130512369261789222) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603750411) (lf 3391821) (lf 129749620490288) (lf 25840603750411)) (node (lf 12148170899) (lf 117659824472116) (lf 12148170899) (lf 12148170899)) (node (lf 7718232147) (lf 9298077857433082495048) (lf 7718232147) (lf 7718232147)) (node (lf 61030076637231) (lf 1107994370387132486) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 963870386419851410) (lf 11275624488) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 7010591510958326464662) (lf 7379454319987958022172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441764553) (lf 1130537656016338952) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664461525) (lf 9002749773083725561864) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8412526040113556504708) (lf 1144021519279570988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 7527091329569755938856) (lf 4362592303) (lf 4362592303)) (node (lf 6510321745) (lf 828747553519894548) (lf 6510321745) (lf 6510321745)) (node (lf 1139548161054703836) (lf 7305649321597894688782) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13355901063) (lf 3260711) (lf 7969885242734605287460) (lf 13355901063)) (node (lf 130303739125925) (lf 131951999451166) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 1080959575597367342) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461608) (lf 101165472088112) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1171593) (lf 3359067) (lf 1044943972181082182) (lf 1171593)) (node (lf 64324987297813) (lf 112163071557696) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852433429) (lf 9372081008709192351820) (lf 7852433429) (lf 7852433429)) (node (lf 1080995317913796782) (lf 1130531064315183192) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10478164998020038606860) (lf 1597518) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115288719541) (lf 7822338307344378200092) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 1130512367516958732) (lf 1810635) (lf 1810635)) (node (lf 69826975260727) (lf 1098953083654111240) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 6715398561535624495238) (lf 1008911880586788928) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1581121) (lf 918826688195428392) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 738675561106538518) (lf 1990885) (lf 1990885)) (node (lf 8523849825) (lf 972855590743834638) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 738672805482364950) (lf 1597575)) (node (lf 57728185999397) (lf 1144026466477916236) (lf 57728185999397) (lf 57728185999397)) (node (lf 47834057990151) (lf 783720898397323308) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693605) (lf 1130537656955863062) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033271307) (lf 3522869) (lf 91264834207782) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 105564659515436) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028331806795) (lf 7896071254737473241142) (lf 61028331806795) (lf 61028331806795)) (node (lf 68726792233005) (lf 891813891691561016) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136283283) (lf 3539307) (lf 8781713156148537688168) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 131955086458956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 698134917183275016) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7584161841) (lf 1130537662727225452) (lf 7584161841) (lf 7584161841))) (node (node (lf 1581215) (lf 954870333855924252) (lf 1581215) (lf 1581215)) (node (lf 2056383) (lf 900806792127774750) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 747682759824424974) (lf 8389369933) (lf 8389369933)) (node (lf 974953) (lf 8707908112678497615880) (lf 974953) (lf 974953)))) (node (node (node (lf 172037) (lf 3162383) (lf 9076626829067826954262) (lf 172037)) (node (lf 128105521160329) (lf 86871887822876) (lf 128105521160329) (lf 128105521160329)) (node (lf 7047028807) (lf 8855355984270085161004) (lf 7047028807) (lf 7047028807)) (node (lf 7449927751) (lf 1044925280483049499) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887797121270128132100) (lf 3178821) (lf 8560262118987189125158) (lf 9887797121270128132100)) (node (lf 62126769446959) (lf 116559910174766) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843434569) (lf 8855392024062220468288) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127393965) (lf 108862053679174) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10256632915856606773254) (lf 3219847) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 93696104730989123407757334) (lf 138552827412566) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061472918) (lf 1130512367248523272) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880243) (lf 6124994647185017716744) (lf 16577880243) (lf 16577880243))) (node (node (lf 88255274414891845003001860) (lf 954870334661230632) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389107757) (lf 7379481348182792060968) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 1071941932995690510) (lf 6376054863) (lf 6376054863)) (node (lf 13872483031964266987576) (lf 828739301008605196) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 4764852231) (lf 3440927) (lf 972867685371478052) (lf 4764852231)) (node (lf 26941055131685) (lf 92369580261406) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 9371810776238875213870) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 1130522264866586662) (lf 1908841) (lf 1908841))) (node (node (lf 9961593097067773902854) (lf 3457359) (lf 1062977062656868400) (lf 9961593097067773902854)) (node (lf 16308920467) (lf 139650057355316) (lf 16308920467) (lf 16308920467)) (node (lf 14295916691) (lf 1135017065582280776) (lf 14295916691) (lf 14295916691)) (node (lf 110620845065368920025317422) (lf 138003205521488) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269787) (lf 11678277678) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 7527046286976412385308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866687700) (lf 1130481581190922252) (lf 123159866687700) (lf 123159866687700)) (node (lf 1135041812513980628) (lf 747672310303211528) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 88858040197222780681601030) (lf 918841538044854318) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228243487) (lf 864783492666884136) (lf 4228243487) (lf 4228243487)) (node (lf 15101305049) (lf 85222083919892) (lf 15101305049) (lf 15101305049)) (node (lf 9335178535360133824700) (lf 8707601871202370748430) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1188972292462395396) (lf 3375405) (lf 9002902910864219226148) (lf 1188972292462395396)) (node (lf 846771849111306380) (lf 95668786282536) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436448843) (lf 9371900848231422787630) (lf 5436448843) (lf 5436448843)) (node (lf 1080992018976014504) (lf 138001997414448) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1543675923) (lf 3490139) (lf 1107994367903793222) (lf 1543675923)) (node (lf 93091568025198314593222676) (lf 123158187999296) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007239381) (lf 1144037459110920270) (lf 134705007239381) (lf 134705007239381)) (node (lf 1974385) (lf 1130534362850115672) (lf 1974385) (lf 1974385))) (node (node (lf 12684861581) (lf 15033172003) (lf 12684861581) (lf 12684861581)) (node (lf 864792845495992488) (lf 9298122869240100470812) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827019) (lf 1130522263121756172) (lf 1827019) (lf 1827019)) (node (lf 140204310421719) (lf 8560117987306438590472) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8486322024707295297670) (lf 1144019869408149568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559225) (lf 8855355982071061905448) (lf 12953559225) (lf 12953559225)) (node (lf 1990887) (lf 137998776008726) (lf 1990887) (lf 1990887)) (node (lf 1040449) (lf 6125057704176870785044) (lf 1040449) (lf 1040449)))))))
set_option maxRecDepth 524288 in
private def p39218 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19342988791253b1cdc94dc7af21154a662738414a52f0fe482e5295827e00340c4809901b203c47ec52938ca206cc0fe81ff046a0a2482e928f20d94a4632881b3235a0d5483681ff05124174947c7190ef30fe41664681a11a191c0d68e3b105a20d4419893f116e240c48688d510f2109c0f281e30a1a1de414481570be21a0434190890c961bf41fa85d30fd9480e0d6832b2406021a943c1951fb14a1683a805921061eec8369287209a06cc328823503fa0d349425287a10641d4943864d00b2021c41a8833116e240c46a887925161cdc3d6908aa51b0a440f1528b835a191c0f28427064a14343c85289851203c293fc647035a20b441a8833127e22dc481890d11aa21e421381e30a1a0a2493f8790a50f41d48418059250b4234906927aa50724f44158086a503234c93481e2a4ff181439986f70be21a0c844527d82f601248e4527b8c86143c21352798f56422a93bc65324eb1eac8c9908aa4e7458c4665271916e2352937c00f003649b62818313025949ae3c787910ca646fa934c90310f1499e2bf8490a4cb1e7c84652638ca61e54930c6050df9149e29585270b1d497e8ed8914a4bb0a4c0f1453f8c4213b420a453d8a7a15f429f525b80f2460a92cc4ef0829495e19a9232a4ab00cc0178fb2a4a7190c928c51b084d493e48d924d810a492e4818832a49301a404b435f8cb201b421a435d86ba0e641af52478c5219ea922c05b0136003201ec1ab007948ce0d69232a48706b414881e301ba490643a923f926a210a91ec52f086948ee009800f02a548e60078154a46f06b410881e3246b480404252338c7601840f25231880610ba917c1ad01fe0cac0f2814310ee48b6496884c864701cc219431f86460e4418f516180f24582915c52d085d056e2bc857307de1fb20abc15b0036055a914c1b10096073a3b3c37315991d8e08381268d971d9c2fb87628d8f1b2c2fa86c6910724cc4414cc18e961d34660522786aa0d3c12152258e6e1d82911c34906860eb2910c3eb06ad487e306802aa43b041c0aa491d916e24720dec1ab007209b40de521b820e04b290cc0a500551e4e39b87648f1f1e3c2ff8792a1af435c86c870121a9485e0d9865b03fd22d61c688bd1169229649d88a4a42b1dcc3b78af2a42713743a052118606049a907c425241b47b404351f180b247c2905c32d03c948263238424a40f019421352058366195c307520383ca480637d882aa3d7111c8f551ff8466195c03581faa3fb020c434c86923f724fc416488f926a223a8fcc66503c647de37d8914a3eb24f444551eba3c647ac04151f3a3b6238a8f8c42523df020c8f6c8cb23d724f441551e98f323bca8f3c45f088a34fa476c93b11d9479630787cd0e7a163a8f1c1ad10e2232c0f28773084d47863258676a3bf0da457851dd871a22e44a488ac92732a442608a8a9047208c49c51db927a232a8ecc57b0b1a124a8ebc1ab0379475615486f6a3a715042b051d18c9619d28e6c7cd2399473e30b84510825473639c858e807b0bbc30c803d037d472e3ad87daa393041c09447ef8ba60fd43f751c78b5a124a8e2c7cb0b9e1e243f651c382c60f7c06d8190a3831d5c3a8860e8fbb1f2c1f485cb0fda194c1e385a90fba1a1c09851bf8b9646f63e583e90fdd46ee28e88f391e6217a8dcc5b10fb904c63e487db0fba1cdc316860e825704ac0098130a36f002c0028487017946d60d880470c620c4411c81d49033003440c8816a3671a2c23d51b180ee100c29a8659086d469629a91a4a35f0fcc3f851ad83660d2c11a81fca35718640de51a987de1faa8d3c52d086946961aa9192a3470b741d651a18a5e10da8cfc3cb079a075a8cec10702b11fc63e587f0915324b4454431589b6163a183c307062a0eb28cdc93f108d24a649e8928a33337046df858ea32f240c4635195927e21a28c9c7370f2146461718380a31f193c8c6486f820e013418b812c9043208443740af82d602ba8b6d16d082923d649688f48863100c218518d880610ca8c1c403230545ee1f3840090b745ec42d518b896646264128860a30f1f2c3f751858d0e1bca8c1c65d0865460632d81fca2ff06cc0ff517d820e054a8bdc949120945e612882aea2ef100c21b51758806197421b5173836619740ff5171918645be49a883a9093212408d48db9292236a8b6c11b118a45ae4968848924724d449151698e6e1d7a44fc5a7092520a6414889ea2cf16a41e591658f921f728b1c93f1181458632e81fc91bf21444834825904a237a440c943110123ce41188f0914f23cc48488a6a2bf231c481886ca2bb16c424c515b913624ec42947eb8f961faa8acc8c1127e245a8abc6870d85455612882aa8cff193433a467d8cfa17cc33f51538bfe181437951518be617d4379514f8ca61e328a6c1b5036e0eb28a5c2510509452623c858ea28f22ec428c94310a145160e083c904fd22664a18898a2871014203858ea2831cdc3b1513f8a8e134c27c513d860244da89dc077086544e616a913784a20f241d6513582c2168c0ba490b90ce1bee49e88708df31be42fe86fa911320a44444815902a242c2f8488592662212899c1070055142626d85089283250c4a05131917244be4a4885aa25b253c431c90910c5251e4a4894690af0f241404827904e215a895c477092144a634783a70b1d) (ReplayFast.packedGroup 6 0x3f64105829117aa2efc91083eb25bb0e8415452dba0ea4b4c07c8fb31076119c96cd29320d94b5e33b860f04b21b9c157483b8076194433d8627210e122c20988c3126a20ec82e826b017e026c96ac0f71fb14b4e031906d040208dc82681ad0c8e0cac0f2887b116e2354213850d0a22420c233905d20da4b462b181a707f22bd2967c1e3059a47d68fa8870a5970e4c15452c9807e13bc07f8415028622fc963c93d10954ade2f485e3256b0cac0f2492f8a0624ba957c531069e055a956c3130a061d9294fc34f07094a6e185830307594a5e93d88ab241706b490552698d061a8291ec0ff028544ce0249132a35b193c20191aca3db177c2808564a35b118491e51a78c02180c0154937866a494c93f88aba4d2234a36ec4f7211507fe201864d08c2469a0c1d085030607fc96381ff040218442f185e5036619440fd867705121bfc455908d256e41b48d6902500aa187401a90870e4a42243f186dd1256020449a882e915719440d981ff04024b221a9d1ed011107fe1a981ff250e24da2f7c73b07590d4e2f185ef03fe17a41a9904d00ae4ab21a9c1ff0c9e06cc95a929f03fd0d461a88353075907fe2f485e320ea01640ff86510c9641348448035010620cc4818879255e078a0ffd07503fe22aa49bd2a9210522ae02c85ef006a020c455904d126e4172455d08d00b200d40418835116e23549299025235a1e8c83641ffa0ea17bc30888ab03fe413402c905d011224de2f485e31066240c43c81e305120a4c844890d8e4a4aaa0ffc1b3256a06cc841907500b201f40ff48ab80b2178c01a91f1010620b441a8833105624fc45b8903127a205c46a88791156224442584270a1a2434826928b0e6e24be310908a921b06cc95a81b30c22243433b81fb0dfe4a5c14482cd20b9243601a905d253618442f487370f220c940f48355204a4a5407f90050a061d94171868187f20dd22f7c61d210d060e84286810306189c10092cb211a17bc327867b08c21e8484145ef830641d42f78651258d1df649f890d0be117be965908d0c86016431382010cee1bfc392908920ba1f8c111820d20da41348d681b303fa07ec81283250512494c28d88d3120624bc49b86dd0bde1df2965c2010c9a4174111820d20da41341a692c3836607f20c1d2c725864b2c967908d0402420c3278403210e06cc0fe81fb256e0c941f5906d235a0d04812851303054b3e963864f040206cc964d2c903f9060e02a8e3b1c6e00d4040882d105624fc49e88c1109614fc20984150286422c24584e709de03f47d9900500920c4c015812f014e060c1d652c9869a4b22966d1fb01014b2e94392c2a5934adc83652c3a0ea080495b906d25864b1e82692c5841a4172961c059036619448d681fd204a0c941a6908d24a6146c46588d1127a24b4415884d010200140a152c18042034a95bc22320b91a0684292b70d014afe148905ca57b1a1c84452b7a50e420c95b92a8a55b021c419890310f2078c95682890c9e417414992ab21114aee0d680572417191490552b98d0e1b12044c0870002022295bd28721064adc8268057010e20b449f88c10f764a9483652b78c9e06cc94f92b5a0da08d4959c34d03f94ac601a8414a55b1c949579088a5571a1c37b529d833e0e12948c7250c961bda8f1c72523091a0684291e30d0107fe0438835106622dc48188d511224a440ff846b0512417490d8674a52349ec84686510c4e0d548128511084e18fc84487250d0e47840f486f6a4371bfc3bc51e3a0ea486c8369291209a00d432381ad00b24a740f18289010647c44168835105624fc45b893d121a23548f1908d0c9a4a2c30287330be21b5c84492a18e4a1bda94ec05925074a0c438529180b206cc32891ad046a40940fe920d869a42349069252a437016401a8083106a20cc41588b7120624f446a88792436413432391e3211a193494e928aa437016401a80831066240c44888ab105a24fc46086270366194490d832506d207fc144905d058e0b3412e86ff082611f436286870e1e422290dd2a120ba00d49484681a10a421c340928721064aac8268057253e41b4043882d127e23049568035082a104c29f84ef254a139c245908b200a42347d98313066a012490d9024a55f0a4c82e52ad80ae06b44168833127e240c460887903ca191484692a5806a105429f84ef254a422c1899004a5574a1c841864f03664a7c836823503fa0d34954c7a121194a9e428885ca3f747ec46052a5806a105429f84e7211618a43c9529fa50e4a4e3dd9082a50f193c942c40308c210ca340d087210a41d402c9285006a020c41a8833116e240c46a88790d020c9493f904d250e41b41a6834b211a494c812528780b2421401a8083106a22dc46a9287204a494c846883312061a0419288ab105a24fc460905d25231ebc1fc908b06ea18a439b82e325321d92943c059006a020c419890310f21a04192927f209a224494892a0a4ff06b432381e48d03016401a80831066240c4488879106a22dc46a882d127e205c340902524a642343269293209a06b4323927f03ca109c0f1920320ba04e42868289052241b40068fd9013203c40cf81a1070a19cc2b14681a53e41b49438681209a4a8e32891aca50f20cc481889110f24a44298904d02ae06b432381e320ba0a44943529fa53e4a863d1908ca53f)) (q (ReplayFast.packedGroup 6 0x4b4c2fc85fb0be617d43139087252e3f6414881e310e621c443a893f127a24d4460888b1086486c96f8303200a041c022802b0132490c0708189095e45f484491510dee0fbc12b82a886071844181803f082d4b7e2459292a5b706540aa52d3a4424a947a7904d20da4174105864700ca06b40438439210a4a5c7ec829103c621c443a893d126a222c421921b0cea192c84484af01c2026c9494145a4424a947a7904d20da4174105864700ca021c84290250656060c439887510ee24fc49a892d1072210c42692d30c4e421c07b8fd905224b6c92180e50016106c0a252db81f20d1c7d980d9007609ac24580bea5a74884826806520da41741059025030621c449e888b10f622dc46a92a51e9e191c0438439210a4b4c846851b085203dc7ec8291095e486c8e89088a5a74884826806520da41741059025030621c449e888b010e10e4842864d0cea4a5c7ec829124354a5e9529296a4434214328906d010e10e49528f4f046e19ec92386272116421c04b80450086401418f8fb306060bcc2458ad524422b42952c441010d4a5e07b8f4e915b2524456838ca51b21344968830a44316b424d52038872025a082c08708823d3a05ec2892435021e8428105017a480c0398fd900da3d3c03b902500f24134028801f20ba021c841820d0282022419a882d1066423449f8903118221e443e85e32549021e82e84610c9e08340438833120621e443e864524564232901c07700da01e47a7805100e63f64826906d04224094195814120b9211e1089202828306b414880892402077a05ec105210a41d405e814100d641340338fd920ba0a440288069204a191c0d6823f2442420c2888427119a234c49f89031182211c43c81e7064a0e0c171928d200a0c4c845853f00764a4e07c8fb2a51b03fc937c4ef007e046a910c06b209a019c7ec905d0522014403490250c8e06b411f800f003638ec23380f91f661b74802926f2116188494981e7064a0cd41c18385211a0c2c0d1864d025219ec28091cb0c4e421c143849b04d6122c535c7d318811b7607f803725bd0506842810520ea050482686471e9e1b7482e806f1fb20144106928310f924be01a808290fb06b4106928c90771cdc3c546dd9e9e00d40a0807b204a41d4826864700a2020441a8833116e240c46a8879084e1b74962805124fe04f40758a5e8dbb0144812907524a642343268141209a191c213807b035a080493f81e32516417409e82890c0a0a4c84486f70ce603ac53543038c521b720a0cf4f017a00d40388fd900ea409411a865120ea014400e8e3b1c6e020441a88b711aa494c95e908d21120d341c1838503f20f0c1f382a1075a0c0c16c90050f22143401880ff0282020205ed075017a01ac034808d209a41b4812832b25a6488205ed0751e9e4b648368051017a01d4037904d1fb200d43239296817b00d48368051204a20ec82680711fb24094028800f003621f401a8081105a20d449f88b7118220e446a92bd211224bc094816d02f63ecc04d80bb017a097423e848b210e4afe31386870e4a1b12497c92f253121f601a805110fa020295ec63f095e109243ed00501fe01c47ec865120da014400e801f105a20d449f88b71182211c46a9253211a0504286887d09ce105408d82f30bc6184430e908b084a421c39b84af257a183a0a0c82b127a212c41a88b711aa20b449f8817084e050421185ed01b2003294bd2bf246d21f6802887d211649c6310889d89ee105243ec6290e6e1d943af879105aa0f2c18c483b842202149008183865649fa082c1831e9e4214082879b8806193c23284328a7b06cc8b04347835a03e407b8fb31fb2026c148805d03ce490407042fd80ca4a5a115c3c504fd041684281831e9e41d441d834708ce420c11f80f91f6600ec08292a3209a191c03281ad01ee41747ec809b05224b6c1c2819f02a6055c07e850d001a109c938881e820b42140c18f4f20ea20ec1a380f91f6600ec2339083204a018c28881050c8e109c46988cf120624d443c88430c8e06b403180f720ba3f6496f809b0522037409a81e6820b41d484190250a22018c84281831e9e08fc1b1904d036619440fe8325069a423429e9253151e2344115879b125a21f4845884d1266050c44e810501fe0bf4802831315ad4b6e32381ad064a0d3c0f3908d10f649c493d4347847e4b6c826867d25ce409404b80431f6603dc82e8fd905222ae494e834705520ac41288725154209ac843529da53a48ea973c23f25b6413407c8fb3012e00b4022900501fe03dc82e8fd925bf191c03281ad01360a44922881f103a205c45b8903127e235443c8841084e079c09e80dca5b706cc32881fd248e0d34845879721194a4e323806510e621ec49f88b711822354213850d0ac200ec94c483ba0da41d441d861125b64a4c96f52e3884a4b86070923f119d4b7e836867b0ca24b7a96dd2d3204a08dc82680f925c120ee836907501f24b6c81292e310764a4e2339292a5cb193433b483b90764b7e82692df150d20ee41d8fb2a5c708dc82692e19f66417410092d50c8e01940d682910136078c921887310f6062449f88b7102e2354213850d243a055480280fd006e003296dd06d20ea04cc03192d325b64134323832b2442119c8418511084e234c481887924fe4b7e105905ca443413483680f720ba) (q (ReplayFast.packedGroup 6 0x24b417180fd109138e680290831096001471c92d5000a49745474e39810e420c425803f000a185c034850d1c720c943b98383070a056484682e301fa1cdc935855f09ce45b271cc84b000a38e41a792649c73001496a8a82909704cc4254e3585261c2c8fc48cba3ee1992425d05d0402001431c86171096230621388d31206246c438c71f0cc9212e82e8201035a001431c850d109649fc0f183250ee60a4c8b0908c9097001430b86391c7238d43cf88c0902f06b40028639010e245c48a893f127a205c42588711196003409f81e7084a035c144929500ce3f6296ac20f20b94a760438437046601ac351929c91e31ef484148c1807e21cc43d893f116e230446a8413082a109c21284f309d216fc239857111e214728c0c1b306aa460292fd25f0cc94b1607b8086a56b11bc8c652b3869a0e12952c1b3069a196c0fc5293919624f441580808d4706cc351522b8cb248aa8b0d16121114a0630b9258a28f451c1fd52778cb60d348c94087810e41720f2c1ad03c949d60d6863b256949762989264a45f0f2c1d651ed835a4af414e9280a2c349dc00240879c6e021a7a7c8b7106a022271bc7b7000923ee0d99274906706b492e40879e9e021c22c8004886f149c83640879c6e420c9528f4f2106021c71b91ed200a10dc83680311c6e420c0438f4f000a089c4ab9293253a001411380850cb220cc82681b3069a458221bc0312106001411387b30f4e422c84687370a5a19643c88437204a0d548268057010a1964419904d03660d548b04437800a48bc0188005044e015404284030cb220cc8268079086d23c6478893b11f547b671b908323da4a96296929ca3db420c293906d1c6e3d3c8f6902500ee041c0ac834f253b0d4c84651ed800a015448e904d23da17fc2f98659255a42343cc908aa3db00141138035010620ce002863b1066240c43c920d23d94a4e02b8055209a409493ac34b22c1495631d887ca45f1e9c846520d80e645da8f7c6170c6a1c2c3324e379c6e420a8f6c87d1fb1468648d8e3b920620cc0444e37a0ea3d3c0028087044e197c2368005089a2a1a351c65b2565149e3dc8004810f001432f8245010e409403a85270a57100c32e91a08a4f001432f8249010e40941228f4f20ea11b402c8005089a18e41a58075036642142868427119624f441591ef200a041c29580591c7638dc8f6852722861a8c0169255015200aa8f7c059000a113411391ad8062020a842c5630342055a48ec07922e91a8e0028639089a089c351850d23de109a351c0050ac2140c93c4087800a197c1228087080601e432e8353211a14b421b43538f3e0012043c08708723d3c02a80050cbe092412290750c720d4c9298427211a143432d834d24e9041641a891d0cc9021e7a780050cbe09241228087064a1a8c082483f923a20d2351c055000a18e4226835324a6109c846850d0cb649d21a9c005089a089c1a944338e2a1992217d1fb0109021e0438105a4b641d2043c055000a089c226920d15c5001684281050c9e100c0438439000a10cc7a740058d464b1484281050c9e100c0438439107e00143518087066a42342178457210544ee03f826b210f20cc164890311213ece43d85f1116e2442490c07723590016002905c89fb13f42c748778c9e21362018920907f44ec81240058d4606b402b8005211a19140f28871127a20ac01a807e800b021c21c9085020a193c3518057035a24c4812883f00e63f6414881df10e221dc49e892d105621340024931880601dc29a8434800b021c3518057210a0414327840308720012217d085020a193c201842f010d1a8e84281050c9e100c04384390d464132495c061245d10ce0368432924310e4219442f887248aa002c42f0a1a050c002807e907f04140438439231e4212351c07908650416082805120ea42147d98f4f00d201ac0339025209a3f640d686470d46192c3269089211a0a74257851b066a20fa351d05d1f663d3c94e9085010e41d411f84390cf6189c8439247211617dc308867d0dfe04140338fd900d64134034902500a238ec148892b21121f4c351832507060e141e187d912420cd48464921864a1e343768ac68d470a4432381ad03ce21cc49f8921252609ac24586a292570a4432381ad095e4a944958931126a22dc4678875108a10a40f3813d01c94a7683a81051f663d3c035904d0c8e019c7ec8069204a0144842906d20ba082c0c1887b116e235494e864b0c9a422484684af0a3610a294ed05d020a3ecc7a7806b209a01a4812906d20ea019c7ec805104160a440c18871127a222c94e80870872421433d8627251e421a952c4af0d061c1436f529d820a3ecc0458f4e9f674a9483a48c7927e248241fc1e7115610a20a2c18902a9041683a810502890d1e49e883e860724d44954105810e10e4842905d020a08fc9108097200a00b40218fb3060618cc328864b0c9a4134844908d0526231c1a39024a48b09ac30e848b24d10d1e07b929d1fb20c942578346918f06b403180ff066a079c439893f102e491496a4303810e10e4842867d0dfe19ec92386110c4e422c843826b09160c0c4638903124a1f4c35152d3a3ea0b22967c28905914a5e01080f0a48706b49674145828a41d2910c045012d210e415807e828b4884826864700ca06b4836908520ba082c9528f4f028a) (ReplayFast.packedGroup 6 0x49562288fdca48318e43908425241347cc26651ff80ba0a440f1924101c942163908711212906be0348005086206bc8429249040208dc07c920923fe2c2425391c31fa61c8c1fc9245185b3e947e98cad0e4a0a0c7ef826b185949160d38562a46f4224913c8ab227147fe7eb904b20b60174148872323fd482603484312492080411b80f908764822909c7230c8e0a44908c3f9248548267eb904b20b6390c02e8291097e47fe2b181a102ae0fe419291f5859a47d40ef5085800a06bc0348431012e03e41008237210a47fc58484a70f763f6a8ffc4311fae390c8fcc4ad20fa401e82d90070e4a1c8c5885085800a421422182871fb6417c7da904f23db129c8f5c2910136191c8df51b981ba49040ef50858f7641da721cfd71f62026c825905b052201748f580e1020e48fc0ac8875064a077a0d7c069012e01a48dc8e43237242140d74c89863e32247f141af80d210c450591b923da03e40d784a71fba1e9c7f251f7890e473a0d7c1af0bbe158a8f6d1ed210b489c8424c8985e60fe464451eda0f21e9c84051b9941601a42188b092372129c7ed87bd1fb946e683c87bd20ed401e7d891ed20b5390e90e8e3f8342158a505c43b00d210c44cdc45120f114661438fdb20be413c1d7c64705220a368dc9088835f1ee409990611fba38fc72190971f6e401c02f8643013600dc21288cf11aa48fc07080df051a0a540c4815501fa207c0d78a0b0a32063c42e881b075e05bc0c3899aa3db0a0c83d826b154147ae82d8fd72096400c7d881ad0522017401b809b01c2210491f887503be0c940ac80fd1031400614390011f963ffc8e5d1810c8e0a448dc51c5a2a61e2a8e1c4a7094a3f828dfc0e12482078a8dcc8d510e2078a8d9d1b320c2082c82851b38426089482351ab8cae07ea8cfc44f087641da8b5c5d50ac544a682d872120f125260c48943864a055a006d16b001924fe18186de927b197421a493b8c9e10d249bc0d7103124d6032928a926719148f5492d80ce46320a0c20d0281247e02b9236909718ec42544338c2610ca489c63f23d924463e79128921f014c92a49038e0a491243ec05710f9240603092b691fb019449b418380ca060a084c109242123e60d591aa917b1f248e547dd8fba46fa0bac16102e906460b181908fab1f043ea41bf835606fa0bbc16102ed05e60b0817882e705840b9419382c6064a0c7c163031d079e0d681e683bf06b40ef41e3835a078a0f0c1ad03c11f963e187e4916f11544964865917a219242cc8bd10b1207e45b881e912722dc4494845916e211241ac8b710692076481881c91a7240c469483d920620f246cc93311b1226e49d889a915f250c457481b9286206a46bc94311ad22c64a488b09143252445048e7926a239a41cc93f10710b4e49e82d2902724f44094685923e1a12324c9130c9117c648885f091ef243c2f84571920215c2459c8fd0ae122c647b8570915f23e42b8438d91660e3244ac8b10719206e457838c85a72254169400d90360032409c8130019207640e800c903f207c00651818c8e01948b9c4a7084945b632a9230a2c3017c95e513980ca49fa1afc40306bd0c8e2018322a11b06cc8ff508b8f9a484a0dec61f037942260329208a10710148d950758f9246e2836c5c5238500f610f803ca09b06c48cf410f82d2043a3a0c7cd0e81096e0da825a8fd31f2c3f447ed8f961fb20fdc1b303f507e60d981f888f7101423d418782ca061a0ebc1b103ad07560d881d483a306c40e841d38362074a0fbc1b303ed1a3e3e7868e8fb71f243ed47d98f921f623ebc7c90fad10d6201843485c306dc17041cf8362073a0ccc16703311f7e3e487dea04b01d48c049318cb224c27ecc075254523fe1f791c48fdf1f2c3f7435380f245ca143c05f00ca3f42002c00520ea0d4c02f88fe800b021c14380049c6f0d1c45f48ffa58a3f62143c2872112420a478c5e50dbd0a1e14380050f7a1e943d8906d211a422c29a86590a4f0d3c8c94287810e23fc0359025050e018c83a865d231a001471b906d010e4094143806320ea118c47842879c6e021c47f806b06a6149c32e884c85070a0c1c982869c6f021c47f806b1c6e420c89c904d06a544e60438e37210623fc035902500c641d4826c65d08c6463271bc8ff010e10dc95448ffa04a413489c8e37210521262b8838d109223fa8a0c455250144e6043806106a60014844c90924c9149e29392d8a0bb01b48c6492d807e4a02293c08706a600142938909211a18dc8029089125a413482e884b841e212a802c4631c7301b471ac655231924b6231806d2305242623184030a5a0d7a462c6870d812306939842490f70fac89c4849921222ca0fec23300d606cc8ff865705420a940fe45278c2e00121a9c00506a61edc841443780d608cc3514353886e0014293906d06a64234424927890e322dc43d4849810e011428183130e6e49b40959141255a00a401383cf0b6617cc2fa8130886708942194817842649d20fec1fd06820eb221bc0050f6e41d4002843f086e4a748269005000a41d4424902524f2001496a905d126e423407f80050c721cdc30b803f102e0c9442590890ca61e4428688c0909706b471a4817800a185c31c881710e121260439083200a0014034884b0c2e00fc71c908b0f3213dc8468415069e14c4462838302b2)))) (q (q (ReplayFast.packedGroup 6 0x17c1d792f520b10bce11f82011c5a408c825906b00b647d209bc00d026e3f447ee8fd3041e2a1c09b82f31fa1144e8ac840e85e700dc7e6800d1fba3f4c10780051c663f5c47e8fe505e6144c8e148ab83ca22ac21345138ca600147ee8fd30e4225bc4b68b0d162214447ed85630ac21cc40d387ab0d0e2bd47f1880923822c4a179c20f0e4218ec7e6808b05e63f5c844835fa3b647aa179c20f0c7601841af926d1fca3f8492b8293109621d42f2893e826f003401b80051c66144c07c8137094e4aa4543413785e62fa4954805b161a144409b9051208e41fc8274137961a25ac02d92fb23024ab446688d5027a04dc43881e70522035c7d6803b1031144e719800d006e00141008513094e49ac83c451385e6016c10080f90a262c3402d85110a322524828904720ff18e439084250ac6233c2ea9278929348dc09e92ac8a2741e4825905b1f6218ec04d91be85e7408c25392f6835f417c289906882070a440f1400d801a001492a8e2d0205003601b8005129201ac49e81af046e194404b9221248e00b402192e9001a10dc21d907f0f2e4202006c31f25e210ec02d8fb1200641fc04d80ff05e613dc00641af929201ac49e81ae92934af401b80051c664bf44a492e9087629aa4b1c38f06c1003608d8963001929ae02d80f9000a412c82d8fb105221c8c04d85630cfa17542ef8487099646e43258725248e0a0c83d87d720fe126c1358a6a8997132c07051f5865647d24a4ce33000a252421d904a9293001401b8e3304024bf411f921300b64bfc8359059094e191c4a491bea5ff001401b8e3304024bf411f921300b60cac21d91f5a0b60a4439183f923e9484e8119021203a407c02f9212a5fb38cc0d7c1af00094bee31d864720f146fe14891bea57b4af400248e98c9619ea422c64d0cf5132e265884511d14be602f9021203a407c10583aea5ef407402e90232052407c10783aea5eb0cac91b52f3989e04f463352f1887641aa977cc75027a314241dc64d107546ce8d9906f2092083c82c52ed89ee334a975c5e308254ba621d9022a4e700ec31c91f724e6109a973c03b23ee18e446052df9f4e40a481192d98c72129c02f803b118247da96ac51119b54b1647388c2a57b467c036893b089e114484752afa0f241dc3de906aa5473e9c2888fb4a53b1c845f85027a04e40a43de9020a37312b4253907c9c6701b42184e2d80da24ea644c5d3033130b62e585e08c8b38bc719858e857b0e841b04101903a21e201bc00500d200dc009802d008601140808e2d02aa05640c48325253a19140cf91b71f4a3f4c2438c89050e3f448dc86472386192c54392471fc6188420988bf0df6079c15d82bd185932267e58fd90ca23f549238c88a3730a1c7e892372112191c46788d511ce21c426482bd03cd46de253805f255a38fc812865103f60a240728841247e458c46784250bc6190c7dd9001890e104a71fc05f094e3eac921809b01be38c6420923f22c6233c505c4130bc61092322d29d006e004c034815503120564716810112760114021802d000a3f5c7d890030136121c82d81a1095619440fd82890c8a104445f88c3068e45bc07180bf095a09ac83e907b0c4e1c9433c464589ce13bc2ae90768957416c7eb8fb101360c94255904b14160174148834f01ba420491f8645254512ae2558fd69c5b01a4080893b006e004c002919f1c7e0552505d04b20d6082c82d44ab9f62412c82d809b00ba0a448dc410388763f5a080c037008600b40098069000a4a74505900102aa056419292af020240941a581031fba3f5c7d28fd50c7247dc250d1631fa6245c3908171844a49d2081c4a720f242043d3906a820306240228043005a00140808fdd1fae3e947e891f7117e1bec89c820f1fa5040625384a1095641e47168e311f62400c825809b23ee06b402e88bf1186204c1a3916f020604048db80dd02e205bc14c829b10914ade46188e709921c847e952af800a282c58452ad80be4604467923f01be039404d82911f594aa683c904b041e416a951c87503cd4a760478036a487121c7d5500180d210c2721d15924e9266e2438fae835f10ec4cd403780d200140d78431006e025c1008237047e41648248fd520d6191c02e8291094e390a01bc069012e01a421881af000a400407c803704663f54835916b894e2c22894d16b099900de1008243006e44a42538fdd24863f6c2b181a1255e1e7c7f252439fba090c2ec8b0f0342055c1a787a51fc944a683c8fd72096416c8948fb10c76017414891ff090e490c43a88e71022133a94ad2750c2e00fc48b928ba2c61052935d04b20b64996894863b23fe497637d91eb922a49d2800c20100d210c40d7800524ca49ac11980f923d6129c4cd4e4383c621d491f80e11293026c07c8fae806f08047218037129249742ea85630a3100de8238037246e4004192919ca4bb252440fc549161900de1438fd3208e3eb40d69089246e026c01b88d5064a207c07e8158a3d7499492e8e43088a0a1c82891eb1f6d25264a48fdd1fae3f443909281a41242224a4c949099a238c37d91db250241e48449050a50347fc825828724ff18e421251ff80ba0a4431d81e2929344a439090510c8e47fc4a49236a4f3239c26652758c2e1992936c655086949ae837844520d549967ee84451fad497682d844520c1) (ReplayFast.packedGroup 6 0x3e47d88005090e026c32881fb051241f431e902300b603841a388e309921c4482d463d846e03e47d8803b090e4094840863d20b61c4426488e511c6458c494901d0825000e01b800d0872001449f84a700be266c21b80f90006425c7db864301361094467923f01c20a248469095052e4182001c005127e129c02f800d087218e421288cf11ce48fc4669163133600dc07c88c1200613342ea8b090c2e157c2738fb9211a0a24070800308293ee6253805f0c721094466916325b23ee420a800323d5409e8b1881ea00703e480148c1800a129c02f84390c721094467923f01f210dc4609091013647ac070902705124232848cfb50f4a3eea813d09b0f4a4242460c8c120bd400e39091b91f5a423404d828901c138b604d84871c59266e002800d087224fc4cd805f094e409c93c9002a5530f9420052798076121c921526b91062252921c4c911ca238c8b191db1415409e002800d087224fc4cd872320c1266e02f84a70c72109446791db11ce2454921902724ea266c264501d8bca40724cdc22501f2266a921c721204d47ae02f9161052e4b828dcc7210e12419271fc65b03f524fe01b800d2372150c2318e3f127e10dc3cf9080927f00348dc84630a8624fc71f51b9806e46e421b8fdf20f241dc3d29080a38b0b7484551b99fbe4aba072c2590c1d038e072800701c545c68ba91b8a04f41843dc9058a03b0a5c36f4fff8bfa1b027efc03700d645d27e8c68d014f029c12d4e3f9c7e41e423390769c7f118c232908e91831ef43d29059086e41a209bc20b030500de01b8fd1000a00344608fd70c8e3f4c21c8e3f1fb6119c09b8fdc9c7f00dc7e88005001a3f8c4608fd70c8e0a1c7e984390e461edc7ee8e3f238617648fb8fdf090a187426788e511c6458c8ed840f0a8e109a7d5c549167938fe2ec92809287194c8e248c19fa610e42328fdd0c7604de107872124ea245c8b1881f01bf03e47d24037801a10e40028037094e017c09b904701be413c23390510c72230421240df800a04dc823803700be129c006843901be40742888423118323344678839247e239c07c8fab2486026c01d84c9017e0ae407040df887201a407c8fab00be129c921803b1c7e062490e8fff09de037c20885ed11810ebe2ec84cc826f00dc02f800d087200148c088d510e2191c4a1829103ce129c467923f01ca04dc09e8b26826f00dc02f800d087200148c088d510e2191c4a18291094e233c91f80e1013604dc1d74943806e001400684391286119c82f9181119a458c2539027209703e47d650278076121c8f5854d0821250e0068439006e00148c088cf247e017c2538943052238c4070820f0136400e07c8fb69287003421c8037000a017c25380f9161104de4a180e4806f003421c8005006e411c825846500da04dc82880f90e42490c7d584c909574b1440f41458c3a026c01d826b01bb02fc8b88412806f0014006808d006e409c233907720b60a4402e81ad087203e47d8809b0076121c0a290230e46176426788e511c6458c40c83470df6104c06e85e3026a079a0a2cfb1090e00ec04d84ab200613bc20888bf068e204c0a280dc89574874083818909560562932c29100ba49aa813d05b087241e49549264806f017421c846308ca03e401b8fb5211e417c813809b0c76083c8df403780da497401b863b041e252201bc29100ba00dc7db926b813600ec24380e110820d1c8b1883911c6104c05f84c90bc60b0c8df525d8f6e418292ac189242717540d451f98a0a04b24a1c1891286079a8fbc64b0c4e1c9433b5027a0ee01b481351f5890a473a8f5d08923e6131a8e5c4ef082145ae31492e4a253169c2f0507f87de0eb282ac5a90fad40a632a9176902f018440b5027895a45dc32a9090a00f0c4c28240df8136121c06f88bf0821037e1a3881301be051607e81449fc702540064e378f764162718c05d239525268ff872124b914660bd812a85e7169c2484137895a45dc32a9054806f12b48bb8655212900360028037001a04dc035893d05e63f347eb8519012e010c7d284871c6225247ee4e3180c649cc28d8fe50d463f5454382251fa5146611b82331fba1ee47ea42f3826e01ac49e800d000a0bcc11b80970086146425391f89c5b038471b841092df408c7d384a700be026c243896b9c620382179c13700d624f40068037000a0bcc4b78097005a010c022916b12d52c2683092e71f5925ae02d90791f62400c40f809b01fe22fc4b5881292df003409b806b127a0014119916b12dd29ae08f810e92df41e449fc7b920d5207e01d91f685e701ac49e82f3012e010c96f42f3a05201ac49e90230c72017c2538425119e239c1199027203e1c848944137801a00dc00281371c5a0bcc7e68fd11fae3f4c28c91c3127e03e47d28487103e3f6c33e85630e4a177c7ef8283093609ac61b481f8c8e01842888427119e239c33e86ff103e133a4a4cb0d160e146c2888fe51fb6211431385630bbe126a49fcfd31fa23f3411f8fd506560fe45718af507ca10041c883568a33003458442f3801a00148b582f2875f03e47d342f3800a003409b8e2d05e646e407c900685e704dc716904b20b60a4401b902300b6001400682f314d603e483b8fb10136121c070834711c6176426342f3840208fc17984a725f20ebc8249047161a14449688518875f)) (q (ReplayFast.packedGroup 6 0x3747d1822321c120de89290e12232080406e8fa31e4e3c8c11391210c5625240ea805100f201c418791071ffa406c22380312526458213cc30904f1037607c80dd012a037410088cd21e608cc86090e113364114030823f224218ec11c90991f9200e413288f910ce1bec0818ffd00ce078c1499125232a245c30b8e35220e4464409c721088a199206ed1191f9203748708813106e2c2404b843908c6119c88391210e4218e40714b0990263f24870804721320a0c1328e42906f4384028806d00d6019c88390c123da3ff2409d0e11f92266c822803b090e2c2407b8ffd0136016c409806d00d6441c860843b094e4992409c99b208a3f248709221012e406c02380ff213206ac1328813106e02fa584c0dd21c210e42318467220e44840318721041e490c86084a5094e01ac89281711ff9266e7e488cd21e603748708069133610e42318467220e44648908639090e207c39088c301c6239c10784c921821294253834b224a07f47fe499b9f92266c8709249008e42641418b0904ca4464721c487092a2ec24cdc8cd21e603748708201047208fc11990992242430430c82650c7623a44359195111e245c88c87210cca0b2421c84450526441c892852f22d923367db911901ba266c23388cd21c203dc7fe8faf1f7208dc860805d237e026c7214fb981ee3ff47db911901ba266c23380f91f923ee48228921220e125421d848717cd3ee67e4809b1336446406e84671f5e43847db88cd1e4e3c8c02d91bf21823f547d290989f6f266c8708f271e46085c10590991faa4302719d25f0849266e3dc9120919b037446691210c6a18e48929005220d233606e84670c6623348608237248e1ebc89348cd81ba119c32388cc91d300e413291d6918300fc17781be90f7018419581e48a0314bc71944498c62075206ecf271e46447406e9099008e112403688e91f6e448428090c10a7a266c32e81fb10f623040e9499b9f6e448447480dd2132011c88e81d5118318c47dc450188923f747db9121133623042804fdf8be646327eec44900da23a406e90991f97011c04b4fbb8792452a7dbc79b08913ed606784949337112403684391336447422d911891d3037484c823d2242447411c87bd21e5112606e9099223a441c4749121089203e47db8201045e43047da90e11c6244627dbcfcb01ba42640238fbb03aa0f247db4fbb91d2037484c86311f753ede7e5914b223a441c474912108923edc06e9099008e43847ee90c11fb63ed27eec06b012d3f6e1078291177d23a6883911d11d2110c88c48e99f6a446406e9099047a18ac7db910701f223a27eac23d008e01ac4a448e9894e43847e4809b23d623a48924fcba20e037484c8047223a438407b80f91ffa44647e4805f0886129c7e59121047a3f3631581d29f971c8493c4fbba24244747dcc7b1224d3ede88c9107012a023421c80dd2132011c8708f271e4611a44a4862b218207547db90f3041638c47da4fb78872037484c911d236a0c3c893901b0c4200fc92c88bf23b646047dac0f71ff93ec68ca89170cc93ebe25388cc9f4f129c92040dd8082189488e90e101ee03e47fe91191f92113c1328487013603727d2c1b921c23f24141849504ca121c5514e4381f23f22716c0410c4a49641778d9d919220840df4b098436080c10b912121823f64879499ba31e448213cc279039d230621c90e108ca448488c820f118125be2888443084d25ae390911892931944315893fa58607ec0ea887b03a51e6e036879a91a3011c0e748cda20e01b48c748c18c7603cc7e4871d01c5140688c85011ffa438431ec63b1291140610790e089fb18ec10a81e28937228c19d4495892a15dc24d44e58c8e019414984a50519128601f91ca83fb0a9c32b917e82e30a9c8d540e39c86207a06fc4e50e7e043a01bc50109f9003607f813e8007000c01b800d087200147ef8fd701c63f34031809501be3f6c2888171086e3f9492988cf11a2239c91681fd1fc2470c7e983af8e220eba0fecd9d1b3601ac32b81fd25860c9491e8fcb061623320b8c00301be3f6c3dd8fd481bf0014006803700063f7c7eb80e31f9a018c21c84671fba05c47ea84371fca146c93980de82e3000c00684671fba00147ef8fd7087218e407c8fa50942207a071c0031fbe3f5c01b800d000a3f8c8128fe501c63f6c0b88fd90f523f520b8c003006e3f8c7ef8fd7000a00340718fdb204a3f943d28fdc81c740947f2864300d603e47d2843908ce3f7440f80e322c6470c48b865725863f4c1a5872102e23f52071c0f91f4a121c95b881e800700dc001823700d603e432881fb0512003423284670872001431e84a700be038c4608fb50136121c01d896a918301ac11b865103f60a2407c84a700be4b0c19288c125463e9c21188cf11a248fc91680e10016050a466c3ff070d230602f84a7013600ec070896f247e1444467842281c718f402f8005094e00dc001823700d603e432881fb0512003423384391fb240940718fb52126026c32192e281c7017c25388c1243a062407191b7247e00ec467927b1f75230646087bb1f5d230602f84a7013600ec0708e2d247e13bc467927b201118f601b8003046e01ac07c800d08ca10e40028fb1090e18f446091708c7b119411b80f91f62001424384390c7a230682d814523ee41ea31ec23700d6) (q (ReplayFast.packedGroup 6 0x8d488c909921e606ac01983f922e220b4415882f2496458c8ca91db111e239c17882cf059a449c12f8263052a114c3128415037e104c27382e305ca120c23f8765116a1ccc34288f70c92129c21184cd0b6e134c2b8417f8dfe3ff487082752242446437186cf213203747d182191e4e3c8c1a290f30132195c37192c3068207ec15282a1075a3f8402984530c4a020c4169163232a105480081bf09ce3f24171817f106604ac80d483381ba3e8c2298833022e441c2538b5a8d9f3c9c79180dd0d9e012c07d46e3868a43cc7ec90451fc203747d18053001e01e48838447094e0dd410c90990c563ebc0ea808120360b8c188882d01fe449c8cd84f702350dd606e8fa3088e3f8404191f1105a20ac41785e322c6476c4738423099a143428885d5223a4a642af434581ba3e8c04c865700a6088c1fc83450032003c03c9107088e129c044882d105620bc418919523b6223c47388a9084a0b3416784c90bc60a2412e847d03f20c941ba82e3039e426447482ef1f92406c0bd80d2868b03747d182230132195c7938f2303f60a241668891249645c401680330dc509d63dc827484f345dc29787bd223909d606e8fa3044e1bfc04c865700a63c9c79190f304ea07e429e92c3054a0a84883801b001e49ec84c925f075a0c0417085f703a909d687980dd1f46089c37f80990cae014c7938f2306960d141a0904504ea0a2415081f1075a09e401692ad2132012c0268fc92036026c22c861701fe020c416924b1032246c2f68664a55b00b406e8fa3044e186493d9107231a10e49564279a1e603747d1822700a6497c883918d087209e484c80330c324ab6041882d105e421e8ca888f037e0b3417183f7070d09e606e8fa304f20c247e481cf106e097484352a3911e0b2292fc0dd1f46014c93d909904f2497c7e4527b8c72113493d427586820d1404c865701ba3e8c02981fb0032003c03c9107089a18e413a909924f700cc90ec61923d909d67938f23243a497c7e4827904e9497e31c80dd1f46113401791f1094e446290ec1cf03a60c242fa825b0759472e346825aa2e745cc88c51258c0a17d43b24fb18c3218d43858fb111d120de01780530105026604c9121224a487492f924b1236472c8928099224218d441b9274a4cb08b447d525fa39620dc916c0dd01123e8a90ec70b21c147b60828082a397026489080dd23863e8a294c5290a46163a8e1c45f223145fe23e8412a26703740418fa28ec701240bd927d0ec6139c1718d9d082909d613a83aca103037401a8fa29f7346843324e33861e049a4a4c6350e12129471948438c4a496204cc0dd1f4602648838e43224a0264883863f01ba3e8c41b803523e2129488c4347882a104c2cd84d3091a23644594099813220dc89280dd1f463c9c791807322320d1c000805500ae41148608921223a1174044882d22c6465442190990d9e012c0268fc91f72406a421d11901ba3e8c490911d08ba06cc0398403200220cc7e4901b014a44ca1a3c09900e621dc892883721c203747d18347203600c403f882b0df60ebc860882d232a458c04c911900e63c9c7918fb91f9220cc84c804b0d9d20ce06e8fa30062193c31281bf24b2230417b911d21e6449c2308235248d0d1e88c80dd1f46420401a90e1224a026488c8073106e03747d18083105a20ac8b186fb075e430441983471f9120ce419804d20024262419cf271e464004371d0990d9f08c44a443af8c8220ca1a3c0f50133438441b912501ba3e8c7fe8053052e0ebc8798fe110861bec8ed83470d9e4304328823522fe038404c809b1f921b8c88380790a7a07ec1a282af04a2470c0bd804901a611f488c87112102020c26488e7105d470e7fe83af21e603747d1912521c2210c37d86cf218208d48ed80530dc6441c29e83250ca201e47ec9045258e406c07f91b7828614348bb4843875e43cc7f080dd1f46014c41b8842a12703747d1845322313f8606e8fa3005a00cc018909920363ebe11d862b0ef30c3c0ea43af81ba3e8c01a83ae8dc3117488c43af81ba3e8c8709125052e014c41b91711056476c49486e3220e46dc1d7870f0dc11b8e7d791608d9f190443e42f185e2424a1d7d0e1224a20dc14b80dd1f46014c8b8882b105e223c3bc83af0df61b3c0818fe121810ebe41b80dd1f46014c8709171224a46dc41788e70872118488c83af22391b8637085eb0dc546de892917f895a44628b8c0dd00fe3e8a84dc077231d425e23e90958c4a104a811c641005e408a849c623037d40063129000919b18fc01788cca12311dc347508d885e1052840c0dd08a63e8a83ec64100ae408e14e900981063f5690081e2961318fc466c4a523e120de89280dd1f4620dc7ea9121119a40247e4804b1611407622b911ca0133f54890802d001e03747d190e1041a088c10c90c121e642647ec804d208a406c02a8081105a458c88c8fb981ba3e8c7dc8fe5220d4016327900388c219ea7f2d18f2232118424384a12239227644e9126919b233484c862b0872080406e8fa321c208348608fe38ca219ea466c0dd119a3e8a7f0c079231d3f5606e8fd51f453f7632e81fa9fab089c8704fb98c7e016401784a51f6f4a4c2124faf81ba3e8c721c447223120de06e8fa3106e2c2684c88cd8432438241bc0dd1f46233487988372182266e10690e0919b) (ReplayFast.packedGroup 6 0x476c213850d0df644e4192829b023206540ae40bb8016448404c8119001a05c4860804d1f5e0a6c083864701ba3e8c02b8141001a065496d917d0a1a0c94455400b81ba3e8c04c800d02e2430402b8141032e002c80d86cf061e449c30a8035010a20b48b184150e9a2a02005c197013200340b890c10c8e03747d18057028200c4042882d1056476c844842700160c4408d400b8b7e03747d1803122c620cc04c800d02e2430402b814101aa1b347908f2503aa012c7e48617082a207c05d84d300160a920cbc099001a05c48608647023203747d1805702823c9c79190f30536093c80d8031010a247c416882b0512458c37d91db106644e421383250a1a1ecc893837500420c1c0cb815c86eb0034199c19501e10c1e00880ab060e0752127c6cf0b69046e3d59126823300340378073220e03747d181192242113414d809902e24304323904500ae050488c8333061e406c018808510561bec0f180ff22720f6c06e8fa3089a050402b830f203600c4042882b23b64224251882d23360c4489382e3023613ac127433381ba3e8c0068073220e0464890844d001e02640b890c100ae05040ea86110c6211b4893803517960214416874d2515093e06e8fa3089a191c02b81ad0282003406a80990d9a3c8479282e3061e0c4480d912700621854042882d1056492c8cd88190df6476c48d811b03c6422440984f5049e127414f88890ae10a968b18057035a00d430b8819082a104c23a859b096a2094459429b813200340b890c10c8e411406e8fa300ae211c8794119813200340b890c100e6441c323806f208a03747d180570c9618ac08c90f30cf610e44234119801e18ac0e9825d001a01bc82281d505c602643258171218201cc883864701ba3e8c02b81411e423c947f082a10622406c89380ff23c219ec37f8439223243840428375105a20ac41784a3093a466c37d888f0236046489c81e3059e13d427583b506620ccc14588488283003404c820102e20504860417180e205c20a0c0dd13363e8a006c0dd1f460424860800d0282081c370804d2131050684980dd1f463ff40298035010620ac37d810921820a940a0909301ba3e8c7fe8053006a020c416919522c6003408490c10bc618ec20a912109ce0a8484c81bf05c604ac87088e902f63f220a0d09301ba3e8c7fe8053006a020c4169163001a050414d85e3082a104c273927d1f92121c88c429ba12603747d18ffd00a600d4041882b0df6042415290c0828343cc84980dd1f463ff4029810921824114195814121c10a6630c80330c76014c416882b232a1bec47c81bf121e13f40f282d1076e0a6414d88ad10fe09c2370c00d0212430406e8fa3040e084410a909921e63ebc89044f18f6244720bfc2e30255003608490c101ba3e8c7fe8053203600c40bf90f3042201fc416800d22c6411437085e30c8e18ec8839121124213c2371c03108ae4962370cffd01ba3e8c02981092182406c018817f21e6084403f882b0df60a9608190e0801b20ac96386fb105a06b419580ff03be24dc006417fa03605fc89082a521c1188e29791768a3b229c28e42a58212430406e8fa3042a00c47fe805323fe21e492591c3010505fe08490c101ba3e8c0bf9099040e00c47fe805300fe042486080dd1f4605fc84c820700623ff4029882d105620bc8b191950df6223c870829102060a940ef85e30c8e449c19281bf220e18a4171862309e3447437084f08c47026432584610cea1bfc16683f7070113c606e8fa3006249620bfc17f21c1097e21c924c82ff3ff408490c101ba3e8c106823b0c5600c4029807f105a20ac8b186fb0206178c3239107200a44740bf80ff208a01dc8c7843924b105fe8cd80dd1f4600c408490c1035a3ff4029881901363f2402581d505c60c4408d84f1224d042606e8fa31ffa014c04c90e102fe097c890889d21e63f8411a901d224e042480d82a521064262152c2190c460bdc371410984be448444e90f321c203747d182a12132086408442a1809a3eba084c25f2242227487982351fc205fc06e8fa31ffa014c084886d2496020c21c867c821302640bf825f22422274879901d224e188c7f090e123ae23a47e4804904be448444e90f3046a05fc87080991e4e3c8c54982b9058a29fc54282a5054205ec1ff81090759227606e8fa31ffa43840298223113a42640199171105a458c8ca82f1224e22d417182ef0c4a406c47489b50a323f2244ec25f224205fc44e8098a10718ac8f0501d8c5208d48f04b5b846207524dac0dd1f4600d42738503203a105245ac0dd1f46088c019805300fe20b48ca8625037d2276315823123c102ee8b180dd1f4600bc419883903a2097405d8617082a045c08989b5103120ce308863111391cce03a834b25851b8e0df886d249601fa367c04d0c620c5c0ea425f84be03747d190e1044e05fc38f8a9284bf03747d180350132195c12f910700f2213430b8ffd00a643841138083105a458c209865f02fe44643909177231a11bc2ac8685965612e45a14649806a0d16041924b1236098e38f927484bf03747d1844d0c723ff402983451056476c8b9417f9ffa43840bf826304bd16d63d99126868b080491642958c3223a20c0c1810b6909d6054908284c7197c398425f84021bfc06e8fa303b2014c04c86cd1e423c94890866f0462))))) (q (q (q (ReplayFast.packedGroup 6 0x472a917c62d0a0948b63e791338d16163a18bc317226548662028490a397165424651c38d5e1a9430751ad8ea61d64307518b8bfe17cc3b2517d88de11ac8b9c64f22ed45c67c9844121ed3dee21d84531ef5454e0f482aca2830f3c3ed4fe58b663f92893c3b3056e449a4a6c393071e07ac4a651338c62075a896c1eb04810ac62e787ec855b0ac41cd82aca24f093413851218d6a124288ec6ed21e5446631581d6a20f172c879c3f3230d43862d49164a183196c0fc509989c6043a849c3c722c9420e2ba853a8327171c1f1877b03254206498893d06b141162e791bc85ff0edc0dd837105fd40be31781d29e7f0d2c03a917c832704f43f2912d0325221e06d8f3e853f221c14f501d8c5e0742443c863110d406e12682b904e13ff635281309fcb0f3c8b2448d88e612327f0c62d25713f263c087871f5f1acc7d2c6a90c1d266e2d483cd0b960fbc8b287ed230e1ab44cd4f25879a3c92061c0c701853e8e32886748187030c01548ef8afe125a414c82911dd3d062d487da9e7f0f742e1813d0ee6064c19d8f27914a217a792c5a911c13c8632b81f89c871bb41f982ab136b01c4157499b8ca604c24b5c2072145253607682a8927323bc41482fe926f2164477491f88e612d2480c0710055238635b9164916b1ae406782849167462425a48ab8ca61e2a453c6592461145e06d85c50f861b6c25a88dd11c220944578865129a064c28b87e4913b171409e841b2316064a44ac3e7055d222627d858e910b0b4445642eb85d609ca437c11702f121a632881f8909b236442a48338cb24172370c63103a116d602681ce89e307a415442798c560742127c0770861065e0cb824f00ca018c79f424f832e3d740308f40832f015402b8059205d06163158183808e074a0a4c21711d10506029807e81bb23044348088801b01240978165030a163a005c00d01ba3e8c0a08279212642040a4800b049e43820a4c6250015026637b85f50ce9002e04c800d0292041488380dd1f46390c0cb800b213208ec87980dd1f4602640068149020a441c11890c10c8e420413c814109e2247c41582890df6476c0c144f58c8e078a14dc7650ebe0b549174183830644e421384f52089052687080dd1f46050413c8439006a052414d90988a7f47f447441498292441c06e8fa3006a065c005843904f205040068231047613c486090f31056191c37d91db10f6078c0f28427208a0a2427ac3250a1a16d20a4c0dd1f4600d40cb843904f20264325800d080601cc23084f122ee447488c882d105614348b191950df64b1c29f912709ea4264370904502923f242438fe50822406c273886e8293065c0058231218206c406e8fa3006a09e40a0800d0096029401581070292406c07892590512178c0f146e1832e002c11d90f3046243040d880dd1f4600d413c8141001a240419592c90826050c80d848701fa013490c8fc889eb03747d18035223a10e429f9127032e002c33986710282003404c8625200206fc92c84151f920b8c80d84e7014a1d94024860d0e72454c01585cf020e14ea13cc099032e192c005800d01ba3e8c028805500ae016482290c1220e08c484c917709ea44640528fa4832f026406e8fa32242065c84c86e100a2015402b8059208a430488392650cae09e487946e1a2421b843dc90f28dc320cc88380990caa0034039884d01ba3e8c370891b249600d427846e1a242002c0cb9099045a430431d90e11066441c04c8655001a01cc42686e0906703747d1803501ba3e8c890844d09e2492c48d90e11066448243fd1cb075920ce06e8fa3089a18e4370c14104c516d60ca806f252e057223ac03323fa0a520cbc0dd1f46065c883805922420504870896b24f5065e0068475032d13d60fe82a7029e03c2278c141226513ae02a808288eb448404c8655001a01cc42680dd1f4600cc0dc800b0282438414a8249048a21b40fe924b0696020c02a904486eb18ec02b84fd06ea0792005c00b21c10dd616883db053e221444a400ba12603747d18099001a05c486080570282002c84c80330537020c416919505363f24199c62511d10c1e31d86190e421992152c3f50ba61fb214dc0f50019093e041882d232a23a40cbc0f51f9104662e587ec820b01cc71a400b813203747d18119001610e471a8e43220d002e08c80dd1f46026400681712182015c0a0800b220e195471a9177020a406c3679127032e448430a824f0aae446401a842f01ba3e8c01a852f208a18ec04c80571e4e3c8c40f84131f9211f413a88470a5243cc0c2830f0255093e082901b0d9e449c06e8fa3013200340b890c100ae002c88381191c6a065c2789120832f050406e8fa308c2447401a811b885e14fa082c1190016441c04c8655001a45dc2868e3501ba3e8c0b890c100ae050401881052242118488c911d010a13bc41888f50bb2154a082c0dd1f4600c404c800d02e2430402b81410c76185c05d911d0ab244640428939020902ee01891ad23f64502005c099001a05c486080dd1f4602ec80d80310236002c188912724e203747d1803100ae0504217400b8016448431581d500963f240a09119092a121c544411b81ba3e8c05d901b0062026400681712182191c08c90f30536247c144811b00420cca08dc099001a05c4860864701ba3e8c02b80bb203600c40a080851056) (ReplayFast.packedGroup 6 0x105e03e80fa838f0e8c2c486a31a1d035e1a28015002e0e541d382850b1a160c1ce857b0746162448880d70556071c10089950432089c1118927082e391c78688931d65249e1d185891ace36046b888938c56194435191ec882f15ec2c68345074e0e7406b82ab132a126438282af005a0e54142826b25b64bdc95e865104d6059c5c5816516be1c140af861d12062494493883d232e224c20b8413255e10e48c68d14a5ef122c3958c3ea5b71874481848b08824ae64929197082547b63078d0fa5161d024cad1ed1a3e09ac6878395074e0a141a2839d01ae0abc4ca8705005a16340af81650af6059c24c861d1206122c492892716be2e2c41e91971126105c957c59d01aa0a2405f82cb187a027c1ec83b50b8a064442e8851115e13a40ba51ed874e0e7406b913b81ee0aba4cac0f71aa1071e1d380d705120d141ca8285038e00b44ca87052572347c02392971ace187416491d7184b465444649958b1a15ec6c48d5104d6126495741c7874e0e7406b82ab055e0a241a2802d038e4a5c4ca861f23ae21ac44787190591071e1d3839d01ae0aac1578345072a0a142c6857b09320a2401691ed038e1c14612913b25b54bd61a5923aa5b7110496d4c25a5ea020a0e3cd8904d6122c5d881c703d208b46128c2b06ce3aca8f6d1ed01124bd6416916325bf187495e8412a3db016421c92db257247b476752db887247b46ba52b98e0a09ac164888d118e240a8f6c65d06452656016858d0b0615ec2c492971c8e1c144ca82c91122492c044807f087201648f6523d888238ba8f6c3230c892656319865d0ca238bc72080590c2611348f6430380aa48f206bc395074e0a141a2830301ae4a5c96d8d672572080410d82031b0226546b452b98c3e1c14341802d2572475a96dc57b0b1a12641ca83a7050a0c0c94b8c42a57321ac49192bd0d414abe245808f1761310e2458aa281af4a5c2c6857b1b12391c06b849909162ec410d82031885035e6c4802d0b1a15ec10081bd10d645bc24b8ee9091216342c1857b0b1205ac0b38c1d171602fc06b8fb981e24662181c395074e0a142c6857b09320c0c6c4848b04d62a8a621ce691e1a265632881fa860715ec2c68499068a011c1ca83a7050a1a0c38289951886347c30e83031ad207ec31986511b02089c7dc4303841a0c0a621c16b02ce09ac2458c1d188603c49744c43983a160c1ce81fb0cb61fc462186db187926560268047005a071c4ca826b02ca122c30e8903183a2d7c61289250526465c2098417022e373c693823108b2378a4cac2010e0a1a0c0238d1f0c3a0c0c6b482311b0218d47dc430382d6059c149864100ae078c43a83030dbe03c46ae84ad1af10d161ca83a7050a16340b4839d0af605ac1a292df036206e494492db0056126420192f5132a09ac95c8d891aea35a495782ab0e0a0a4c6c089e7047a19cc68f844113b52656201857b0b1a12641d38165073a361478c8ecb25ee0aac732829313be02e44ca52f78c7e00ec100822f04623534784844100b2020c385883f24e94bd61ca83a7050a15ec2c6849925ed4b7e1ca83a7050a4b7c97a929725ef273c95e92d91b094a5e97892971b094bd62c6857b09314bc6132826b1c894ba69748297052239a2974c58d0b0615ec2c48d9f05264662973c16b02ce03c296fc395074e0a142c6857b1d1e4b7c6b652e181e2368a1a2c395074e0a142c6857b068a3a3c6b692db25bf125c713826d139e122474052db9ada3a3c1ca83a7050a16340b4857b02d606c4944802b09320804201848b0c3a00ec73e92db140a104c04a88c91a6a20d496852db887e1104745823d1a694a260b4816b251134661008d690406083c6b38fcd1b010d161a28395074e0a142c681690af605ac68c826704d6359c0d8802b0932100c2fc8d7503a64af46bc871b0876286c50292c9812a19cc236500982d6059c078828920114a260e981b10bf200aa68cc395074e0a141a2857b0b1a126495e89cf82d205ac4e789d1005527264e48203043234c24e4ce25041a34ba240c4810436083c71244819c82080c730434582d205ac1a2802b072a0e9c14281b11c8a3614132858d0af6126496c89ce868b0e541d38285068a39946c286cd02d6059c2018ecb0076191c03284811c8a0994312820323ae272443344819cca100c76580650c8e00ec2fc816b02ce074c10084811e1208f46a68441010620ac4e4c6fb020623760f192891b7512061008e6508063b2c0328647007634641d3815f02ca0e7421f86172592465c46984150826207c21284270b36120426985bf115e237425a80d505220aa44ca80b913914b26323891b10263b921a2c58d02d215ec0b581b30056100c2fc849925923614765803b25b639140e98201045e08c46a68f0908b2016431c8344a5b709944e892d9890e3b92968c05901054b262bd858d09324ae42bd858d0932099c4e892bd891612146bc52b98bf2100c95c826b0916274295ccd751ace18740e98201045e08c468f8d81006a116402c8715256f18e48f652af9b1236143098395074e0a146b68169073a05ac6b482ab05264ab41338d67036200ac2018d7500ca10fc42552ad82d205ac4e489c700554a5e1338d669f73011c68f84591f7122f62d783cb11794a2e18881d0a4fb02e40bb525f8d4e1ac4307524d8972165405c8177109a)) (q (ReplayFast.packedGroup 6 0x469e02c805700aa39f472688fb1bf933be7458d3508b2389c0b28cef10da05fe0bf81be99df465c677519b9d2e389c1ca857b074616240228dd30a160c8427b82f7011e2f3a811ce271d2e087c11082091cee34d472684372045287e0b4816b0c16487a50cc1c71d1600241d38169072a05ac50c802b036206cc2fd860904fe389c726863b0412287a811c7991d35287e7408d6d0b1a15ec249845101c61bfc3624a199d02071c7458d6d0b1a15ec20184931cfa11442438a0508da1c7440f88c311ce121c22880f70992129c6d141c79ada00242c681690af605ac0e38ced143e00ac2018e7d1d02124c243843b140a286474284671a6a0164811872523363a4a811cd6d090e181c31383a7072a0e743628a1b04fe19dc11d880f080227ca50cc5431d02160c2bd85e10bb22862493c9270fb5287e1ca83a7036209fc30481b30012189c6b6858d0b060e742bd8e810926121c36287251d260aac8c389dd143e1b6c5094cefa0023a02676c16902d6469a621c29d1c99071e81181c70402005400b80091ada3a048ec8487188647dc7498cef1d023a142c1857b0bc217643868cec99df3a4c7408e85072a160c1ce857b0bc2461c2ec8cf10fc61fcc74d8ffd19dd310e6218f3f01f5408e6218d35038e08046b680091d02114c81184611cfa0164937d19b23ee3a4a8cdc4a50e1a49e2811cc430012071c100862701f63cfc33d4f4f8fc6336279fc3a7073a05ac0b3864b0ca23be615580f0988700240e3820118863a1423386271ada3a048ec8487200a39f421d8b06988701146e98d6d0af616242a184ef0a0e3a048ec8487089e024466944eb89de2fe20e3c1c71d0a35b42758d3508ae3a042438c431ba6224c2504c4388ae00b40268e2711264002496cdfd1e7e3932275c1c71d0a01146e984ef0b1215ec2838d6d1d024764243808f17f1071e6b683a7073a071c32586510c9e3a4c72682ab1cfa13ac69a84671d024764243843b011e2f9a275c06502d6059c220902325c1071e01680091ada0e9c1ca81c7008a013469a827f1c4e14ac7498e8108a623348008e7d1192248441a84eb1bf9237621c84611cfa2334740452b8c4e16342bd87250d0e0d1624986c4838f00b400486271ada05946e981c70e4a1a1c1a2843908c2119c73e8e8123b234d40278059090e1b1404181cb038620b45e68b5922c6045c20841c79ba600b400486271ada3a4c29580471a6a3a0422988cd1cfa118433d81c704623932295c04f08ce0024313808f0cf50d1631381ff8e4a19d20e3c057124224ec0ff8dfd0a1a3a6c07f91ed066a4a340a140d782d2059c0aa4009801235b474783450b1a15ec2c4861d091612640e3826d1c4e01346e980d71d0a141c0e8c4ef1631035e0238d35005a074421c84590882035c74541d18826232441a808100b2015c02a8e7d1c9a14ac6fe41c78af6163424c80091ada3a3c1ca83a7050a310a06bd18f1cf900261a28395074e0a142c6857b01ae361424c80091a9a011c94b81c701223b2c7728487087630da0e3c0d7068a00246a681c7012238d20e3c0d7068a00246a680471c8a361401681d1038e237478484511dc9237606b8345001235340238e451b0a0744016930083a30e9c1ce82010406086c7328f090ca207ec232892d055d071e199886d232e4b7a004c0d7072a0e9c14283451b0a00b400a80172606391402680091e12089c22c81c711ba074478c48dda5ce0a9c97b8e6483a31c2c31a80e31dc9071e06b8395074e0a141a28017002a00b46c293031c8a01340048f0908b2089c6dd8837105a458c40f8ee480134c0c72281c7001210e4220918f1d95071e315858d074e0e74100820d04463994757865103f6071c307868f02e24b5a004d3031c8a18ac6f38f4f105a20ac418916323361bec45492711e3a002477c8ecb11ba3994118865103a24a2c96182e31d5e1a061928680a437486c33b48dd82d6059c323887d11b93be6315864f1df211840ff867b001608c411d8e6524163aba77ccde71df24b6425040098c56002402c805700aa3b2c7328e15046224840e88ef905c649ba7a7cf4f23da020c77c8e1500b22484765530384320ccc436924b260a3c249818ecb00b21104041530584320ccc436924b08b220dc0418fb11b76015c78c92e7054e3992981c21926030ccc436919710ee4b7e8008ee4a3db015403f4f4f811211747724d0f813602fa06bc395074e0a141a280d71e9e16342bd849904d6343a7a7c58d0af6347c0238499252e343a493c6290ce9035e1a291ed01ae3604113802d08b235e48fa88939e9e232206bc0d723da224c6ba8655068a00b46bc871b257a187422984131186239c267918d08c217646be4893a3da035c1a2802d26024adc6c0864b1126249c2238d78924f00b402c8083105a458c01692de912736041a28015002e0e541d38285073a08041068219044635a46b3892703f618ac4495301805a35e422392ff80b205ac0b380f1054e35a410692fd8c8e402295bc0590e2a184c113844d256d4bee2208144a5f30b2414492e701f54bde02b863b20114b6e21c845f020a3b1a957c809059d112e2258ebf08ba3b0a225c44708963b6a8f6c26b072a0e9c142858d0af61264687d2bd15452e2e217841296bf4af45d8499582e203ea488c16b02ce0a9c07848938c0a4b5a0a2c48b0289) (q (ReplayFast.packedGroup 6 0x59c0d441d190fa21dc63781d11a82347c43e864f0012189c201858d02d215ec2c4816b18c21a1c3929285036200ac249804d0cf21b142438d2708c2070c6a2850709d54a16004887d18c21c9434386270b1a0e9c1ca857b04fe0d12630cc6f03a234c46a0887d01260e9c1ce82ab1aa20a4c3888d411a3e16342bd8493090e2f04630867318e131be0e88d311a82347c43e80090c4e024c2c683a7073a15ec2c482010416272469c82a1200a124c69385071a8a121c27791f7055635441498c6e83a3002443e8627012616342bd8589250a08041068223139235a472c8e510542401424985071b9e397424381d0a50b024c43e80090c4e100c2c683a702d20e542bd816b250a35a402b930b092600d4041882b0df60ebc9818d88a61b020c90083aea6174a142298d78a50b21f443b9284a613114c72c530788a63ba233cc0090c4e0e9c0b4839502d61a1c39286c50cf209fc0e181b100554a16049887d0012189c201858d074e05a41ca857b02d6124c94293038d0e1c94362827f03624c0601581c323ed4a16017840302d205ac19981b1005601349428057010620b441591630df60ebc7748deb090e12849438efca50b0ccc0b58169080606c4015804d0c9e39646e78487011220b48b184a1250a3972199c02f2602396471283332003457c8005301805e015c041882d1056465437d83af0666391a7d8ce591c4a121c1328c3690fb07f40498d811a923b847308057041a00bc2438453010620b441591630df6104c2f1887d03c63ec46db52f984463aaa97bd2f51c214b7e6b48e691caa49446cf52d988823a7a96bc2ab25cd4a7610c82231c55487e11a86769b1b19446c64927872a15ec493519b806600bc6b3502784320cca18bc04d062d36ce37d887d1b6d36361188676960f10fc69e41fd83fa20de22c84511a811ede3cf8d58869747bc77e41fd8126487c11387b7001207f46be8d790e424b5c96c8d670c3200cc96f924b12361994319863723362c1a0fec093243e07f438f930683fb16342bd816b02d207f424980090c5e06c490f80931b1a089c3db840300560d2c34386c504ba070c6d98837105e223c38f92f901253ec614492e69b67197c76d846f25390d2e04987b7243e07f41a5872102d605a40d88403005616342bd84931b1a089c0b28a93163e29640e180b915590d2e76d8ee90e164c0a0fec093243e089c3db834b03fa409c14a8fb11b6621b497b924b0e4220dc77450278126487c11380050e42409c723863501c5409e04980050f6e38f490f834b03fa089c41b8475a04e20b21a5c02f044e05ac0b3863900b247c423a8005119a0d2a6c6c093243e1edc00486ff1b1a4c04983434b894e391c6cd900901e20a9c71241fd844e197c2c685830af6162432284751f62015c02980551d9e39546d58e0702e207f41a58248a60f089c01793071d7e18e402c9298a603487c00480930f6e363411393011db64c1e449881e9b67089c23a8fb100ae014c77e8e5d122236ca980c00901261edc90f8d8d0cbe4c043975305951202d45205303805e089c98189171236458c925881f23da05747055303a3de49d4319863723363cb2980c6ff25ee100c01782270d0e195441b882d2496458c48d9303036218bc980860f103e49d493886371dda1cdc7785303903e0012980c16902d606c4015804d103e377a41bc02f106e020c02b805502ba37e44888d96a5ef089c132829508ea21ac0298055111e0b24144815d25ce365a6c6c6ff044e35f46bc92d708064b646b3861900664b7c416924b22c6465448d81bf060e35a40d986ff044e0b8c6b380330c320e542bd841523de49d4273874d1b1218cc31b8d8d0d0e2c1c970c1310d954b7e041805525bd4b6611392d7080605a40b581b10c5e00ac016804d1ac24b648f692df82ba359296cc82d2496458c48d927123de49d46c68d890c6e18ec3438d911ad21cdc90252d79aea18e402c80352533493c93a527b9ace35d402c927aa4a3026c8f5c4af23d5487e68f87b71a8a024c6a0871f103e458c48b921f24ea080410782250f3e34c469c86a31ab1487e31986370c72356469e919b8a5a45da811c21b0529401e2969276960f089c6c88e4b08ea3ec402b80531e5a39c44888dc694331a1c90247938412389a0e3c16902ca15ec2c48129200e049a049c093038e1edc745417f8c5a1e4a049c1c71d1635b40b38a19012605fc73e8639160e34d40238e27087e087c1048e771c9a3a0421b881f25ea3a6c45f8dfd23b6018c9284b07840208a422682151cee39343518e9b00b200b40b392f51bfa24b6949925282ff024c50c802d038e3a2c6b6892d02fe34d2496c09314323a140e38e8b008e118c7138209230639320bfc201045239dc8d384591d024b3440f4093838e3a2c04984511d0105760b481670a5e0552049ca191ada16342bd815d1d02124c2438a8901262c1a0aec1c71d16286430b892d005a3a1469a815d01061ee473b882d232a458c016879f1d36408c0bf804d1ba649c474b873706221d920bfc02d02ca389c0bf804ea047458c016929899df072c13f415d82d2059c02c805700aa39f47268dfd0a5e05741aa834b1d361e9c73b492d943200b40e38e8b1ada00240b386110c5e18b47138e972046466c69a804f08b233bc2738415119220d441082f11cee020c02b80551259) (ReplayFast.packedGroup 6 0x2fc0e1809d1a82027c75f8059006a024c6bc81fd027e072c13080050882189429f4261812607f404f813f013a350475f80350396194402c80090c4e08c40fd84410512020c415882f23b6223c130921b1d4509867ec86a31c16494c77841cb80b208041118ea31fb21a8c7058ef1088224b205fc09d1a82002404981fd013e04fc3138725017e080410681cb1cb102fe05f80090d0e024c0fe809f027e1c9432586f7013a350475f8059006a0e9c1ce826105524bf472c426180121a1c04981fd013e04fc392864b0dee0a9c07d40bf813e027475f84411a8102ce106864723e1027605f8035013a024c04f8261096e121c6ba80b30287050c6ba4261817e027c1308d75088e024c134863f1b124bfc07d426980b23eda130c487013902fe04e84871a3d0276004809303fa027c09f858d0af6027468f82611a5e124c18b8268800f10ec01d84c924f223940038839017d0c5e95f8725036205a40b5872314364c02134cd3d087600ec0b581671aa21c44252863f24a20b4c69188e511c603c48b18929051223c42094261872a0e9c0dc827f013a347c0498265001207f404f813f0a5634f46a884a523b230f20e1cef901f5044e3138112813b114c04e41138d0e1c9432589270d850276049800903fa027c09f8627013a35d402c8113040208346b481cb006a1bfc3929243028712946c4411380b2024c01a8083105a20bc8b188e708260b4c2f18d8923e202ce25392ff1ab90276049802f18de00bc04981fd013e04fc004858d074e0e542c1857b0b12027413f864500b202cc111929304d102ce4668316813b02cc0178093001207f404f813f0c4e16342bd84930226027410082310476395474f8057010620b4415882f10721bec4478d0f075e070a04eca891a2a00bc0af820d0446395474f865103f64b0c7ec82a103960a241928e071bb61bfc04e4113805e016494980590b1a15ec24980b3005e024c0fe809f027e0024089822301062334416882f1072223c6878143038708c40d8816902d60ca434387250c964afc37b81c303820a2401589eb06de0b1a0a1c009012607f404f813f0c4e05ac0b380fb1e7e03c414482c90dfe19da089c059005e044c0a18261064e282c25284a723ee0ca62c683a70b060e742bd858902d6059c1558fb8864f0164017862702be19440fd92c31fb2072c14483250dfe1c9493c84a502de386468d809c84c3016496641cb8ca219da0a1c059005e072c1068e5104c2050a169c711094a1322130d1631072104c68785e31b4e10940b884a51d65072e0b58169036205940418bb116b226ec416802b22c601340e584111bae045c5e6411380b20804118823b1ca2460432390091b4d02ce0178093001207f404f813f0c4e16342bd825d04ca0984416882b105e458c8ed88e7022609a424992bf05a6080411d8e9f00b202ca169d289009a0b4c38884c9094a3a7c6ed928b24e23b4a169c16f1d6649c49458f2884d316342c1857b0b121914715805904d208d47ec86a31bee494c725426980b22724169411384c220ac37d882d0126099412e802f001207f404f813f044609a408988cd01660c5e2958e4685a738948c086472012366a059c8cd22c60974017858d02ca160c2bd858909264afc20985e30bd218848f88f29094e0c5c8cc8deb201239a411880b28227458c132825d0b1a05942bd8e2f09264afc2098ecf0bd218841d78ed31caa0c5c1188ddb01672d64059811284d3024c11181fd013e04fc2c6857b00b2015c72a8e2f0462124c5444261812607f404f813f03a2016402b80551caa381c7ec8e9f044602220e8c02f010105be7238eb3054237aa09fc58d02d205942bd816b1b0235247708ec7005e111c02c8487027e099472081b1092611b45ba8a03140a02cc015804d1bc6044c0a1c82d0101044e8b188190226104209fcd811a923b84763848700b2111c017858d02d205942bd816b027e39040d8849308da2dd461b8a05005601340e58de3192a045c04091fb082104fe2438059088e00bc0b5816704322334041853f1e1a20b42f188391a1e36dc80480f1054e398204fc09303fa21f477089951e1a1c446a48d171b0205ac0b4840303a206cc015802d0cba057c229848718de39040268de3013e09a4130813f1c2201540608081064a20b4417853d22c6239c116841109923aac27984e90952127c1948327109104fe0b58169080606cc015802d1b023b846378e41009a378c24384530cba49947558223011220b48b184a10c463bd2060c05501fe020441592c7236d027e04981fd03a221f46c08d491dc22654786871108a6121c0b58169080606cc015802d18de390404f858d0af6124c551409f82d605a420181b3005601346f18d17005a057c12e81c31fba14f41448325013a38449328eab044638ec44882c8813b015407f8081105a20ac417916310724b1c4478413082202fc0608143027e0b2c2f385e909e613a408b809f013a05bc2e183d905a621224cac09303fa21f46a48ee11b0205ac0b4840303a206cc015802d0cba00242c6857b092631bc72089950d0e18bc0d983950af608b40e186c91d5604c43d18f1498df114c8009026927708d48fb487d8012189c0e885830b1221f411a88fb200a1a8c29d917d1275318622b84531db521f68c784610cf30e541ce84010af6160c2f084eb82ca)))) (q (q (ReplayFast.packedGroup 6 0x3a8c35191b51de21e64776413f807a35e404980bf038604bc32b81fb0512027400486870b1a15ec24983a7072a162413f8327000a086c81181cb176221ac0228091111e2ebc09f84090d8a2ed4316850a825f027405f81b3007a185c6bc800903861a1c2c6857b0926024c1d38169072a05ac1008233045e3a8c13f80050292465448b808f0056100c2fc8ebf0d8a10fc31c86ff24e900f604e80bf0366024c0b4816b007a04bc1008237045e07f4201849e83fb07f47208ec7090e00ec132862523ae10ec8af841283fb16342c1857b0b121c84228881f01c6232431c882120461912097c12f08a205ac0b480bf03660b4c01585f903fa024c09787210386195c0fd8289258605c401e858d0af60274249839502ca160c1ce858902ce121c40f89bb1186086c44788e7099e17540d483f708020b2c351873306ee09742a081d700050b4e0fe8093025e1c8405f809d038605c401e8047090e207c46188c911ce208426490231b36129c71741fd817e02740d981c30cae05a40b584030bd200aa097c009017e16342bd809d0366124c0e191f702e2024c01e83a702d20e540b58487025e100c015804704fe39041328aa2825f36dc0b4816b1d8e10ec2538a150956334201ec1c3001200f409791f71b0104be04980bf038600f40b88d5d0cae07ec14492c3013a06cc004816902ca05ac0b38451025e18bc02381d50056100c6ba84a700be49044de85d5044a06a41bb8d70825f06cc22887211aba05a40b58d67043604bc01584031aea129c4de412f9ace086c0208617025e1a8c6c8863724ea245c8438918825f01146b08d67072a0e8c6b8831905de02445e5403d813a02fc0d98093040208dc119822f1b0235c46b3808f0082185c228816902ca05ac01584031aea18e4409891722c6465420a81bf007a139c171812f1ac1070e2c6809d017e15ec0d9849309e6070c1ca83a7045e09fc004808f05a5070e279809d017e06cc049816902d6070c2508d791dd23b8438581fd08063f740158289008e001410d9023254621aa0fec4f309423b84774809d1af2024c75f843f24a207f2250c09d017e0e9c1ce85e7008e33b425045e78126027405f84f3038616342bd81b3092600241d3839504fe0b4c2f3865d0bd302448c645e78b1a15ec24985e7187a2ecc2438d67043636022f3c143090e024461b843b08a23b1a169c16902d600ac2fc86070e5e1b120e1c25d05a6070c19342d3808e4a220e1c1c308a236041328e40838706cc0b485830b1205ac16981c308061974015802d008a179c1328e41210a391c31a80e3044a38ac47d86a322ee4634231853a8bcf05946b38d811b123584312821b0e4218d494a91ef09de245c6be919508c606fc08b8b5685a705a40b5841905a6359c6c08143043626f45f484ab812200aa169c265090e390472384ab05a513ce04e80bf074e0e7411b8651094344ec0fd43279af209940024295894a001e2438006817f0a5405f41c38b1a160c2bd85891aea099432240bf874e128405f809300120e7415484f303864ba414383270a56408c4369197103d14ae6db82911cc10c9e71282911b350a1e3439290838713cc1ce83a705520e54250827f02ca070c4e38993017247644ee41c3817e024c279839d074e0aa41438395094209fc04e858d02d215ec0b584930a56070c21c802b064e12042f3826508a239022f3c08f17550c9e2c685830af61624193918f0bcd14ae05f809309e60e741d382a9050e0e54250827f013a16340b485830af616240b58493038600ac29584810bd211942f3c5e71ca917a6240858d0b0615ec2c4918f1f62179e10186448a5702440478bbe89e70e741d382a9050e128405f809d012635d46b48d5d1ace080c148840302d205ac1938ced0056463404a89b2864f16342bd84930122023c5e18bbf096e2f02143c4a1017e027404983a702d20e740b58327052a0aa41438d691aba359c10184a705222f0c4f0849f811e00aa143c3a7052a16341938395094209fc05f809d012615ec21d8493090e127c1438265012230da143ce25050e366c32384a701360a44971449f82d205ac01589cf142609942538d9a86530e9c1ce92d6864f0a543038395074e128413f80090bf216342bd84930d8a1bfc05f8093073a0aa4193832925d24afc240849f1cc218e4254c44501c5128605f809d012600242c683a702d20e742bd816b0362011c2498ced0056070c14a82a9064e0ca497492ab0dfe1c9424f8e611b3e1114253805f24f1127e3238291087636dc10780e28653121c4ef43279ad2357418bc4a70522278a14ac0f7013909a6233867a8387100c04e80931aea121c07b84031caa0e9c1ce82a91b560a444ef40bf813a05a40b580bf1d7e100c0e182618362011c01541c39cb235e404e8093074e0e541ce827f000a099410180f7055236bc1488bab011e4ab205fce59013a024c0b4857b0b1205ac05f81c3041e080c1058ee1000a3a8c0d88047054246d40158ddf1dda142c27b89e5052207f607b8dae838735e404e8093038600220e5c16902d626bc4d8802a8387191c032816b02ce03c46d782910136040c8df887310ea12bc8ca888f1dd21a1c09f86f70c9633b47708047052a001209fc6ff05920b3412e826507f20014751804704724a2205fc3a7073a027e07b82a8813b0e9c1ce816b02ce) (q (ReplayFast.packedGroup 6 0x3f347328ecb1e12127c32380e28467114c747848904da389c7e6887d08da2f9a0fec58d0af6125c09b803d001e114c0e18e8f1c9a12244788bb11c4e3f3443e41c3826e06f424f846d175d02fe09786ff074e0e5411980bf050a1cac007806700e63f3409b8a8903862d647478e6503fa3c620e1cd6d1ad2083494b81c296b312245ac929704da389a5acc58d0e560e541d382850af6125c0de8c3d13be3a4a544c395074e0a1405f800f1f9a3a046bc8ee91cb207f6978829303f9284e962841291e309b41038bb09073184c10a8664846705ac0b3819380e203c20a1cee1042a3962097c12f11e200f40378071073a0e8c0a184391071050e478812f007a01c40398067026e01bc00e800f003e035437f81930466278c0a1872e94173a047748a03875e39620a1c03d00a2003c0b4839502ca160c1ce857b0746059c0d48385070e17542f0855b06c21564094883b006a0c840418fcd105e09744738a0302861332501ce811dd212a472c41438286121c26749e38b0621ce1ce91868467064c2c183a7073a0aac37f83950af621f44e78667230e08cc4f089dd13c61fcc4398cb893c70aec4018e811cfa4a0472649dd93ba32ea4f0c9df041a39642528e5493bf3a042528e7c93bb0aec4088e811cfa3934252928084670d8c0b2816713ba31ec5b48c5f172617141da83d9032220248978c8511721adc11983fa93bb0e542bd87ff0fe63174439c6a50fb646b41c3477b827a1dea0c9c583074e0e7415583a30b12059c3978627108a461c1b08541032621cc4e789dd171a313c63392f30ef71dec71049dd82ce1b6c6558b9f19b6328c15d813d1bf9273e749820d1cd1064e5df8b8517d22fd45ea8bed0db6064a4e3ce8b089a39f24d9cbe9177e036c5c249af9b6e11146d5499591f6264e25684a71d9d256603c8fdc925b1a8c29d48fb8b1a160c2bd85891b5e46642528daa91e300f4478806b01f523c607d803d00d204bc1ce83a3011a20e63978627108a0d841c2412f8dfe0e9c1ce8725007a014409780fb09d601ac036808d0baa0aa441c88f111f636dc770852b1d8e249e2538bc291f723ec6d78dab088a2a1a47dc8fb08a22a1a47dce591d7e10fc7ed48f191c622464488e55041e3b1a471cdb7041e367a448c8e31dc2129c44848e3841e21ac72c48918a562af2435c4451f4d20e67458da31d02393473e84a7088a4a02097c03d0d0e20e401e872500e601c4033813710fa11b40b280ed006a01bc00e801f0d0e0e741d1812f070a0d8432986fd0f02183c317889116ae21ac5ed4891906e48f47458c6f1dc121f643e8e4d044e398243ec20d042a3a2a439cc6b19620aec72681db194d04be0978a8690d71c9434386ff007a007400f839d07460e141b086530dfa1e04307925f0c5e1acc2558809177202e4600483980de01c400e801f072a0e742bd83a30fb60e1c1c291ad0ca60d822f4c45f1d7d12ae93d8d80893f00f410682271cc23604784807100f236dc97d8ec6837b00f400781bd04660c9e03880fa837b04dc01e800f037a3f348cd849f037a16342bd849716bd06f609b81bd0476466c193849f9b0a39146378ee4864f19cc01e858d0af6125c09b81bd0476466c37f8395257a30dc07d8073247a187c8eb916510d6310444792ae837b03ec09b803d00e206f410682d3844639420dec03d00e206f4123806f00e604dc028858d0af6125c5af81ca837b00f40388137001e08cc0de42cf888e23320e1c03d00a235a42548d88837b00f403783a3073a01c41ab807300a216341ca857b092e10040e581c3037a0fe46b841cb9cca38547658eaf1dca191c2238846837b06f40e1d2bd185d06f60de8bad17620da42448ea2837b19cc95e8c2b186e0da496c4137807a003c1d383951a6a072c691807300e201bc69e8d311a560b4c0e1828504660c9c0de823b1a7204dc1678874837b00f40078d350396348c03882d3072a0e9c0e182850466353468f8d2f037a21ac167c88f059e347c6a6826b0b1a15ec6a084970e36122461f42cf9a3e3534135858d072a15ec37f82cf1a82125c8b2848910123102193c03d001e34d40e58d2300e20b4c1ca83a703860a141198d4d1a3e09ac53e423384023f344e441c39a6a070c119870f1aa108ce169803d03960c9c69141c385a600f40e58d2300e634f40388d310c8e01bc68f8d3500a2003c11984ab04ca070c697823b1a72127c2f3cd311a6a3544279c293242108ce3138d311a7a34d400783a70b060e7410089c903a647dc6a882ab052608cc32688450cee10e435b8d41230e129463d92810fee31e2255c2d3007a072c69180711a6234d402884a91aa20c9e3258326893f0b4c2508439093d12a614992d3075d1286313864b03fd127e6a082d3007a072c691806f1a5601c469880731a7a34d447e84e51ab2354432683278e4a1a1c07686f685a700f40e58d2300e634f40388d310c8e347c69a8d49041e350439084a8846734ac6988d3d0b060e741d185891ab20d842a0851b066a314a0fecfcd13922eaa0e1c25d0385072e06a80fa838709948178d2e827f05a40b28031233638cc6b0412f9b0210fc6ba4093812610fc22a8ec28127024c763409d87f227c2049c43d1de900f604e8009017e070c01e80931dc208dc8fb4093813a02fc0d9803d012605a40b5812f027e011c0158959044a) (ReplayFast.packedGroup 6 0x264c4938a899bf2082c6fe49939d0a082c72e496f9caa082c73e49278a222bac586832b08863962478c8911c023a9c1d38583073a162472880f901ee39dc154803d1b4e0a4403685391d3e144456048e391c6024c75588911d16082c73048e3812622444718e4d042639da471c225041e3942448c06b093d1e4e14e84af0d8f4bbc5c8409384020e9c1ce857b0b12024c24f806700d601b403482a91bf237f46cb8e07041e080c1488e111bee47dc15091b51c32372c70e855d8a1612bc27b8c728a6f119c29b4093812613ae007804300790b2e1ca857b0d8e1b1431687da838f05a40b586070c1200aa049c093026608042c1839d0746162424f806700d601b4165862709d6071c233884506c215049228384838f04cc2c185890a72071c0c68203000513ae8fb862700da01ac0338481011a211224fc0f9007912062c181330b1215041ce83a705523a046d18e7d1c9a3a4c74d8993053a0c5e28d8c748597120474587931c99024e100862f03aa024c0e940bf8ca61bda049c27d007a0c3c8da862f036208042bd85890a16024c04680be812700f40468261007a01b40358067012509862c6857b092600f4033806d1d02368c6b68e7d094e23c2049c39d074e0aa401e805111c6024c2ea889081270e741d382a90aca06340498291157102fe2bd85890a1600f4036806b00ce014400f825d0266160c1d191f7108a15043a0867d0dfe02fc35483f7034e183c2ae8633031a098497482cb11161bec8ed81e7066a3bc476b896f1e0909862c6857b092600f4033806d1d02368c6b68e7d132623c20c6c5890af6141c2c181330a72397472a8dcf0a2213bc598418b83160634424400980123b920a0c20d05220cac0a0920103bd050e2208424821305a40b581b300f200aa004c1431b76042472280091b0a16341d3839502ca15ec0b584910082098476584a708760a0474780d3062e003c6a6849f043202cc75791f11cca18e43218f091e4608d4351449f828636ec1308ecb0876017c0848e450c4a15ec2c68491001236140b2816b043a03740e58de704ba012406942618212391431280410af6163424881431b7600246c2839502ca05ac18b8d4d08a6014c1308083039620b412e9163232a034c20a81bf0092139c1718de724e23c748b286ca862f0e9c1ca816502d6010c14080d284c308040848e45040e088410e8e651e12127c75741cb8c4a01048fe91d6821300246c2816902d606c402581091cca072c130802b08063b2c03286471d1e0c5c0798d4d006a08348044317801236140b5804b02d2098474781b10056100c76581091cca0e9c1ce8dbb05520c5a130c2611c2a13ac747426184c23b2c0e581091cca04cc0a18dbb09963a3a275c2611d96072c0848e6500de01a46dd8d4d041a38c2265c3a7073a0354253829100f60aa40468c6284c301440e581091cca00246c2804b0b1a05942bd816b00da01cc03b8d4d1b763854248803501a609747478291041a18f40418f09105620bc315864f0df6223c0ef82c906561bfc757823b0ced072e49381cb00da132a0e5c0091b0a012c0d8816902d613ac01541098212072c6a6806b04c213ae20184cb88763b2a0e5c453021300246c2804b02120144038806b00f236ec6a68ecb094e072c74784cb0c562d6c7478dbb1a9a3b2c25384eb1d5e088c5454a2587f22f7a275c03505420c446f38f1d259a49c2265cd4d1e12089c76584a708da2fa223ac2290111072e10082311e1218e490741098012361402581b102d205ac01584031d96050c6dd84a714120424117823108d904260b58169036200246c2804b0056100c7658dbb094e3a3c4de80f91a9a088c75786a30212072c7ec846c8397100c76585830b12150470a851b1449050e00480f51b09002605884cb1b762a245ac81431a9a00241068e8e801313ac0a18d4d099636ec05884751e1200240178057010620ac8ed86fb105a07640d6858d0af602c424b816502ce01cc0378ecb1c2a072c3239139084e08ec09e8139170e2d3c05a881888eb050c6a6802f00ae11d40414b599cca01c401e44eb89d63912544c143124f114c6a644eb828635340178c6f1d1d050e2658dbb0162050a130c16902d60982265c0b10996353427584a71d9601b400444eb89d6399406a858d0af602c424b83a7072a05941ce82851d1e0aa41488b6518da02e460f48f1890e10ec0468cd089d7132c6a680b100d60022265c0d50162105a24fcfd90ca2160c2c480790d4646348bb84610a7509b6103845f0c76487205fc0bf0b1a15ec09784970dfe0e9c1ca839d007a0a14007805101f613ac046806b00da1754154826d1ada368c7408e8f1cfa1224253843b19a109b62c6857b092e09b47728d791b5e39641358291257a3072136c26d1aba35a46ba8d190522249a136c16504da36ec7328ecb01360a4425384cb183e02e45b2426d891209ac5d88c2f0576307205fc0bf038703b401e41bd8b8e064205fc12f074e0e540a18285017d050e0338008817f02fc1198171025e1bfc0e18ee51af2350475f802f02863a0413581bc8287396432380571dc2050c226924f1071070e05f8171025e070a119c07325cd07f622392da838700f409b800f00e6114c0fe8d6d1b0a35d40e192971f9a04fc95b8d8083fb16342bd8497026e00f400784530dfe07f411992f104d6))) (q (ReplayFast.packedGroup 6 0x395473488cd1cb1070e070803d082e01c409f83170896070c01a863b007a0144070808310561bec27e81fd052639f4147c9df23e107f601e805101c218ec041882b0df6079419291db073a01bc2c18ecf1c3223f42138f2d0a1a461c3c741c3807a01447458d811cc23c34017930c827f04fc0048687007a105c0378071062e03840fe81c3051e3b1c7308e1111fa02fc78a428f862e105c0fe803d00a2038494180e1062e105c09f81fd03860024343803d00de01c495580bf051e395470392571dad0a3e01e841700de01c402880e1051e127401780831056476c25187211cb2382c47e8ef0894737f49298e9a83fb07f4770844d1d7d04fe0048687007a105c0378071062e014425184ab01da04fa255c6ff007a105c0388317003a007c03e80e10012059492f860f0c5e1acc236844b048a12ac5ab8baf01722f9a251c6ff01c2194c24e8ec71aea39547038ebf1dae00bc22f923524ad1276070828f005e12742f48e611c2223f478a449d8c66113494c428f9b0235946b48d91089a23f209fc03d082e01bc038831700a2003c07088f1051e00bc6c08d651ad2113431c8847027e35c2147c0e1007a014418b841700e201bc00488f10bfe1a1c00e801f02be0e540b2857b02ce18547458d170bd239847088ee1010602cc32388fd093a128c4158f150df6476c09881e32272109c145828f066204f428a88488c2b17fc00486ff0d0e00f4037807100a203840af81650b060e740b3844d0c72020c8f8882b24961bec8ed891b0dfa109c33288e30fda16fc30a87371a3a3a5c7368e1d1dda13f49198515093a0a2c1478331027a212651f8a790b460f0442448f19d8e35d472a8e071d7e00bc22f808310561bec92b8ed70f561cdc76948e38d0e007400f88cf872a15ec448c1310b060e743f6487d8c2e104a0f5c1eb0ded210609886c08897112c22685e9888e3b82225c5e91d8d10ae6cd91611c8d0c9e25791f0862f00f403e81d085a719041d781e3053a368a130ce6123de39a20e8c07301f504be72c82911b5d03860048201025e0b4c43e8327012600f403c8201025e0b4c1938093007a098443e807100ea0e9c2c1839d0b1207441138ec71c2236dc21580e10dba0abc78685411e2a0a5c18b442b9d8e129c77041d1825e0b4c43e8201064e024c01e80711cfa368c0e884a71d010c9e1938e8b0442389a193c22704323902169c12f008a080409b8d351a92024c10d8d2e81c31a1c09782010746162443e865704c21ccc0e8822704323b1c6db8e111c8201643178093007a360400f800f005e026c90281d5061e0c446f1874101fe4a9414480e1108248fc40c88cf0bda050a0e8c12f04c208044e38e7d1d16469c11086391c4e109404988d51ada20d40e8426184c208a41138e7684c34be4745412f84022244049803d008a04dc097832705a504be13082010c4e2244049803d001e07540288045026e160c1ce91f725ca211436e89cf0dfe04bc21c918706ee1e3c21589e1089608346b68e7d24f23a02225cd691cb249e472a426191c622441008093007a003c7e6862703aa007c022813703620e8c2c482611d36088c1068ebb1ce20c4432887410895238e02282011122024c09b803d00ea01dc03791f7139e23c44718e7d041a3952478cda3041a367a471c03d00de0e7403a83a7055212bc55e92e9188519e696f8e4c8897189c4714261840222440498045026e160c1ce83a30b1219e432786510c9615041b089cf05a6112c1c281a70fc609842b1444b912201141008093026e19e4328839d0b06192c3f889cf0c9e1f8c130844b1629098632586510c9e01141008891012604dc333839d0b061fc44e7826113c21c3c680467991220804049803d001e3f3431381d5003e06c41d18589124e23c433c42d392de0b4c726496f841a084473b492791220804049803d001e3f3431381d5003e011409b83a7072a160c1ce83a3124e0d6c4b7867723ee19ec37f82ab230e273c21c846108021f8c4f089dd18f525be1d3839d00e207e48fb82ae924f06c431383a30b1223c6188874111c73e9433b40938096024a448c627008a08042c1839d0b1206344488d351a5e085c69c8fd91a5647dc6a886dd230e35046ac87e311e2401469e854111c523c66ac87a11a892246022818d04022244713929d1fb2189c2c1839d23ee1b7472391871c961f8c47890050f4238f2478ce4b000a391c6fb858d0b0615ec2c485410c8a238e28d84a519f92246100821d043239dc8fb84cb0dbb0e9c1ce92a5136a1a8a265c39d0b0647dc8c38e9b09961e5c74b44cb9d363f643288627243e491c3928e930fc6098423087a11d0909867498e9b1bfa160c2c48e7d0a82277c28d8cfc831b27247268e27040e34d2049c62f04fa074a022c04500d2127a022c8e3031a22440498201008a119c910806700da128407c826111e23a8c6d38e511d3e10ec2654045808a024c10084eb012e019c03689271d4e3a8c73b8da71ca23a7c22184ca89d7023424f418d91c6024c10084eb031a119c04b806700d601b425080f904c223c46eb8ea31b4e394474f8d7108761b7470048f192de082c72c843b25bd063604988f11326119444885830b1214e4049839d07460d5c544818d04160cac7428e7d0a222baa4c9c09311e2249e2c1839d0746162407c803d00d601b41ab853912de) (q (ReplayFast.packedGroup 6 0x240708c6101a2373404181cb105a20ac12e91630df642541d7847d257e37aa068cc6100ae012c01680e10012020c416882b22c61bec1d780d10dc6104c71e8efd08fa072c12e92be81a3012c07080090bc618940f18e470512005400b8627072a15ec34387250dea224405dc6c101a21b0a044c0a1001e00f402580bb022a04fc01680e1031606ac1308089105a458c3dd88431c55098671e8ea701bb189406e41c38c4a23020d5c589001e00242c181aa8317028405d811502fe193c0c541ab846a3f6449d86dd0a7645d20c5c00f007a012c0248dcd0c4a377c01680a101c20024044882d22c6465484a91d708fa097495f800f007a01246f58711074e0e7407a82af1b2a07ec14b84ad0ce631da0bfc00f231d04fe0079286822b02ec050800f007a012c024802d01c2373c7128625011220b48b19259250e397205dc00f10ee028603e80a1106e02842298ee0814303840508e8b006a02ec73081151d8e04fc32380570106070c6d9882a827f028405d8e6100ae04fc01a807d01c200240bf80831c8220b4317809304fa075c8b18247061e0c446f192711e21045605080bb1cc2015c09f8e8b006a0384004816502d60454007807302fe36dc0418e41105a20ac13e91630df6034c081847d25d5045620180a1027e05a40b581151c8206c4025802a822b04fc05d80a11cc2038402b8035010620b48ca916300fa05940dc862502fe091420a81bf0092378c08b8a408177028409f80e102ce062c20181090092012c6f18e410c4a037405d8eab00aa4bda05dc0a1027e062c20181090096390431281ab0092378c01a80e10012020c0e5882d04ba458c8ca8413082a49c40df847d09ce3c441718117022a18b43b286050d8a01e43978911017636da0c5c03501c200240b2816b1d8e01640c58e4104fa012c069847d01063b844169163082603d42f18db703fb129c8f8418b80b205fc0248de30c4a016401a80e10012059c04180dd105a20ac7559163232a476c20a9271037e139c78882e30c5a1d9439b8f1524a64bda0bfc625006a03840b2816b02bb020c0e5882d04ba458c8bf80d2814300d405081fd01c205740c5805100e63a040bf8e58831705740508e5900ae3a04070863b201205fe6d79235121d057e02b884a82bb04fc0fe8403021201240508ddf01c207f42018109027e012c8d0807903660284004815f105a458c8ca84ab24e205fc34389111d02001477688f90c5a097436286ff02b9057e8d080790106057c488817f9dd247bc740415f80a636ba050c1fd027e038401a8317001e0124025826101421c840af89110c2e46848f792751c8e37ac31b80dd1e5a3acc1a69217051205fc46188c9111e208416681bf07ee46420bfd1ef24e222dc79490070695057e390804b00920054070815f02ce23248b18835122e020c93a805300aa18dc6cb8dc706aa48ea0afc72101c2057c416808882bf03848d091950c2e105427380e1001249d431b815d1b9a37cc0df82e30e9a05fc6f7415d81c249d431b85ed23de465430b841509ce1974201800924e222dc0c581bf05c605740708009072a15ec780834b02be3c120c5ce471c96392434387370c5a48120aed19509ce185c32e840301c200241ca857b037e03741718117022a05747598eb71d76057e34392e082bb02ec6e390071b8502ee0b28167147e014c40c80d914a1028609f81fd006a0c5c007804b009203840af816502ce344c71386171ba606ac07a8da300a6020c05d882d1d0a458c8ca91cf082a06fc0ae847f090613a417a82e9022e04546fe8a3f103202840c5426181c2022409f83170096012400a803503fa02c4070924b12360d1c130805704d90986925891b105a458c20180e1001239341308dcf0e421a1c32a927124ea39b431b862d1ce21cdc307426d8c3203844169195037e23e41db924b123620ac37d815f060e09b427e8d130e12093414c8374868f389c71286170e4218ec3324317827e00d418b81fd08060424070834708fa20b48b191ce862f07f42018109006a04fc070816502d6034c12e831711f221b492583478106015c02980f51b3d0c5e004816b02ca034c13e8403021203847138e250e42015c31d929883fb04fc00481fd0d0e0c5c01a844b082e02c4070800902ca05ac75f8059010620b48b184ab01a609f41a344ab88fa21f2225c41701c2112c416808300b2127602980f51b55112e05880e1001216340b285830af616240b59163232a473c23e80d304ba09f447c83470c89105e0048687018e03240258049016203840b38417105a020c02c805700aa376c7178e551c0e185c06e92f51d3d105e8ca916301c2002430b841509ce0d1c6ed8e2f24e206fc76982e30c5a02243b286c524961cdc37f891b1dae18dc93a43478c2e03840af80590c72020c8f8882b2496476c48d8427068e1f143e38d110356205218bc0e1001239f402c8639006a020c416924b22c6465448d8317082e185c33286ff0595105e23e91cf1d010c5e070800904ba09f447c8e2683fb04fc07081fd006a0c5c76791a123dd0c5e05880e102be016431c91f1010620b4415924b22c6476c48d8427062e346c1a3c5bf0c72185c409841308e60d1a18bc0e123dd07f60708e7d1d2618e473e89df006a47c20e1c057001e00b4804413f81c200f418b841700e204fc22581c31ad2) (ReplayFast.packedGroup 6 0x22400480a10c4e03841ca8165073a05ac72a8057006606c4049827d0476034c01a8e9f08fa020c416882b22c61bec20983af241618847678ed71da61a1c392864b0e6e1c8c1fc860f080227ea019c0b3010e395402b80bb005e002405080e11c5e00cc041882b0df60ebc76786870e4a192c07a8139874e0e748ea41158066020c416916302ca05ac08a81ca816700bc07a840301120424059805700a6367a059c39d0806022408483a7055202ec0b58169027200ac0d881c7005e0284004864f01c24a840594139805e028400484030112042405d80e1074e05941ce816b00a201cc15480d725d202cc13e80d308fa00d4041882d1056458c37d89290826282c2f181e31b3e39a42f28723095a1b7a06bc64f121902ce06b80b32506282a06bc16502d6391c01981cb0106097441680d322c6425a059c16502d61c44059825d01a611f406b80ffa5060eba06bce25006610bc84a40b38952072c712402f80fa00f40e880e10176021c01e91d900a2007400f80090142189c03e8d75005e020c41586fb01f601c472a83af1d9e1a1c392864b0165021e01a808681671bcc07f86c0810f021c0598059083202ec04480a101c2002406b80dd01ea020c41591db085604e447d899522c23ba209cc05901c2020c416916302ca05ac183811584ba425c06940dd8462024a06bc0f501ba10648f888fb132a045472c40878142192c00487250d0e02cc02c80890c4e01f407083a702ca0e740b58083105a458c37b828901ea0aa406b80d31b1a11f484a84131b36021c2f181fc81af016407080090166020c417888f0176097413e82c9017601f406b8723010d035e02c80e1039502ce00480a1007a007c00e80b30d0e1c94325818b01ad03fe34388ce81af00f400480a10166035c03886270c961a1c392805901c2020c417888f10561bec05d83a7072a1b0c12e827f0dee0a2416384f523ee08ec1fc8e5081af192c3438725074e0e748ea91f70c961c9434381eb007902ce02c80e1010620c4454882b23b61bec416803d0176022400480a10c4e16341d38583073a15ec2c480b3055e035c32880750272178c2f6863f1b12466470c853f013610ac40c823116b603fc0fc82e30d0205ba09cc58d0b0615ec2c491f1027246642538ee8827312942578dae81670164041882b0df600f403880b302721294501413980b2020c41591db007a01c406e842700de1bec416858d02ca15ec7348d891c3206b489c887b02723acc2498333103208ec98240dd8c7e191c73440d7883219e497484f4816702cc8f8863f1cd102ee00480a10c4e02ec749864b01ae07fa05dc035017639f406e80e10c7e0a3a06bce81011202ec73e80dd0142038401a80d70c9a057467640d7827e028401a80bb1cfa037407080d704c20a346d180711c9a191c0e1801d003e002431380e1072a15ec34387250c1e04c439b86c10d863a5c23e825d04fa1884713841322be475a146c01d003e00d47408009017639f406e80590142189c07083950af6129c04191f1105a178c31f916308263a4c23e86870e4a2102130c0a101ae04fc01a8e810012022405d8e7d01ba016407083a702d20e740b58a1f038e020c41586fb23b624d472681b3005603d46d19161094e3a4c4de84230e4a1bdc28684f10f21035e01a80bb1cfa03740708e9b0c86035c0e1c28f1d25035e07080bb1cfa016400480dd1d02028401a815d01ae3a6c32186870e4a47c425386f7054e368a06bce9b0c8605a40b38e4d11fa37f406b850d084e054c46a832510e244e20aece9b0c86016404191f11056129c8ed8da300de128a09fc0a1027e00d47408009017639f406e80590c4e03842c683a7072a15ec01e8d6d0926007c00e808311ba121c416882b1d26458c37d86870c964afc209860f24de09fc310823b04623a5c73b8e4d0e6e482c74d413f817601f423540dd888e3a0205dc0dd01760e74201808902120e9c03982a91c9a015c050864f0012038401a808510561bec169890d1d2502ee20180890212393402b80e102d205940b5803d005600d40d88e270c4a03740ae4089811202ec06ec4531d0102ee007803d009202246e9804b1c4e00b405080e1001204fc73e80bb01ba39dc71681c31d0a01544908dfc8177022409f8e7d001e00f401680a101c2002472680bb1d2641f407a8da28177193c00780bb007904fe007803d009202246e9804b1c4e00b400480a10c4e038402c81c31cee03741308e4d1d260ca44898da281bb08d435184ca8113003c01e804b009200b405080e1074e0e74044813f0ca20a3406882f5055e07ec11a80dd00b20c9c18b8085038620ac8ed842a862f003c01e8049005a37ac18b8d94864f3acc6d383178c7e0c9a0e1d1fd038503766ed8e2f01ba3a7a183c82d105646548ed84250bc618fc8eb8e4685eb003c14cc0f500790a36050813f0ca2003c01e80090177189c3438725017504fe09f8089001e00f400480a10c4e0384130800f1caa11040168e69065218fc1938d9e827f0224007803d0012028431380e101a204fc130c6870e4a192c05dc261017509b6323828c84c31a1c00a801703170e542bd88910de504fe0ec802d001e0ca408a8dab1b5e13946df411580ae0764041882b0df6476c1d78a0b23023b3a068c44108a63afa044c00f007a0284044928700ae193c0258049005a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70e2d0927c837f16848a3927c8357172c1f787ec83171bb43f7417f9afe35f42c7416fa376063a0aec39b071e0a0209fc3eb09e104e6239859b0ae1029615582af014a240209bc5a302ed045635f907482270fcc37687ea821317143f687e907a61b34459819081bb0fd464440d7809609f40eb40b3845a1a8a050c62d1431021e19f83890679016e02b84fc809301a48ce40438caa1bca017c8cb03c500b603780f0801b00241d3839d005e00340168d351a8a010c6918d4100b6021c69e864f089e012469882a9052202cc0508c62816712b44868d50814300bc01680871a7a016c004839d00860e9c02482a91a6a348c69882911a82038406b8bc31aa219cc3888b2a80930034017802d1a8a350402d81370012021c69e844f0806038408480dd009234bc6938e2d035634e2043c05b005a00bc6a080431a4600346a28d35026e038400484a7088638c469880dd1a5e35146a084430832160c2c48625008211ac5f482351a7238b469387631a5614e496a405b805a00bc6a080431a4600346a28d3501c23524390845b00b634f4253805f0c720d7c212405b801a00bc0168d451a82352422d8d350086348c070840300b6042431e8d3080b735146a08d4908b634d4007846f0c7a460c6984043805e010c016c02d093e01b4006805b1d86113c75f405b887a10ec76d402d81c2127c046808b150d0036016800d00da127a016c009005e038402d8439001a11846a486170806021c084802d026e0124693804b1a5e02cc6aa862d00f206cc69a8d410e4205a406180c90142354431a91ef252a245c2739195037e0b8c3b286050e5e0b2a050c02f026e003420180e100b6021c0848009087211846a48617005a0124693804b1a5e02cc6aa862d0d0e481439b87b6810f11846a48d351a821c8421c8d310c7618f493a8d23122a01cc37d80870caa08cc8bb82890a5e078c0308d2a810f01cc194405b805e34d409b800d08060384004816902d602846a4805b1a5e06c402580dd012609f411d802b1a62044c69c80511aa2350438886410bcd016e017813701ea00bc004800d014235246a089211a5634d409b8403074e0e741d18d2300b6044c6a882af095a0a5c8c7922b00f235641b080871a61016e4908d2b00b6002402086250806038412e80c723ae04244338d310df60ebc2508d50814320dc0178137001a00240508d4901ea05fc6918d411a6a100c1d3839d021234c41548291094235442568c62814300bc09b8d411a6a003420180e10e4202840848d3101ea18f469140a18c2e003c09f891723de19946a8863724da14b46ac400d827200bc08a800d026e2c1c30b8d3d0c7234d40708d411026245c48a91db014204fe8ca91630c2e05940168049009610546938d2f037e045c52640a1805e04dc09f80510142109209fc13f0143129c05041398272127a09fc16902d6281c504802a8273003408a80e1074e0e740b3806b00ce0aa409f8ebf1b56114409c413f81c20454006813f00ce18e40ae8daf088a1c8407c80e31ab905760708115001a0e7403583a700ce0aa40b3843f027104fe1ce806b074e019c15481671cfa3a046d184450273022c4d9400d801a3b1c0178d491d1603841d3839d1dc2127c0358067027226bc154852b094e022c5e1411589d6045209cc06b00ce39847188db6825f01941364115801a11b2059d27105ee3672050c0f51a4500ce0978e80801b00bc0708009072a160c1ce857b0066119c69a8d3d1a82003439286670ce6461c6a880a1094a06cc4de8c0d0fc61fcc6ac8ffd18150036017803308ce34d400480e1001a0284343864b027200bc233804381ea04da006c02f0066119c6a08d3d1a6a04dc21c80090c4e038406e80b30086003408a8d510e22129459541158e6e1a1c9028d391a6a0e541ce84010e4603461fc89fa801b34e469780410c4a0eac2c68169072a160c1d1858906363554178886d232e105493884e7001a349a021c0090c4e010c059c651243d010e233802f1ab21e8c69c40338012189c0198fa30066002431391d100660024313802f008602cc068808b0cf9034601780e1014102ee020862523ad02ce01780e10165010e1d3839d055634d472680bb007a010c6768674817739f474980671b4612bc14e8abc806700bc0708009074e160c1ce83a30b121c948c380330ca2193433482ab017600f409b806700d215041b080d125d212046fe40d182ce2e0c5e48bc50ef62eea05dc0330ca20024392802f01c202ea019c0090e4a00bc070803301a202ce19480b31cfa3a047498e4d1b46019421d8912816702cc01e40d1822a034469a4115807a0e9c1ce80f3046e0abc0fd40d1872a0e7469e8d411aa2129421d8be9046a34e420083f9195500ce0048725005e03841d3839d006602ec03580711a6a34f46a08d511a460abc4ca843b052e318a05dc0b301f234d2059c0f9014334f46a08d511a6210ec27240338012189c0178137011619ea017c02f00660342044c4af1d7d00ce03e803303a200f2019c0f50012100c044810901420e9c1ce82a901ae00bc21c80a12136100c044810901764ba41ce83a7055200bc21c858307464c24630930724561fc41b084530065021e19a8c508067382c77883350fc6315a017c0b3010e0024050802f00660374717808901c2127408a40338176021c0598ebf005e) (ReplayFast.packedGroup 6 0x2f163aa908a91131d5429544ff89fe222218fc31f063a0f240e94bc3836609023f8c3ef0fe10c861cc838f06412cc642d818e861315242a68b3086030c241804bbf8f960b5483f48c195060da45424221977e2f145e18209044223025e2cbbf0452084c4604bc39e9608548244bbf977e2f0c102821d11812f0e85582071efd2efe837905104223d4a5ddc6350cc92ee65dc909d214608a47ac4bb997723dcc1098f6a9773085410890c6976b15242a68cbc89fb453427e83ac976717fc2f9875e975f0f5419c4a7f85820adc53f4121863a1cdc486812088b7006422d4bad8c1618043c84baba54e0d525cfc60b0bf21d92488c3f51221070e05c869b03852e4e0e58fe11fc9282e80e9229092903862bd8a0b01c12e462d791c10fb526f63a689bc970b0b445ad4341875a0d04154473b83de091a2b8c57115d90b86170873a96eb18c43b04a8b96ea2a2c64c4b758e962dd243fc02105b621fa489c3f502ca1f2c1e789128897450c225858e9223059c3e5914d1221272692e905e90df0f744e442e587721674437426f82c2058c5a9417982c20b94137817897070e2c52b4b758e92325a370c6e1203a1f625b4c3b105f50cde270858e85170a2c19b4b658cb247925afc3dd07c632a25adc24d076e206a1ddc3bb0fa92d662ff92608e771cec20b447f86ca11fa5abc3cd07591ede33787b6969f18bc36049bd877226f44e740ad815a11ea586c6ad0d7a0e8a448c3f50f96059c8a691650d5a2242583c4dd0f212a2e3a68d04910b0f6c4424a89936a1f6217cc2d105f10b86305802905c104561e68114848706c40d98242937b045c4de4a318d6a1f5a043c773010d28be3ff8c9a943f19cc3984a0b8d22424a37ac3c70fb517b61f786f487db0f941bd840085df045c3a682fa85cf193c307414f87da053a137c2ef05ce49ac13742e5876e0b921c5c1171665070e80d85ed03850ba6174826e85cb213c42a88ad11060e2c172826e93bf18bc4ef4a0785b60eb2501c62b03a9278605891c693bf011c0ea49dd8d221cc2141c62b0505273e1dc859d022e05d21aac3dd06a9272609e85c306763c9c0c749c78c521d824ded15b05f5204e2d183c1102604da4dac285050211260258448882f1bbc20b49b3801e04a24d7d1c90631264e1e58017235a25be18e804d0635208e411885e92d7171c1f1818e837b0f8c0de4041887201022a7cb330a9e2c3a2f4c5e915fd253e12586cd055d252630285fd0f21251687987eb0b9e24f632d8790927706d40d982aa926b173c3f84319863224340e94929a2a2074a0f6c62f0d8505360f682ac828f05340a3802a921f0f0c8bd449d8f9a1272322c657258518663228619198d0c562d68314920324044874913a29a244a493c7ff168d244e2d981651fca224434387ee922316c483a86ab11211d163a28814921f342c3ff8cc692031fcc480490d863218c418e490190123322467c24d119d23e64a787e491e313ac1d648e38b621ad43ef42718bda09c246ec62f22ad01be03781528ba317440cc414f8ba2053c0cc48cf8da60a7a466c5ed04dd087e10f90a29027216440948cb87d21002460cf5b1e8e087c7b148b78b0e15e4283477d8c961df2454c77309a605be2e1816e90cf219c830896b1ee5219e43382150442411a44ec277063522463e482a50fde174c32986788bcb179457f48778f920f2421582810af60c443ef48679e9208247ac48658c02181c3794849802e00a4094484787921d6435e87d89087088c113820d215521061e091349073173c87948378d0e10aa410c43f1f05206616a8356902725143ea47c78f8a34ec1128d4a8f8b34dc73d82291d191ede334860e8efb19343f8477b83b60dac84e47639e4243043f544f587e613d23a3c3f1226d191640486448deb1e243f846e38796190a36fc6f1235d13d637886ef09e91b7635c82828d031adc7f24679a28604c2322c80f1a11190e35a90748c7b05a416b91368c3320146624615a24e17b6441885482431d7c18e411d823a048401545e986d22bb22f3c5ad092117961b98a908b7f1a1c140459b816204da2c4c3a107260e9c0724571967604f453a453f85b21d02295c31b063a01340e94515945e28c430744fd85ae00aa27ac3c9226e453416c860e853f41b41ef829e89e31bb439743a38f0e0e8a275c47708f2096a072d14d01ca0eb2265c04b1f99127e1eb849e80e301c435144ab9e4e021a251c38509430704122449f87aa315224ec2d90759120e2fb85f30f2110ae1e4842a89030734141447fa2620fea22dc02102b1112e39e860e888711bc234806d22ed07de03581f6885f09441e4800d227a09fa055c0ab04b510ae140830186020eb220bc6f10c1d0e8e3c0860e87130f640c843758dde42421afc86502710d5609e85c3031d0d2e2c2849084930724124434784a2215a19fc1d3008e11ba19ec7470ef90cce128828086531b9c375860e864f0f7444e4317887649e20a0c05702810c1e31d883885eb0ef492642f1888a2522169c6391025038e22880e28597114431e428f888a49ca0a1c05902850a3625c91ca84db00c48f6410380ba040a130c3bd038504de1e081368083010484a423380ca13d20ffc03f24e107e610791fe83d7100c915406380c6494a06bc62f01ad07461e390e0839716cc8a04185847a06120e3c0791279)) (q (ReplayFast.packedGroup 6 0x1f2c0ee8db90522017408181df241618cc19285351e2d077611e822f0472012474684030402065437d8ead1cc61f3c1d4858b075616041cf8579036214041558f0f0c820a4c0f081dd065a2d9478b41dd9e1e3bdc74685790b0e18bc3188f0b1e26141427687050e5631f204fc7cf0f96018443d832b075e18cc0ef8cc71e1d01260ca91db0df608e411782010f9e0e7c3e583a50f3a098c48b916300920d5c04f863b03f2078c0ee87cd0b021f2c2c38e051b32383c03382fd1c46103c704853900ca1e541d786531c35103e3e7858b075616042bc81b108062d9431786311c2e387c2078e0c85fb383c2c085870ed20cb417e853b03c2382414990291c35078e0fc863b03c638146cc84271c460cb489c81e11c120a4c23181051c35109e3e589091c1201941198ca3075e0a2428692631c35078e31d87cf0f960776030887b24ae078c1d78eb51d7a0a2430d4049840208bc11c81950f3a098c48b916303ba18cc31d804914250776100822f047206543ce86fb0f9a1f2c0ee809f03f207941928107084e196429ac5350f29109e8ed82010df60ebc0f2832503f2162c3e685810af21f2c2c384270f2a194c07b9198884f143421380f71b59041e11c810701ee36a2083c201032a1bec90580f71b91027e100822f047206543ce810710ea23e43e783a9073e1f2c329809f0df921d643a8cda91f308bc11c890a820f08bc11c8e53040206543ce8263122e458c62788f880930e941cf822f0472313c1ac8403008e1f3c3e685790b0e06c43078631039239bc0ff8dd10092041c29791f8989f100c3e7858b075616042bc81b112122d9472f862f0c62396c733840f1cdd07760ee8c4f012a24c2627c201045e08e40ca879d0df633b407b8c4e99db08bc72b805f19b703dc6d041dd840208bc11c81950f3a1bec0ee80f7189e395c02f8da0989f07e40328dac91fb396c0328ec083bb03dc0ee4501812a04120eec501040208bc11c81950f3a0ea41cf82a903ba025455c41dd83ba23f2280c0010a0123f63e787cb1b420a5c3de8e6a8a03100c1d2839f045e08e41ac8201032a1e74131891722c61bec3e783a90f9a06c428081e111fa0aac32a860f0c5e396c8fa8e6691fb02546274501840208bc11c81950f3a1f3c3e582890a0239cc1498f2f0f7b195437e4501847214043d387a51d511e7637d879d1c9d140623185008f3b39ec40b8dff0f961e9c74e87bd1d1224242988e7f19621e3a0cac239047a1f2445f81951d1a39ec3d98e990c621e9c74e87bd1d1245a430b84e7082a140c01f8dd4832b245445f8239045e08f4100839f074a098c7568e630f3a3b240328cdb0ed223f4196920b06b2384c91b887911a6328c2868157032a36e42538ee299b708f411782010472245413188bf0f3a3b240d88f1719b634043298ced19f934067318f0f09ca3b8a67ec7cf0f9a183c75683a9072e0e7c20083f9013e2762676c23d040208bc11c891504c6336c756888b0c5e4a3c7854cdb847a3c5c1178e630f9e1f2c14482931e1e186e32986fc881f186c2768485081d1e7611e87cf0b160eac2c085790362100c3ce8f1716ca2424308862f0c623bdc7858f1309da103c2428ee28f3b08f4117823908063ab43e787cd073e0e940d8876906b2331430786310f3a3c4a663c2890df93316731832d07520e7c32a82ab1e1e0a4c55a426384c6010e3e787cb198a394c31d91ef24ea3ad437f8042998b100c3e7858b0f9a0eac2c08579036233145b2860f0caa47bc3d38f2e998b18bc3188cbb0c761ecc7374cbb886632e63d98f1e84c7098c509c6390c76395a485ce5311f31e9c73948cf8f4e3c1a097c293025d21d68ed86fb03f239ac8b08e5690db121430e8a13099d02ee32382030206242c05d48638876121430e84250002104a017c63b005d20f62e383e120da1b6c43188f889eb036c46744498f9613d2114c3110891052601a82290c724a6201cc03904ca343c43a883d0bc621b40a448758206343c8b7887499630c9489c4cab819a1252654c057041a020a651c647240d240e245803b2572240a64ccc991eaa3e041028f649933326410e821120a532668388207215926ce00d89b2992f0fa41e1840091bf237c2ed4c898b4e499c2f04c85878e1f62284c5a50aaa142263dc3c70c8531e61f987ea98eb193c9184c738d564242637c0db116521ae02f886a8597083c165437584b20dd249dc3a7001a1a441ca8284818300c406040a59276029228bc3e30a2d24ce0328932837f0ef40df4c6d80ee42025efc21b040642da5edcbdb17bd10d6297843498cf11447ce4c63877a05da630c019001e034a62fcf6f040e427a21ac0770869317632e860e98ab154458a4c4387961f7a620c399071e0c6a085c10b025130f610182191ebd1f1e0d88c3c8f8b1f1c3e24c3786a6091a26fcbdb186d0b5e26f82d6978b0b645e247c78f8e088c1138eac9773210c5dc4c3f876a05da61ec1b5050130de8628f71043a417a617c62f0d9130ae348800c983f3dbc108909e96ef16642ca859316ed30761de82c1037d302e1e591ad0fbd2f7e82f90a1040e3dc2421c84317be083c1128f5a97bf210c7b1820b1efd2f6e5ed8f6104063d425edc219041a413a5eac30f17a92f0e0d88bc294d7032401542d785ae29aa0c1c62f03052f56188850a96f3165c2cc859516f1) (q (ReplayFast.packedGroup 6 0xd48fa409b81fe027405e805b045a026c3178eb11d2232ec48d924b08e9026e07f807f00b608b40d8809b025f1f3c3e6840318b903fe03f805b04621f3c3e681b11d923c2c201865d025d027605e807f00b608c43e787cd036218cc07f809d1d923c2c201812f8c5e183a04ec05b046208b403f80bd0c6601240d880ff0f9e1f341cb839f0c6e04bc0a4862f0c1e100c750846d0139052665c8eb0825f01fc3e7858b075616042bc81b11cfe3a7474884030c5e2d9207fc2010bc600d424280fd9126104a05ec07f00b608b411880490f9e1f340d88d4b1a7634fc201865d01fa183a03fc04900fe02f46a140fd8c621ecc6ab40bd80b608c4024807f1a96185c05e86391a6e080439082d301c6245c48a8d2122c6476c07f8d53025e218c07e862f1a9d04be32b87cf0f96129c37e82a71a4903f631c87cf0f9249fc43180011a9e03f443e40ff80b608c4024807f1a96185c69b820105a624548ed891722c61c8431c80e31a4202f43e787c9094a0bc443180011a9e04bc43e40fd84fa03fa05ec05b0462012403f8d4b0832479c6a1407f80b608c407e823300b608c407e8e8d045a3ab402c8201006a01fc415882f23b6223c05e8f0f0c7e078421240bd8f9e1f2c32b86fd017a1bca07fc47d0d9103f6226863900b2016c116820101fa192473d40fd8f5603f474c844d00b21c7c0a440fd80b208043e687c90c6203f441691630ebe139c20740618f9a1f2c32d878a80b7018407f805b086a1eac73745018a02397c21a8e6f09161e64739448b8f9a1f2c245450188061f3c2c583ab0b0215e40d887a51ce62d9431887b11cdd016e024806100b603fc21a87ab1aad122e32c852d0f1510a63e787c90016364c13e81ec881f185c22c92b0875f3b543cc8ed880b7016c43c924b01fe080422c8057125d04be23e862f04fa1b2202dc05701fe080402d843908be113409741f98f323a72097ce8303f20ebc7758ec1020a36c202dc0610f9a1f24207806101fe10a402d891b249604ba02dc6170402015c1d7863b00b60a2433286ff0a0200d402d82bf195220b48b1848b256114063e586f91e55122e3e487cb0e9a1d243fd8ccf06fa327221ac7cd0f92103a214c7cd0f921eac2078e98884f199441f8ca8881f0c445ba412f806a32a207fc40f00c208ec0248d4b1cc6015c7468201025e03fc787412f80c208ec2078e630f9e1f343e581b1025e100c32a860f0de618bc398412f847601241008ec9085204bc2134429847601241008653084f3c5c7648d4b1dc600d4499440f80c208ec0248d4b05fb114c77142638f9e0ea41cf87cb0caa041415486fc8467111c771406180920184123412f8f9a1f2c3c5878d0a1a0c94119407f840201fa030c12f00920e7c1d282630cd21934335835900c20e5c1cf87cb08020bf465387fb19490bf63e48369195a201465742e795c60da457a4061836218ac0ef87a300c1098e0d8862b0f9e1f3430787c90f96263c3f9898a8467489c651409d880202720efc7cf0f9a100c17341958c9e091a097c049048e012469d81951d421104729820107520e7c3e581b10c5639ec0ef86690cd6192c1558eb5052604bc63586d118d1077e73d8e5304021f3c1d487cd073e1f2c30781df05563ad4149812f13d2276c368867313cd077e3e487cb03be19cc50787f31421077e3e58864832b1f3c3e681b108060654756862b05cd0656024865f048d0406245841281fb1164497409f8a5a1e52030cd5b08823b62024c201045e08e40248439013e077c030883301fa0e941cf83570b021f2c2c385390f1d03f648480fc8137026c75040fd887e284c1d2839f06ae1f343e487cb1d42395c70481950a1a24ac6ee87b30f1a3b542f985030ebd018604f80490472018407e843f0f4e3a8207ec43f1db1026e3d98ed480c3077c04f8049047208bc0368403008e0ea42c581b101f203dc057802b01fa11447068e5b1d4a35ec6d88061102e06b401d809b0201077e02484390466077c127c52f049d077e0248439046624c404f823908aa077a119c09f03ba01220f1cef30f4e3a920efc8cf1d51077621f84511d8106563e5878e813f012411c822f047a08043e58ead1cc63a3404f8ec900ca191c0ca81dd064a0cb478b81df0ca63c3c1d7887911a61e3c286842903c3129477141df8f9a1f2c0ef879483bb07747318ec91d1a0ea41cf83a506b2078432982ab1e1e0a4c77184a5157907863e687cb0f16077e298843d1ded07767648e8d1cc60ea41cf8ee301ee0aa46dc8291094e31420cac23d1d1a08e475683f9047a08bc73182391d5a384c195839f07520e941ab80f705523a346dc8291072e1004626409f847a3a341178e63009210e411c809f032a0a4c1488f0f020a36e20cac0f71cc63ab4709832b074a0e7c1ab83a9055206543e787cb0f79027e11e822f1cc608e4756804908721f3c1d4839f0f960e944988f1706b20cb404f80f705521ef40cacee31b723c3c083c4ad18a1027e11e8e8d045e398c14982911e1e14046dc4049847208bc11e8201073e0e940ca86fb00923ab47318e8d013e384c0838ec903ba24242318f1706b2331421a4107809208f410081950df608bc7318e8d23b61f2c0328647046644e465183af02060a2419281070a1a498c78741dd809208f410081950df608e4756822f1cc63a3404f8e130f9a) (ReplayFast.packedGroup 6 0x1c8416989171232458c447841500020bc478d92cf0df9144e02486cf08ea103c2898eb10f663c2a289c04901261eac6c1447580923c7c0498d8e889b185c3108f12881f139c02486cf05420b3c226840f085a024c3108f1e889b01440248467150d10b60288049081e024c2168d4e859f01243e4848518021f4c167433d8092012c36780cb09ce01447778621067a3b8c1508e8308ea350c216c059006a423219ec04b01963a0c273842d1dce18e402486cf1dde188402887150cca245c8b192b1020211346a140cb8092012c367841900a21f240658eef067a144c2368beb0e922fca289c0490d9e3bbc150827c8a0730043a48bf889231f243e98bf2867b032c0258e83009a012423a830f067911d621680490d9e013402883a9072e11d47718fcd01f20a1223acea51dce3bbc31086391976245c8b18101089b03e46bd410180760402216c0490d9e3bbc31781df04fb1ebc75240cb8092012c36780670f9e0e5c1cf87c904fa121424380cb0c560a84216843301261b046b98d6f0e4a362c20084a5144910ce315805100921f3c3e681b11e3e3a44219860f0ca2192c73384e51e3510ce4db89bf08ce13b477d442d809218ac36780510f9e1f343e481b1081e024c78f8d4f0c42016401a8083105a458c20a8b091e36192c30787491385103e31580510f9e1f246908d87006a1b043928b091b15032e243848500921b3c065840f00921b3c0498eb119723c2a207cd731b1e1ecc6c140cb8092077c187862f0b6a361c065812a867b16d409580cb039d0bf679584a517ed0b3e75c804913761f3c3e6839f074a06c4315860f0ca219341ac8e6f1e620cb45eb427d8092019c3e48c010f9608463f98c028097019c0248de1056608440258bf900921f2460084350e9237c2108cde10566019c02880490af2161c273850b116e18c413e84351bca08446ec42b3809212142438de90126358a13ec7cb17ce300c2ab8bfb10761dbc6fa42118f9e1f2431c82111ac6038c37f87130d8237a2108c61700a201240498de91baa121428984328097019c6f0827d0f9a1f243af8de10832014402487cf0f9a0e5c3e483a5036237c418e821103aa005c023804b0c1e34a42368d63059e192c6f6427d80920e5c2bc87c9074a161c3178631121a37a46f8850b090a2fe4600874f1799098e6a782271d2108c636a86d113820cf4607405d8c6201720f3c6210466398c0328647035a15e43e487cb0b0e044427b81ff0a1622fc37d91db0462328c84486530a1a3c3c3c7832503ce1b6c36b87451a0d08ce3e687cb0cb60d343c642318f9a1f2c3c5878d0a1a0d346518e62845b0834746421197e62fac3a78bca83c31f4c78941df809a1de20eec79900ba3c0a0ccc79f0f2e3c4a083c2112575017602487cd0f921b3c02e409f97ea1fcc5f9405d916e1d7a028c05d00a2110421d8d4280a301740288d3f08a63b02033c0490b1615e42498093092101760288049008e0174501806703ba3b22033c04900ba011c501805103ba08b202ec09f00ce0144034806b003e10e402487cf07521f341cf83a503620aa40ee805d1d8236b472b8e091cfe3b24148862b108a183c1b08ed90c960cd40838ed080bb027c02881dd03be01a40358067003e10e402487cf0f9a16042bc8587036208b40c2862b04ba183c02e86ff03c22f540cc41e18be621148e9419983ba10ec0f0405d873e0ea415487cb0df201740cc8dfb1bfe38346cc8e1b094e1c441488c76833316041cf83a905521f2c37c8199074a161c1188e8d1b4a393c74a864d06c215043c942318f961be41188e5b1b4239ac2538711052e31da118c5810f961be41cf8199046236c46e087110526129463b42318f961be42c0839f074a161c14882311e1e3bac32684a706c215043634231852212bc55e405d888a3a0c6d88e5b00ba3baa116c43b1dc5027e21c809e83c33b8c7418ea51cb623f4325820b09523baa0efc1df1d8a10ec76f41df889e10f476041cf80920ea41cb81cf03aa18bc14240fd825e393a05ecf2f0f323caa04ec6830e021a8204dc7991aad014620187cf0752162c3e683ab0b020e7c2bc87cb074a06c404d861708b202740978b650c1e18cc32a80bd00a201dc039806d085a34b41b082b31a4a34cc6ad8d53066a0a740d68c5318a2315c0f386d50eea3eca05ec09b08b210e42288d43013f01247e5405d8e16083c02e84a8813b026c22a8459087218c431785f30c2e0c8c7ef805100ee01e40368d2d1a66351c6a78d571a4a18ec1318d530d060a7404e848b1ab502760d68735066a17c443881e68137012403f82fd1a9610e40368fca80ff06c431581de80b71f343e58659013d012602d809b0872496c04d807f00b608c40248d3f1d92117c760409b80fe027404d8ec0813b06c402d812f0c62026c11682311dc63a943d98eee813706c402d809b0c6204bc03f809d1d9a08c476480bd04021f3c3e480fd08fa121c364827d1aed03f630b803501f9027602d823100fe06c404d8631025e3b2473f872100921f3c2c587cd0af21a44248846d090a281466a92050e55026e05e805b0462012410081b1013a026c0f0812f0c2208cc20787130cca245c8b180fe881f384c01a848500aa2e2a119c0790cba188c32e80792569078604d8691013a02f403f805b045a08c41008ea11d9239fc8d08cba81ff)))) (q (q (ReplayFast.packedGroup 6 0x1f2c0f381df01620a1410980471251084e131846d0e2633520f3c7cf07520e7c3e586f30df2195c15441df809601240b8819903be393c11380f31a65077e0258215041e03cc69b41999ade083c6b540bd8e62019c3178007009602f40ef8199042a08b20ccc1df0096084c10781991a95077e73187ab0f7239bc21a8e528333012c0288049041e082c75691b503be3c4c0cc8de503ce3c5a109ce8d1c9e34dc10987ab1cf646d474c421180be129c18b41fb9b7236941078da0817b1f343e487cb059e2862003c04b00ce014402487cf0f9206c40fd82110dfe08cc78d80930c5e1b246c5825d1d2a121c00384a71b820acc6a982f11e1e08941078eb51cd646d421b80bc85e31f343e487cb059e3ebc3338cd70fe63362167ca210fe62872159c4190f9a16042c38227044608347878eb51cd63f6432880710a82386c7d78f2f0a36285a119c1fb00a2187424282331aa6016401a92cd082508ce2428691042207ec033872b0dfe01443e783a90f9a0e5c0d8862b030a027c25382331b8108460fd84190096019c02887cf0f9a16043e5858703620a5478d848504223c3c3158e950e36286c67a8cd50c1e19343288f2f1cd608343b78d530a6e33aa108c1fb00ce0a5478d848508320144024865f0e26339466a84a708da370402382110be6074c1d48397046703cc14242118cbe1064028806719aa11b402580490b02161c74a8225041e3ad47358733086e150470d8f2f0a3633aa0fdc067094a084411982d3052a3c2c3848ce500ce106410884a50466014416982951e161c2466e846d090e361c15985f300920ea41cf82cf00d607ec07982ae8567121c03382951b0e012c02485790b0e3a441128eb103be08a428582b31e3e13dc67c42958f9e1f245a7423380ce106410884a50096014402487cf0f9a15e43e4858703621bfc14a80930c5e1b2412e82fd04663ebc5048a1508da121c6b782251ae6077c8da850b0566363c27b8a2284671294024809300ce1f3c3e4862f0d92097417e804b0c0208cc2438d6f044a089c1078d731a4235ac8da865b1b1e1e646c94233894a012404980670f9e1f2431786c904ba0bf430b804b00a23344119841322c60bc217ec0071b0508ce3178049012600fc01d8d63046635bc0ef82251ae50bc6252805111ca132214ac0670e4e084625287cf0f9a1f243e581b10c56084431584a50f9e1f2432882950d820b4c167c3a9073e0aac16742d3890a1c0c67242cf9cce3a44388829318ed0a5602887c90f96199c66f87f319c1084630780cb94521fcc515409f99ca334450a86670c1d018e51487f71455018602f84a724fd012e033805100921f3c3e687c90f9606c4025803f00c2187404f862b00c612145f38c01137626e460184130c1e22fc319864b0c9a199c5ff87030d263cbc3b5881480c7027c31580610c3a012c01f811100ce014402481b1019607fc27388b7082a22fc46491db106a4b446a1804708ce49244228e0d00c63bca0ffc7cd0f921d7a065c1110f9e1f342bc87c90b0e142c777849109ee140c60889bf0d2e183c3338c0e813f0184025803f0222019c02880490af21f242c3809f0c62142c065863903fe3bbc27b8c1117f21a5c94a41ffa3ea456417840cb9dc63c4c24284f717f1027e030861d009600fc033805100921f3c3e687c90f9606c404f80cb1dc6121460089bb1372300c2098bff0d26183c45f87030c661bec7878815240a194c7318f170eee44e2065c09f00c2019c02480cb090a1c4c5ff40cb8c72018402580510f9a1f2474187150195027e4ee80618096019c02880490f9e1f343e481b100c23b9c31786c10dfe027c771863901974a5427384f70ebe3bba04fc7cf0f9a1f243e5809f0cce183c4e187f313890186030805d0096044403088b70832014402480cb0cbe11a45f584ef09ee3c0a065c04b0222018445b806708320144024821108ea13dc5f589bf08d611a4119843280c3012c03380510092018406581ff042211d431084f717d626fc1198f0b086610b2119c0490f9e1f343e481b1012618bc6c1860f0cce1b02108c049090e2fe427b8f1f05fa47dc78941ff80ce0184065804b009218e40ff848701c62fe439084f71d3107fe025806700c2032c31c811100a201241cb87c9074a11d40ff84f70f3222fc6088bf9252a476c3a586ff0e4212ec5e7842921120c741198e4e81971f343e486310ebd0186025811100ce014402485790b0e142c06580610aae15545f38bef09722fa2030c05100921f2c0308211052a2fb42ad8c130972301214ac7cb0ede2fd42ad8c1509723032108cc030ede2fea030c63100a201243e787c90422024c36086c90dfe09740308f171b2647dc14a8f2e80c31f343e5883b00c21e2c7468e630ca6139478742118f963c2c41d800a8197139c31c871d2529012e0338051009215e43e5858700961b3c06584e70a0a0cf4108803b090e2f9c4dd8c030822155c2ad88bf22c62fec5fe86fb122e1dbc167840f05a618e407184c117ed103e3e787cd0f9206c4315860f0c9a199c360800a859f0124367805105e20b4c15082ce85a71f2c78b80610f1e32c47314211867a012402586cf0b0e15e4065850500ce1f243e582d3090a084460042f18c721c4c93a42d380921b3c207844d09ce01443e787cb0a26077c18785f30c5e16d4785825d1d22) (ReplayFast.packedGroup 6 0x3b3430e84850826230c491802f04ba02740238ed0813b1c0c934402f800e012c01d8ecd090a000401a80510c3a104c45f86fb0c5601243e787cd036209e47e680170c1e193432881ad1db2395c76a810706223a82000c04b00ce001c02887cf07521f341cb81b1000218ac03f8d3f030a00bc01d8ecd050a12140238ed1013e03cc04d40478f9e1f34325860f0f921f2c167403b800e01fc315804b00ce014402487cf0f9a1f243e581b101260a5405e8d771da2121c167860f0c9a199c7a78ed8805f001c000807f1cfe012c03386ff0e360a547664001800e000469f804b000e3b2401d8ecd00a2012473f802f1aee011c72b82cb01e636b2023c007009201440258ec900763b3473f802f1aee019c0238ed10e5603cc169809b895a36b2023c00700923b2401d81710e62079a017c7130c2e240c0a2802f1da205c46d6403b800e012c03380510092024c14a80711aee39fc37f825d0076121c40f88c322c645bc48b8d0f1b5a00bc0b88ed123de08940cc8ea0805f395c50980468003012c03380490362000404d802f1a9e024c317829500ba34840978d370dfe18d40238d3280bb100c025806700921f3c3e681b1012618bc14a812f0c1e1bfc31986551b163a547358047841e038a017c02f0806019c3e681b100ba011c3d887a51e3e3cc414a80710cb23eba023c4030f9e162c1d585810af206c477d8f030c5e1e645b28f06805f01b40238049005d026e00084030096019c02487cf07521f341cf81b11e16024c3178d83025e183c74684871cc6195478782ab05262aea000c0510136027400080f71b7203e474681451b0500060238049000201b4017400183620004097863100a201240bf8e991e5605c46e2814501f2363a0bfc1b1000204bc31885870af2141402584850e261a44033817f0e56084c77f417f80da0144024858b0b0215e42c3817103ba13b47448db5028a03e40bf41dd809219745fc917703ba1ec474482251d51077602485810b0e499449640018096121438980470d22100c033805100921f3c3e685790b0e06c40ee86550c1e18c40008e6f03c2397c28284ed0e6233a20f0ce6f00da15e42c384632442374428592ec800301b4000820f1d321ec4744802f88c6025a000c63b0caa1c4c30987cf0f96199448b916323ea0004663802e83bb39ac74a872b041e2ffa04ec09b08061f3c3e681b11a96354c32a860f0c62355c3cc87b11ab6122c6a3409b813a34dc025809d090a352c38186cd0d22019c02483a9073e07843958c7117fe07ec15587c500e61a8c21a809b1ab5027602587030d9a1a440338051009207fc30981dd0e5612144818cd508c607ec079809d1afe18c43d88d8e83f72ffc36683a9073e0abc4ac8c71052e07ea0eec0510096019c0ee86310e061b3434885790b0e1cac74c848519aa118c1148e8883bb011c02587030d9a1a440338049073e1f2c0d8812f03a61cac8aa848519ea31c436d8ce4813b011c02481d304ba160420181b10af21f3c2c583ab16ca184c036804b090a02744929197103e47d46c9803f0f4a07746b18463244107fe02587030d22121474686cd00ce01442bc85870e5633542318ef703fe18c478982298a0a084e2768ce883ff01440338cd50d9a01241cf81b1025e0cfc7319155052631c20d6c6330c9619343288ed11db2395c3418735035a20520f1c2271cfd0786144829312b234ca0ccc437236a0eba080d1fb1951034610680571faa32a2025c0071d8201fc771804b000e3b0403f8ee308061f3c2c583ab0b0215e40d8863116ca10d40f140718f9e1f24617404b9dde1e643d88ef309163b7a003c007009601c477180d11dde3a0c1138225041e350c7528e5b086e47a2068ce83044e08946a191b51d4901c6003804b009218ac74180710d9e07fc45b84351d4a088c1058d431cb6119c7f14071800e0144033862b01a202f47758e830092024c6bd92511b623bbc080827d00e21e5c7794101800e3bbc033862b01a202f47758e830d22012c02883a9073e15e43e585871cb60aac149820b1d4a0a846f0850b09ee31fc63289e50fc6103a068c62b000e012c02887cf07521f341cf85790b0e06c477381e11dd618fc34180d10c1e19343288ef31cb604046bd8e8305560a4c106820b1a863a9407991b5054236c4777855d1bc104060d6861d020222fc8ed88150eda328a068c0071dce07847758e830e0a012400b8fcd07520e5c142839f03321cb4752840101a107860038ee70c5601243e783a90f9a0e5c1cf87c90f9606c4325860f002e3f34741828503323a9420083f903bf27f43f98a008333001c02485790f92161c15082291bc2142c77784f70fa628b2031c7cf0c961f2c37940078096019c02487cf0f9a06c400380630c56192c30780171f9a02f41d483970f921f2c1428199090a0b3a0ccce91033205c4733820d01e6353a0ccc7c90f9636f425380ca817b1f3c3e487250d81018e02480bd090a121c0318f0b0126360a031c007017a121c02580490f9e1f343e487cb03be0784049862f1ade06646af920510d6129c03141e1817a12140258e9104c608941078eb11cce10dc8da800b0f323c7a05ec0070096019c20c805100921f2405e829504263c2c0f38e8d02e21c6c7318cf319aa082c2368ead236a0782109c067017a0a54003804b0832014402483a9072e)) (q (ReplayFast.packedGroup 6 0x25541658c7b047a176c482912f0146288c83689e4814725a40d18c7b047a01f40cf82cb0bb6241400f802501e2049c7fb807f109240548698edd080643d44aa8163007213a445880a323d609f2093c969033e31ec03f85d50abe173c8de911d0d9a09f44aa40c18bf2005c14a88ff06f6075411b8005202a0304887407f92d2068c0cf82cb00fa1f2c2ea85f90052007c00b860b080e009414f82f1024e142c28381f90ec2150c0eb8c7b000a08f406985db007a241c8a188510b9e158c03f82fd05ee26c44c8826113750bf64f589cb04c2265a17bc1bb12b90bc645e82b2853f25a40cf85730b5e16b48de911d0d9a09f414f42d3858e41b2167c3e9237a1fac2e78bac859b100c20385430612173c29c42cb8b7216f44d442c790b6176a150c5ad0a1501f603e82a118f60ace403898a854305fc40389fc853f201c4d5429586ee325a144c0b118c509f62de897312c225dc131d06d08e6036c25c88b2847b16642ca899c846f15244be42338d6a3f92118c59d0e9a44fa116c3cd0d6e1f62114c3cd11c1089e0dd82c120b105fe2d8817e844b273c49b84f8842b0adc109c24d03ff036c14f41fb897612320fcc5f90c161d843b281e78b5e079635b909283c71bb415741e18d6e0cca0eec80f0a29061e1e78186839f0ddc95441ad8b5e142a0ccc2d106ce1dcc437416da0ce415c1068f56828b101435f80cf22b904be40689fa8207069408181a712d1040e08181071012262a081c16d025e051433981850b523c94081817f03321ffc4d141998ffe27144eb89ad14420dcc16083d9037d06163ff8809147905fe202912082db051430085f9080605b433a41038b521f242028407020505b6235815f812a19da0a4c1650b56019a0a2c40308d204be01c812f034e27c2097c039025e1ffc508412f8072172c2f085a91012283a083c5a91859040e0b3812e8203040450d869f13a5040634b869913a1020e10d8203217d00e601c8403010610f422a844f21ed020e0838039010610f42278101047a040c3128403219a08dc857820101ee03e47f98fc3052209940a488e8820f00e40418403087a115422790f7020208fc87183f92199040600b801f2406020a07fc5a901fb17242f040bb84ca204a01cc039020210e430085f90cea00e421d80bb2216020c07f8101046e42d43238065047e051408382010dfe1c9427980fc817700e404180ff020208dc21d90b5047a040c08380bb01ee3fda0a2c43b21d502ee13380ba825f17342c740398106100c07f8039216208dc09740398806051483b80ff0402020c87a8451220208fc86790e501f200e42438fc4829330941634145880603fc041823d025f04bc88040ff887217e4300840301fe051433d9100828b100c07f812f88a243d2083c43b21a5040e201919f000903fe07f8101887610fc88440ff887218042fc867a81fb10ec88640e3878a45ea05ec37d192d020e04180bc81a316c43ed40c189ee0bdc4f640bd880602f47c2843b1f2102f62298403088243d204fc5a72431020e22b8403010500e607c80f71f8a00e47fa409d88b22082041c44f087a3e0a03fc403259101f64b984b912ed01c62ef80678f96172c8a1405d8b9644a202dc0f91f8e001413290d280a3117c30b8035082647ec023404d8be617f4362404b820617ac350404997062f42023c05308be020a021d1651fca16a40d4403b8b521bd2017c16d0351001e25384a51b810006003803b009214f419280790cba01fc000807d00a20e7c1d2802f24b645dc237852f0a5a155c709835b01823794026830f0a32073a017c1b1000e00ec0978631009214f4017807f000201f4025806700a21f243e5848500863a6402387c5069a07e2023cbe70f3211bc2458e9c8087121401a8713044e300c60087f710d900ee025802f00a20004003807f00761c4c07f9163122e0c1c72782270a02010a01dce8d1cc600d430e84850202104a017c00700fe0004025805100763c2c01a8617005e399c74882150c761c84213402f807606c43e687cf000e100c0238f1b0caa183c3188f1f000200d403f8f0b00960144024895902e20a240178e911b7a1c840298083105e223c166879907ee002c9598148808f00ec003807f1e16185c025805100921f243e581b10d9a1c2431a80471cce04bc3188f1f0f623bec017872b24ea2fc460c8c17122e247460485570461011e01d800700fe3c2c30b800100a2015c4258e90807700ec003807f08060004025806700a201243e681b1012618bc14a80711f5e04bc32a84871b06362c6b78d6b0c2e057a01dc00700fe100c000806700a21f340d8803500763c2c317829500e23ebc0978e8d0c6619547318f0f0526034201dc001006a01f4003807f009600ec237806700a201243e58617239e22fc8b186fb122e00bc6018047052a017437f8bba808f00bc0038001008e399c31d805703ca0c943b8805b0015011e00381b1025e18c478f87990916002a01dc06700a201245f3802f805e001c03f800103623a3474882150c5e03f2017c00700fe100c00080670f9a06c4113820d1e16398c14a80710cba3eba003c00100fa012c033800700a201240178ec908da00ec76680931aee39fc243822717cd00ee003802f1d92012c000807d08da019c0288049090a078c5f3402f8002001c01a804b00ce01440d8862b0076) (q (ReplayFast.packedGroup 6 0x1c94832439fa0e6432413390f080470e7c01183e913190e7e0d387fd1301008e0d380230f960e7c202c8070fe628d21cfc023034e1f243e580d394761ff45194023802a06d400e81b700460ebc1e3839f075a003401e869120ea034a1d3c1db205905b60b683a7214a081c7bb420fa09e083c847440382920fe67b5820721390ebe4c481a7100e26021d5c1b5036e0f143e38c2b07590e9e10c82031ecd0e9630486030fda1fa41f986f681fb169407e43a38b5244a435a88ee873f05943e483cf22990d5e30181b30c1a06dc1ab835d07de1e2a1a6c5cb22390cfe352833f230e15cc2bf916507261a3a19fc38f073645942bb868e867b077c8d4432f8f0a0bda196c4bb123d0ca62ea83290d0a2c7a194c4c1098a2c5a0e7c2af039e0aa2192c54711510bc6178884e862f0964639430f8c5245a2183c28d0fd90bf63c2877f013d005e12891790552452c00b827e85ef173c3f442f387961f6a178d12f20d90b3e2e585a90fda0a348c3427b98de41b2112c59d022e089213bc27704f60eb2166c64d0e7e027a165c32f0656429a159d035065a40aa14fc03508a6015c5c5418383061252146c65322ca1a1c065428180e610c213ec5bd1662176a135c791177e1e2a054c689015211ea003c007181508f600384fc846f001c5c8411d800e0472117c0071619051e0038146843f001c20b41f9800e1122072c00701c9078e003858883bf001c1d141d5800e3f22052c0070149073e0038a188143001c05041ad800e0ca20c2c007238505fe003925e82bf001c8d640c3800e030a0a2c007133504c600391c08207001c3ee40cb800e04c204fc0070c1d00ae003802a80c3111490480608137001c5e187b680e32d6c45d406787d224d2014c007018a29aa012ca8506de2a0200fcbb515fd005e003862f1431004e0099238800f00a404d8029002e181c2fc84050206177c2ee8067003e450c3e480cb000e03d4396802509261b22003c017000d007e00f829900e225da033c01700cd00a600b81450052040c2ef85dd00cf21cc0334029813e00a44c14145828a263c4008986828b027c4b440c18b961fa2014c029018102ce1f79186813f02cc04f8986825f0fa40ea4127a366049c10b821b040642aa093c145040a087a080c3e90fd502ce0d3812e813f069c04dc9830ffa02ca044c3a903c501fe03f871d0e0e446a03fd1150e1a448a003c07f000e3bac2578db080ff005c2018ed101363b02038c0170806265447d80891dd100de364872c8067001461e8c5e802f01fc4c181a5006600dc00b807f1306027c0bf85a70d220034033818503bd005e00b803380fe09f200bc033133201fc4c18037002e1bb44ec89f50342269c836885d10a2049c79289fd0b36040200bc03314021fcc00b89fc806700cc00b8184804b040c2ef80f5003e00f48a183970752000413f401780fe260c08185dd0bbe00dc00f8017004a1f24792914301a600f2019c071006e01fc4c18f250066040c2ef8067001a12144048a1c8293412482c820d1e95051684e8209218d01c603f8983002e009406981008067005c012814501a600dc03f89830b961bb408185df00e2019c1ce8395074e003474087ed0d220fe439882811d4608ec959803312c1051603f8983020306b4081407f8ffa02cc01b4029805201fa059c029131d028e1e181ce80ff20443fe8a00806f21940518865006e169c04f8c2b00cd00de01b898712ee12ec4b94071803e07e201cd1930fd900de03f807110ca00e400b8405004a00dc0a480b302020bcc06940b38b5205141ca9164806f00dc05941279332273413089f280ff01c430385f90d861a44432807f130600340a2407f818200de43287cb007200dc0d3807f024e1a442af85cf001a450a093c07f034e01c44c19219047901fe0d38983045e00dc0d38983007201c40d1807f033e150c2d882cb0bb6241c4288127046e09840af4237901a274a080c7cb0b96177c30385f90d8610148a184990012040451b89d50d36287201bc23710ca1f2c01c826b006e16bc615909284d701c430385f90d8609ac2d2822f130509ae135827d834e260a135c071080a179c11ec6070bf21b14849822e846f21942e580a38146260a117c807101a28da038c071034621940388149016501c61178983101a01c2117c07110ca00e42ef80671d021c6400641458b52019a059c0c1130501c643280711306268401c85430d9a181c30086f7144e16e412883f30b321f2c40385db146e24144838145079a236c42888d7143611cc25a80d5055202cc0588177051a0ed41dc869113f627bc43b81d4816718042fc801f002e00f407d827f045e24fa038c8650072181c30086f704a20fcc0d680f50552172c00f8071072a00347408691034e0a043f689fb01660fe475141ad8b961f2c00f803d035907e607a85df007a019a0f1c001050106b62ef9142806f1014203803709fe06b20ebc3bd04d605da0e1c3bd038507561e3840082bf20344d04127901a286a01cc127007104be4068982824f18042fc840308d6057c23440c1902204ba01cc103130600e44068a0c814700a4406898680ff16642c9899e80fb0fcc0f14029902225a401488cb078e0aca014c969034601fc424807d0052007c159819f024e030416781530dda0b3405140c1852a2e7c06040a380fa25a40d1807f033e) (ReplayFast.packedGroup 6 0x48b4110445f8b9e136c2d787c90fae45943ab838f072a08848999186889b1934397444b878e06ca214c6af085210de3148730886b19b439844298d5e321220bc5af01961f5a202c57f238d0ff61bb890e875f16bc3ed87d707221aec355818d03be422c0d643ab82261bb43c3878102aa1cb21d2c4e10a7d05fe3e5918713c60e3c0bf858f0d12459219fc2d106ce26f219ec6e5067d03ae374832e81cf03ac073802a866716bc117430d8efa19d2183d231114e1ba406042fd87e606da112c74d04490b3e1e781b682df1dcc1ee813d02dd083e48088111202201c3fe8cce8107020c10742cb88e6127a146c36906ce2b3211bc3e9078e16c411b426987e6455200ecacf149a045c5854017803a005a0b4c01d02d108de00e8306845f0074245422b803a1232110c01d0921087e00e849883bf007419e41dd803a0bf20eac01d051906de00e82ce805300740144007803a001a0dac01d089506ce00e8236823b007408e41b1803a08ba0a3c01d028d06b600e821e831b00740ef4185803a07520bfc01d0979057e00e81ac82ab00740c24145803a05fa098c01d02bd030e00e80c2820700740a240cb803a04c204fc01d0205011600e80ca807b007404f402b803a00aa013c5ef0fb5008e5708a9d056e2ad200ec01d07ee008c0db80270402180c2fd81b3036a06c433b8127070e0e1420b81dd07962efc2d49165008a063200ec01d02aa009c10080f9007a008c13489f9036e180c2fd81b3036a06c433b84350456049a0aac155036606c4013818d004609a44fc8201036a0884165838707922efc21a41558046009c10086030bf606cc0d8815484d3008c0db87c9004e080430185fb036606c41d583fd02ab19dc0934023836e10a4011815512cd08ae1c3838507962efa10bc6db042505563ff8811036e05544c681071301055610b81b70852008c0138201036606d40d8822b024e0e1c1c283cb0e6201145df8155036e10a4165422b804e080430185fb04d1085e0db8429004e0b2c10b83730665085e0db8429059606cc0d88027031a008c10081b5070e0e141e58bbf02a906de1d7830c81a7082c10b8f46804f0e940d38957004e0f143e38691001a117c11581b3036a06dc0d880d301f211341fe824081a7101406943a592ae009c18683cd085210dc0d881b504fe1f1c34881b301f20e941224437882e13e21d2c00d09ea172c21b84f7074908ae0da81b10456008a27ec3cb0ec913e621a89f888670ec421944f78c0617ec30681070f22156433a44f583ba27e440689f683bb204430486030bf618340ee44e58172185413042218402180c2fd81b3036219dc11044378f960fbc8a643f98b4a1392199c1b30362052421b83f8838b071419944f39e4243043f444ef8e5e1a1c39842db85b642620fec44703f913b631486270fad13a62e585a50cf613962ad85e0823700d422b811a82d305a4061893a8993200c3fb8b0285bb0b745f2880918350b763f987ff17c5005e1f58251055207c43e483cd002e030c0b48a06802f0f343e483eb04a224ec8d1801684ef0fac1d082dd039d00060008276864b0f741924231822e08c2262c1670e8d0276228809c89830ae427a42cd836e0b321cbc6292449078e1cd81e28153123c0544089872e0222185c0011c5105f6185817d025505e61de8178897b1f2433c434187d60d0225dc16910fd0b860db82e0896b0fcc4a2449f82c6145a00ac01513250c06000830087530f3444841e38752078a24cc5cf235e0c5c17e44918b9e0bf43f6448d8b9e122e1e383e9060d11fe16e8740860f0c1c8de4429879a10a223ac0cf0db9117e0da81b70f960fa41d6444d8f922d5a224c3f307591116312829e886f06cc0d882198292080c10c8f5a87570eac01144358ff627fa219c3d908fe0d52216c36505a22da2214c6b70f8d07861e681e084430e1411044178ffe203c51c440fa1061782030c4a700c1090e2698224804f008c4b38027034a090a1eac2b707f5009e0118027061b259c4048988804f10a44a982cb004e10a401181a912b61ffc4c685cb07de461c186880f13090c3636686ed12be08544ba4027861a0b2c2148417004e008c1ea83810eb6254c4b2897b12f20c9609e8324861b0b2c21487c9082e009c1b18023035210b41bc830d07aa010c348800d229a1ffc407895b12a226344c283f30c86103a216c5fb0c1a03f43b24417882e10a621481a1130110a640882ca884f16c451843d587b20f544d244178596009c1b1895b12a60f6440888090ffe203c4c08989131a26140d285a914620d344a8840f92e2257c1abc2b7037d0cc61eb81be81fb155407e42cb8046259a159c29d052e427a013c027178602544b6418787f6204424f405b8b66061a013cbc30872008c4b3895b00b6009c121c8111301009e5e1801d01ee180c12185fb0cea06cc01381b7034a06844a889530566054c198835907de0552159c2b305960da4198896485970f640b082cb06631e240aa42cb8766180c0d9860d12ca1e341a6895f056e093473c909d20620fec19891dc856706cc1ae896505660adc4af82ad0dda05563ff898c80b7007430180270c1a25ec02d81a102aa254c1ab89650f220da43b9813d207d016e4bd854b087206c42b1898100b612f44ba42b3881e0b2c159903085970cd4165909c881f432c1659034880f))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc23984b1083214e4099818f07ba20345774567901a10ba29aca43153a2a6c19f8aa68a0704342f582bd8ffa192415e849d90222c1215ec10d057a16f42ca81a314ba1274558826110a2241c2ed861b0a6a31542d781f921261a94225449d8386186a217caad04c2296215ec4b9165d0ac61be917a829b1bac0a641f98dd61b120f0c1f5055907360f482bd027d07162d98fe5009a0472052c3f30b9e43cc37782210fda1dfc37887c904a20f340528503038a2a22063c8110bdd02961e683f304a218f40f0857b001a24ec34880c710ae1f7c05281cd0ea606b20f0c3f304a207e47dd8857018e07342c341c3878e45ec1f38251045a078435b81c3136a08ec39841cf8c7a21dc34886bd001a10bc24e80c301da073a0e1c6b710ed04360e1810d101a2b12086c567056210a408645678386183a261c2610986237a158c1c30ffa2b220e1c10d038615a42c885670b2a165c2eb82b10fc2173c8de822b0d661b340ce8ba104f6339a158c10d0346070c2ca85990ffa2dea0e1c10d0da6070c1588429058f203458f42b18ffa2c8c0e1c10d0da60b1c342822b0b66070c158880d033e2d52158c1c30d0a043436982c7101a18642e783e90fda1e14115857b237a0f1c3e482b125561a3464283ad060a04ba30cc5cf11fe0ccc0cf8ba5172e0cfc5cc41c3821a1a14369822b0b660b1c0e1842b901a29620e1c10d0d0a0b1c36983290b7a08ac2d985cf0666070c21586190bb6241c42882610c472034556442b8b9e0fa43f687850efe08ac2bd86bf0a06095421541c38b7a08ac2d985cf0666188c0e186190bb6241c42889cf04c22a6a311c5cf07d21fb43c2877f045615ec8de88ff06660f1c281862319091a1632482c78da6043416384298b9e46f42148682858f04340cf87fd14f60434369819f0ffa1c0416386f515610b1e2de819f03ce14d4597868509720b1a380c84f225e1a12369c6d30c2509c613080b904e10bae1df869f0f82098405c884f10aa204c456888305d51bd613081a314b91b4e08686d30dbb067c36dc80714f11b5e25c88de8da7043430d85cf237a1b3413186d1900e2cb2131c5bd04c51b3e4038aae8aa3173c2a891bc87c30f843e18b848d6716642c88b7904562dea2a8c5510d05120635984808aa30f1435988cb07060ace3378730852715441598feb05263fa2363cb1508122ce2362c6670e5d1b0e63080fa8d0b2cbc564906d14f5154686c90bb05223fe22a6c5510a9a2c2a311c2b10c461a140e091248c3315340e1ca53166a070c55345bb8b762b4a222c2070889180e38d86028b371acc2cd45f18be21862206c3d707b22e3a0e5c33d0796047409885750fb21abc0aa81dd0a7d0436408810c823b0f2c09887da821b043457b84b915f104364088ab71022047434b8a6915ee072c582810d15f1072e534921303963f94316840d16021b060ac8af8881b173c19e81dd02122be2205c40d081613da35fc84703b91ab61eb8a5d16460d5c55845938b2a164c58c46a3856e2ab208ec81102391a8612a82208d330f2c3ac87d8823b066c08e8697900e2c0a08ec11d0d271ff4582411d9496203447f82a50fde2c0457087850efe1b940aa841715f60cfc56683cb02621f6202dc11d00b51a3e2c685e68d13173c47f84f28413082400246858b7e1bda324c7fd0c911a0e37286148cf31b9401e4649901a2d2a323c1cd0c291906337803c84132f7c1044637901a201c5a4442b81120f1421584008c4b201c54a4623878a1be43e583e908020ac41c18255106d186e40387fd169918561f482208c27201c5904209a13e082486a45bf84aa16fa308c3e50979183e4038ac685631be405f82b08c1b45943ec85af2315182e19f8b348bdb0c0413f42838c4e0a0a2d5c57324cd11fe955847e8b13173c2f6447f8b121bda16dc4e108fd0836230820c832b496c0ca420d88c630da0a5c14b05b506560ca820c88ff1e0c23f420d848e16ac12040838106417c850820921b9082e1068c1f0446082a304c5f31ffd181e86b860322221c2c88b46038e0a1c54889420b84163d7a300c2850c5e09fa2fdc8071925042623980db021117c640885f08bf3324465f8b73067e32822f8c80d100e332a2f7c7fd101a33322f5c5cf223907e62e786ad0d7a07e40ee91ae869715d41a542f783ba0bda003c5b1000d17360d6821e8b772b9c19f8b248b6b16642c98b6e8b5718ac33a459b8cde1caa2c4c255050911263e58251089108367be90a9041a430a16fc2df2131161e0fc80a48af31a2c056428d8af20a345704579851a15e20a8c151029600aa2c0c1c110ad15e61b78aca8aef330464987491919158e3a48afa894319cc250455d85aa0d822abc09d22e114de2708740825b0044096805a8a6b153459c452f8a9a2c92033cf212182019a28dc0a90b1d145e3fe8b408a2b0634089451386122cea283c15f0e5901d603a82a885d322041d883d7049a0ba45ad45038d7a1ab401e435186a21cfc49e4501877205da27cd06d196913d62de84f489ef207447b44f58b722e8a25ec7cd2345127e897906d164d11c6238849689331ae424a426b893a09aa248c59916fd0cb62d981e48517217442f881b114a0a2a0acc5c50da6036c8369189065904362dd84b908e641b406d86db116501d6086807502b112361d2803c8917173c1c78395230e) (ReplayFast.packedGroup 6 0x4112043caed167615c404340b5958629d417180b515da066459d855105d502d63a582eb02c6167c3e0897f11fe068c59d8b2914ae170c239906d01b621744308851128222bc41285010776135c26c80b7016a122434e8695083a12ca070cac30186029406c819f14ea038456c812501462d1c0fd8aec81c3079c599832d14ae273c081884e81b3030c58e80a51556061c0708ad901b22d140518aed0d7e068c52b8261109e1fcc8978b4706aa17ac59d40d992fe22f40cf81a301462ccc53a8a5704de2bb413083dd02d2213c42c8b47225e251c3e185c70ee22ca44b581bd0fca04e409a813b01b21b5436c84d5081503860618b1d01c22aac5a2869f0346295c05c874b10250386061819f14ea061c06180a515562c740b183b705c60f9c0d18a5701720984427885510a6209c89789471106226c0708aed0aea2d7c1688b470f86171c0de8771071a03544a787e481c30f1c8bd87c9076e14c41f68b47152206f407081bb01aa0d0412582730d22321484987430b5e0e2c17f418781861afc5618aab01862c740c38b45077e1a7c14e8ad904e20bae3f98b4684e30f0c12681a31196295c1be8271056a2a4214ecaab07be058c12682eb0d65061e56180c3163a02940c38ad9117a2ccc0518aed064a2cec2148b4703f71dc441e8b28830f2b0c1ef8163030e2bb41b3819905a22cec2148b470ee2171c1f0894b10ba228c3f281bd053a0ce20c3c3b7078e09341f68a91056a06ec359815981722334130407187ae0d94168807104b5038e2d080b902f206fa061cb1d014a2bfc0ac8aff0186038c0c5892681c72bfc0618a7501c62bb449381698bd605a459d40e3818606a457f83cf0b66116c49340c395fe056457f80e3030e2aac0618926830f2bfc0ac8ac315fe0adc07183d7030e17a40df819b14ad061e15b83d70336295c0df87ff06de2d1c2c88ad881c72bfc53a80e31556056435b83cd0085038e57f80e302b320245a240e395862bfc15b83b30ffe2d1c07185e9030e22e4081d12f20da2ca2071c12d14ae2ca41788260814b0bf40cf81030d320bf458e8a750752295c5a18b2902b22b0c0fd8aab0ff62d1c0528b3b01c62bb40b4c199064a2b6445e8b3281c7038c12883c70f92005c076829901ea488c308860102d107ee2d0869b0172098442681fa8d0b0c9459d43a983460bf608182f995fe07664078b428207069c34c810305f22c041d48aad163e16a40ec8ac5056e0f5c0d28a5909ca06fc348836f22ca0f2c56d41d9955a2c7c17e83f307260f2c1e78b2b02322b6c52c842f0ed20dbc427912f11421a141ec85c5183a064454980d5027e0aa457781d905a22eba30cc2b7042d0ea638382f9901e2bdc54f869b034a292c2d082610172215446c81fb15f109fe2d08c3e82071a64381827f0d822c043848a9316022b1415d85cb020613cc57783850ef509fe38186990d822c7c0d28b01158a1c2452c85a116020f342d487db0e86040c5778369075229dc0db839b14b209fc42e861884ff0ed44288899187e02c48a2827f15b606e417c46c18d82203c57b470ba0da2c5a384c7ff16951c0e34c83cd05fa1c0c383cb4b0e0b1ffc58047038d320f3417e86c115ee20045914701815203ea37ad10908ae3e4a375ca4b15f6045c56646c18d821b12012c02506e21d9a31ec63d156d1b4e00780f08d8b203c3fd8b048d831a642d483a9079a0bf4362880f0d811b164078ab68d831b0453446bf833e29d234cc699168a20145a146b38346295a34cc1a70d031a04404880516011a160d08a768d032c0c4078b488c7b0dbc5594619a0da2caa2fcc1a114f117be0d08a6882cb05943fa88011605059658087f9169104b67f286af0d0216cc19e83cf02ca1f2c1f785d108b604b22ebc811196502ae15280ab0f21174619e811d083f17cc20f4591867a1fbc15286e909ef1e040c681550d31107e37481de883b107420f84f687ab44c412dc3b307ae0f520b4c1ad0201030e3f786e90dca0a9435b822d0186105c39b84370ec902ae3f786e503160a941fa81670f961cdc39f822d075a096c055816889770f14465412d83be1ba425d81b302aa12f47e8812d04b5161e4038ba68aeb04bc1e3833d223a1bb4089857307060114334872e8ad32524241803685a712e41694533900e330a298c3c7223a15cc22d449d900e33ea22dc33d0a2a1abc8b24351929231e211ec90d031901d61fa807501b905a622d80dc828f0f0c0ab801305aa0ddc1f689ae818708b419e82a50fde194c098407d8f960fcc31e8251079201f472180e902d2030c677823c824b08b40f2833d026215cc37491bc823f09441e283e90f961bb413489e30fd60d4422440e7824a047c0a380e701b9117e329826a858f0ecc1d88c28829f12e465a410d829e0b1c0a7810d0bd60af63fe8b22829f0af40868569093a0fc407785d10336053c2ea80c70be20a943f780a50efe14c429981ad101a117c2ba85870d321a442c882f510222dca2c8c811196d161e40885f88aeb204461a445f8b5e48bc22f4569833e0af224ec10d057a067c2f587fd0939159e4088a68857b0af408685030bd614e64068a768a071ff453d44b1897229ba15ec503057a12c4297c80d10222c02258c329021a173c2de85950c6e23fc41c81a3014a08ac19986cd0aea159c4278851225e236c48385db0a86)) (q (ReplayFast.packedGroup 6 0x1ffc2f28c83189209bc5d4421f805212520c4caff0ffe00bc1388b4681c7320c624824d19920adc1eb82c7193600bc0c48ba904b6066c73a8e7911762e04071821f19e209ce05886b5092909c619e812d083e06a41528781031a05541594189805e06240d4812d19063124137ccc9032633fa017c02f168508965e882d117b107ee08b874d127208c2017c02f033e0be20efc74d022e273c8ad82fe805f00bc3fd8b4683b31e84834402f94ea00bc17c81d9117a01c45768b330b6208ac34241d9805e0be41bb812e805f2aac03881d9005e2b6457f8a750b6208ac59d819915d900be56c8071044a00bc1e383ed0dc229d42d890930d561aec0ef83c707da08ac0fd8a9104960b0c0dd91f704e1089603885b103b209bc17c81a3078e08ac84983ed044a1aac35d8b5d0dc2092c0ef91e1058606ec138c55f139109be5ce81a316a5092e12583af0d561aec3a881ad03bd094e1e58910832308c4414819084970dd41d784170eae1bc40ef41bd86da02c40de421f90a2318c0b9856b05d1001e00386ab0d7617340ee87530749001e2d88c4306ea001c3ac86f1043d08965b384c116f9020621c8080842f1aec00341fb9586130459441d583aa1fb20e6c3eb0399072e96e8360837f10dc11041bd85820b8c11392291f7d06de37681130367113419e8113223a15cc02241b18ffe3122061c2bb018504ee19e841701961abc09d815483270f5483640eb81d6072a0adc33d0ba2056c3c384f681870ed4061419187720bba0c3c2e5126e08c20bcc17922b60b920bcc1170e9a10b200bc251079a0fcc00b80f501da0a64300914b097a06b40d891a882d307741d2413b831a4712084c4d30a8e0892070c77115d5036606c86a31601036615f82b9153d02961e581b6810f1934394407180e2069c0434071810e029403880d901c23c94581834d027103861a68f250299036604380a500e2036457b8f2510122c8206cc087014a01c406c80e1160a3c9409d40e18bde172c7928b03034a292c1e0859f156e03845428af920da036c42e8851128204dc058810915c20e1427981db06d61dec7f390a901ee122425b8843215a1f5457a86270cce13a42b141098b960fbc0d59187030a1e043c386e50e620a0c01e40e18b963c9458181a514960f042cf8af908e6171483680db10ba25040708ae102f22bd425b827b02120c9c3668afd0b3605a439641798b96287c1fc869115f61d243ea40e18b960fbc0d59187030a1e043c386e50c821cc206cc087014a01c406c8f2501c220242fc40e19e4a069440483d9158e296c54a8373076a0aec1fd80e1117103663ff80d8820706340d540d990123c945a685f91e4a069452d8ac701b206242e58f25158e2cb4239906d0b8a036c42e886110a220940818b13096e09ec08484b30d9a106c2cd872d167e05a635481dc82073c940d28a5b012a0fe407d8b37139e2b748a284a104a6064a06cc0b1020609fa038c087014a0364038414d8ffe05a209ac75302a9036606c834d16461ffc57b40d9869a04d454f8b0501b204ee3f98b0281b316a40d08a69069a2c140d28a4b04c2213c429912f128e23b40de80d5029a2b3406c8afd0b9203f42f08afb0ab2102457a40d98b8e0f8c3b7819904621f945708afb0d9a0fac39682ad055e1a940f980d8826b04ec1a68134827706943ff834d027605a64048b4c82770d3452e8261109e44bc0d08a7b07b216a459785c5032203540a6813b15bd05361e587db22ca1d643a9815f02aa1cbc32882ac82770984427912f03420d3453d83d90b522cbc2e2819101aa214c476836f183a2a5c09d8b410b9203f42f085590d8d04ee0a6823106aa2ce45799153027e1b9c06cc393036501c604380d900e104e63f98b0481b3068406c880915ed03660d280d910122ada06cc809153e04ec5344071810e068403840c3939e0db48a34071810e02940388b2115ee2a8c55d840d14da0ecc15b80c31646085c58b40c395ee030c572836907f622e4897870a80e301c409c81bf0b5206940bc81fb030e05a41e591650d220364272813483f72b343ff8ade827301c409c41bf96061ffc5a64139834a04e40bcca690ffe29ea09cc2e3027218f41ef817906de2a7c5258b0504c2171c427912f128e06f43d182970fc905e61b78a9f14962c1405c824d0b421f0c0bc41398272061e55b87ff159104e609c8169953e04ee5258261109e44bc8368af882731ffc35641358ffe2ac206cc7ff14b901c60d2807101b22abc5638a7914b60984081c84f01c344bc8368b2c81b3069406180e114d229845318a67056e0da406c40e181860cf42d481a501c20474374844d018103865668a9b1566291c14680e080e306940388b03155e2b1c53c8a5b06de03861ec835680e30b8c0d280c3051a01c45348a6114c60adc06c407185c60e04146816300e203841ee82e303320cfc08180fd0a6a2afc1ab8afa82072bf455483571581038657083d900462b840df8a9c80e3292c5218a4514920adc73c807081b329a45308a3f0662298a061c33d0b5206ac3c08787031a055405bc4ed0e61021e05280c301b2021c0e18b4505d602d62f5811e810f030c0cf8ac3163a03845a2859f0186029406c80b515b20bac53a80a315da0f1446581a306c60df45948a57152241b41e081db10ba217c42888a502ee02c424080870d06) (q (ReplayFast.packedGroup 6 0x186c31b810d023d03860708b4080eb243c1f383c904a21f240e7405b879209441f3890f019e24ec2f6401585c6049402d801502261bb403a810d024603b414a856882470b8c092805b002a044c37683cb0365047653d880314d1005602d8075021a005430d8503102222f428b810f0146056a087c51705fa140a077c4b915cd03a65728a4904c22a7203ac05b002a0b8c09286e30c361b6c2f5911d022615f42b980ed052a03a4278864d2326142c0888123100e2bc459f8bab00e903b6408869681d3201c13e8b3e80eb2abc03a8a5a80b718dc171812500b60ff4297405b80b6192408688bd06120054171812501d207145c9835081d3037429c85bd0652176c4838851101a0952063c3d907ba2b82041ca6d147e0984530405b85c6049402d8637117a03bc184405b8c6e0b8c09283cb20ea16c4355811d015e020c0d180cd018e016c37880ed03c1020e2d883cb0fb61d4c07485d5117a159483a86ab023a0054171812503520f9c158840107fa19f4188864905f21bc425a808281d303a445e863681d318dc08782e3024a02bc04680f9002a175402d80e8821f0b8c09280af0baa043c0d180cd0be2016c07680fa821f18dc17181250baa0054074c1a9021e051c0748648821f0b8c09280ef800e1922074c3e7078610042d887db045e078c3a9830506260c442be81ad021e03bc014804f815e075407d80ed009e00aa057c25701d211e406280ae81df03b407741f58b6e13d20f1c5f30bea085a0afd12b0de503be44a82ad03ea078a073c4c9160a202c5a640dd8b321654527401585c6049400a818b052d01d61de859902e900561718125002a0ac4297401583360b8c09280ef062a0b8c09287ef0de21bbc15287cb033e057c28683f10baa037403a929f204a1314154839304ae039c4d780150be1039e18b80e704790c5e24188890f210c560cf80c680eb0e8416a807482bf067c0af42b187860ac20afc15f021a204457e415f85c6049429780ef0baa083c1e586b511c61d643a9815f062e0ab4395865102610b0e3fe8a5c824b0b0c055829d029e049430d88bd0a06028c17ec7fd16720c94579412587860fa417e80bd0146068c3b188cb06c6049445e86db100e2cb454a8af120da076c09e87730955049628685d50abe0c2418a8125100e09f659b832515e104961ef850d061217542af8157017a16dc63d812516ee0c9c13e8a83056a2a7213ec13d064a09f459284b916310c9e0b18e87206604f45748ae715ca134c1af906c862b02f45338a5f0db6076c09290a1056a298217ec637117a028c29c880d15de0c9459a42f9901a2a4a178c80715e10bbe09e8a8285d7165c2cc8a5a858f1ba433d42c3902214bc0a780ab14d2056e40387fd16062c1445e815b15f60c94570423794d20d54570414f829e08dc16182c705d2049428b42c7858608dc0a7829d01560b1c174c807167d0b964038b7e858f31ec58d8a731552068c52a8261093e213a161c23704d7203459e4237829e08dc135810d18f6186a135c10d18f60f0c3e583e90b9e02f48de88cb058e1a2434186b1086a1cc4315849501f209ac2ea854d0aca2f6c312426b8d1e09aa11bc649021a173c11b8636829f2044161859505ca0a740558b9b0b7a201c66188bd176a13e48978905029e176a161c2e50586175a172c10d05870b0c29742c7879222d4067848103790b0e40886e30d2d084e37e864b0e61075e836885d10a2075c10942bf8b2e1242159c54505650ae61ee82b3827a09f214ecab301560a745318807101a1ff45638ac5159222f40ad8429157e2ad41928ac0855f0b1454c429d90222ada055c19f01550a0e4038adc815720440558acc84a71ff456f40bf824e23445dc40ab852e20440cf8af904a60f2414180ab017d0a0e08682790505094e2dc819f0336292c2cc8a9f053a2bf42a4825304f62bda129c5d504a50a760cf85d5021a094e12980ab81561a5a129c2530be10a662c282a084d716b418a84db0eba13ac94d850a84ab10bc58f40bf87ea059c3f782a5017e194c12a826a852f20440cf8692850b162c47840b7854a16c421380870d6a1cdc05b87648507033c1e482a50fde194c23f427f8d621cc213dc6d704c109e6067849884e30b441ed8b5b0935083e0c5820e84df1e1c3c08145092908c6002901d0929089e118822684b70e444b14231889e115437a422798ce3e42008c0110da50756048808d0055063642386b7031a08b20dec39b0d4106c6329803c831315ec2c181d513c5026e07a8284805f00bc08a8070809300f404d873a805f00bc02483cb031102ae0ad83cb0fde03ac37480aa831b1cb43a9815e810f1ad419e8643082e0e3c37480870fd5061e2d787d70eae1d44283413b8b3a061c11884d3016223ac23888b0809300bc09d8ad915fe06c40c68049005e295c57680710d6a0cfc5998927067a0a943f78653082d06c60d4818d805e0f3c0c4c64300e101260178049027731ec038404995fe00bc02483ab036200bc02483ab145e06241c3802f00e22a4435a81bd092901260248afe81c70cf420f813a81870b0415b8bc680931ffc137825b03120e1c2f280e3005e0cf420f813b01860a943c08155031a23fc02440c3984e30845db8b61188a0f5c061404995b2157c398812b0cda09e42a782270092403a137c1a904b70624017812d0336) (ReplayFast.packedGroup 6 0x10e4042401f82a214ea00bc0d50711005600a8649003e005c01c822b0b62043201cc0150171005e31b8015803e005c00a803918f602fa01cc61b002b007c0338017002a068c04180c7078e31ec0cf83ed163606dc01c8aa914aa2c9c17a80b50155020e822810d0d0601d6337827e80cf005c00f801500ce01d463d810d15ad01d603a806780ce19240728083025e007a072c63700cf020c00f801700ce31ec09780bf821a145a033c61b0c4a005c03388ff05d1019e00f808309760fa417180c70bd6043482285cf00ce075434187ed017e1ac40f08397092a03e41058c9902da17643e984df0a5a0dc40a48f7b037630ea063c01705d1020e17180830706192447f80b9802e09aa05ac6910c19020e171801f010604341c18c7b11fe186a041c0170a2e007c17187cb07d2020c08986ed13c60e0c0d9878106860ffc072872d0c4e1cba041c01f03460b8c00b83830366067c0558c7b04f20b9415f8083077202d405c80c720da217442881770162064454740c7802e127205cc0170b0d02de07b8002816b005c4038c468157007c0fa80170baa2c6c5608b2714e6201c12b8b3f0a260cf42254083802e201c640401f9022007c34940278d761aac0ee401f8a5e204400b8083004e02d42f580eb01560a746458b9520da2174428801f010e045411986b518462dac2da8289092902d6647814f0316063437188bd04a2051c6188cb3176a32d40638b708107005c076833d0106007c32184270d6a0e3c0df4083803e021c05b8233197a2e6c5b889cf067e213c64f912f0756048a013c11d0a6617ac0a7401f821a2bf200bc0270c92203400b8027002a2b6a00bc80d016a020c17183f3004e143400f80b9078e04bc2d783330fb6459400b857f0c5a1d440d6810124ee0aac156825901ea0d1200fc01f004e03760848b34803f009c00f842a818f166413d40b5816a009c32440b5824a009c05a880d004e020c05c850d033e007c2158a771f5616642db8ac502122cd4199857f1656095c8368b1f10ba045442891c70512188a05cc0270c6d02d64068ada810720344088b01004f02e40138083078e00540db8253003e02e40418c7b004e0f1c0db82c303860af42db87fd0a920424558812d16722c542d781f90fb645943a881548107009c05c8083016a186a041c027003e020c30d81890d9e06cc08986ed0da21e043968691028a0bd40f140838c36009c0c586db030a01d600a8282804f02e400f850d024a009c1e2819f00ea08b40f3874300720fb404182530a1a0c243fe8a5d04862ce2041c131042d00e60f38039021d01d605c802704f21b7403a861b03c61b4430782630d9a031c0804075824a058a013c1250172007c2db819b078e31ec0cf808307da1b8403a829d004e2b442a4825715a501d663d8075057a1ff454b8a5d15620564564407598f616dc28685d501c60c242af80dd01de01d45228109157d01d603a80e881df29040848a8c81d32a8c12b8aa481bb28fc0848a70810702e40cd819f18f6007c06e8549010603bc0748199045d066e14180b902c6186c1f286d1003e0624367819f0db60bac307906d10ba21444e7850104c202c40f18807166e09bc20287ec8323093410081bb056a075411880db03fe3f4c252920d20b506264038a5a82c7058c36d8283030b066417840838b6e020c2ed415983760ad4126815882c7067c05c40ef95a612e456840e981de2b92041c905120e44bc42880e9010502e640880b90d2504b62cc84c2823b20442fd40e7828a1cb205cc0b9003e495205cc8110f96007c2868a4b01da0cf407380e30b5e22f40438229051a0e0457b8a9f14d202e40b385d3054a1fbc24186e915f206d412a82751f81039e2ea80e7031606a2073cafb0212009a063c1850e59007e0d1852f0346204411e81e5018e08cc00f8b05156e2bdc57c859504aa0b2a063c01f0336047200fc23d0b6608a40f28913003e038c45e856710222b340738ab6803f08f411981e50b6e04b4092827d018e007c0c4816315aa2b4c1388ad0831307140c48ab505662afa0b1c3b102c6244c286812d02ae08cc142813d06ca0b44219835503220e04701428b8dd21cba142c5b715ca2b9c1388ae8803f14340e285d515f2007c5708255057109f611e89130acd09c62a2825684d32b1c5968215155d095e2ca82d284ab12e457b41e583ca08f412881a30a5d09461e781b6847b068c07641e59022068c34940e986aa03a201cc3e9078e079435b822d0ae6183401c40e7953e039c570422f896229b20c4cabb09722af2013c1250156299200bc01707e60f34128818922ca1f6c22480270d7a0b8425a826882630f3435b833d04521f6439687310ae618a43748673026200f44da873707361fb210bc3cd0d6e1f64398872d0c520b1a05fc201017d07ee1dc81fa841f083c2f84159877a05620f1c61300e107863588434816f1b8c05b41698bee05a20eac2791415073e2a6854e838b164c0384189872a06220d9c5fd083d04961718124829f0b8c0a7419187b60a2a0bfc17f0fd1009e3e6802682b718b43b041478b6e16f45cd40e782c604f4073412389f2316208fc6592419039e1ed82d10b6e0d9c2a4877304e20cec2b7851c80fb0b441b3819080eb0ad40dd905e802b0b8c00a405b8b1a0a1200ac125002a016c297807d031a039a02dc07500b6)))) (q (q (ReplayFast.packedGroup 6 0x256429e80ef01f6025c09881a9019a01c2077c00502e246e407740658286106404e80b70286106404e82a9012a050c20c809d0a1a001483080651fa6017c147904a80cb0aa4286814320c218e40798fad103e0a3c45f806523b6411c1608171094a4192154c14320c20ac4002414382863d2423382f320b6062614a800482870014179905b00b20aa401a8143040206242f1830503fb11f4038418985e6416c15482f5028619ac3388201031200d402c81fd05860c0c46a41fd806a07f47e982a900b2129483282fd05fe0c1616388c9060720d401c42ff8c3a188483190670d0e0a1c8c281b101690bf624382f981ea3eb20c8d1f30321050e0c482f320b6050c31390630e2e070a0a1c2a923c219dc8328633094a1c340a142f584c60626179905b0dfe070c0c490630c7e101a0bdc17b1365062637f82a90386418c3929065094a050e0c491f302850bce230879b1e920acc00242f1986a1ffc62542eb84b22bf2070d21501c1029e27580a7092d042e5e2831d021614fa07fc55901fd007e271801e83631cdc0d842e98d7618c43eb42e78e86142404242e588be461a170d0d12166080c83c42d3887219920c8c4390321063621c818c831710e40c5418988720622165c43908290b2621c8410858f10e420942c388721092160c43908410afe21c8422803b115c00e42bd88b2007215dc45500390ae625f801c856f12dc00e42b388a60072158c45100390abe22e801c8557152c00e42a9888e007214ec44100390a6621f801c852f10f400e429588760072144c66300390a16330801c803f173c00f425588a209520e1c035038508c68798230818f1c9406341698c0a05a2114c229005d03562e780d4814b0294017413b82c204ea0dac0bf03690a0e3ff880919ed09f63ff88091a0506ce16082bb15310476227801c8187030c0d982bb023904a6008801b025109ee8b284fd0fad012e133861f05220b24446888b118e1bec025427389460e020b9c0d9055d023e04e81050e5d022e32585a909da17742ad86750e4a1f5c20b84fb245901a6047808b0055004e034801281e30e141078272804305cc00e401b8042006c07840ab815611bc00e427384e61c7c38e90c284e743b439190c684df03e404e4259883600720e2c6b104de051208bc38302561b2c0e28259022e404a137c0bf066d09867a682651e6504e609c8b0284a3073c2b286cb0256071408b9018841f23041b9836b15c1079657c87ff165d05ce7bd825082630684017819f041d0276236809d00390396290856d0a3d021e13781aa803b021c00e8af4810f069c098401d901e1ffc58a808705120a0c07283f704fa041c0d28561149a23fc1da82e707f622ec4288b1101d60a1400e826102e609cc0f24087851209ec588808700e109f61eb827c85070a0c144427d84fa03941ec81a117190a264048b1285070a0c13e8285056e2ae2142c0e51e4a2a82141c27d18d20adc61c827f822a01c213ec80f01ca09ec1a68b1084f71ffc58a42718d721cc2072c02f101203920f2cc95139e334a092c5c9081d045e0a48163022e0612091cbf718062f045d88bdd0c322e1a087d055005d043630381e50e3a1c5c86f40ef8e5e052a00ac10d024603bc00a810f110e0492039c073205109b60888298812f069c04b81f583fe095a04bc25703ea025c3c387810dda039c038426b8c4e1cb2131c1f504ad09660b183710259095e0178146812f069c0178097028d044e2d4802e812f07fc08981f48027004c04b41cb87d6072a12ac487103e4b140c542538cd21902128d0e308823df2121c7e900cd08f64078805160508c605984f2845f036c5b1409d813a155c229843b1f0d08b60f5916d018108ae8948070845316a41794227917a2b6a0afd18502bd08960d3822506ce0552112c36311960f0c0d38162839307242464217828a087a105c26d251a0c0a0fccbb3248d079630186070e221c8488f4049809207920c7c5c5031d01260178147009207d6402814a809301c413c81b7005e051c0ea816d03460524420884f225e07d42d584950e5a1cc407c804902aa0d540ac87f3029e17ac0fc4049805e051c0d181491082214c44d80a302c60f943a587f305fe053c09687ed0dca19bc1bd8781009107d689781f503ff1fcc0a741f9833641b407441f580e21a9c358861501d205648368355033614540aa41e7901205b20f2c1bb03c7067c0edc16d03ab00bc40481468387114c0e14015802a0892061c015018500be00a802e80e3005403841c5802a2a2a030c01500c1070e00a886c837f00542b841bb802a29d20dbc015155506ce00a8c20833700545614191802a131a0c6c0150aa5062e00a84ce831300542664185802a2cca0b6c01515fd058e00a8ad882b3005459d4155802a2bb20a7c015168d052e00a8b428293005452b4147802a2d12098c015161d04be00a8c32825b00545484125802a304a091c015178d047600a8bb6821f00545c4410d802a2f62080c01517c103be00a8c0681db005462d40e9802a2ca2072c01519c5020e095814b0ac1019e0418066803f1e2400f40d58f0a1b7a063c627118902fe3e687cf007902e60ed813d205502d61f981188157089c22c84530de902160428c110e962f3a042c7490e9a2f4a041c809100a1fcc666406780ce1fec3ff8cca80cf333c4078d0c8073) (q (ReplayFast.packedGroup 6 0x560fa83e903221bb404b8f21014e089400a85cf005e1fb200ac3830336078c00a81bf02ae0e9a017c0a703ea02f401784db0efe045c15081110091029e0c881f50dca1bb405e87cb0332076c1f48c97033a185426d875d00e216b435882a1014e179c2c6929a833b01f40ed419983aa05b40c881f50dca01c403e864708e9064e04984cb0e61064612b81ff03aa06440b640c381861dea0c8d04500f90616109872c812f025c0ed415b8cd20a2a096c67d02de19fa08bc9c702b61cc2074c5a708ce178407c857f113d0266074867d02de0fcc33f80990fd103a6186816f0cf9011619e804481cb23cc07240bd83b6028c12b81db022e173c0f183e9223a0f0c05e87ed08021da41b1812d0322073c0c281bb01d2066c3a4828920da208c3df41918b9e46f4341818d83c201c208bc7d103ce068c2e783e90fda23fc12881170ce6025404e852d015505c60c592c5058d0266325809882cf059c0b84187872a0e4c1c782450602091a0c0cf3d053a402a0a6c14d1f2d05d60ba8f5e82ef3d2c14e906a803b05dc00e829d21e905de7c182971f2105d614e90ae82e73dbc14e90cc82e343e414e8f9482df189c314866f04c641540b88805101e05ba0b8c66f000d05be0d38b0282cf0a541598f8882c70a5417040738e5e01cc04e416196da08bc5a84159864215720a7c14f05660ac47bf414f9efa0af4876414d853a0acc87d414b990e0c94646405380a643f414e8f98829344441598f9e828f0ac415e8f94828717fc2f9804d04f504fe8c5924682730a0c15b827c80a70acc02941358dd604ac2bb9012825f3cd414e8fc281db0b943f640c3818603b409782b5020103fe337824881bb43b414c90e281ab028c11e40b9901229e2051c1a700fb098c04b815501ba051c06a81b702b2028c0cd81ff07d201f40b180bd025a1d8c15a819f0376055c05c407d8f9603540db824d012e055406e8147077e1f04074815900e20b8c168874b06ce221c0dd8167033a174c15287ef0292120c91286e902c201f43c88885030a1cf444b85ad0b1e09b417d40a3812e055406a81b701ba051c1df815900e207fc098911d037615fc19283550346061442e814910a2168c4f08176812f03740a380d501d2025c05181a3033e06ec1ef81490b4605840db824d02c60efc3e0807120da21744288941103605dc0ba80b105da1f543488494812f025c0cd40dd80e231ec13140d580e209e41314007826a2cac53b80dd027e04e4580814b00e2005c07f8115155a23fc577836903262b141f980d5107202d43778007059e009c20b8adb0c16296206eca77165604e459e813f002e03fc06e8aef064a06641138b3481bb01c40a5813901fe045455685cb16020fbc05982cf014a1b3452c8adb042a03741258ac4827f1c1409cc1a7029504d60d0814a81b303640b98ab6823705bc57040ff9692202458040f38dc6017a00bc01714f606840a7401780e2005c558811501e5005e00b80f381e6017a00bc0f3160a053c03880ff15922cbc2e281a514ba046c5a586b50dc6190c56f8393030e2ce44e7833f03be213c5798a97225e005c09f411b81e6203c58240ff81e62c1403880ff0dc62b7c1b78193165d03fe5a584c1165d03ce0d3814e81df200457c40cd871e4b2a03bc801156d019625284a71fe1018638d81c280bf053409c4057852a3e3a02ad0ff053a3e6a029cf8d052a3e62028c1350451011e08186e5016500e613f86088007000c82f80511e9200e41578004807300e40288f490006417c02a805700b2407c823905b008e41647ec90610f4a0182023c0511e92015c823805920b6197402a901f0006417c3da87a920ce469483440398006417c0ec805f00ca418402980511e92000c82f8035023600e483388310c5223d40c684e7061e01dc023405f8006417c1008e3700ca4184326800320be0c2c71380710f5a419c314873722d600f40a284770e5a179c02f868d06920a6a03bc10701fe20ea032c0030cbe2722030d1b120d1017e39b875f008e041c8a7405180ca001403080f701f23f4c7d6848700ee017c82d846500a1017e02f84a703220afa03bc00500c2084412a905b08ca4182032c50d016d01860028003023a417a029c0031392000c82f82ab0a8e1434029806108ca416c287851120d2407c326818500e216b406640538006417c28680650006417c03880530a1a000c02e883a80c30184001905f0a8e14340c280710b5a01dc32680ef203e03360668e3681df000c82f807108fa0aac2a38f49006a0b24464883500aa0202066c527069e2c1c28240778006417c2868065a0d206bc287901f20b601dc8b9406180062722029c7ad20cd011e01791688007050c83080050e3a000c7a482a9008e1564002814320c203347e9805300c2416c30b8035123a3d24154814320c2411c433863b00c9033617c800502860954830406585a6097c48d40518e3a4182001c14320c20aa40238559000600140798fad0e3a0952023c047028641840028051122e458c40f82f880a3011c066806520b6050c8308617000a0aa402890690a5a01cc8dc90650c6a0b4a028c1430f3e4182023c0cd0552019482d84631e9200d40a190610c2e00141858e271fa60144023847d090a20b401780fb20c6458c16584e70abe02a40c08528819b0aa4032905b08c6050c830820110ce) (ReplayFast.packedGroup 6 0x4327807d0e5a04142b0852d01f601dc05e8117124200c48c780010ac214b403c8c6106ba09d413f8089051a14a43658135073a046409c40318c9e01f43968387070208ec11a825b22ca1b2c16d82530b7e31848c6401f852a0acc7b64001803e00e401f800101aa045c05e812b143e1cc41c3802508c2028c80690e30062187402c81fd058e020446440a38dfe070a040c835010100fe37f800101aa045c05e812b143e0e1c0128f3d007e3df2020c003010900fe242861d007e05c2000c0d5000202f40954001803e03440388039014609e43988a1f141611841c380250002404200fc0f900ad0006038800108fa3d547ba8f9500121c8c0cd4001800200240388147105a20bc8b188e7029211f400f818b008200120a4c07102ce3ed40a44167801219cc01c4149899612520a3c0590062020400440018012000402bc49500e1000687c800100e200e423e8fb50ce6066c265907a801300240b3401990122cb2004c009028e0522007c58103820d1c0de86fc8013002403b801c8013003c0d4918f003231d4070800900ae0234294847b0d161cb2007d18f001e31d4070850d0c9e0c8c84d925b0222125402781eb02f6002c0d781ad09da459408481910cf6413412d8381048106be15990b92082405c19a820b0402081c33d862b000906b60058f3b1eca3d0c19a811d11fe02d47ba82911569015e6a782b31dcd015602a82b300ad06760ce90d483571cbc03341a382ae0b5c1c0415982b20e120ccc7ff002d047608b805e803b00e408e8071033203e400e8c750345047608e8070834703a4055806d034506a6327807c834f496c82e82448133026403341a5822e090a0cfc04f0861025e055804f012e0a0404e414384fe044c04e814301f6023c0cf4143817a09fc6308143013a068e71a872e8287044c630809d028646320d0c025070e053a04bc27f017a03ec63080d9012d067e0a18322833b0a6486640e9833a03a208ec04d092615fc04640138186004a00ec01d023a00740cf82951f09067e159801c833b067408e829721ed067615d80e88337062c962804082d701340b591488333038408840e981d243d414c910881d30a541589100802b03a400a4191a2ce0052043c0870029011e0238014830f0b9c00a408b811600520becf410029040e0818014824b049400a416d845a005205ac0b500290306060801482cb0c1c00a415587f2005208cc1190029052e1a6801480bb017400a413187460052083c107002900ee01d8014822b322400a4111a2520052086c1ab002904260e88014813f027c00a40f1913e0052070c5c9002903662aa801481ab156c00a40d18ab20052057c5a5002902962e58014811b178400a40778bbe0052026c5a7002900e60008006804f00e40264001803e0a1400a807704ba01c406f81a70b96007c00086ff101e2be415c90d501b21a0438c80b5225244440f5802705d643da03bc015034e01dc4078a9e80ef00540d386ff04fe1a0200fc01500e2007c0d380d52251007e00a81a70d8a00542ad8559034e069400086ff003e03c41f7880f14962bf457d8109159a0294340401f802a17742ad8559034e007c00080710b4e1bfc04a8245048e01dc086868122ce1f5c1748381224a06c40d54077848e0914317807f04e601da03fc01501661a1c0814077848e09141c081870622034446e81ed12921fa200fc01500ee007c2ac891d014601fc00a80710dfe1a043fd86bb0d56040c00b407f80e20004137849480ef005400f8559123a000405180f1012a0272015c5dd0029007e00a800102220254046801f005607dc961865b18f204542e480e100fd00ae00a801f0222023404a802b00ee38fc2e587f080570054000801f034e07cc36285890885007e00a8111011a0254048800100e2169c37f865723561914057802b02be007c221411584560052088c001015503f611b8afc81bf1fec00b4001802a069c00080d58b961b12000c015000208aa031c64b00f9013e07e8014800300540888001034e441c3624001802a1bfc0388111026211f4325806300fa119c2ad855901de028c1f986ef01aa03ec8ec8495034a0a8c153862723ee02d40d6810303620b341008157075a013c0dc823b00022374114828d01be045416290c9213a430c7b58621053d0456051828d149629a457e814b03f62bea06fcaa9154e290c0848a9a809f09040be80df009d035600a81110dfe01c432580ef0dde172c2d380d50d22123c31380b5001a06d206ac01500e2044437f864b01de1bbc03e85a7016a035482a84ed0361035600a855901a9044608880710dfe0402088c01502221bfc08a4117834e005208ac0770b960262088c01500e2169c0d380770b9604442ac80c1016619343c8873d02fe08f2088c01500ee069c083823c820300542d3864b050e44ac37b40ef802a169c325815e80ef005400b81a7034201dc07780710dfe200453484c102ca045454f4077802a069c03b40d381a63e6c1588fa081a70af415991148187068400a40bd834a0052053c06d2051025e218809c80fb19f40b78674802b00541314003812e000c03e8402812f086411180d280fb081410e8f58809301ac8d5402f824e277c5dc401580e2025c0aa819103ea075400a816d00ea1a0c03e4015814e06440fa86ed012e07547908279002a066c1bf80c30201))) (q (ReplayFast.packedGroup 6 0x202459f40918e4a015a019c01f00660acc14a8f4d04063d72017c05f0dc604c435a802e80db1a9c17b805e809b0134036408d822e019a018c0130ac1000e32783232136463c3cd925b0402007408b80fb0026400c92381eb02f6189c315803300060564018401b82de004402788ff014a02f400e87250dca094c11081dd09c20e641cd839d0a6e1b2c2c0808d0a8201dc00d91cd0af203ea046c1050d8638d2042c62d036101e609680630181006608b8085002e01c403c86e3003101e603c8011011a158447f80bd0b762942046c07100f2022400cc01915f1022e03880898c861ad41ca872d01161cc2042c1170ffe2be203cc117003a00440f2406180c20acc14e8ff280c33ce414a8f3680b7138426e8560807b158400e402f8002158200dcc6124764b040a94015822602348b2400ba08600543cd8f450566118481a80610016022408380c6802b1e6c7a29043002a1c9400580612069005607780b502010046061803d022e00440528155003619b433386730e4a011c1c380250182461c118838f005e01c402686b914160054036800300b501462568fec808b12942578fee805f044c022401b814a055401e80c3022e00440a5801b01a201440868381051a0244279802f00b601be35a807080b7055c365808500de40f2028c72f0dd213bc0088691001a029405e803d022e052c3f38071009a1ac435c86b5028a06d41e8873f00b500f6061801b022e052c01e8673012a01e4048805104e60d4c04e4051803600f404a80790ce600440ad8051014a03442a1811702961f2c03b872f0d9a1a4400680930152163c26880a314f2202453440a3814602de40482688147046c57e4091812a19cc0a5820d013901e6052804706f203fa039c80923bd00f60c6803c8097043408c8385188100f60088691001a029405e801b01a2045c3e58047070a012c37286e90e4a00f416c809102320e3c03c8739014601cc07d80770a35028e068846301ee03e4052814b09e6045c1c2820f02ae004437f80b700e21ae40c180a28123012c37286e9007a0b6400880510e4a02940a5804709e6045c1c2820f003603440ab8691001a1bfc3f381b101220f243648077036a02a404980f708c6060c05b80a3824e01ba049c07301f5024605280ed113a14aa025c117014a011c1c280bd003600440aa814b0182461c3978399071e199c233805122d2048418d8129012603ea008c1170022030c025809101f60324038404b814a1cc433680470096055c068801a80971cc4025809b802a01c2025c7310cda199c05186050136088400880a5008e19cc1078385029621a407d80710dfe012a04dc011014a1cc433680470ce6083c1c2872d0cce028c05e814b10d21f2c37f8399071e0e743f3801b01a20004233807901f61ce403b858f04ea012e23e80cf03a6000c025806f951e0bbc52f404ba07640b4818902100963f3a00dc05d00e1004605287310cda011c3398385017a199c0aa814b021604641528399071e0e6c0948011003601bc04d80dd024a483204dc6730002026c18c410b8296042c061801082171cc433380a30efe047c396866d0c0a0b340d880a5017a19cc0aa814b01ba000418f80c30251037607b846a816f3ea481c903704223f3a051c7310e5a19b433c40a185624412046c38f0231014e04e8021011a1ebc0fc8052811b027401087af0f4605bc029916900a9022632591e280f325bc085406d81c20344046406b809a19540af405985aa071c6368818802701b408b80d50146004c45e8387004a012602c80dc8027035408b806d0146020c09580f701b2004c038808901e211dc2c2849500f201ac91082a10c5a02dc3978049036202841f5827706b61d541c340b78056035408b806d0146020c0448071092a03c42c2812b00f201ac91082a10c5a01fc033407981aa045c03680a3010601c40448079010e00e203cc0d9025601c404480a301aa004c07b811700da020c0158135027209c40c180b7027e020403c82dc827f082416e41398df2250c0e54135810602cc0d54083870a083c04180dc814703540388089092a045c01580a2825701c4044849500da045c01580d5013a028e051867c80db022406c80d5050201b407d408981b2035404480f9022e00ac63a81a1117a0314453916d034903168b6872e8113045c038802b01aa09bc33e80890147189c39286b5108a1fa402f408981aa03e4137801f0cfa01c40678117005602bc004872d2256192c20b924700be014c88e87d301122c0a00fc01f02e502260d98a7f14f90206040819c81070e14107805881030a5415890d080f3086c0b1406d80da067a02cc2950562439a018c0310002007c020c0710002002465584951f6a031406480b10a32045c88c856100820544146838103021bac0bb826714862a9c54d81791539010600085ab009a15847da84950192446408b851922560d2c2a0812d0c9a1cb402c8079008217dc16f877f0cf600a4896818480831934096856104a600f48a7813f09da4474344804100a501e600085ab009a15841a58541092a03d48958cab11fe020c3c18185042e07c403d4059870e0e043c1825280630004327892100fa1cb408280fb022e01dc28c85610a5a00c47da912b0192496c88c803f070e0e040e688ff030900fe2b0835d0482000c146813f021e061c1cf8a7c8063) (q (ReplayFast.packedGroup 6 0x600180390022045c0038000800b00e4008811c8007008c05e8071001e007408b80050006002c0b68008801731d40024009800a03140334003801e007403b8117000a00ac0058009029e000c033808f0e5e1cc407d86550d22123c00681c480070074002852d0a4601dc08b80030056030408681190caa0e041ce81a7245a0c440e44009800a003c08b80c30352193c13c83230032496c01286cd0e4a002408e814b008e2c0c54f8a4b14d2025455b400f803a01dc0028003001e01c421386e30d6a01d4321834b01121d94398872d231e31d4245894d16b1003e007801d000a06a408b8003049e496c0f58195048a004c06b8381005a096c140832302fa03648c54013862208a2007c01d000a06a413f8117001e15840a1852d092a005492d806b0051003e00e8005035209fc08b80d9012e071c24a916d00510016001802b003a003c00b816f00fa018c2ff85fd0ca2001401380130f92044c13f81090186010c13d810f004a0e5405684fe8027003c00b80790119001600d802d001e005c23e807d0ca2000c0158005022e03dc03c801f00160264391802104fe08ec0098295005e0994178402f9e6611147de4005803600b4007801700c604b4001802b022e03dc03c801f029a015400580990e1e1f8c010827f189608ec0028265025d00b601180fa8037033c00b800f00fa194403181170051003e0078017802e0272002c00500270a54019400f822e004c01b800e8027007401e808b022e003c3928023001600840158013070202cc02f40138186000c011800b004208d41bc8157032e01c408b8093001e1c9400180230016008411a823b003e1bfc1008279005200bc0ba8005029a00d47e1400f8006008c0058021046a05bc00e872d001e00f403880c3012202bc08b8089225603d400983790346055c03d821e8027045c1c0810300bd003e00e80d90026045c00740138046007c00e81910081003e00e872d0d9a008c0058021005602f4001866902de02fc02f814b018623fc37281dd04420e0400c800f04a60f4c02d85410266006c0b58495005a02c403080471606058409b884f225e063c5344003803a00c408b8023008a000c00e80490cfa193c082826b2005000e00e802300ee045c024867d0062004c07d804d1242193c2969003248e189c31584ed00060b740a588ff0232012c1a9838502ba146401f400380060122026c01d0046045c0188045801600841c28045070d012600e811700460684018800b029e0e14022c8ff000d00ae015801c806f1c9401b403b8d6a00e201bc72d0c4e01c435a806c805f0a5401782b31eb900ce1598f4c805f007c37f829505663e2c13084a8805303d4012c01d004600ac06180fb0016009405980c103d600bc019803d02ae01ec01081a3005100ce00e80c103d6008c0158077065e14943bf817f01ce026404e402f803a030401181eb13c61f2c0158077005e14942c7809d0e021cb403c402f803a030401181eb005602cc01e89490906027403c808b006d00960f28039004a0074011802b00ee030c07d872f0e5a1a4431380a9001a00bc33480bf0b1e016c0a28070805f0b7435a8044804b008c07d820100721cbc0c980030065008e011802f0072005c012811309da00ec009867b0bfe01bc13d4045855a048c15b8293177a1ffc5e4403b802e00e4005823f01f203dc02b87250f36006401d90e3008a43ba01dc06500a243a2012c11700e2017c07c8495002e00e407b879b005e008c00586270e4a1a9c17b8031012608fc87490e3004a3fb200bc117007200bc011800b0e5e1cc4366869100e2030c35a82710d62017c05280bd02961ba400b807f01ee00640a280690092020404180a3047205a43a1804714d22adc01d80db03123f5a023c0b7017100ee5818a9f0176292a017c0f90046035406880390022045c01780708047007401d8465004500ee00e846901360072011c03900e2008c397403584ca12a2012c4ad0031008e02680ab014e11a200bc0a5121238e43f4400b807200ec00b88ff022e0a34075820f009e052c00880e10f461ee41b18071022209e40ad8075004a1fa40238725092a03e407a805312420d4c0058023056600d486d8ffb028242f2011cf791ed20cac0114047a22a034c71c8295014100963bf81dd0dca039a00bc017022e1fcc01d8047009e066458180710dc61ad42138643051a00948928495030a07a407a80cc808f037c0cc8117160100ee01c8117010a1ebc3dd805d00761e8c02380730022024c57e8ae1018629a407e813d01c9011e008816500d20294023836300b205bc01240598022024c05283ef008e01640b786290062440a042c05d023a00ee04381090076027c042883b0e5d021e03886e30d6a109c14680870022041c0718560810f1cdc455883b0e4d01761b1805d0226045c03886e30d6a109c1198643004a0a3400a8391071e005c1ac87c30ffe07bc5258afd159a170409d8afb2256032a02ec117010e01c402f805d00221582043c11700e21e8c3dc805f014a00443f4810d00ba1b940498031051a05b45e282532209001e03880f3000d02163438084800f1b14003406981d21584018809d0186045c07c807101e211e403480390112017c043815705ae028a050c0a121fd028e1468381009102562d181d68127006412c803d003a045c0388afd0112) (ReplayFast.packedGroup 0 0x1c4001803b00020452001c0050005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39218 : (runProg 6 (evenMask 217) (s39218,get4 s39218 0) p39218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h34 h60 h64 h72 h76 h80 h88 h98 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s39218 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3273 64),(R Z7203 u88 88),(R u1 Z3 1)⟩,⟨Z989,Z4552,Z989,Z989⟩,⟨(R (R Z1654 u88 88) u128 128),Z5388,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2513 113),Z6250,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3528,Z7537,(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1143 u88 88),(R (R Z4939 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u34 Z1931 34),Z5575,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2681,(R (R Z6462 u88 88) u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z414 1),Z3741,Z7776,(R u1 Z414 1)⟩,⟨Z1335,(R (R Z5008 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2175,(R Z5834 u103 103),Z2175,Z2175⟩,⟨Z2841,Z6642,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4102 u12 12) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5186,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2320 109),Z6078,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3038,Z6834,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3328,Z7309,(R u65 Z28 65)⟩,⟨Z1005,Z4620,Z1005,Z1005⟩,⟨(R Z1786 u33 33),Z5426,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 (R u34 Z2530 34) 49),Z6286,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3572,(R Z7571 u88 88),(R u1 Z206 1)⟩,⟨Z1187,(R (R Z4956 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1981,Z5659,Z1981,Z1981⟩,⟨Z2757,Z6500,Z2757,Z2757⟩⟩,⟨⟨Z502,Z3811,Z7835,Z502⟩,⟨Z1358,(R (R Z5027 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2214,Z5956,Z2214,Z2214⟩,⟨Z2859,Z6681,Z2859,Z2859⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4176,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1493 93),Z5283,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z6120,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6872,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3384,(R Z7372 u104 104),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1036 u88 88),(R (R Z4905 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u34 Z1822 34),Z5479,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u49 Z2588 49),Z6378,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3633,Z7625,(R Z273 u8 8)⟩,⟨Z1212,(R (R Z4973 u12 12) u76 76),Z1212,Z1212⟩,⟨Z2038,Z5736,Z2038,Z2038⟩,⟨Z2781,(R Z6572 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R Z534 u12 12),Z3874,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1388,(R (R Z5046 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2241,(R Z5998 u104 104),Z2241,Z2241⟩,⟨Z2942,Z6770,Z2942,Z2942⟩⟩,⟨⟨Z920,Z4297,Z920,Z920⟩,⟨(R u29 Z1510 29),Z5331,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2394 45),Z6156,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6984 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3464,(R Z7506 u88 88),(R u1 Z102 1)⟩,⟨Z1098,(R (R Z4922 u12 12) u76 76),Z1098,Z1098⟩,⟨Z1852,Z5542,Z1852,Z1852⟩,⟨(R u60 Z2645 60),Z6426,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z323 u8 8),Z3688,(R Z7680 u88 88),(R Z323 u8 8)⟩,⟨Z1304,(R (R Z4991 u12 12) u76 76),Z1304,Z1304⟩,⟨(R u109 Z2121 109),(R Z5767 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2811,(R Z6606 u104 104),Z2811,Z2811⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4068 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1412,Z5097,Z1412,Z1412⟩,⟨(R (R Z2292 u76 76) u124 124),Z6034,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z2994 u124 124),Z6811,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z958,(R Z4390 u103 103),Z958,Z958⟩,⟨(R u29 Z1568 29),Z5368,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6204 u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3211,Z7091,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 (R u60 Z3277 60) 64),Z7213,(R u1 Z9 1)⟩,⟨Z993,(R Z4560 u103 103),Z993,Z993⟩,⟨(R u34 Z1723 34),(R Z5393 u103 103),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2517 113),Z6260,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3543,(R Z7542 u104 104),(R (R Z167 u8 8) u12 12)⟩,⟨Z1148,(R (R Z4943 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1940,Z5598,Z1940,Z1940⟩,⟨(R u113 Z2713 113),(R Z6468 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3763,(R Z7797 u104 104),(R u65 Z440 65)⟩,⟨Z1344,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1344,Z1344⟩,⟨Z2185,Z5864,Z2185,Z2185⟩,⟨Z2846,Z6654,Z2846,Z2846⟩⟩,⟨⟨Z724,(R (R Z4114 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 Z1473 29),Z5203,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z6086,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3044,Z6851,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3339,Z7314,(R u65 Z32 65)⟩,⟨Z1009,(R Z4644 u103 103),Z1009,Z1009⟩,⟨(R Z1791 u33 33),Z5442,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2550 113),(R Z6356 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3585,(R Z7580 u104 104),(R u65 Z227 65)⟩,⟨(R Z1195 u88 88),(R (R Z4960 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1985,Z5701,Z1985,Z1985⟩,⟨Z2764,Z6508,Z2764,Z2764⟩⟩,⟨⟨(R Z507 u76 76),Z3818,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1366,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1366,Z1366⟩,⟨Z2220,Z5964,Z2220,Z2220⟩,⟨(R (R Z2888 u88 88) u128 128),Z6690,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4224 u103 103),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1497 93),Z5306,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),Z6128,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u60 Z3062 60),Z6921,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3417,Z7490,(R u65 Z66 65)⟩,⟨(R Z1041 u88 88),(R (R Z4909 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1826,Z5502,Z1826,Z1826⟩,⟨Z2600,Z6390,Z2600,Z2600⟩⟩,⟨⟨(R u72 Z286 72),Z3641,(R Z7640 u88 88),(R u72 Z286 72)⟩,⟨(R Z1224 u8 8),(R (R Z4978 u12 12) u76 76),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2053 u8 8),Z5746,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2785,Z6580,Z2785,Z2785⟩⟩,⟨⟨Z551,Z3881,Z551,Z551⟩,⟨Z1393,(R (R Z5052 u12 12) u76 76),Z1393,Z1393⟩,⟨(R u60 Z2248 60),Z6006,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z2958 60),(R Z6794 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z924,Z4316,Z924,Z924⟩,⟨(R u93 Z1531 93),Z5339,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),Z6164,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7029,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,(R Z7510 u88 88),(R u65 Z116 65)⟩,⟨Z1109,(R (R Z4926 u12 12) u76 76),Z1109,Z1109⟩,⟨(R (R Z1865 u98 98) u104 104),Z5547,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2661,Z6434,Z2661,Z2661⟩⟩,⟨⟨(R u72 Z329 72),Z3696,Z7701,(R u72 Z329 72)⟩,⟨Z1315,(R (R Z4995 u12 12) u76 76),Z1315,Z1315⟩,⟨(R u34 Z2145 34),Z5798,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2818,(R Z6614 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4080 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1420 60),Z5114,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2299 45),Z6050,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2999,Z6816,Z2999,Z2999⟩⟩,⟨⟨Z967,Z4420,Z967,Z967⟩,⟨(R u93 Z1583 93),(R Z5374 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2494 49),Z6216,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3258 u128 128),(R Z7099 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u60 Z3283 60) 64),Z7243,(R u65 Z20 65)⟩,⟨Z997,Z4588,Z997,Z997⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5401,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨Z2522,Z6270,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z180 72),Z3550,Z7548,(R u72 Z180 72)⟩,⟨Z1154,(R (R Z4947 u12 12) u76 76),Z1154,Z1154⟩,⟨(R (R Z1971 u98 98) u104 104),Z5604,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2734,(R Z6476 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z459,Z3774,(R Z7803 u104 104),Z459⟩,⟨Z1348,(R (R Z5017 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2198,Z5899,Z2198,Z2198⟩,⟨Z2850,Z6662,Z2850,Z2850⟩⟩,⟨⟨(R Z748 u16 16),Z4128,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5227 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,Z6094,Z2329,Z2329⟩,⟨(R Z3049 u124 124),(R Z6856 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3355,(R Z7332 u88 88),(R u1 Z37 1)⟩,⟨Z1019,Z4696,Z1019,Z1019⟩,⟨(R Z1813 u103 103),Z5458,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),Z6367,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,Z3594,Z7598,Z247⟩,⟨(R Z1199 u88 88),(R (R Z4965 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1998,Z5716,Z1998,Z1998⟩,⟨Z2772,Z6516,Z2772,Z2772⟩⟩,⟨⟨(R Z511 u76 76),Z3825,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1374,(R (R Z5036 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2225,Z5978,Z2225,Z2225⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6704,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4256,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),Z5318,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),(R Z6140 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u60 Z3066 60),Z6950,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨Z88,Z3452,Z7495,Z88⟩,⟨(R u93 Z1070 93),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u34 Z1830 34),(R Z5524 u103 103),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2605 113),Z6406,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z292,Z3647,(R Z7654 u88 88),Z292⟩,⟨(R u29 Z1255 29),(R (R Z4982 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,(R Z5753 u103 103),Z2083,Z2083⟩,⟨Z2795,Z6588,Z2795,Z2795⟩⟩,⟨⟨Z558,(R (R Z4050 u12 12) u76 76),Z558,Z558⟩,⟨Z1401,Z5062,Z1401,Z1401⟩,⟨(R u60 Z2259 60),Z6014,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z2978,Z6799,Z2978,Z2978⟩⟩,⟨⟨Z931,Z4336,Z931,Z931⟩,⟨Z1552,Z5347,Z1552,Z1552⟩,⟨(R u109 Z2421 109),Z6184,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3158,Z7082,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3498,Z7517,(R u65 Z126 65)⟩,⟨Z1119,(R (R Z4930 u12 12) u76 76),Z1119,Z1119⟩,⟨Z1871,Z5555,Z1871,Z1871⟩,⟨Z2670,Z6442,Z2670,Z2670⟩⟩,⟨⟨(R Z352 u103 103),Z3719,Z7724,(R Z352 u103 103)⟩,⟨Z1322,(R (R Z5000 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2152,Z5810,Z2152,Z2152⟩,⟨Z2831,(R Z6622 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z689,(R (R Z4086 u12 12) u76 76),Z689,Z689⟩,⟨(R u60 Z1428 60),Z5142,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2312 45),Z6058,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3006 60),(R Z6822 u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z979,Z4516,Z979,Z979⟩,⟨(R u93 Z1593 93),Z5378,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6224,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3263,Z7124,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3320,Z7275,(R u65 Z24 65)⟩,⟨Z1001,Z4604,Z1001,Z1001⟩,⟨Z1765,Z5414,Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z6278,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z194,Z3564,Z7559,Z194⟩,⟨Z1160,(R (R Z4952 u12 12) u76 76),Z1160,Z1160⟩,⟨(R Z1975 u98 98),Z5645,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2749,(R Z6484 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R Z480 u12 12),Z3795,(R Z7810 u104 104),(R Z480 u12 12)⟩,⟨Z1354,(R (R Z5022 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2206,Z5935,Z2206,Z2206⟩,⟨(R u64 Z2855 64),Z6674,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z776,Z4148,Z776,Z776⟩,⟨(R u93 Z1489 93),Z5254,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z6108,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u60 Z3054 60),(R Z6860 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3373,(R Z7345 u104 104),(R u1 Z41 1)⟩,⟨Z1029,Z4718,Z1029,Z1029⟩,⟨Z1818,Z5469,Z1818,Z1818⟩,⟨(R u49 Z2578 49),(R Z6371 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z267,Z3614,(R Z7607 u104 104),Z267⟩,⟨Z1205,(R (R Z4969 u12 12) u76 76),Z1205,Z1205⟩,⟨Z2032,(R Z5730 u103 103),Z2032,Z2032⟩,⟨Z2776,Z6524,Z2776,Z2776⟩⟩,⟨⟨Z528,Z3860,Z528,Z528⟩,⟨Z1382,(R (R Z5041 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2237,Z5986,Z2237,Z2237⟩,⟨(R u113 Z2927 113),(R Z6740 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z883,Z4277,Z883,Z883⟩,⟨(R u29 Z1506 29),Z5325,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2384 45),Z6148,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6955,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3458,(R Z7501 u88 88),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),(R (R Z4917 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u34 Z1834 34),Z5536,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2615 113),(R Z6418 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z315,Z3675,(R (R Z7663 u88 88) u104 104),Z315⟩,⟨(R u93 Z1287 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2096 45),Z5760,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2804,Z6596,Z2804,Z2804⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4060 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1408,Z5079,Z1408,Z1408⟩,⟨Z2273,Z6022,Z2273,Z2273⟩,⟨Z2990,(R Z6806 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z936,Z4380,Z936,Z936⟩,⟨(R u29 Z1556 29),Z5358,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u64 Z2452 64),Z6192,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R Z3206 u128 128),(R Z7087 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,Z7533,(R u65 Z130 65)⟩,⟨Z1138,(R (R Z4935 u12 12) u76 76),Z1138,Z1138⟩,⟨(R u109 Z1906 109),(R Z5564 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2677,(R Z6451 u88 88),Z2677,Z2677⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3735,(R Z7771 u104 104),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1329,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1329,Z1329⟩,⟨Z2159,(R Z5819 u103 103),Z2159,Z2159⟩,⟨(R Z2837 u103 103),Z6634,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z696,(R (R Z4094 u12 12) u76 76),Z696,Z696⟩,⟨Z1441,Z5163,Z1441,Z1441⟩,⟨(R u109 Z2316 109),(R Z6070 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3015,(R Z6827 u88 88),Z3015,Z3015⟩⟩,⟨⟨Z984,Z4538,Z984,Z984⟩,⟨(R u64 Z1624 64),Z5383,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2509 113),Z6242,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 Z3268 64),(R Z7148 u104 104),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3274 64),Z7206,(R u1 Z4 1)⟩,⟨Z990,Z4553,Z990,Z990⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5389,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z6251,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3531,(R Z7539 u104 104),(R Z164 u8 8)⟩,⟨(R Z1144 u88 88),(R (R Z4940 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u34 Z1935 34),Z5580,(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u49 Z2682 49),(R (R Z6464 u88 88) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3756,Z7779,(R u1 Z415 1)⟩,⟨Z1336,(R (R Z5010 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2178,(R Z5837 u103 103),Z2178,Z2178⟩,⟨Z2843,Z6644,Z2843,Z2843⟩⟩,⟨⟨Z714,(R (R Z4104 u12 12) u76 76),Z714,Z714⟩,⟨(R (R Z1463 u76 76) u124 124),Z5194,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2321 109),Z6080,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3041,(R Z6848 u104 104),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3333,Z7311,(R u65 Z29 65)⟩,⟨Z1006,(R Z4624 u103 103),Z1006,Z1006⟩,⟨(R Z1787 u33 33),Z5432,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u49 Z2531 49),Z6288,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3574,(R Z7572 u88 88),(R u1 Z207 1)⟩,⟨Z1190,(R (R Z4957 u12 12) u76 76),Z1190,Z1190⟩,⟨Z1982,(R Z5664 u103 103),Z1982,Z1982⟩,⟨Z2760,(R Z6502 u104 104),Z2760,Z2760⟩⟩,⟨⟨Z504,Z3813,Z7838,Z504⟩,⟨Z1359,(R (R Z5028 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2217,Z5958,Z2217,Z2217⟩,⟨(R u64 Z2860 64),Z6682,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4188,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1494 93),(R Z5286 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2339 45),(R Z6122 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6876,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3385,(R Z7375 u104 104),(R u65 Z62 65)⟩,⟨(R Z1037 u88 88),(R (R Z4906 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1823,Z5480,Z1823,Z1823⟩,⟨(R u49 Z2589 49),Z6379,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3635,(R (R Z7635 u88 88) u104 104),(R u72 Z276 72)⟩,⟨Z1214,(R (R Z4974 u12 12) u76 76),Z1214,Z1214⟩,⟨Z2041,Z5741,Z2041,Z2041⟩,⟨Z2782,Z6574,Z2782,Z2782⟩⟩,⟨⟨(R Z536 u12 12),Z3875,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1390,(R (R Z5047 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2242,(R Z6000 u104 104),Z2242,Z2242⟩,⟨Z2946,Z6774,Z2946,Z2946⟩⟩,⟨⟨Z921,Z4308,Z921,Z921⟩,⟨(R u93 Z1527 93),(R Z5332 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),Z6158,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7001 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3465,(R Z7507 u88 88),(R u1 Z103 1)⟩,⟨Z1106,(R (R Z4923 u12 12) u76 76),Z1106,Z1106⟩,⟨Z1853,(R Z5543 u103 103),Z1853,Z1853⟩,⟨(R u60 Z2648 60),Z6428,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z324 u8 8),Z3689,(R Z7697 u104 104),(R Z324 u8 8)⟩,⟨Z1307,(R (R Z4992 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z5781,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2812,(R Z6608 u104 104),Z2812,Z2812⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4069 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1413,Z5104,Z1413,Z1413⟩,⟨(R (R Z2293 u76 76) u124 124),Z6036,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2995 u124 124),Z6812,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z959,(R Z4392 u103 103),Z959,Z959⟩,⟨(R u29 Z1569 29),Z5371,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),Z6210,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3216 64),Z7092,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3280 64),Z7239,(R u1 Z12 1)⟩,⟨Z994,Z4565,Z994,Z994⟩,⟨(R u34 Z1729 34),(R Z5395 u103 103),(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨(R u113 Z2518 113),(R Z6262 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z173 72),Z3545,(R Z7543 u104 104),(R u72 Z173 72)⟩,⟨Z1149,(R (R (R Z4944 u12 12) u76 76) u103 103),Z1149,Z1149⟩,⟨(R u34 Z1943 34),(R Z5600 u103 103),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u113 Z2719 113),(R Z6470 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3765,(R Z7798 u104 104),(R u65 Z441 65)⟩,⟨Z1345,(R (R Z5014 u12 12) u76 76),Z1345,Z1345⟩,⟨(R Z2187 u98 98),Z5868,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2847,Z6656,Z2847,Z2847⟩⟩,⟨⟨Z741,(R (R Z4116 u12 12) u76 76),Z741,Z741⟩,⟨(R u29 Z1477 29),Z5213,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),Z6088,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3046 u124 124),Z6852,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3351,(R Z7320 u88 88),(R u65 Z34 65)⟩,⟨Z1013,(R Z4648 u103 103),Z1013,Z1013⟩,⟨Z1800,Z5445,Z1800,Z1800⟩,⟨(R u113 Z2552 113),Z6358,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3586,Z7582,(R u65 Z232 65)⟩,⟨(R Z1196 u88 88),(R (R Z4961 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1986,(R Z5709 u103 103),Z1986,Z1986⟩,⟨Z2768,Z6510,Z2768,Z2768⟩⟩,⟨⟨(R Z508 u76 76),Z3821,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1368,(R (R (R Z5032 u12 12) u76 76) u103 103),Z1368,Z1368⟩,⟨Z2222,Z5966,Z2222,Z2222⟩,⟨(R (R Z2889 u88 88) u104 104),Z6692,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4248,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1498 93),Z5313,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),Z6134,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6946,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3422,Z7492,(R u65 Z67 65)⟩,⟨Z1042,(R (R Z4910 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1827,Z5505,Z1827,Z1827⟩,⟨(R u113 Z2602 113),Z6394,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3642,(R Z7641 u88 88),(R u72 Z287 72)⟩,⟨(R Z1225 u8 8),(R (R Z4979 u12 12) u76 76),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2054 u8 8),Z5748,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2786,Z6582,Z2786,Z2786⟩⟩,⟨⟨Z554,Z3882,Z554,Z554⟩,⟨Z1394,(R (R Z5053 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u60 Z2250 60),Z6008,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z2959 60),Z6795,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z926,Z4320,Z926,Z926⟩,⟨(R u93 Z1533 93),Z5342,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2411 109),Z6170,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7039,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,Z7513,(R u65 Z117 65)⟩,⟨Z1111,(R (R Z4927 u12 12) u76 76),Z1111,Z1111⟩,⟨(R (R Z1866 u98 98) u104 104),Z5550,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2664,Z6436,Z2664,Z2664⟩⟩,⟨⟨(R u72 Z331 72),Z3707,(R Z7705 u104 104),(R u72 Z331 72)⟩,⟨Z1316,(R (R Z4996 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2146,Z5803,Z2146,Z2146⟩,⟨Z2820,(R Z6616 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4081 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1422 60),Z5116,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2300 45),Z6052,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3000 60),(R Z6818 u88 88),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z968,Z4436,Z968,Z968⟩,⟨(R u93 Z1590 93),Z5375,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2495 49),Z6218,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3259 u128 128),(R (R Z7110 u88 88) u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,Z7245,(R u65 Z21 65)⟩,⟨Z998,(R Z4590 u103 103),Z998,Z998⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5403,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 Z2523 49),Z6272,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z183,Z3551,Z7550,Z183⟩,⟨Z1155,(R (R Z4948 u12 12) u76 76),Z1155,Z1155⟩,⟨(R (R Z1972 u98 98) u104 104),Z5606,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2736,(R Z6478 u88 88),Z2736,Z2736⟩⟩,⟨⟨Z466,Z3792,(R Z7804 u104 104),Z466⟩,⟨Z1349,(R (R Z5019 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2199,(R Z5907 u88 88),Z2199,Z2199⟩,⟨Z2852,Z6664,Z2852,Z2852⟩⟩,⟨⟨Z750,Z4134,Z750,Z750⟩,⟨(R u93 Z1486 93),Z5234,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z6096,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3050 u124 124),(R Z6857 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3357,(R Z7336 u88 88),(R u1 Z38 1)⟩,⟨Z1023,Z4702,Z1023,Z1023⟩,⟨(R Z1814 u103 103),Z5459,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,Z6368,Z2575,Z2575⟩⟩,⟨⟨Z255,Z3595,Z7599,Z255⟩,⟨Z1200,(R (R Z4966 u12 12) u76 76),Z1200,Z1200⟩,⟨Z1999,Z5719,Z1999,Z1999⟩,⟨Z2773,Z6518,Z2773,Z2773⟩⟩,⟨⟨Z512,Z3830,Z512,Z512⟩,⟨Z1377,(R (R Z5037 u12 12) u76 76),Z1377,Z1377⟩,⟨Z2231,Z5980,Z2231,Z2231⟩,⟨Z2893,Z6722,Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4258,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),(R Z5319 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2365 109),Z6142,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u60 Z3067 60),(R Z6951 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3454,Z7496,(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),(R (R Z4914 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u34 Z1831 34),Z5526,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2612 113),Z6408,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z298,Z3649,(R (R Z7660 u88 88) u104 104),Z298⟩,⟨Z1278,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1278,Z1278⟩,⟨(R u45 Z2084 45),Z5754,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2797,Z6590,Z2797,Z2797⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4054 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1404,Z5068,Z1404,Z1404⟩,⟨(R Z2264 u12 12),Z6016,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2979,Z6800,Z2979,Z2979⟩⟩,⟨⟨Z932,Z4356,Z932,Z932⟩,⟨Z1553,Z5350,Z1553,Z1553⟩,⟨(R u109 Z2424 109),(R Z6186 u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 Z3169 64),(R Z7083 u88 88),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3500,Z7519,(R u65 Z127 65)⟩,⟨Z1120,(R (R Z4931 u12 12) u76 76),Z1120,Z1120⟩,⟨(R u45 Z1873 45),(R Z5559 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2673,Z6444,Z2673,Z2673⟩⟩,⟨⟨(R u72 Z380 72),Z3722,Z7725,(R u72 Z380 72)⟩,⟨Z1323,(R (R Z5001 u12 12) u76 76),Z1323,Z1323⟩,⟨(R u34 Z2154 34),Z5812,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R Z2834 u103 103),(R Z6624 u104 104),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4088 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u60 Z1431 60),Z5144,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2313 109),Z6060,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3009 60),(R Z6823 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z980,Z4520,Z980,Z980⟩,⟨(R u93 Z1594 93),Z5380,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z6226,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R Z7137 u104 104),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,Z7285,(R u65 Z25 65)⟩,⟨Z1002,Z4608,Z1002,Z1002⟩,⟨Z1770,Z5417,Z1770,Z1770⟩,⟨(R u49 Z2527 49),Z6280,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3566,Z7562,(R u1 Z195 1)⟩,⟨Z1165,(R (R Z4953 u12 12) u76 76),Z1165,Z1165⟩,⟨(R (R Z1976 u98 98) u104 104),Z5646,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2750,(R Z6486 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R Z483 u12 12),Z3799,(R Z7813 u104 104),(R Z483 u12 12)⟩,⟨Z1355,(R (R Z5023 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2209,Z5939,Z2209,Z2209⟩,⟨Z2856,Z6676,Z2856,Z2856⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4149,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1490 93),Z5262,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z6114,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u60 Z3055 60),(R Z6861 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3375,Z7348,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1030,Z4730,Z1030,Z1030⟩,⟨(R u34 Z1819 34),Z5471,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 Z2579 49),(R Z6372 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3615,(R Z7608 u104 104),(R Z268 u8 8)⟩,⟨Z1206,(R (R Z4970 u12 12) u76 76),Z1206,Z1206⟩,⟨Z2033,(R Z5731 u103 103),Z2033,Z2033⟩,⟨Z2777,Z6526,Z2777,Z2777⟩⟩,⟨⟨Z529,Z3861,Z529,Z529⟩,⟨Z1383,(R (R Z5042 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2238,Z5988,Z2238,Z2238⟩,⟨(R u113 Z2928 113),Z6743,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z894,Z4280,Z894,Z894⟩,⟨(R u29 Z1507 29),Z5328,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),Z6150,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6957,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3460,(R Z7503 u88 88),(R u1 Z99 1)⟩,⟨Z1091,(R (R Z4919 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1835,Z5537,Z1835,Z1835⟩,⟨(R u113 Z2616 113),(R Z6420 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z320,Z3680,(R (R Z7665 u88 88) u104 104),Z320⟩,⟨(R u93 Z1292 93),(R (R Z4987 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),(R Z5762 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2807,(R Z6602 u104 104),Z2807,Z2807⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4062 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1409,(R Z5080 u103 103),Z1409,Z1409⟩,⟨Z2279,Z6024,Z2279,Z2279⟩,⟨Z2991,Z6807,Z2991,Z2991⟩⟩,⟨⟨Z941,Z4384,Z941,Z941⟩,⟨(R u29 Z1564 29),Z5363,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2457 u16 16),Z6198,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3207 u128 128),Z7088,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3506,Z7534,Z139⟩,⟨Z1139,(R (R Z4936 u12 12) u76 76),Z1139,Z1139⟩,⟨(R Z1920 u103 103),(R Z5565 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2678 u124 124),(R Z6452 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3737,(R Z7772 u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1330,(R (R Z5005 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2165,(R Z5826 u103 103),Z2165,Z2165⟩,⟨(R Z2838 u103 103),Z6636,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4098 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1444,Z5164,Z1444,Z1444⟩,⟨(R u109 Z2317 109),(R Z6072 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3018,Z6830,Z3018,Z3018⟩⟩,⟨⟨Z985,Z4540,Z985,Z985⟩,⟨(R Z1627 u16 16),Z5384,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2510 113),Z6244,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 (R u60 Z3269 60) 64),(R Z7150 u104 104),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 (R u60 Z3275 60) 64),(R Z7207 u104 104),(R u1 Z5 1)⟩,⟨Z991,Z4556,Z991,Z991⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5391 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),Z6252,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3540,(R Z7540 u104 104),(R Z165 u12 12)⟩,⟨(R Z1145 u88 88),(R (R Z4941 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u34 Z1936 34),Z5586,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2705,(R Z6466 u88 88),Z2705,Z2705⟩⟩,⟨⟨(R u1 Z420 1),Z3758,Z7785,(R u1 Z420 1)⟩,⟨Z1337,(R (R Z5011 u12 12) u76 76),Z1337,Z1337⟩,⟨(R Z2183 u98 98),Z5845,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2844,Z6646,Z2844,Z2844⟩⟩,⟨⟨Z715,(R (R Z4106 u12 12) u76 76),Z715,Z715⟩,⟨(R (R Z1464 u76 76) u124 124),Z5198,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2322 109),Z6082,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3042,Z6849,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3335,(R Z7312 u104 104),(R u65 Z30 65)⟩,⟨Z1007,(R Z4628 u103 103),Z1007,Z1007⟩,⟨(R Z1788 u33 33),Z5434,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z6350,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3575,(R Z7575 u88 88),(R u65 Z221 65)⟩,⟨Z1192,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1192,Z1192⟩,⟨Z1983,Z5668,Z1983,Z1983⟩,⟨Z2762,(R Z6504 u104 104),Z2762,Z2762⟩⟩,⟨⟨Z505,Z3816,Z7844,Z505⟩,⟨Z1360,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1360,Z1360⟩,⟨Z2218,Z5960,Z2218,Z2218⟩,⟨Z2867,Z6683,Z2867,Z2867⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4206,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1495 93),Z5294,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),(R Z6124 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u60 Z3060 60),Z6887,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3390,Z7390,(R u65 Z63 65)⟩,⟨(R Z1038 u88 88),(R (R Z4907 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1824,Z5489,Z1824,Z1824⟩,⟨(R u49 Z2590 49),Z6382,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3637,(R Z7636 u88 88),(R u72 Z277 72)⟩,⟨Z1216,(R (R Z4975 u12 12) u76 76),Z1216,Z1216⟩,⟨Z2044,Z5743,Z2044,Z2044⟩,⟨Z2783,Z6576,Z2783,Z2783⟩⟩,⟨⟨Z538,Z3879,Z538,Z538⟩,⟨Z1391,(R (R Z5049 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2243,Z6002,Z2243,Z2243⟩,⟨(R u60 Z2947 60),Z6777,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z922,Z4312,Z922,Z922⟩,⟨(R u93 Z1528 93),Z5334,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2397 45),Z6160,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7002,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3467,(R Z7508 u88 88),(R u1 Z104 1)⟩,⟨Z1107,(R (R Z4924 u12 12) u76 76),Z1107,Z1107⟩,⟨Z1854,Z5544,Z1854,Z1854⟩,⟨Z2651,Z6430,Z2651,Z2651⟩⟩,⟨⟨(R Z325 u8 8),Z3690,Z7698,(R Z325 u8 8)⟩,⟨Z1309,(R (R Z4993 u12 12) u76 76),Z1309,Z1309⟩,⟨(R u109 Z2128 109),(R Z5792 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2815,(R Z6610 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4074 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1414,(R Z5107 u103 103),Z1414,Z1414⟩,⟨(R (R Z2294 u76 76) u124 124),Z6038,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z2996 u124 124),Z6813,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z960,Z4396,Z960,Z960⟩,⟨(R u93 Z1580 93),Z5372,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2491 49),Z6212,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3237,Z7093,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R u64 (R u60 Z3281 60) 64),(R Z7240 u104 104),(R (R u1 Z18 1) u33 33)⟩,⟨Z995,Z4576,Z995,Z995⟩,⟨(R u34 Z1730 34),(R Z5396 u103 103),(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u113 Z2519 113),(R Z6264 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3546,(R Z7544 u104 104),(R u72 Z174 72)⟩,⟨Z1151,(R (R Z4945 u12 12) u76 76),Z1151,Z1151⟩,⟨Z1948,Z5601,Z1948,Z1948⟩,⟨(R u113 Z2720 113),(R Z6472 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3767,(R Z7799 u104 104),(R u65 Z446 65)⟩,⟨Z1346,(R (R Z5015 u12 12) u76 76),Z1346,Z1346⟩,⟨Z2189,Z5871,Z2189,Z2189⟩,⟨(R u64 Z2848 64),Z6658,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z742,(R (R Z4118 u12 12) u76 76),Z742,Z742⟩,⟨(R u29 Z1483 29),Z5225,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),Z6090,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3047 u124 124),Z6853,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3352,Z7321,Z35⟩,⟨Z1017,Z4668,Z1017,Z1017⟩,⟨Z1811,Z5454,Z1811,Z1811⟩,⟨(R u113 Z2553 113),Z6365,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3589,Z7583,(R u65 Z233 65)⟩,⟨(R Z1197 u88 88),(R (R Z4962 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1987,Z5713,Z1987,Z1987⟩,⟨Z2769,Z6512,Z2769,Z2769⟩⟩,⟨⟨(R Z509 u76 76),Z3823,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1369,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1369,Z1369⟩,⟨Z2223,Z5968,Z2223,Z2223⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6694,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4252,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1499 93),Z5315,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2360 109),Z6136,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z6947 u88 88),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3427,(R Z7493 u104 104),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),(R (R Z4911 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5521,Z1828,Z1828⟩,⟨(R u113 Z2603 113),(R Z6402 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3644,(R (R Z7652 u88 88) u104 104),(R u72 Z288 72)⟩,⟨(R Z1226 u8 8),(R (R Z4980 u12 12) u76 76),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2055 u8 8),Z5749,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2787,Z6584,Z2787,Z2787⟩⟩,⟨⟨Z555,Z3884,Z555,Z555⟩,⟨Z1395,(R (R Z5056 u12 12) u76 76),Z1395,Z1395⟩,⟨(R u60 Z2254 60),Z6010,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z2962 60),Z6797,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z927,Z4328,Z927,Z927⟩,⟨(R u93 Z1535 93),Z5343,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2412 109),Z6178,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7054,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,(R Z7514 u104 104),(R u65 Z118 65)⟩,⟨Z1114,(R (R Z4928 u12 12) u76 76),Z1114,Z1114⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5551 u103 103),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2666,Z6438,Z2666,Z2666⟩⟩,⟨⟨(R u72 Z332 72),Z3710,(R Z7706 u104 104),(R u72 Z332 72)⟩,⟨Z1317,(R (R Z4997 u12 12) u76 76),Z1317,Z1317⟩,⟨(R u34 Z2150 34),Z5807,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2822,(R Z6618 u104 104),Z2822,Z2822⟩⟩,⟨⟨Z671,(R (R Z4082 u12 12) u76 76),Z671,Z671⟩,⟨Z1424,(R Z5140 u103 103),Z1424,Z1424⟩,⟨(R u45 Z2302 45),(R Z6054 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3002 60),(R Z6820 u88 88),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z969,Z4444,Z969,Z969⟩,⟨(R u93 Z1591 93),Z5376,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2498 49),Z6220,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3260 u128 128),Z7119,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,(R Z7265 u104 104),(R u65 Z22 65)⟩,⟨Z999,(R Z4592 u103 103),Z999,Z999⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5411,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2524 49),Z6274,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z186 72),Z3553,Z7553,(R u72 Z186 72)⟩,⟨Z1156,(R (R Z4950 u12 12) u76 76),Z1156,Z1156⟩,⟨(R (R Z1973 u98 98) u104 104),Z5608,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2742,(R Z6480 u88 88),Z2742,Z2742⟩⟩,⟨⟨Z469,Z3793,(R Z7806 u104 104),Z469⟩,⟨Z1351,(R (R Z5020 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2204,Z5919,Z2204,Z2204⟩,⟨Z2853,Z6666,Z2853,Z2853⟩⟩,⟨⟨(R u80 Z755 80),Z4136,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1487 93),Z5236,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),Z6102,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3051,(R Z6858 u104 104),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3359,(R Z7341 u88 88),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1024,Z4706,Z1024,Z1024⟩,⟨Z1815,Z5460,Z1815,Z1815⟩,⟨(R u49 Z2576 49),(R Z6369 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z256,Z3596,(R Z7605 u104 104),Z256⟩,⟨Z1202,(R (R Z4967 u12 12) u76 76),Z1202,Z1202⟩,⟨Z2001,(R Z5726 u103 103),Z2001,Z2001⟩,⟨Z2774,Z6520,Z2774,Z2774⟩⟩,⟨⟨Z524,Z3854,Z524,Z524⟩,⟨Z1380,(R (R Z5038 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2235,(R Z5982 u88 88),Z2235,Z2235⟩,⟨(R u49 Z2895 49),(R Z6723 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4261,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1503 29),Z5320,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2381,Z6144,Z2381,Z2381⟩,⟨(R u60 Z3068 60),Z6952,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3455,Z7497,(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),(R (R Z4915 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u34 Z1832 34),Z5527,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u113 Z2613 113),Z6414,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z3651,(R (R Z7661 u88 88) u104 104),Z300⟩,⟨(R u93 Z1281 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2089 45),Z5757,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2801,Z6592,Z2801,Z2801⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4056 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1406,Z5069,Z1406,Z1406⟩,⟨Z2269,Z6018,Z2269,Z2269⟩,⟨Z2982,Z6801,Z2982,Z2982⟩⟩,⟨⟨Z933,Z4364,Z933,Z933⟩,⟨(R u29 Z1554 29),Z5353,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,(R Z6188 u88 88),Z2435,Z2435⟩,⟨Z3183,Z7084,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3501,(R Z7531 u104 104),(R u65 Z128 65)⟩,⟨Z1127,(R (R Z4932 u12 12) u76 76),Z1127,Z1127⟩,⟨(R u45 Z1886 45),(R Z5560 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2675 u124 124),(R Z6449 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3729,(R Z7769 u104 104),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1324,(R (R Z5002 u12 12) u76 76),Z1324,Z1324⟩,⟨Z2155,Z5813,Z2155,Z2155⟩,⟨Z2835,Z6630,Z2835,Z2835⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4090 u12 12) u76 76) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1434 u12 12),Z5148,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2314 109),Z6066,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3011,(R Z6824 u88 88),Z3011,Z3011⟩⟩,⟨⟨Z981,(R Z4524 u103 103),Z981,Z981⟩,⟨(R u93 Z1595 93),Z5381,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),Z6228,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3266 64),Z7138,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3325,Z7307,(R u65 Z26 65)⟩,⟨Z1003,Z4616,Z1003,Z1003⟩,⟨Z1782,Z5422,Z1782,Z1782⟩,⟨(R u49 (R u34 Z2528 34) 49),Z6282,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3568,(R Z7567 u88 88),(R u1 Z200 1)⟩,⟨Z1167,(R (R Z4954 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1978,Z5652,Z1978,Z1978⟩,⟨Z2751,(R Z6488 u88 88),Z2751,Z2751⟩⟩,⟨⟨Z491,Z3800,Z7825,Z491⟩,⟨Z1356,(R (R Z5024 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2212,Z5943,Z2212,Z2212⟩,⟨(R u64 Z2857 64),Z6678,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u80 Z806 80),Z4156,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1491 93),Z5263,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),Z6116,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u60 Z3056 60),Z6863,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3378,Z7350,(R u1 Z43 1)⟩,⟨Z1031,Z4732,Z1031,Z1031⟩,⟨(R u34 Z1820 34),(R Z5473 u103 103),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u49 Z2586 49),Z6374,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3620,(R Z7610 u104 104),(R Z269 u8 8)⟩,⟨Z1208,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1208,Z1208⟩,⟨Z2035,Z5732,Z2035,Z2035⟩,⟨Z2778,Z6528,Z2778,Z2778⟩⟩,⟨⟨Z531,Z3866,Z531,Z531⟩,⟨Z1384,(R (R Z5043 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2239,Z5994,Z2239,Z2239⟩,⟨(R u113 Z2933 113),Z6753,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z906,(R Z4284 u103 103),Z906,Z906⟩,⟨(R u29 Z1508 29),Z5329,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),Z6152,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u60 Z3072 60),Z6962,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3462,(R (R Z7504 u88 88) u104 104),(R u1 Z100 1)⟩,⟨Z1095,(R (R Z4920 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1836,Z5540,Z1836,Z1836⟩,⟨(R u113 Z2617 113),Z6422,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3682,(R Z7667 u88 88),(R Z321 u8 8)⟩,⟨(R u93 Z1293 93),(R (R Z4989 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),(R Z5764 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2809,(R Z6603 u104 104),Z2809,Z2809⟩⟩,⟨⟨Z564,(R (R Z4064 u12 12) u76 76),Z564,Z564⟩,⟨Z1410,Z5083,Z1410,Z1410⟩,⟨(R Z2290 u76 76),Z6030,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2992,Z6809,Z2992,Z2992⟩⟩,⟨⟨Z953,Z4386,Z953,Z953⟩,⟨(R u29 Z1565 29),Z5364,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2468 80),Z6200,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3208 u128 128),Z7089,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3512,Z7535,Z141⟩,⟨Z1140,(R (R Z4937 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1924,Z5568,Z1924,Z1924⟩,⟨(R Z2679 u124 124),(R Z6458 u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z406,Z3738,(R Z7773 u104 104),Z406⟩,⟨Z1331,(R (R Z5006 u12 12) u76 76),Z1331,Z1331⟩,⟨Z2166,(R Z5827 u103 103),Z2166,Z2166⟩,⟨(R Z2839 u103 103),Z6638,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4100 u12 12) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1450,(R Z5167 u103 103),Z1450,Z1450⟩,⟨(R u109 Z2318 109),Z6074,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3025,(R Z6831 u104 104),Z3025,Z3025⟩⟩,⟨⟨Z986,Z4548,Z986,Z986⟩,⟨(R u80 Z1638 80),Z5385,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2511 113),(R Z6246 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z7165,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 (R u60 Z3276 60) 64),Z7209,(R u1 Z8 1)⟩,⟨Z992,(R Z4558 u103 103),Z992,Z992⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5392 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),Z6258,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z3542,(R Z7541 u104 104),(R (R Z166 u8 8) u12 12)⟩,⟨(R Z1147 u88 88),(R (R Z4942 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u34 Z1937 34),Z5587,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u113 Z2708 113),(R Z6467 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3759,Z7789,(R u65 Z434 65)⟩,⟨Z1342,(R (R Z5012 u12 12) u76 76),Z1342,Z1342⟩,⟨(R Z2184 u98 98),Z5852,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u64 Z2845 64),Z6648,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z722,(R (R Z4108 u12 12) u76 76),Z722,Z722⟩,⟨(R (R Z1465 u76 76) u124 124),Z5199,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2323 109),Z6084,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3043,Z6850,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3337,Z7313,(R u65 Z31 65)⟩,⟨Z1008,(R Z4636 u103 103),Z1008,Z1008⟩,⟨(R Z1789 u33 33),Z5438,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2549 113),(R Z6354 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3578,(R Z7576 u88 88),(R u65 Z226 65)⟩,⟨Z1193,(R (R Z4959 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1984,Z5671,Z1984,Z1984⟩,⟨Z2763,Z6506,Z2763,Z2763⟩⟩,⟨⟨(R Z506 u76 76),Z3817,Z7846,(R Z506 u76 76)⟩,⟨Z1363,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1363,Z1363⟩,⟨Z2219,Z5962,Z2219,Z2219⟩,⟨(R (R Z2887 u104 104) u128 128),Z6684,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4212,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1496 93),Z5301,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),Z6126,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u60 Z3061 60),Z6918,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3413,(R Z7489 u88 88),(R u65 Z64 65)⟩,⟨(R Z1040 u88 88),(R (R Z4908 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1825,Z5497,Z1825,Z1825⟩,⟨(R u49 Z2591 49),Z6386,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3639,(R Z7637 u88 88),(R u72 Z285 72)⟩,⟨(R Z1222 u8 8),(R (R Z4977 u12 12) u76 76),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2052 u8 8),Z5745,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2784,Z6578,Z2784,Z2784⟩⟩,⟨⟨Z550,Z3880,Z550,Z550⟩,⟨Z1392,(R (R Z5050 u12 12) u76 76),Z1392,Z1392⟩,⟨(R u60 Z2245 60),Z6004,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2952,Z6793,Z2952,Z2952⟩⟩,⟨⟨Z923,Z4314,Z923,Z923⟩,⟨(R u93 Z1530 93),Z5335,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2398 45),Z6162,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7009 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,(R Z7509 u88 88),(R u65 Z115 65)⟩,⟨Z1108,(R (R Z4925 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1864,Z5545,Z1864,Z1864⟩,⟨Z2660,Z6432,Z2660,Z2660⟩⟩,⟨⟨(R u72 Z328 72),Z3691,Z7699,(R u72 Z328 72)⟩,⟨Z1310,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1310,Z1310⟩,⟨Z2136,(R Z5794 u103 103),Z2136,Z2136⟩,⟨Z2817,(R Z6612 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4078 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1417 60),Z5110,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2297 45),Z6046,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2998 u124 124),Z6815,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z962,Z4408,Z962,Z962⟩,⟨(R u93 Z1581 93),Z5373,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),Z6214,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3255,Z7096,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 (R u60 Z3282 60) 64),Z7241,(R u65 Z19 65)⟩,⟨Z996,Z4584,Z996,Z996⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5399,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u113 Z2521 113),Z6268,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3547,Z7546,(R u72 Z179 72)⟩,⟨Z1153,(R (R Z4946 u12 12) u76 76),Z1153,Z1153⟩,⟨Z1960,Z5602,Z1960,Z1960⟩,⟨Z2731,(R Z6474 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z455,Z3773,(R Z7800 u104 104),Z455⟩,⟨Z1347,(R (R Z5016 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2197,Z5875,Z2197,Z2197⟩,⟨(R u64 Z2849 64),Z6660,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4120 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1484 93),Z5226,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),Z6092,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3048 u124 124),Z6854,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3353,Z7323,(R u1 Z36 1)⟩,⟨Z1018,Z4694,Z1018,Z1018⟩,⟨(R Z1812 u103 103),Z5455,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2555 113),Z6366,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,Z3591,(R Z7597 u104 104),Z244⟩,⟨(R Z1198 u88 88),(R (R Z4964 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1996,Z5715,Z1996,Z1996⟩,⟨Z2771,Z6514,Z2771,Z2771⟩⟩,⟨⟨Z510,Z3824,Z510,Z510⟩,⟨Z1370,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1370,Z1370⟩,⟨Z2224,Z5974,Z2224,Z2224⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6696,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4254,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1500,Z5317,Z1500,Z1500⟩,⟨(R u109 Z2361 109),(R Z6138 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6948,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3451,Z7494,(R Z87 u98 98)⟩,⟨(R u29 Z1056 29),(R (R Z4912 u12 12) u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u34 Z1829 34),Z5522,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2604 113),(R Z6404 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3645,(R Z7653 u88 88),(R u72 Z289 72)⟩,⟨(R Z1227 u8 8),(R (R Z4981 u12 12) u76 76),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2056 u8 8),Z5752,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2792,Z6586,Z2792,Z2792⟩⟩,⟨⟨Z557,Z3885,Z557,Z557⟩,⟨Z1396,Z5057,Z1396,Z1396⟩,⟨(R u60 Z2256 60),Z6012,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z2965,(R Z6798 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z930,Z4334,Z930,Z930⟩,⟨(R u93 Z1536 93),Z5345,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2420 109),Z6182,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7057,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3496,Z7516,(R u65 Z125 65)⟩,⟨Z1116,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1116,Z1116⟩,⟨(R (R Z1870 u98 98) u104 104),Z5552,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2667,Z6440,Z2667,Z2667⟩⟩,⟨⟨(R u72 Z334 72),Z3715,(R Z7708 u104 104),(R u72 Z334 72)⟩,⟨Z1321,(R (R Z4998 u12 12) u76 76),Z1321,Z1321⟩,⟨(R u34 Z2151 34),Z5809,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2828,(R Z6620 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z688,(R (R Z4084 u12 12) u76 76),Z688,Z688⟩,⟨(R u60 Z1426 60),Z5141,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2307 45),(R Z6056 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u60 Z3005 60),(R (R Z6821 u88 88) u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z971,Z4456,Z971,Z971⟩,⟨(R u93 Z1592 93),Z5377,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2499 49),Z6222,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3261 u128 128),(R Z7120 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R Z7267 u104 104),(R u65 Z23 65)⟩,⟨Z1000,Z4600,Z1000,Z1000⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5413,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 (R u34 Z2525 34) 49),Z6276,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3563,Z7555,(R Z191 u76 76)⟩,⟨Z1158,(R (R Z4951 u12 12) u76 76),Z1158,Z1158⟩,⟨(R Z1974 u104 104),Z5633,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2748,(R Z6482 u88 88),Z2748,Z2748⟩⟩,⟨⟨Z478,Z3794,(R Z7808 u104 104),Z478⟩,⟨Z1353,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1353,Z1353⟩,⟨Z2205,Z5931,Z2205,Z2205⟩,⟨(R u64 Z2854 64),Z6668,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z767,Z4140,Z767,Z767⟩,⟨(R u93 Z1488 93),Z5243,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),Z6106,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6859 u104 104),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3372,Z7344,(R u1 Z40 1)⟩,⟨Z1025,Z4716,Z1025,Z1025⟩,⟨(R Z1817 u103 103),Z5464,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),(R Z6370 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z265,Z3613,(R Z7606 u104 104),Z265⟩,⟨Z1203,(R (R Z4968 u12 12) u76 76),Z1203,Z1203⟩,⟨Z2031,(R Z5728 u103 103),Z2031,Z2031⟩,⟨Z2775,Z6522,Z2775,Z2775⟩⟩,⟨⟨Z525,Z3856,Z525,Z525⟩,⟨Z1381,(R (R Z5040 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2236,(R Z5984 u88 88),Z2236,Z2236⟩,⟨(R u113 Z2921 113),Z6739,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4276,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1505 29),Z5322,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z6146,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6953,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3456,Z7498,(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),(R (R Z4916 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u34 Z1833 34),Z5531,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u113 Z2614 113),Z6416,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z314,Z3672,(R (R Z7662 u88 88) u104 104),Z314⟩,⟨(R u93 Z1286 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2095 45),Z5759,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2803,Z6594,Z2803,Z2803⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4058 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1407,Z5078,Z1407,Z1407⟩,⟨Z2270,Z6020,Z2270,Z2270⟩,⟨Z2989,Z6803,Z2989,Z2989⟩⟩,⟨⟨Z934,Z4368,Z934,Z934⟩,⟨(R u29 Z1555 29),Z5354,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u64 Z2449 64),Z6190,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R Z3205 u128 128),Z7086,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3503,Z7532,(R u65 Z129 65)⟩,⟨Z1128,(R (R Z4933 u12 12) u76 76),Z1128,Z1128⟩,⟨(R u109 Z1905 109),(R Z5562 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2676 u124 124),(R Z6450 u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3733,(R Z7770 u104 104),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1327,(R (R Z5003 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u34 Z2156 34),Z5816,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R Z2836 u103 103),Z6632,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4092 u12 12) u76 76) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1440,Z5158,Z1440,Z1440⟩,⟨(R u109 Z2315 109),Z6068,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3012,(R Z6826 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z983,Z4534,Z983,Z983⟩,⟨Z1606,(R Z5382 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z6238,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3267 64),(R Z7145 u104 104),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,(R Z7308 u88 88),(R u65 Z27 65)⟩,⟨Z1004,Z4618,Z1004,Z1004⟩,⟨Z1783,(R Z5423 u103 103),Z1783,Z1783⟩,⟨(R u49 Z2529 49),Z6284,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3570,(R (R Z7570 u88 88) u104 104),(R u1 Z201 1)⟩,⟨Z1172,(R (R Z4955 u12 12) u76 76),Z1172,Z1172⟩,⟨Z1980,Z5657,Z1980,Z1980⟩,⟨Z2754,Z6498,Z2754,Z2754⟩⟩,⟨⟨Z495,Z3809,Z7833,Z495⟩,⟨Z1357,(R (R Z5025 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2213,Z5954,Z2213,Z2213⟩,⟨(R u64 Z2858 64),Z6680,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4164,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1492 93),(R Z5269 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),Z6118,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6869,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3382,Z7351,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1035,(R (R Z4904 u12 12) u76 76),Z1035,Z1035⟩,⟨(R u34 Z1821 34),Z5477,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u49 Z2587 49),Z6377,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3632,Z7612,(R Z270 u8 8)⟩,⟨Z1210,(R (R Z4972 u12 12) u76 76),Z1210,Z1210⟩,⟨Z2036,Z5734,Z2036,Z2036⟩,⟨Z2780,(R Z6570 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R Z533 u12 12),Z3868,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1385,(R (R Z5045 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2240,Z5996,Z2240,Z2240⟩,⟨(R u113 Z2934 113),Z6766,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z907,Z4288,Z907,Z907⟩,⟨(R u29 Z1509 29),Z5330,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2393 45),Z6154,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u60 Z3076 60),(R Z6971 u88 88),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3463,(R Z7505 u88 88),(R u1 Z101 1)⟩,⟨Z1096,(R (R Z4921 u12 12) u76 76),Z1096,Z1096⟩,⟨Z1837,Z5541,Z1837,Z1837⟩,⟨Z2628,Z6424,Z2628,Z2628⟩⟩,⟨⟨(R Z322 u8 8),Z3684,(R Z7673 u88 88),(R Z322 u8 8)⟩,⟨(R u93 Z1299 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),(R Z5766 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2810,(R Z6604 u104 104),Z2810,Z2810⟩⟩,⟨⟨Z618,(R (R Z4066 u12 12) u76 76),Z618,Z618⟩,⟨Z1411,Z5093,Z1411,Z1411⟩,⟨(R (R Z2291 u76 76) u124 124),Z6032,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z2993 u124 124),(R Z6810 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z957,Z4388,Z957,Z957⟩,⟨(R u29 Z1567 29),(R Z5365 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2474 80),(R Z6202 u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3209,Z7090,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3527,Z7536,(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1142 u88 88),(R (R Z4938 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u34 Z1925 34),Z5571,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R Z2680 u124 124),(R Z6460 u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3739,(R Z7774 u104 104),(R u1 Z408 1)⟩,⟨Z1333,(R (R Z5007 u12 12) u76 76),Z1333,Z1333⟩,⟨Z2174,(R Z5831 u103 103),Z2174,Z2174⟩,⟨Z2840,Z6640,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4101 u12 12) u76 76),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R Z1461 u124 124),Z5181,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2319 109),Z6076,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3037,Z6833,Z3037,Z3037⟩⟩,⟨⟨Z988,Z4550,Z988,Z988⟩,⟨(R u80 Z1644 80),Z5386,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2512 113),(R Z6248 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z7202,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39218 ok39218)
